#!/bin/sh
# Run from a copy of this directory. Evidence and reference logs are read-only.
set -eu
cd "$(dirname "$0")"
base=$(pwd)
test ! -e rerun || { echo "Choose a fresh copy without rerun/" >&2; exit 1; }
mkdir rerun
cd snapshot
shasum -a 256 -c ../proof.sha256 > ../rerun/proof.log
cd lean

unset LEAN_PATH LEAN_SRC_PATH LAKE_PACKAGES_DIR

if [ "$(uname -s)" = Darwin ]; then
  export LEAN_CC=/usr/bin/clang LEAN_AR=/usr/bin/ar
  export LIBRARY_PATH="$(lean --print-prefix)/lib"
fi
test ! -e .lake/build
test -z "$(find . -path './.lake/packages' -prune -o \( -name '*.olean' -o -name '*.ilean' -o -name '*.o' \) -print)"
lean --version
lake --version
if [ ! -d .lake/packages ]; then lake exe cache get; fi
(cd .. && shasum -a 256 -c ../proof.sha256 > ../rerun/source-after-cache.log)
while read -r pkg rev tree; do
  test "$(git -C .lake/packages/"$pkg" rev-parse HEAD)" = "$rev"
  test "$(git -C .lake/packages/"$pkg" rev-parse 'HEAD^{tree}')" = "$tree"
  test -z "$(git -C .lake/packages/"$pkg" status --porcelain)"
done < ../../dependencies.tsv
lake build > "$base/rerun/lake-build.log" 2>&1
cd ..
shasum -a 256 -c ../proof.sha256 > ../rerun/after.log
cd lean
sh ../../controls.sh "$base/rerun"
