#!/bin/sh
set -eu
src=$(cd "$(dirname "$0")" && pwd)
out=$1
for name in MainAudit RateAudit RateScope PublicationAudit PublicationScope ProgramCases ExplicitMetric OutputCopy SeedCoordinates CommonTolerance; do
  case "$name" in
    PublicationAudit|PublicationScope|ProgramCases) result=$name-final.log ;;
    *) result=$name.log ;;
  esac
  lake env lean "$src/checks/$name.lean" > "$out/$result" 2>&1 || { cat "$out/$result"; exit 1; }
  cmp "$src/expected/$result" "$out/$result"
  echo "identical $result"
done
python3 "$src/audit.py" "$out"
