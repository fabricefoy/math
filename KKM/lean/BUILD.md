# Local build

From KKM/lean, with Lean 4.19.0 installed, run on Linux:

~~~sh
lake --no-cache build
~~~

On macOS, the pinned toolchain may require the system compiler for the native plugin. With the pinned toolchain on PATH, the following command passed in a clean local build:

~~~sh
LEAN_CC=/usr/bin/clang LIBRARY_PATH="$(lean --print-prefix)/lib" lake --no-cache build
~~~

The default targets are listed in lakefile.toml. A successful build checks those targets, not every classical statement in the papers. Consult the theorem index for scope.
