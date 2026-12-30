#!/usr/bin/env bash
# Run one of src/'s programs leaving NOTHING behind.
# The source uses NodeNext .js import specifiers, so it can't run under node
# directly — it must be compiled first. tsconfig stays noEmit:true; we emit to
# a throwaway dir one level under typescript/ (so `node` still finds
# node_modules) and delete it on ANY exit. The rest of the args pass straight
# through, e.g.
#   scripts/run-compiled.sh oracle 500        the first 500 seeds
#   scripts/run-compiled.sh oracle 100 300    seeds 300 … 399
set -euo pipefail
cd "$(dirname "$0")/.."                 # → typescript/
name=$1; shift
out=".$name-tmp"
trap 'rm -rf "$out"' EXIT
./node_modules/.bin/tsc --outDir "$out" --rootDir src --noEmit false
node "$out/$name.js" "$@"
