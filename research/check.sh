#!/bin/bash
# Typecheck one scratch module:  research/check.sh Bridge
# Prints Agda's errors, then EXIT=0 on success.  One at a time.
export PATH="$HOME/.cabal/bin:$PATH" LC_ALL=C.UTF-8 LANG=C.UTF-8
cd "$(dirname "$0")/../agda-impl" || exit 1
ln -sfn ../research/scratch scratch
timeout 580 agda +RTS -M12G -A256m -RTS -W error "scratch/$1.agda" 2>&1 | grep -v "^ *Checking" | head -"${2:-40}"
echo "EXIT=${PIPESTATUS[0]}"
rm scratch
