#!/usr/bin/env bash
# fake.sh … FILE: Agda's progress lines for FILE, taking the seconds its `COST n` words add up to.
# A `HALF` with no `WHOLE` after it is a prefix that does not check.
for f in "$@"; do case $f in *.agda) break;; esac; done
echo "Checking ${f%.agda} ($f)."
echo " Checking Lib (Lib.agda)."
sleep 0.2
echo " Finished Lib."
grep -q HALF "$f" && ! grep -q WHOLE "$f" && { echo "error"; exit 42; }
sleep "$(grep -o 'COST [0-9.]*' "$f" | awk '{s += $2} END {print s + 0}')"
echo "Finished ${f%.agda}."
