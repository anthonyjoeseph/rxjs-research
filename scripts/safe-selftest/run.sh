#!/usr/bin/env bash
# PROVES unsafe-check IS LOAD-BEARING: each failing tree must FAIL naming its
# check, the clean tree must PASS, and a tree of no modules must not.
S=scripts/safe-selftest
T=scripts/check-safe.py
fail=0

must_fail() {
  if out=$("$T" --src "$S/$1" 2>&1); then
    echo "SELFTEST FAIL: $1 PASSED — its check is dead"
    fail=1
  elif ! echo "$out" | grep -q "$2"; then
    echo "SELFTEST FAIL: $1 failed without reporting $2"
    fail=1
  fi
}

must_fail undeclared UNDECLARED
must_fail claim CLAIM
must_fail pragma PRAGMA
must_fail none "no modules"
for t in ok owing; do
  out=$("$T" --src "$S/$t" 2>&1) || { echo "SELFTEST FAIL: $t was rejected: $out"; fail=1; }
done

[ $fail -eq 0 ] || exit 1
echo "unsafe-selftest: PASS (a proof module undeclared, a claim doing IO, an unsafe pragma and an empty tree fire; the clean tree, its test runner undeclared, and a module over a postulate do not)"
