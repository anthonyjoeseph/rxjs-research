#!/usr/bin/env bash
# PROVES spelled-check IS LOAD-BEARING: each failing tree must FAIL naming
# its check, once per planted finding; the clean tree must PASS.
S=scripts/spelled-selftest
T=scripts/check-spelled.py
fail=0

must_fail() {
  if out=$("$T" --src "$S/$1" 2>&1); then
    echo "SELFTEST FAIL: $1 PASSED — its check is dead"
    fail=1
  elif [ "$(echo "$out" | grep -c ": $2 ")" -ne "$3" ]; then
    echo "SELFTEST FAIL: $1 did not report $2 $3 times"
    echo "$out"
    fail=1
  fi
}

must_fail transparent TRANSPARENT 1
must_fail unfolds UNFOLDS 1
must_fail spelled SPELLED 5
must_fail absent TRANSPARENT 2
if ! "$T" --src "$S/ok" > /dev/null; then
  echo "SELFTEST FAIL: ok was rejected"
  fail=1
fi

if [ "$fail" -ne 0 ]; then exit 1; fi
echo "spelled-selftest: PASS (a transparent or missing evaluator, an unfolding away from home and a spelled program fire; the clean tree does not)"
