#!/usr/bin/env bash
# PROVES spelled-check IS LOAD-BEARING: each failing tree must FAIL naming
# its check, the clean tree and a count within the ratchet must PASS.
S=scripts/spelled-selftest
T=scripts/check-spelled.py
fail=0

must_fail() {
  if out=$("$T" --src "$S/$1" --ratchet "$S/none.txt" 2>&1); then
    echo "SELFTEST FAIL: $1 PASSED — its check is dead"
    fail=1
  elif ! echo "$out" | grep -q "$2"; then
    echo "SELFTEST FAIL: $1 failed without reporting $2"
    fail=1
  fi
}

must_pass() {
  if ! "$T" --src "$S/$1" --ratchet "$S/$2" > /dev/null; then
    echo "SELFTEST FAIL: $1 against $2 was rejected"
    fail=1
  fi
}

must_fail transparent TRANSPARENT
must_fail unfolds UNFOLDS
must_fail spelled SPELLED
must_pass ok none.txt
must_pass spelled ratchet.txt

if [ "$fail" -ne 0 ]; then exit 1; fi
echo "spelled-selftest: PASS (a transparent evaluator, an unfolding outside its boundary and a new spelled program fire; the clean tree and the ratchet do not)"
