#!/usr/bin/env bash
# PROVES copies-check IS LOAD-BEARING: each failing tree must FAIL naming
# its check, the clean tree and a count within the ratchet must PASS.  The
# budget is four definitions: `heavy` copies five through a re-export, and
# `ok` opens and names six privately, which no copy carries on.
S=scripts/copies-selftest
T=scripts/check-copies.py
fail=0

must_fail() {
  if out=$("$T" --src "$S/$1" --ratchet "$S/none.txt" --budget 4 2>&1); then
    echo "SELFTEST FAIL: $1 PASSED — its check is dead"
    fail=1
  elif ! echo "$out" | grep -q "$2"; then
    echo "SELFTEST FAIL: $1 failed without reporting $2"
    fail=1
  fi
}

must_pass() {
  if ! out=$("$T" --src "$S/$1" --ratchet "$S/$2" --budget 4 2>&1); then
    echo "SELFTEST FAIL: $1 against $2 was rejected: $out"
    fail=1
  fi
}

must_fail alias ALIAS
must_fail heavy WEIGHT
must_fail record RECORD
must_fail telescope TELESCOPE
must_fail foreign 'FOREIGN Owed: 1,'
must_pass ok none.txt
must_pass heavy ratchet.txt

if [ "$fail" -ne 0 ]; then exit 1; fi
echo "copies-selftest: PASS (a submodule through an alias, a tower's copy, a record value opened over, a telescope told twice and a parameter opened by a copy of its record fire; the clean tree and the ratchet do not)"
