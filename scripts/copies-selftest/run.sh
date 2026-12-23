#!/usr/bin/env bash
# PROVES copies-check IS LOAD-BEARING: each failing tree must FAIL naming
# its check, the clean tree must PASS, and a tree of no modules must not.
# The budget is four definitions: `heavy` copies five through a re-export,
# and `ok` opens and names six privately, which no copy carries on.
S=scripts/copies-selftest
T=scripts/check-copies.py
fail=0

must_fail() {
  if out=$("$T" --src "$S/$1" --budget 4 2>&1); then
    echo "SELFTEST FAIL: $1 PASSED — its check is dead"
    fail=1
  elif ! echo "$out" | grep -q "$2"; then
    echo "SELFTEST FAIL: $1 failed without reporting $2"
    fail=1
  fi
}

must_pass() {
  if ! out=$("$T" --src "$S/$1" --budget 4 2>&1); then
    echo "SELFTEST FAIL: $1 was rejected: $out"
    fail=1
  fi
}

must_fail alias ALIAS
must_fail heavy WEIGHT
must_fail record RECORD
must_fail telescope TELESCOPE
must_fail foreign 'FOREIGN .*Owed.agda'
must_fail product 'PRODUCT .*Pair.agda:4: X '
must_fail tuple 'TUPLE .*Own.agda:11: o '
must_fail header WEIGHT
must_fail absent 'no module'
must_pass ok

if [ "$fail" -ne 0 ]; then exit 1; fi
echo "copies-selftest: PASS (a submodule through an alias, a tower's copy, a record value opened over, a telescope told twice, a parameter opened by a copy of its record, a product passed as an argument, an unsigned tuple and a copy under a header of two lines fire, as does an empty tree; the clean tree does not)"
