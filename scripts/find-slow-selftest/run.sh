#!/usr/bin/env bash
# PROVES find-slow NAMES THE DEFINITION: a slow one inside a submodule, one
# past healthy code that alone outruns a step, and none where time is spread.
cd "$(dirname "$0")"; F=$PWD/fake.sh; fail=0
try() { ../find-slow.py --root tree --step 0.6 --slow 0.7 --budget 60 "$1" -- "$F" > "$t/$1" 2>&1; }
want() {
  grep -q "$2" "$t/$1" || { echo "SELFTEST FAIL: $1: no \"$2\" in:"; cat "$t/$1"; fail=1; }
}
t=$(mktemp -d)
for f in Nested Late Spread; do try $f.agda & done; wait
want Nested.agda "SLOW  Nested.agda:28: Nested.Outer.slow "
want Late.agda "SLOW  Late.agda:9: Late.M "
want Spread.agda "no one declaration"
cuts=$(../find-slow.py --cuts --root tree Nested.agda)
echo "$cuts" | grep -q "Nested.Outer.shown" || { echo "SELFTEST FAIL: a second private declaration is no place to cut"; fail=1; }
echo "$cuts" | grep -q "hidden\|^22:\|: go$\|import" && { echo "SELFTEST FAIL: a clause, a \`where\` name, an import or the start of a block is a place to cut"; fail=1; }
rm -rf "$t"
[ $fail -eq 0 ] && echo "find-slow-selftest: PASS (a slow definition in a submodule and a slow module application past healthy code are named; spread time is not blamed on one; no cut falls inside a declaration)"
exit $fail
