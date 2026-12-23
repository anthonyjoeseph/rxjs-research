#!/usr/bin/env bash
# PROVES agda-clock IS LOAD-BEARING.  The cases sleep, so they run side by side.
cd "$(dirname "$0")"; C=../agda-clock.py; fail=0; t=$(mktemp -d)
no() { echo "SELFTEST FAIL: $1"; fail=1; }
run() { local n=$1 l=$2; shift 2; $C --limit "$l" -- "$@" > "$t/$n" 2>&1; echo $? > "$t/$n.code"; }
code() { cat "$t/$1.code"; }
run child 1 ./fake.sh 0 4 0 &
run parent 1 ./fake.sh 4 0 0 &
run split 2 ./fake.sh 1.3 1.3 0 &
run exit 9 ./fake.sh 0 0 42 &
run search 1 ../find-slow-selftest/fake.sh -W error Slow.agda &
wait
[ "$(code child)" -ne 0 ] || no "a module over its limit passed"
grep -q "MODULE OVER LIMIT  C.D" "$t/child" || no "the module over its limit is not named"
[ "$(code parent)" -ne 0 ] || no "a parent over its limit passed"
grep -q "MODULE OVER LIMIT  P" "$t/parent" || no "the parent over its limit is not named"
[ "$(code split)" -eq 0 ] || no "a child's time was charged to its parent"
grep -q "module-clock.*C\.D$" "$t/split" || no "no time printed for a finished module"
[ "$(code exit)" -eq 42 ] || no "Agda's exit code was lost"
[ "$(code search)" -ne 0 ] || no "a file over its limit passed"
grep -q "find-slow: Slow.agda: checking prefixes" "$t/search" || no "the module over its limit is not searched for its slow definition"
rm -rf "$t"
[ $fail -eq 0 ] && echo "clock-selftest: PASS (a child and a parent over the limit are stopped and named, and the module searched; each is charged its own time; the exit code passes through)"
exit $fail
