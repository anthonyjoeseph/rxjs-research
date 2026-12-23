#!/usr/bin/env bash
# PROVES agda-clock IS LOAD-BEARING.
cd "$(dirname "$0")"; C=../agda-clock.py; F=$(cd ../find-slow-selftest && pwd)/fake.sh; fail=0
no() { echo "SELFTEST FAIL: $1"; fail=1; }
b=$(mktemp); $C --limit 1 -- ./fake.sh 0 4 0 > "$b" && no "a module over its limit passed"
grep -q "MODULE OVER LIMIT  C.D" "$b" || no "the module over its limit is not named"
$C --limit 1 -- ./fake.sh 4 0 0 > "$b" && no "a parent over its limit passed"
grep -q "MODULE OVER LIMIT  P" "$b" || no "the parent over its limit is not named"
$C --limit 1 -- ./fake.sh 0.7 0.7 0 > "$b" || no "a child's time was charged to its parent"
grep -q "module-clock.*C\.D$" "$b" || no "no time printed for a finished module"
$C --limit 9 -- ./fake.sh 0 0 42 > /dev/null; [ $? -eq 42 ] || no "Agda's exit code was lost"
(cd ../find-slow-selftest/tree && ../../clock-selftest/$C --limit 1 -- "$F" -W error Nested.agda) > "$b" && no "a file over its limit passed"
grep -q "find-slow: Nested.agda: checking prefixes" "$b" || no "the module over its limit is not searched for its slow definition"
rm -f "$b"
[ $fail -eq 0 ] && echo "clock-selftest: PASS (a child and a parent over the limit are stopped and named, and the module searched; each is charged its own time; the exit code passes through)"
exit $fail
