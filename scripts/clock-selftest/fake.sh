#!/usr/bin/env bash
# fake.sh PARENT-SECS CHILD-SECS EXIT: Agda's progress lines, a child checked inside its parent.
echo "Checking P (P.agda)."
echo " Checking C.D (C/D.agda)."
sleep "$2"
echo " Finished C.D."
sleep "$1"
echo "Finished P."
exit "$3"
