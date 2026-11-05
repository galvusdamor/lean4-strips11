#!/usr/bin/env bash
# Build the whole Strips11 development and audit it.
#
#   1. the build order is *computed* from the `import` lines (tools/order.py), so a
#      new module is picked up automatically and an unqualified or cyclic import is
#      a hard error;
#   2. every file of Strips11/ is elaborated, and so is Strips11/Union.lean, which
#      imports all of them: a file that builds on its own but clashes with a sibling
#      fails here, which is the defect that a per-file build does not see;
#   3. Audit.lean prints `#print axioms` for every theorem of the development and
#      `#check @` for all headline theorems; the run fails if any theorem depends on
#      an axiom outside {propext, Classical.choice, Quot.sound} (in particular on
#      `sorryAx`).
#
# Expects the prebuilt Mathlib on LEAN_PATH (as in the Open Math OS VM).  Takes
# about five minutes from cold; one build at a time is enforced with flock.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=".:${LEAN_PATH}"

mkdir -p .check
if command -v flock > /dev/null; then
  exec 9> ".check/build.lock"
  flock 9            # ONE Lean build at a time, across all members
fi

# 0. the audit file is generated from the sources; if it drifted (a member added a
#    theorem), regenerate it, and fail only in STRICT mode (STRICT=1 ./check.sh)
if ! python3 tools/gen_audit.py --check > /dev/null 2>&1; then
  if [ "${STRICT:-0}" = "1" ]; then
    echo "FAIL: Audit.lean is out of date (run tools/gen_audit.py)" >&2
    exit 1
  fi
  echo "=== Audit.lean was out of date: regenerating (STRICT=1 makes this fatal)"
  python3 tools/gen_audit.py > /dev/null
fi

# 1. build every file, dependencies first
order=$(python3 tools/order.py Strips11)
echo "=== build order: $(echo $order | tr '\n' ' ')"
if [ "${SKIP_BUILD:-0}" = "1" ]; then
  echo "=== (SKIP_BUILD=1: per-file build skipped, oleans must be current)"
else
  for m in $order; do
    printf '=== Strips11/%s.lean\n' "$m"
    # The machine is shared, and a Lean build of this development needs 2-3 GB for
    # Mathlib alone: under load a process can be killed for memory.  That is not a
    # defect of the file, so retry; a genuine error fails all three attempts.
    ok=0
    for attempt in 1 2 3; do
      if lean -o "Strips11/$m.olean" "Strips11/$m.lean"; then ok=1; break; fi
      echo "=== retrying $m, attempt $((attempt + 1)) of 3" >&2
      sleep 20
    done
    if [ "$ok" != 1 ]; then
      echo "FAIL: Strips11/$m.lean did not elaborate in three attempts" >&2
      exit 1
    fi
  done
fi

# 2. the axiom audit
echo "=== Audit.lean"
lean Audit.lean 2>&1 | tee .check/audit.log

# 3. gates
expected=$(python3 tools/theorems.py Strips11 | wc -l)
got=$(grep -cE "^'Strips11\..*' (depends on axioms|does not depend on any axioms)" .check/audit.log || true)
if [ "$expected" != "$got" ]; then
  echo "FAIL: $expected theorems in the sources, $got audited" >&2
  exit 1
fi
if grep -q 'sorryAx\|Lean.ofReduceBool\|Lean.trustCompiler' .check/audit.log; then
  echo "FAIL: an axiom outside the standard three is used" >&2
  grep 'sorryAx\|Lean.ofReduceBool\|Lean.trustCompiler' .check/audit.log >&2
  exit 1
fi
# Lean WRAPS a long axiom list over several lines
#    'Strips11.SomeVeryLongTheoremName...' depends on axioms: [propext,
#     Classical.choice,
#     Quot.sound]
# so a theorem whose name is long enough would be reported as using a non-standard axiom whatever
# its real axiom list is.  Flatten the continuations (they begin with a space) first; the count
# above is unaffected because it only matches the first line of each report.
awk '{ if ($0 ~ /^ / && prev != "") { prev = prev " " $0 } else { if (prev != "") print prev; prev = $0 } }
     END { if (prev != "") print prev }' .check/audit.log > .check/audit.flat.log
awk '/depends on axioms/ {
       s = $0; gsub(/ +/, " ", s);            # the flattening above inserts double spaces
       sub(/.*\[/, "", s); sub(/\].*/, "", s); n = split(s, a, ", ");
       for (i = 1; i <= n; i++) {
         gsub(/^ | $/, "", a[i]);
         if (a[i] != "propext" && a[i] != "Classical.choice" && a[i] != "Quot.sound") {
           print "NON-STANDARD AXIOM: " $0; bad = 1
         }
       }
     }
     END { if (bad) exit 1 }' .check/audit.flat.log

echo "all files elaborated"
