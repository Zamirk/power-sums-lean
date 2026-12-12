#!/usr/bin/env bash
# Run with Lean 4.33.1 and the pinned Mathlib on the search path.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
out=$(mktemp -d "$PWD/.lake/check-XXXXXXXX")
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for mod in Earlier Bounds Residues Exponents Finiteness Intervals Period Numerical Eighth; do
  lean -j2 -o "$out/$mod.olean" "$mod.lean"
done
lean -j2 Audit.lean | tee "$out/audit.txt"
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 79
for name in $(sed -n 's!^#print axioms !!p' Audit.lean); do
  case "$name" in
    OMA.R_mo_144208_R1_H4_R1.dvd_of_eq)
      expected="does not depend on any axioms" ;;
    OMA.R_mo_144208_R1_H4_R1.pow_two_succ|PowerEight.reject)
      expected="depends on axioms: [propext]" ;;
    PowerBounds.exponent_bound)
      expected="depends on axioms: [propext, Quot.sound]" ;;
    *)
      expected="depends on axioms: [propext, Classical.choice, Quot.sound]" ;;
  esac
  grep -Fxq "'$name' $expected" "$out/audit.txt" || {
    echo "Unexpected axioms for $name" >&2
    exit 1
  }
done
for mod in Earlier Bounds Residues Exponents Finiteness Intervals Period Numerical Eighth; do
  LEAN_NUM_THREADS=1 leanchecker -v "$mod"
done
echo 'Kernel replay completed.'
