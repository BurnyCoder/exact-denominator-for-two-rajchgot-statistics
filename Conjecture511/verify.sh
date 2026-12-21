#!/usr/bin/env bash
# Run from the unpacked project with "lake env bash verify.sh".
# "bash verify.sh --core" needs only the indicated Lean version.
set -euo pipefail
cd "$(dirname "$0")"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
if [[ "${1:-}" == "--core" ]]; then
  unset LEAN_PATH
fi
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
lean --version
check_module() {
  local module="$1"
  shift
  echo "Checking $module.lean"
  lean -DwarningAsError=true -o "$work/$module.olean" "$module.lean"
  lean -DwarningAsError=true --run Replay511.lean "$work/$module.olean" "$@"
}
check_module Conjecture511 Raj.conjecture511 Raj.degree_bound
if [[ "${1:-}" != "--core" ]]; then
  check_module Permutations511 Raj.Ordinary.count_eq_V
  check_module PowerSeries511 Raj.conjecture511_ordinary Raj.conjecture511_bounded \
    Raj.conjecture511_powerSeries Raj.conjecture511_quotient Raj.conjecture511_with_empty
  lean -DwarningAsError=true Examples511.lean
fi
echo "Verification passed."
