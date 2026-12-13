#!/usr/bin/env bash
# Run from any directory after installing the pinned Lean and bubblewrap.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}"
command -v "${COMPARATOR_BWRAP:-bwrap}" >/dev/null || {
  echo 'Install bubblewrap before running the sandboxed Comparator.' >&2
  exit 1
}
if [[ ${1:-} == --clean ]]; then
  lake clean zolotarev
elif [[ $# -ne 0 ]]; then
  echo 'Usage: bash scripts/check.sh [--clean]' >&2
  exit 2
fi
time lake build
time lake comparator --config comparator.json
