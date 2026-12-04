#!/usr/bin/env bash
# Rebuild every Lean result of this repository from scratch.
# Usage: ./reproduce.sh [WORKDIR]   (needs elan and git; downloads Mathlib's build cache)
# Without WORKDIR a new temporary directory is created. With WORKDIR, the script refuses to run if
# WORKDIR/arklib or WORKDIR/g512 already exists. It never deletes anything.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")" && pwd)
if [ $# -ge 1 ]; then
  WORK=$1
  for d in arklib g512; do
    if [ -e "$WORK/$d" ]; then
      echo "reproduce.sh: $WORK/$d already exists; choose an empty WORKDIR or omit it." >&2
      exit 2
    fi
  done
  mkdir -p "$WORK"
else
  WORK=$(mktemp -d "${TMPDIR:-/tmp}/fri-query-bounds.XXXXXX")
fi
echo "work directory: $WORK"
cd "$WORK"
git clone -q https://github.com/Verified-zkEVM/ArkLib arklib
git -C arklib checkout -q "$(cat "$ROOT/BASE")"
echo "ArkLib base: $(git -C arklib log -1 --format='%H %s')"
mkdir g512
(cd "$ROOT/pkg" && tar --exclude=./.lake -cf - .) | (cd g512 && tar -xf -)
cp arklib/lean-toolchain g512/lean-toolchain
(cd arklib && lake exe cache get)
cd g512
lake build G512.FriThreeFoldThetaK
lake env lean G512/FriThreeFoldThetaK.lean
