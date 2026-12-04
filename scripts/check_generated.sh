#!/usr/bin/env bash
# Regenerate the three slot-arithmetic files and check that they equal the committed ones byte for
# byte. Needs python3 only.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
G="$ROOT/scripts/grand_challenges/gen_slot_arithmetic.py"
NS=ProximityGap.GrandChallenges.Goldilocks512
TMP=$(mktemp -d)
python3 "$G" --namespace "$NS.Arithmetic" --authors "Nam Ngo" --title ' for `RS[512, 128]`' \
  --set "mca:127,239,609,280,1148,512,1,271081:mutual correlated agreement" \
  --set "lst:127,239,546,260,1020,512,1,1000000000:list decoding" > "$TMP/Arithmetic.lean"
python3 "$G" --namespace "$NS.Arithmetic256" --authors "Nam Ngo" --title ' for `RS[256, 64]`' \
  --set "mca:63,120,57,25,108,256,1,2954:mutual correlated agreement" > "$TMP/Arithmetic256.lean"
python3 "$G" --namespace "$NS.Arithmetic128" --authors "Nam Ngo" --title ' for `RS[128, 32]`' \
  --set "mca:31,60,29,13,56,128,1,673:mutual correlated agreement" > "$TMP/Arithmetic128.lean"
for f in Arithmetic Arithmetic256 Arithmetic128; do
  cmp "$TMP/$f.lean" "$ROOT/pkg/G512/$f.lean"
  echo "pkg/G512/$f.lean: regenerated, identical"
done
