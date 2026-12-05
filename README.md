# fri-query-bounds

Lean-verified soundness bounds for one FRI instance, in ArkLib's model of FRI (following Garreta,
Mohnblatt and Wagner, ePrint 2025/1993, the 27 March 2026 revision).

Three binary folds take RS[1024, 256] over GF(p³), with p = 2^64 − 2^32 + 1 (Goldilocks), to
RS[128, 32]. At the proximity thresholds δ = 4383/8192 and δ = 4382/8192, Lean verifies a soundness
error of at most 2^-128:

- with 116 queries, using first-order hidden-derivative MCA certificates;
- with 127 queries, using the ArkLib Johnson baseline we evaluated.

The Johnson bound with 127 queries is also verified at δ = 4121/8192, where the 116-query bound is
not established, so this is a trade-off rather than a strict improvement. 116 and 127 are numbers
of queries that suffice under these bounds, not minimum query counts for FRI. Nothing is claimed
for Fiat–Shamir, grinding, Plonky3 or any deployment.

The full write-up, with the exact statements, the parameters, the trade-off and the limits, is in
[NOTE.md](NOTE.md).

## Reproduce

```
./reproduce.sh                 # Lean: clones ArkLib e9bcc82, builds, prints #print axioms
python3 scripts/table.py       # the tables of NOTE.md (standard library only)
./scripts/check_generated.sh   # the generated arithmetic matches its generator byte for byte
```

`reproduce.sh` needs `elan` and `git` and downloads Mathlib's build cache. It never deletes
anything. `scripts/johnson/jbase.py` and `jexact.py` need `mpmath`; run them from their directory.
The workflow in `.github/workflows/reproduce.yml` runs all three on a fresh runner.

## Contents

| path | content |
|---|---|
| `pkg/G512/FriThreeFoldThetaK.lean` | the headline statements (`same_delta`, `same_delta_4382`, `johnson_127_delta_4121`, …) |
| `pkg/G512/FriThreeFoldTheta.lean` | the bounds for general θ, ours and Johnson |
| `pkg/G512/FriOneFold*.lean`, `FriTwoFold.lean`, `FriThreeFold.lean` | the instance, one, two and three folds |
| `pkg/G512/Arithmetic*.lean` | generated slot inequalities, checked by kernel reduction |
| `scripts/` | the generator, the tables and the Johnson parameter search |

The 17 declarations audited by `#print axioms` in `FriThreeFoldThetaK.lean` use only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Credits

This builds on ArkLib:

- its FRI formalization;
- the hidden-derivative interpolation framework and first-order certificates;
- the Johnson bridge for affine lines;
- the certificate-to-witness interface.

`NOTE.md` names the authors.

Author of this repository: Nam Ngo. AI tools assisted with Lean development and review.

## License

Apache-2.0, see [LICENSE](LICENSE), as for ArkLib.
