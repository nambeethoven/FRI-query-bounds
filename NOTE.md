# 116 versus 127 queries: two Lean-verified soundness bounds for one FRI instance

## Summary

For a fixed three-fold FRI instance in ArkLib's GMW25 model, Lean verifies a soundness error bound
of 2^-128 with 116 queries using our MCA certificates, and with 127 queries using the ArkLib Johnson
baseline we evaluated. The instance starts from RS[1024, 256] over the cubic extension of the
Goldilocks field and ends at RS[128, 32]. Both bounds are verified at the same proximity thresholds,
δ = 4383/8192 and δ = 4382/8192.

This is a trade-off, not a strict improvement. The Johnson baseline with 127 queries is also proved
at δ = 4121/8192, where our 116-query bound is not established. 116 and 127
are numbers of queries that suffice under the two verified bounds, not minimum query counts for
FRI. Everything is stated inside ArkLib's model. Nothing here is claimed for Plonky3, for a
Fiat–Shamir transformation, or for any deployment.

## 1. Setting

**Model.** ArkLib formalizes FRI as an interactive oracle reduction and proves its round-by-round
soundness following Garreta, Mohnblatt and Wagner, *A Simplified Round-by-round Soundness Proof of
FRI* (ePrint 2025/1993), cited as GMW25. ArkLib follows its 27 March 2026 revision; later ePrint
revisions may differ. For a folding schedule, a parameter
θ shared by all rounds, a proximity parameter δ and `l` queries, ArkLib's
`Fri.Spec.soundness_proximity` bounds the acceptance probability of every input outside the
proximity language by

  soundnessError = Σ_i foldingError(θ, i) + (1 − min(θ, δ))^l.

The proximity language is strict: an input belongs to it at δ if some codeword lies at relative
Hamming distance less than δ.

**Instance.**

- Field: K = GF(p³), with p = 2^64 − 2^32 + 1 (Goldilocks), so |K| ≈ 2^192.
- Domain: a smooth coset domain of 2^10 points.
- Initial code: RS[1024, 256].
- Schedule: three binary folds (`reduction 2`, schedule (1, 1, 1), final degree bound 32). Round
  `i` folds onto 512, 256 and 128 points with degree 128, 64 and 32, so the codes after each fold
  are RS[512, 128], RS[256, 64] and RS[128, 32].

**Where the two bounds differ.** Each folding error comes from a mutual-correlated-agreement (MCA)
bound for affine lines in the folded code. Such a bound holds at an exact-agreement threshold A,
and ArkLib's soundness theorem needs A ≤ ⌈N(1 − θ)⌉ on N points. A smaller admissible agreement
threshold lets us choose a smaller 1 − θ, that is, a larger θ. In general the query term is
(1 − min(θ, δ))^l; for θ ≤ δ it is (1 − θ)^l, which then decays faster in l. A lower agreement
threshold means a larger proximity radius θ.

## 2. Two sources of folding bounds

**Johnson baseline.** ArkLib's Johnson route (`lineExactAgreementBound_johnson`, then
`mcaError_affineLine_le_of_exactAgreement`) gives, with the slack parameters we found best:

- agreements 255, 128 and 64 in the three rounds;
- exception counts 1135616881923825356, 549629263 and 35154512 (≈ 2^59.98, 2^29.03, 2^25.07);
- the requirement 254 < 512(1 − θ).

**Our certificates.** ArkLib's first-order hidden-derivative certificates give an exact-agreement
bound at an agreement threshold below the one the Johnson route needs (239 against 255 in the
first round), which corresponds to a larger proximity radius θ. This holds when a slot
inequality holds for parameters (m, M, μ, h).
`lineExactAgreementBound_of_heightSlotCount` turns such parameters into a line bound. We use:

| round | code | A | (m, M, μ, h) | exception count |
|---|---|---|---|---|
| 0 | RS[512, 128] | 239 | (609, 280, 1148, 271081) | 968363869378722615 (≈ 2^59.75) |
| 1 | RS[256, 64] | 120 | (57, 25, 108, 2954) | 18131151965624 (≈ 2^44.04) |
| 2 | RS[128, 32] | 60 | (29, 13, 56, 673) | 264359890920 (≈ 2^37.94) |

Each slot inequality is checked in Lean on generated arithmetic. The requirement is
238 < 512(1 − θ). The first round dominates in both cases. The total folding bound is
968382264890579159/|K| ≈ 2^-132.25 for ours, against 1135616882508609131/|K| ≈ 2^-132.02 for
Johnson.

## 3. Results

All statements below are Lean theorems in `G512.FriThreeFoldThetaK`. Each states that the
verifier of the instance with `l` queries is sound with error 1/2^128 for inputs outside the
proximity language at δ. The totals are computed in Python; Lean proves only that each total is at
most 2^-128.

| statement | bound | θ | δ | l | query term | total |
|---|---|---|---|---|---|---|
| `ours_116` | ours | 4383/8192 | 4383/8192 | 116 | 2^-128.157 | 2^-128.075 |
| `johnson_127_delta_4383` | Johnson | 1031/2048 | 4383/8192 | 127 | 2^-128.257 | 2^-128.154 |
| `ours_116_delta_4382` | ours | 4382/8192 | 4382/8192 | 116 | 2^-128.113 | 2^-128.034 |
| `johnson_127_delta_4382` | Johnson | 1031/2048 | 4382/8192 | 127 | 2^-128.257 | 2^-128.154 |
| `johnson_127_delta_4121` | Johnson | 4121/8192 | 4121/8192 | 127 | 2^-128.122 | 2^-128.028 |

`same_delta` and `same_delta_4382` combine the two bounds at one δ. Each also gives an input
outside the proximity language at that δ, so neither statement is vacuous. The instance's
hypotheses hold for K: a primitive 1024th root of unity exists, and the characteristic condition
of our certificates holds. Every theorem uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

**Why the gap.** The folding terms are close (2^-132.25 and 2^-132.02), so the difference comes
mainly from the query term. With θ ≤ δ, as in the rows above with θ = δ, the query term is
(1 − θ)^l, and:

- our threshold allows 1 − θ just above 238/512, about 1.105 bits per query;
- the Johnson route needs 1 − θ above 254/512, about 1.011 bits per query.

**How far each count goes** (arithmetic on these bounds, not Lean, not lower bounds for FRI).
Since 1 − min(θ, δ) ≥ 1 − θ, the query term is at least (1 − θ)^l for every δ:

- Our certificates need 1 − θ > 238/512, and (238/512)^115 ≈ 2^-127.10 for the query term alone,
  so 115 queries cannot reach 2^-128 with them.
- The Johnson route needs 1 − θ > 254/512, and (254/512)^126 ≈ 2^-127.43, so 126 queries cannot
  either.
- ArkLib's direct Johnson theorem `rs_mcaError_le_johnsonExceptionCount` needs
  1 − θ = √(127/512) + η > 0.49804, so it needs at least 128 queries.

## 4. The trade-off in δ

Below its θ, a bound uses (1 − δ)^l in the query term, so it does not stop at θ.

- On the 1/8192 grid, our 116-query bound is at most 2^-128 down to δ = 4382/8192. At 4381/8192
  the bound formula exceeds 2^-128.
- The Johnson 127-query bound is at most 2^-128 down to δ = 4121/8192. At 4120/8192 the formula
  exceeds 2^-128.

These are grid limits of the bound formulas, computed in Python, not the smallest δ off the grid.
A formula exceeding the target does not show that the verifier's actual soundness error exceeds
it.

A larger δ only shrinks the set of inputs the statement must reject. So a soundness statement at
δ implies the same statement at every larger δ. This is an argument on paper; the monotone form
is not stated in Lean.

So at 127 queries, the Johnson bound limits the acceptance probability of inputs at relative
distance at least 4121/8192 from the code to 2^-128, while our 116-query bound is only established
from 4382/8192. For inputs at distance at least 4382/8192, ours reaches the same 2^-128 bound with
11 fewer queries (about 8.7 %).

## 5. What this note does not claim

- Only one fixed instance, through ArkLib's existing FRI soundness theorem. There is no new
  general FRI theorem.
- 116 and 127 are what these bounds give, not minimum query counts for FRI. The baseline covers
  two Johnson routes in ArkLib, one θ for all rounds, a 1/8192 grid for θ, and η chosen near the
  largest slack that keeps the integer agreement. It is not a limit of every Johnson-type method.
- Nothing is claimed for Fiat–Shamir, grinding, Plonky3 or any deployed parameter set.
- Builds are targeted, on ArkLib commit `e9bcc82`. They are not a full validation of ArkLib, and
  not on its current main.
- Two files of the package (`FriTwoFoldK` and `FriThreeFoldK`) set `maxRecDepth 8192`. Neither
  is imported by the results above, and the setting is a resource limit that adds no axiom.

## 6. Reproduction

Everything runs from a checkout of this repository.

- **Lean results**: `./reproduce.sh [WORKDIR]`. It needs `elan` and `git`, and it never deletes
  anything. With no `WORKDIR` it uses a new temporary directory; with one, it refuses to run if
  `arklib` or `g512` already exist there. The script:
  1. clones ArkLib at `e9bcc82`;
  2. copies `pkg/`;
  3. downloads Mathlib's build cache;
  4. runs `lake build G512.FriThreeFoldThetaK`, which also builds the generated arithmetic;
  5. prints every `#print axioms`.
- **Tables of this note**: `python3 scripts/table.py` (standard library only). It recomputes the
  tables from the exception counts proved in Lean.
- **Generated arithmetic**: `./scripts/check_generated.sh` regenerates the three slot-arithmetic
  files with `scripts/grand_challenges/gen_slot_arithmetic.py` and checks that they match the
  committed files byte for byte.
- **Johnson parameter search**: in `scripts/johnson/`, `bounds.py` uses the standard library only.
  `jbase.py` and `jexact.py` need `mpmath`; run them from that directory.

**Verified run.** On 4 December 2026, `.github/workflows/reproduce.yml` ran on a fresh
GitHub-hosted runner (ubuntu-26.04) at commit `e5df586` of this repository. The only cache was
Mathlib's.

- `scripts/check_generated.sh` regenerated the three arithmetic files byte for byte.
- `scripts/table.py` printed the tables above.
- `reproduce.sh` cloned ArkLib `e9bcc82`, completed `lake build G512.FriThreeFoldThetaK` (9074 jobs)
  and exited 0 after 1210 s, with a maximum resident memory of 4.2 GB.
- All 17 `#print axioms` in `FriThreeFoldThetaK.lean` report `[propext, Classical.choice,
  Quot.sound]`.
- There are no Lean warnings. The only warning in the log is Lake's notice that a dependency's
  prebuilt release could not be fetched, so it was built from source.

The commit after `e5df586` changes only this note.

## Credits

- FRI formalization in ArkLib, following GMW25: mainly Alexander Hicks, with Quang Dao, František
  Silváši, Julian Sutherland, Ilia Vlasov and others (file headers at `e9bcc82`).
- Hidden-derivative interpolation: Quang Dao, Justin Thaler and Kai Zhe Zheng; first-order
  certificates: Quang Dao.
- Johnson bridge for affine lines: Quang Dao.
- Certificate-to-witness interface (`CertificateWitnesses`): Nam Ngo.
- This note's instance, certificates and comparison: Nam Ngo.

AI tools assisted with Lean development and review.
