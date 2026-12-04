import ArkLib.ProofSystem.Fri.Spec.Soundness
import ArkLib.ProofSystem.Fri.Spec.Completeness
import ArkLib.Data.CodingTheory.ProximityGap.GrandChallenges.CertificateWitnesses
import G512.Arithmetic

/-!
# One-fold FRI on `RS[1024, 256]` with the `RS[512, 128]` MCA witness

ArkLib's FRI oracle reduction (`Fri.Spec.reduction`, [GMW25]) with one binary fold
(`k = 0`, schedule `s 0 = 1`, final degree `d = 128`) on a smooth coset domain of `2 ^ 10`
points. The initial code is `RS[1024, 256]` (degree bound `2 ^ 1 · 128`), the folded code is
`RS[512, 128]` on `(ω.subdomain 0).subdomain 1`. `Fri.Spec.soundness_proximity` bounds every
acceptance of an input at relative distance at least `δ` by
`foldingError θ 0 + (1 - min θ δ) ^ l`.

* `foldingError_le`: at `θ = 273/512` the folding error is at most
  `968 363 869 378 722 615 / |F|`, from the first-order MCA certificate
  `(m, M, μ, h) = (609, 280, 1148, 271081)` at agreement `239` of `RS[512, 128]`
  (`univariatePowersGenerator_one_eq_affineLineGenerator`,
  `mcaError_affineLine_le_of_exactAgreement`, `lineExactAgreementBound_of_heightSlotCount`).
* `soundnessError_le`: for `δ ≥ 273/512` the total error is at most
  `968 363 869 378 722 615 / |F| + (239/512) ^ l`.
* `exists_far_word`: some input lies outside the proximity language at `δ = 3/4`
  (the word `x ↦ x ^ 256`), so the statement at `δ = 3/4` is not vacuous.

Hypotheses: `ringChar F` is `0` or exceeds `280`; `F` is not of characteristic `2`
(`NonBinaryField`); a smooth coset domain of `2 ^ 10` points. `FriOneFoldK` builds them for
the cubic extension of the Goldilocks field.
-/

namespace G512.FriOneFold

open Domain OracleSpec OracleComp CoreDefinitions Polynomial ReedSolomon
open ReedSolomon.HiddenDerivative
open ProximityGap ProximityGap.GrandChallenges Fri.Spec
open scoped NNReal

variable {F : Type} [NonBinaryField F] [Fintype F] [DecidableEq F] [SampleableType F]

/-- One binary fold. -/
def schedule : Fin 1 → ℕ+ := fun _ ↦ 1

theorem domain_bound : 2 ^ (∑ j, (schedule j).val) * (128 : ℕ+) ≤ 2 ^ 10 := by
  decide

/-- The domain of the folded code: `2 ^ 9 = 512` points. -/
noncomputable def foldedDomain (ω : SmoothCosetFftDomain 10 F) : Fin 512 ↪ F :=
  ((ω.subdomain 0).subdomain 1 : Fin 512 ↪ F)

omit [Fintype F] [DecidableEq F] in
/-- The folding error is the affine-line MCA error of `RS[512, 128]` on the folded domain. -/
theorem foldingError_eq (ω : SmoothCosetFftDomain 10 F) :
    foldingError (ω := ω) schedule 128 (273 / 512) 0 =
      (mcaError (AffineLineGenerator F) (ReedSolomon.code (foldedDomain ω) 128)
        (273 / 512)).toNNReal := by
  unfold foldingError
  change (mcaError (univariatePowersGenerator F 1)
    (ReedSolomon.code (foldedDomain ω) 128) (273 / 512)).toNNReal = _
  rw [univariatePowersGenerator_one_eq_affineLineGenerator]

/-- The folding error at `θ = 273/512`, from the first-order MCA certificate. -/
theorem foldingError_le (ω : SmoothCosetFftDomain 10 F)
    (hchar : ringChar F = 0 ∨ 280 < ringChar F) :
    (foldingError (ω := ω) schedule 128 (273 / 512) 0 : ℝ) ≤
      968363869378722615 / Fintype.card F := by
  have hline := lineExactAgreementBound_of_heightSlotCount (k := 128) (A := 239) (m := 609)
    (M := 280) (μ := 1148) (h := 271081) (foldedDomain ω) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    ProximityGap.GrandChallenges.Goldilocks512.Arithmetic.mca_rowSlotBound_lt_heightSlotCount
    (by simpa using hchar)
  have hmca := mcaError_affineLine_le_of_exactAgreement (foldedDomain ω) _ hline
    (273 / 512 : ℝ) (by simp only [Fintype.card_fin]; norm_num)
  have hB : FirstOrder.Squarefree.retainedSquarefreeLineAgreementEnvelope
      (agreementIncidenceRatio 512 (128 - 1) 239) 512 (128 - 1) 1148 280 271081 ≤
      (968363869378722615 : ℝ) := by
    simp only [FirstOrder.Squarefree.retainedSquarefreeLineAgreementEnvelope,
      FirstOrder.Squarefree.retainedOrdinaryCurveAgreementCharge, agreementIncidenceRatio]
    push_cast
    norm_num
  rw [foldingError_eq, ENNReal.coe_toNNReal_eq_toReal]
  calc _ ≤ (ENNReal.ofReal (FirstOrder.Squarefree.retainedSquarefreeLineAgreementEnvelope
          (agreementIncidenceRatio 512 (128 - 1) 239) 512 (128 - 1) 1148 280 271081 /
          (Fintype.card F : ℝ))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hmca
    _ = max (FirstOrder.Squarefree.retainedSquarefreeLineAgreementEnvelope
          (agreementIncidenceRatio 512 (128 - 1) 239) 512 (128 - 1) 1148 280 271081 /
          (Fintype.card F : ℝ)) 0 := ENNReal.toReal_ofReal'
    _ ≤ 968363869378722615 / Fintype.card F :=
        max_le (by gcongr) (by positivity)

/-- The end-to-end error at `θ = 273/512` for inputs at relative distance at least `δ ≥ θ`. -/
theorem soundnessError_le (ω : SmoothCosetFftDomain 10 F)
    (hchar : ringChar F = 0 ∨ 280 < ringChar F) (δ : ℝ) (hδ : 273 / 512 ≤ δ) (l : ℕ) :
    (soundnessError (ω := ω) schedule 128 l (273 / 512) δ : ℝ) ≤
      968363869378722615 / Fintype.card F + (239 / 512) ^ l := by
  have hfold := foldingError_le ω hchar
  rw [soundnessError, Fintype.sum_subsingleton _ (0 : Fin 1), min_eq_left hδ, NNReal.coe_add,
    NNReal.coe_pow, Real.coe_toNNReal _ (by norm_num)]
  have hq : (1 - 273 / 512 : ℝ) = 239 / 512 := by norm_num
  rw [hq]
  linarith

/-- **One-fold FRI soundness.** Every acceptance of an input at relative distance at least `δ`
from `RS[1024, 256]` has probability at most the error of `soundnessError_le`. -/
theorem soundness (ω : SmoothCosetFftDomain 10 F) (δ : ℝ) (l : ℕ) {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction (ω := ω) 0 schedule 128 domain_bound l).verifier.toVerifier.soundness init impl
      ((initialOracle (ω := ω) schedule) ⁻¹' proximityLanguage schedule 128 δ) Set.univ
      (soundnessError (ω := ω) schedule 128 l (273 / 512) δ) :=
  soundness_proximity schedule 128 l domain_bound (273 / 512) δ init impl

omit [Fintype F] [SampleableType F] in
/-- Inputs outside the proximity language exist at `δ = 3/4`: the word `x ↦ x ^ 256` agrees
with a polynomial of degree below `256` on at most `256` of the `1024` points. -/
theorem exists_far_word (ω : SmoothCosetFftDomain 10 F) :
    ∃ f : (ω.subdomain 0).toFinset → F, f ∉ proximityLanguage (ω := ω) schedule 128 (3 / 4) := by
  refine ⟨fun x ↦ (x : F) ^ 256, ?_⟩
  rintro ⟨u, hu, hdist⟩
  have hd : (2 ^ (∑ j, (schedule j).val) * (128 : ℕ+).val : ℕ) = 256 := by decide
  obtain ⟨p, hp, hpu⟩ := ReedSolomon.mem_code_iff_eval.mp hu
  rw [hd] at hp
  change (Code.relHammingDist (fun z : Fin (2 ^ 10) ↦ (ω z) ^ 256) u : ℝ) < 3 / 4 at hdist
  -- the polynomial `X ^ 256 - p` is nonzero of degree `256`
  have h1 : (Polynomial.X ^ 256 : F[X]).degree = ((256 : ℕ) : WithBot ℕ) := degree_X_pow 256
  have hqdeg : (Polynomial.X ^ 256 - p : F[X]).degree = ((256 : ℕ) : WithBot ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt (by rw [h1]; exact hp), h1]
  have hq0 : (Polynomial.X ^ 256 - p : F[X]) ≠ 0 := by
    intro h
    rw [h, degree_zero] at hqdeg
    exact WithBot.bot_ne_coe hqdeg
  -- the agreement set has at most `256` points
  let S := Finset.univ.filter fun z : Fin (2 ^ 10) ↦ (ω z) ^ 256 = u z
  have hS : S.card ≤ 256 := by
    have hsub : (S.map (ω : Fin (2 ^ 10) ↪ F)).val ⊆ (Polynomial.X ^ 256 - p : F[X]).roots := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp (Finset.mem_def.mpr hx)
      have hz' : (ω z) ^ 256 = u z := (Finset.mem_filter.mp hz).2
      rw [mem_roots hq0, IsRoot.def, eval_sub, eval_pow, eval_X]
      exact sub_eq_zero.mpr (hz'.trans (hpu z).symm)
    have h := card_le_degree_of_subset_roots hsub
    rw [Finset.card_map, natDegree_eq_of_degree_eq_some hqdeg] at h
    exact h
  generalize hf : (fun z : Fin (2 ^ 10) ↦ (ω z) ^ 256) = f at hdist
  -- so the words differ on at least `768` points
  have hham : 768 ≤ hammingDist f u := by
    have hcov : (Finset.univ : Finset (Fin (2 ^ 10))) ⊆
        (Finset.univ.filter fun z ↦ f z ≠ u z) ∪ S := by
      intro z _
      by_cases h : (ω z) ^ 256 = u z
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [← hf]
        exact h
    have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    have hle' := (show (1024 : ℕ) ≤ 2 ^ 10 by norm_num).trans hle
    have hdef : hammingDist f u = (Finset.univ.filter fun z ↦ f z ≠ u z).card := rfl
    omega
  have hrel : (3 / 4 : ℝ) ≤ (Code.relHammingDist f u : ℝ) := by
    have h768 : (768 : ℝ) ≤ (hammingDist f u : ℝ) := by exact_mod_cast hham
    have hcard : ((Fintype.card (Fin (2 ^ 10)) : ℚ≥0) : ℝ) = 1024 := by
      rw [Fintype.card_fin]; norm_num
    simp only [Code.relHammingDist, NNRat.cast_div, NNRat.cast_natCast] at hcard ⊢
    rw [hcard]
    linarith
  linarith

end G512.FriOneFold
