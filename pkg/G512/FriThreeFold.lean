import G512.FriTwoFold
import G512.Arithmetic128

/-!
# Three-fold FRI on `RS[1024, 256]` with MCA witnesses for `RS[512, 128]`, `RS[256, 64]` and
`RS[128, 32]`

ArkLib's FRI oracle reduction with three binary folds (`k = 2`, schedule `s = (1, 1, 1)`, final
degree `d = 32`) on a smooth coset domain of `2 ^ 10` points. The initial code is again
`RS[1024, 256]` (degree bound `2 ^ 3 · 32`). Round `i` folds onto
`(ω.subdomain i).subdomain 1`:

* round `0`: `512` points, degree `128`, agreement `239`, witness `(609, 280, 1148, 271081)`;
* round `1`: `256` points, degree `64`, agreement `120`, witness `(57, 25, 108, 2954)`;
* round `2`: `128` points, degree `32`, agreement `60 = ⌈128 · 239/512⌉`, witness
  `(m, M, μ, h) = (29, 13, 56, 673)`, slot inequality in `G512.Arithmetic128`.

All rounds use `θ = 273/512`. For `δ ≥ 273/512` the total error is at most
`968 382 264 890 579 159 / |F| + (239/512) ^ l` (`soundnessError_le`, `soundness_le`).
-/

namespace G512.FriThreeFold

open Domain OracleSpec OracleComp CoreDefinitions Polynomial ReedSolomon
open ReedSolomon.HiddenDerivative
open ProximityGap ProximityGap.GrandChallenges Fri.Spec
open G512.FriTwoFold (foldedDomainOne toNNReal_le_of_le)
open scoped NNReal

variable {F : Type} [NonBinaryField F] [Fintype F] [DecidableEq F] [SampleableType F]

/-- Three binary folds. -/
def schedule : Fin 3 → ℕ+ := fun _ ↦ 1

theorem domain_bound : 2 ^ (∑ j, (schedule j).val) * (32 : ℕ+) ≤ 2 ^ 10 := by
  decide

/-- The domain of the round-`2` folded code: `2 ^ 7 = 128` points. -/
noncomputable def foldedDomainTwo (ω : SmoothCosetFftDomain 10 F) : Fin 128 ↪ F :=
  ((ω.subdomain 2).subdomain 1 : Fin 128 ↪ F)

omit [Fintype F] [DecidableEq F] in
theorem foldingError_eq_zero (ω : SmoothCosetFftDomain 10 F) :
    foldingError (ω := ω) schedule 32 (273 / 512) 0 =
      (mcaError (AffineLineGenerator F)
        (ReedSolomon.code (G512.FriOneFold.foldedDomain ω) 128) (273 / 512)).toNNReal := by
  unfold foldingError
  change (mcaError (univariatePowersGenerator F 1)
    (ReedSolomon.code (G512.FriOneFold.foldedDomain ω) 128) (273 / 512)).toNNReal = _
  rw [univariatePowersGenerator_one_eq_affineLineGenerator]

omit [Fintype F] [DecidableEq F] in
theorem foldingError_eq_one (ω : SmoothCosetFftDomain 10 F) :
    foldingError (ω := ω) schedule 32 (273 / 512) 1 =
      (mcaError (AffineLineGenerator F)
        (ReedSolomon.code (foldedDomainOne ω) 64) (273 / 512)).toNNReal := by
  unfold foldingError
  change (mcaError (univariatePowersGenerator F 1)
    (ReedSolomon.code (foldedDomainOne ω) 64) (273 / 512)).toNNReal = _
  rw [univariatePowersGenerator_one_eq_affineLineGenerator]

omit [Fintype F] [DecidableEq F] in
theorem foldingError_eq_two (ω : SmoothCosetFftDomain 10 F) :
    foldingError (ω := ω) schedule 32 (273 / 512) 2 =
      (mcaError (AffineLineGenerator F)
        (ReedSolomon.code (foldedDomainTwo ω) 32) (273 / 512)).toNNReal := by
  unfold foldingError
  change (mcaError (univariatePowersGenerator F 1)
    (ReedSolomon.code (foldedDomainTwo ω) 32) (273 / 512)).toNNReal = _
  rw [univariatePowersGenerator_one_eq_affineLineGenerator]

theorem foldingError_le_zero (ω : SmoothCosetFftDomain 10 F)
    (hchar : ringChar F = 0 ∨ 280 < ringChar F) :
    (foldingError (ω := ω) schedule 32 (273 / 512) 0 : ℝ) ≤
      968363869378722615 / Fintype.card F := by
  have hline := lineExactAgreementBound_of_heightSlotCount (k := 128) (A := 239) (m := 609)
    (M := 280) (μ := 1148) (h := 271081) (G512.FriOneFold.foldedDomain ω) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ProximityGap.GrandChallenges.Goldilocks512.Arithmetic.mca_rowSlotBound_lt_heightSlotCount
    (by simpa using hchar)
  have hmca := mcaError_affineLine_le_of_exactAgreement (G512.FriOneFold.foldedDomain ω) _ hline
    (273 / 512 : ℝ) (by simp only [Fintype.card_fin]; norm_num)
  have hB : FirstOrder.Squarefree.retainedSquarefreeLineAgreementEnvelope
      (agreementIncidenceRatio 512 (128 - 1) 239) 512 (128 - 1) 1148 280 271081 ≤
      (968363869378722615 : ℝ) := by
    simp only [FirstOrder.Squarefree.retainedSquarefreeLineAgreementEnvelope,
      FirstOrder.Squarefree.retainedOrdinaryCurveAgreementCharge, agreementIncidenceRatio]
    push_cast
    norm_num
  rw [foldingError_eq_zero]
  exact toNNReal_le_of_le hmca hB (by norm_num)

theorem foldingError_le_one (ω : SmoothCosetFftDomain 10 F)
    (hchar : ringChar F = 0 ∨ 280 < ringChar F) :
    (foldingError (ω := ω) schedule 32 (273 / 512) 1 : ℝ) ≤
      18131151965624 / Fintype.card F := by
  have hchar' : ringChar F = 0 ∨ max (64 - 1) 25 < ringChar F := by
    rcases hchar with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hline := lineExactAgreementBound_of_heightSlotCount (k := 64) (A := 120) (m := 57)
    (M := 25) (μ := 108) (h := 2954) (foldedDomainOne ω) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    ProximityGap.GrandChallenges.Goldilocks512.Arithmetic256.mca_rowSlotBound_lt_heightSlotCount
    hchar'
  have hmca := mcaError_affineLine_le_of_exactAgreement (foldedDomainOne ω) _ hline
    (273 / 512 : ℝ) (by rw [Fintype.card_fin]; exact Nat.lt_ceil.mpr (by norm_num))
  have hB : FirstOrder.Squarefree.retainedSquarefreeLineAgreementEnvelope
      (agreementIncidenceRatio 256 (64 - 1) 120) 256 (64 - 1) 108 25 2954 ≤
      (18131151965624 : ℝ) := by
    simp only [FirstOrder.Squarefree.retainedSquarefreeLineAgreementEnvelope,
      FirstOrder.Squarefree.retainedOrdinaryCurveAgreementCharge, agreementIncidenceRatio]
    push_cast
    norm_num
  rw [foldingError_eq_one]
  exact toNNReal_le_of_le hmca hB (by norm_num)

theorem foldingError_le_two (ω : SmoothCosetFftDomain 10 F)
    (hchar : ringChar F = 0 ∨ 280 < ringChar F) :
    (foldingError (ω := ω) schedule 32 (273 / 512) 2 : ℝ) ≤
      264359890920 / Fintype.card F := by
  have hchar' : ringChar F = 0 ∨ max (32 - 1) 13 < ringChar F := by
    rcases hchar with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hline := lineExactAgreementBound_of_heightSlotCount (k := 32) (A := 60) (m := 29)
    (M := 13) (μ := 56) (h := 673) (foldedDomainTwo ω) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    ProximityGap.GrandChallenges.Goldilocks512.Arithmetic128.mca_rowSlotBound_lt_heightSlotCount
    hchar'
  have hmca := mcaError_affineLine_le_of_exactAgreement (foldedDomainTwo ω) _ hline
    (273 / 512 : ℝ) (by rw [Fintype.card_fin]; exact Nat.lt_ceil.mpr (by norm_num))
  have hB : FirstOrder.Squarefree.retainedSquarefreeLineAgreementEnvelope
      (agreementIncidenceRatio 128 (32 - 1) 60) 128 (32 - 1) 56 13 673 ≤
      (264359890920 : ℝ) := by
    simp only [FirstOrder.Squarefree.retainedSquarefreeLineAgreementEnvelope,
      FirstOrder.Squarefree.retainedOrdinaryCurveAgreementCharge, agreementIncidenceRatio]
    push_cast
    norm_num
  rw [foldingError_eq_two]
  exact toNNReal_le_of_le hmca hB (by norm_num)

/-- The end-to-end error at `θ = 273/512` for inputs at relative distance at least `δ ≥ θ`. -/
theorem soundnessError_le (ω : SmoothCosetFftDomain 10 F)
    (hchar : ringChar F = 0 ∨ 280 < ringChar F) (δ : ℝ) (hδ : 273 / 512 ≤ δ) (l : ℕ) :
    (soundnessError (ω := ω) schedule 32 l (273 / 512) δ : ℝ) ≤
      968382264890579159 / Fintype.card F + (239 / 512) ^ l := by
  have h0 := foldingError_le_zero ω hchar
  have h1 := foldingError_le_one ω hchar
  have h2 := foldingError_le_two ω hchar
  rw [soundnessError, Fin.sum_univ_three, min_eq_left hδ, NNReal.coe_add, NNReal.coe_add,
    NNReal.coe_add, NNReal.coe_pow, Real.coe_toNNReal _ (by norm_num)]
  have hq : (1 - 273 / 512 : ℝ) = 239 / 512 := by norm_num
  rw [hq]
  have hsum : (968363869378722615 : ℝ) / Fintype.card F + 18131151965624 / Fintype.card F +
      264359890920 / Fintype.card F = 968382264890579159 / Fintype.card F := by
    rw [← add_div, ← add_div]; norm_num
  linarith

/-- **Three-fold FRI soundness**, an instance of `Fri.Spec.soundness_proximity`. -/
theorem soundness (ω : SmoothCosetFftDomain 10 F) (δ : ℝ) (l : ℕ) {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction (ω := ω) 2 schedule 32 domain_bound l).verifier.toVerifier.soundness init impl
      ((initialOracle (ω := ω) schedule) ⁻¹' proximityLanguage schedule 32 δ) Set.univ
      (soundnessError (ω := ω) schedule 32 l (273 / 512) δ) :=
  soundness_proximity schedule 32 l domain_bound (273 / 512) δ init impl

/-- **Three-fold FRI soundness with the numeric error.** -/
theorem soundness_le (ω : SmoothCosetFftDomain 10 F) (hchar : ringChar F = 0 ∨ 280 < ringChar F)
    (δ : ℝ) (hδ : 273 / 512 ≤ δ) (l : ℕ) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction (ω := ω) 2 schedule 32 domain_bound l).verifier.toVerifier.soundness init impl
      ((initialOracle (ω := ω) schedule) ⁻¹' proximityLanguage schedule 32 δ) Set.univ
      (968382264890579159 / Fintype.card F + (239 / 512) ^ l) := by
  refine Verifier.soundness_error_mono init impl ?_ (soundness ω δ l init impl)
  rw [← NNReal.coe_le_coe]
  push_cast
  exact soundnessError_le ω hchar δ hδ l

/-- Any strict upper bound on the numeric error bounds the FRI error. -/
theorem soundnessError_lt_of (ω : SmoothCosetFftDomain 10 F)
    (hchar : ringChar F = 0 ∨ 280 < ringChar F) (δ : ℝ) (hδ : 273 / 512 ≤ δ) (l : ℕ) {c : ℝ}
    (hc : 968382264890579159 / Fintype.card F + (239 / 512) ^ l < c) :
    (soundnessError (ω := ω) schedule 32 l (273 / 512) δ : ℝ) < c :=
  (soundnessError_le ω hchar δ hδ l).trans_lt hc

/-- Soundness with any error `c` above the numeric bound. -/
theorem soundness_of_le (ω : SmoothCosetFftDomain 10 F)
    (hchar : ringChar F = 0 ∨ 280 < ringChar F) (δ : ℝ) (hδ : 273 / 512 ≤ δ) (l : ℕ) {c : ℝ≥0}
    (hc : 968382264890579159 / Fintype.card F + (239 / 512) ^ l ≤ (c : ℝ)) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction (ω := ω) 2 schedule 32 domain_bound l).verifier.toVerifier.soundness init impl
      ((initialOracle (ω := ω) schedule) ⁻¹' proximityLanguage schedule 32 δ) Set.univ c :=
  Verifier.soundness_error_mono init impl
    (by rw [← NNReal.coe_le_coe]; exact (soundnessError_le ω hchar δ hδ l).trans hc)
    (soundness ω δ l init impl)

omit [Fintype F] [SampleableType F] in
/-- Inputs outside the proximity language exist at `δ = 3/4`: the initial code is again
`RS[1024, 256]`, and `x ↦ x ^ 256` agrees with a polynomial of degree below `256` on at most
`256` points. -/
theorem exists_far_word (ω : SmoothCosetFftDomain 10 F) :
    ∃ f : (ω.subdomain 0).toFinset → F, f ∉ proximityLanguage (ω := ω) schedule 32 (3 / 4) := by
  refine ⟨fun x ↦ (x : F) ^ 256, ?_⟩
  rintro ⟨u, hu, hdist⟩
  have hd : (2 ^ (∑ j, (schedule j).val) * (32 : ℕ+).val : ℕ) = 256 := by decide
  obtain ⟨p, hp, hpu⟩ := ReedSolomon.mem_code_iff_eval.mp hu
  rw [hd] at hp
  change (Code.relHammingDist (fun z : Fin (2 ^ 10) ↦ (ω z) ^ 256) u : ℝ) < 3 / 4 at hdist
  have h1 : (Polynomial.X ^ 256 : F[X]).degree = ((256 : ℕ) : WithBot ℕ) := degree_X_pow 256
  have hqdeg : (Polynomial.X ^ 256 - p : F[X]).degree = ((256 : ℕ) : WithBot ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt (by rw [h1]; exact hp), h1]
  have hq0 : (Polynomial.X ^ 256 - p : F[X]) ≠ 0 := by
    intro h
    rw [h, degree_zero] at hqdeg
    exact WithBot.bot_ne_coe hqdeg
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

end G512.FriThreeFold
