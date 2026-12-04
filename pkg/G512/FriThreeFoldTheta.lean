import G512.FriThreeFold
import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.AffineLines.JohnsonBridge

/-!
# Three-fold FRI at a general `θ`: our witnesses against the Johnson baseline

The schedule, domains and codes of `G512.FriThreeFold`, with the MCA parameter `θ` left free.
ArkLib's threshold is `A ≤ ⌈N (1 - θ)⌉₊`, that is `A - 1 < N (1 - θ)`.

* Our witnesses (`A = 239, 120, 60`) need `238 < 512 (1 - θ)`:
  `soundnessError_le_ours`, error `≤ 968 382 264 890 579 159 / |F| + (1 - θ) ^ l` for `δ ≥ θ`.
* The Johnson baseline uses `ProximityGap.lineExactAgreementBound_johnson` (no characteristic
  condition) with slacks `η = 3829/10⁹, 39/10⁴, 39/5000`, whose agreements are `255, 128, 64`.
  It needs `254 < 512 (1 - θ)`: `soundnessError_le_johnson`, error
  `≤ 1 135 616 882 508 609 131 / |F| + (1 - θ) ^ l` for `δ ≥ θ`.

`proximityLanguage` is strict: `f` is in it when some codeword is at relative distance `< δ`.
`exists_far_word_of_le` gives an input outside it for every `δ ≤ 3/4`.
-/

namespace G512.FriThreeFoldTheta

open Domain OracleSpec OracleComp CoreDefinitions Polynomial ReedSolomon
open ReedSolomon.HiddenDerivative
open ProximityGap ProximityGap.GrandChallenges Fri.Spec
open G512.FriTwoFold (foldedDomainOne toNNReal_le_of_le)
open G512.FriThreeFold (schedule domain_bound foldedDomainTwo)
open scoped NNReal

variable {F : Type} [NonBinaryField F] [Fintype F] [DecidableEq F] [SampleableType F]

/-! ### Rounds at a general `θ` -/

omit [Fintype F] [DecidableEq F] in
theorem foldingError_eq_zero (ω : SmoothCosetFftDomain 10 F) (θ : ℝ) :
    foldingError (ω := ω) schedule 32 θ 0 =
      (mcaError (AffineLineGenerator F)
        (ReedSolomon.code (G512.FriOneFold.foldedDomain ω) 128) θ).toNNReal := by
  unfold foldingError
  change (mcaError (univariatePowersGenerator F 1)
    (ReedSolomon.code (G512.FriOneFold.foldedDomain ω) 128) θ).toNNReal = _
  rw [univariatePowersGenerator_one_eq_affineLineGenerator]

omit [Fintype F] [DecidableEq F] in
theorem foldingError_eq_one (ω : SmoothCosetFftDomain 10 F) (θ : ℝ) :
    foldingError (ω := ω) schedule 32 θ 1 =
      (mcaError (AffineLineGenerator F) (ReedSolomon.code (foldedDomainOne ω) 64) θ).toNNReal := by
  unfold foldingError
  change (mcaError (univariatePowersGenerator F 1)
    (ReedSolomon.code (foldedDomainOne ω) 64) θ).toNNReal = _
  rw [univariatePowersGenerator_one_eq_affineLineGenerator]

omit [Fintype F] [DecidableEq F] in
theorem foldingError_eq_two (ω : SmoothCosetFftDomain 10 F) (θ : ℝ) :
    foldingError (ω := ω) schedule 32 θ 2 =
      (mcaError (AffineLineGenerator F) (ReedSolomon.code (foldedDomainTwo ω) 32) θ).toNNReal := by
  unfold foldingError
  change (mcaError (univariatePowersGenerator F 1)
    (ReedSolomon.code (foldedDomainTwo ω) 32) θ).toNNReal = _
  rw [univariatePowersGenerator_one_eq_affineLineGenerator]

omit [DecidableEq F] in
/-- The total error from three per-round bounds, for `δ ≥ θ` and `θ ≤ 1`. -/
theorem soundnessError_le_of (ω : SmoothCosetFftDomain 10 F) (θ δ : ℝ) (hθ : θ ≤ 1)
    (hδ : θ ≤ δ) (l : ℕ) {B₀ B₁ B₂ : ℝ}
    (h₀ : (foldingError (ω := ω) schedule 32 θ 0 : ℝ) ≤ B₀ / Fintype.card F)
    (h₁ : (foldingError (ω := ω) schedule 32 θ 1 : ℝ) ≤ B₁ / Fintype.card F)
    (h₂ : (foldingError (ω := ω) schedule 32 θ 2 : ℝ) ≤ B₂ / Fintype.card F) :
    (soundnessError (ω := ω) schedule 32 l θ δ : ℝ) ≤
      (B₀ + B₁ + B₂) / Fintype.card F + (1 - θ) ^ l := by
  rw [soundnessError, Fin.sum_univ_three, min_eq_left hδ, NNReal.coe_add, NNReal.coe_add,
    NNReal.coe_add, NNReal.coe_pow, Real.coe_toNNReal _ (by linarith), add_div, add_div]
  linarith

/-! ### Our witnesses -/

theorem ours_le_zero (ω : SmoothCosetFftDomain 10 F) (θ : ℝ) (hθ : 238 < 512 * (1 - θ))
    (hchar : ringChar F = 0 ∨ 280 < ringChar F) :
    (foldingError (ω := ω) schedule 32 θ 0 : ℝ) ≤ 968363869378722615 / Fintype.card F := by
  have hline := lineExactAgreementBound_of_heightSlotCount (k := 128) (A := 239) (m := 609)
    (M := 280) (μ := 1148) (h := 271081) (G512.FriOneFold.foldedDomain ω) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ProximityGap.GrandChallenges.Goldilocks512.Arithmetic.mca_rowSlotBound_lt_heightSlotCount
    (by simpa using hchar)
  have hmca := mcaError_affineLine_le_of_exactAgreement (G512.FriOneFold.foldedDomain ω) _ hline
    θ (by simp only [Fintype.card_fin]; exact Nat.lt_ceil.mpr (by push_cast; linarith))
  have hB : FirstOrder.Squarefree.retainedSquarefreeLineAgreementEnvelope
      (agreementIncidenceRatio 512 (128 - 1) 239) 512 (128 - 1) 1148 280 271081 ≤
      (968363869378722615 : ℝ) := by
    simp only [FirstOrder.Squarefree.retainedSquarefreeLineAgreementEnvelope,
      FirstOrder.Squarefree.retainedOrdinaryCurveAgreementCharge, agreementIncidenceRatio]
    push_cast
    norm_num
  rw [foldingError_eq_zero]
  exact toNNReal_le_of_le hmca hB (by norm_num)

theorem ours_le_one (ω : SmoothCosetFftDomain 10 F) (θ : ℝ) (hθ : 238 < 512 * (1 - θ))
    (hchar : ringChar F = 0 ∨ 280 < ringChar F) :
    (foldingError (ω := ω) schedule 32 θ 1 : ℝ) ≤ 18131151965624 / Fintype.card F := by
  have hchar' : ringChar F = 0 ∨ max (64 - 1) 25 < ringChar F := by
    rcases hchar with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hline := lineExactAgreementBound_of_heightSlotCount (k := 64) (A := 120) (m := 57)
    (M := 25) (μ := 108) (h := 2954) (foldedDomainOne ω) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    ProximityGap.GrandChallenges.Goldilocks512.Arithmetic256.mca_rowSlotBound_lt_heightSlotCount
    hchar'
  have hmca := mcaError_affineLine_le_of_exactAgreement (foldedDomainOne ω) _ hline θ
    (by simp only [Fintype.card_fin]; exact Nat.lt_ceil.mpr (by push_cast; linarith))
  have hB : FirstOrder.Squarefree.retainedSquarefreeLineAgreementEnvelope
      (agreementIncidenceRatio 256 (64 - 1) 120) 256 (64 - 1) 108 25 2954 ≤
      (18131151965624 : ℝ) := by
    simp only [FirstOrder.Squarefree.retainedSquarefreeLineAgreementEnvelope,
      FirstOrder.Squarefree.retainedOrdinaryCurveAgreementCharge, agreementIncidenceRatio]
    push_cast
    norm_num
  rw [foldingError_eq_one]
  exact toNNReal_le_of_le hmca hB (by norm_num)

theorem ours_le_two (ω : SmoothCosetFftDomain 10 F) (θ : ℝ) (hθ : 238 < 512 * (1 - θ))
    (hchar : ringChar F = 0 ∨ 280 < ringChar F) :
    (foldingError (ω := ω) schedule 32 θ 2 : ℝ) ≤ 264359890920 / Fintype.card F := by
  have hchar' : ringChar F = 0 ∨ max (32 - 1) 13 < ringChar F := by
    rcases hchar with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hline := lineExactAgreementBound_of_heightSlotCount (k := 32) (A := 60) (m := 29)
    (M := 13) (μ := 56) (h := 673) (foldedDomainTwo ω) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    ProximityGap.GrandChallenges.Goldilocks512.Arithmetic128.mca_rowSlotBound_lt_heightSlotCount
    hchar'
  have hmca := mcaError_affineLine_le_of_exactAgreement (foldedDomainTwo ω) _ hline θ
    (by simp only [Fintype.card_fin]; exact Nat.lt_ceil.mpr (by push_cast; linarith))
  have hB : FirstOrder.Squarefree.retainedSquarefreeLineAgreementEnvelope
      (agreementIncidenceRatio 128 (32 - 1) 60) 128 (32 - 1) 56 13 673 ≤
      (264359890920 : ℝ) := by
    simp only [FirstOrder.Squarefree.retainedSquarefreeLineAgreementEnvelope,
      FirstOrder.Squarefree.retainedOrdinaryCurveAgreementCharge, agreementIncidenceRatio]
    push_cast
    norm_num
  rw [foldingError_eq_two]
  exact toNNReal_le_of_le hmca hB (by norm_num)

theorem soundnessError_le_ours (ω : SmoothCosetFftDomain 10 F)
    (hchar : ringChar F = 0 ∨ 280 < ringChar F) (θ : ℝ) (hθ : 238 < 512 * (1 - θ)) (δ : ℝ)
    (hδ : θ ≤ δ) (l : ℕ) :
    (soundnessError (ω := ω) schedule 32 l θ δ : ℝ) ≤
      968382264890579159 / Fintype.card F + (1 - θ) ^ l := by
  have h := soundnessError_le_of ω θ δ (by linarith) hδ l (ours_le_zero ω θ hθ hchar)
    (ours_le_one ω θ hθ hchar) (ours_le_two ω θ hθ hchar)
  have hsum : (968363869378722615 : ℝ) + 18131151965624 + 264359890920 = 968382264890579159 := by
    norm_num
  rwa [hsum] at h

/-! ### Johnson baseline -/

/-- `⌈x⌉₊ = n` from `n - 1 < x ≤ n`. -/
theorem ceil_eq_of {x : ℝ} {n : ℕ} (hn : n ≠ 0) (h₁ : (n : ℝ) - 1 < x) (h₂ : x ≤ n) :
    ⌈x⌉₊ = n := by
  rw [Nat.ceil_eq_iff hn, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one]
  exact ⟨h₁, h₂⟩

/-- Johnson at `RS[N, D + 1]` with slack `η`: the agreement `A`, multiplicity `m`, degree `μ`
and height `h` are pinned by rational bounds `lo < √(D/N) < hi`, and the exception count is at
most `C`. -/
theorem johnson_le {ι : Type} [Fintype ι] (domain : ι ↪ F) (N D A m μ h : ℕ) (η lo hi C θ : ℝ)
    (hN : Fintype.card ι = N) (hD : 1 ≤ D) (hDN : D + 2 ≤ N) (hη : 0 < η) (hlo0 : 0 < lo)
    (hlo : lo ^ 2 < (D : ℝ) / N) (hhi : (D : ℝ) / N < hi ^ 2) (hhi0 : 0 < hi)
    (hA0 : A ≠ 0) (hA₁ : (A : ℝ) - 1 < (lo + η) * N) (hA₂ : (hi + η) * N ≤ A)
    (hm3 : 3 ≤ m) (hm₁ : ((m : ℝ) - 1) * (2 * η) < lo) (hm₂ : hi ≤ m * (2 * η))
    (hμ₁ : (μ : ℝ) * hi < m + 1 / 2) (hμ₂ : (m : ℝ) + 1 / 2 ≤ (μ + 1) * lo)
    (hh₁ : ((h + 1 : ℕ) : ℝ) - 1 < ((m : ℝ) + 1 / 2) ^ 2 / (3 * ((D : ℝ) / N)))
    (hh₂ : ((m : ℝ) + 1 / 2) ^ 2 / (3 * ((D : ℝ) / N)) ≤ ((h + 1 : ℕ) : ℝ))
    (hC : ((2 * μ - 1 : ℕ) : ℝ) * h + ((N - D : ℕ) : ℝ) / (A - D : ℕ) * (h + μ + 4 * D * μ * h)
      + ((N - D - 1 : ℕ) : ℝ) * μ ≤ C) (hC0 : 0 ≤ C)
    (hθ : A ≤ ⌈(N : ℝ) * (1 - θ)⌉₊) :
    ((mcaError (AffineLineGenerator F) (ReedSolomon.code domain (D + 1)) θ).toNNReal : ℝ) ≤
      C / Fintype.card F := by
  have hNR : (Fintype.card ι : ℝ) = N := by rw [hN]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hρ : johnsonRhoMinus (Fintype.card ι) D = (D : ℝ) / N := by
    rw [johnsonRhoMinus, hN]
  have hs₁ : lo < √(johnsonRhoMinus (Fintype.card ι) D) := by
    rw [hρ]; exact (Real.lt_sqrt hlo0.le).mpr hlo
  have hs₂ : √(johnsonRhoMinus (Fintype.card ι) D) < hi := by
    rw [hρ]; exact (Real.sqrt_lt' hhi0).mpr hhi
  have hspos : 0 < √(johnsonRhoMinus (Fintype.card ι) D) := hlo0.trans hs₁
  have h2η : (0 : ℝ) < 2 * η := by positivity
  have hAgr : ⌈johnsonAgreement (Fintype.card ι) D η * Fintype.card ι⌉₊ = A := by
    rw [johnsonAgreement, hNR]
    apply ceil_eq_of hA0
    · nlinarith [mul_lt_mul_of_pos_right hs₁ hNpos]
    · nlinarith [mul_lt_mul_of_pos_right hs₂ hNpos]
  have hc₁ : ⌈√(johnsonRhoMinus (Fintype.card ι) D) / (2 * η)⌉₊ = m := by
    apply ceil_eq_of (by omega)
    · rw [lt_div_iff₀ h2η]; linarith
    · rw [div_le_iff₀ h2η]; linarith
  have hM : johnsonM (Fintype.card ι) D η = m := by
    rw [johnsonM, hc₁, max_eq_left hm3]
  have hT : johnsonT (Fintype.card ι) D η = (m : ℝ) + 1 / 2 := by
    rw [johnsonT, hM]
  have hμnn : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
  have hc₂ : ⌈((m : ℝ) + 1 / 2) / √(johnsonRhoMinus (Fintype.card ι) D)⌉₊ = μ + 1 := by
    apply ceil_eq_of (by omega)
    · rw [lt_div_iff₀ hspos]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left hs₂.le hμnn]
    · rw [div_le_iff₀ hspos]; push_cast
      nlinarith [mul_lt_mul_of_pos_left hs₁ (by positivity : (0 : ℝ) < (μ : ℝ) + 1)]
  have hMu : johnsonMu (Fintype.card ι) D η = μ := by
    rw [johnsonMu, hT, hc₂]
    omega
  have hH : johnsonH (Fintype.card ι) D η = h := by
    rw [johnsonH, hT, hρ, ceil_eq_of (by omega) hh₁ hh₂]
    omega
  have hline := lineExactAgreementBound_johnson domain (D := D) (eta := η) hD
    (by rw [hN]; omega) hη
  rw [hAgr] at hline
  have hmca := mcaError_affineLine_le_of_exactAgreement domain _ hline θ (by rwa [hNR])
  refine toNNReal_le_of_le hmca ?_ hC0
  simp only [johnsonExceptionCount]
  rw [hMu, hH]
  simp only [johnsonTheta, hN]
  exact hC

/-- Johnson round `0`: `RS[512, 128]`, `η = 3829/10⁹`, agreement `255`. -/
theorem johnson_le_zero (ω : SmoothCosetFftDomain 10 F) (θ : ℝ) (hθ : 254 < 512 * (1 - θ)) :
    (foldingError (ω := ω) schedule 32 θ 0 : ℝ) ≤ 1135616881923825356 / Fintype.card F := by
  rw [foldingError_eq_zero]
  exact johnson_le (G512.FriOneFold.foldedDomain ω) 512 127 255 65036 130584 5684068561
    (3829 / 10 ^ 9) (4980430453 / 10 ^ 10) (2490215227 / 5000000000) _ θ (Fintype.card_fin _)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (Nat.lt_ceil.mpr (by push_cast; linarith))

/-- Johnson round `1`: `RS[256, 64]`, `η = 39/10⁴`, agreement `128`. -/
theorem johnson_le_one (ω : SmoothCosetFftDomain 10 F) (θ : ℝ) (hθ : 254 < 512 * (1 - θ)) :
    (foldingError (ω := ω) schedule 32 θ 1 : ℝ) ≤ 549629263 / Fintype.card F := by
  rw [foldingError_eq_one]
  exact johnson_le (foldedDomainOne ω) 256 63 128 64 130 5635
    (39 / 10 ^ 4) (1240195927 / 2500000000) (4960783709 / 10 ^ 10) _ θ (Fintype.card_fin _)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (Nat.lt_ceil.mpr (by push_cast; linarith))

/-- Johnson round `2`: `RS[128, 32]`, `η = 39/5000`, agreement `64`. -/
theorem johnson_le_two (ω : SmoothCosetFftDomain 10 F) (θ : ℝ) (hθ : 254 < 512 * (1 - θ)) :
    (foldingError (ω := ω) schedule 32 θ 2 : ℝ) ≤ 35154512 / Fintype.card F := by
  rw [foldingError_eq_two]
  exact johnson_le (foldedDomainTwo ω) 128 31 64 32 66 1453
    (39 / 5000) (4921254921 / 10 ^ 10) (2460627461 / 5000000000) _ θ (Fintype.card_fin _)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (Nat.lt_ceil.mpr (by push_cast; linarith))

theorem soundnessError_le_johnson (ω : SmoothCosetFftDomain 10 F) (θ : ℝ)
    (hθ : 254 < 512 * (1 - θ)) (δ : ℝ) (hδ : θ ≤ δ) (l : ℕ) :
    (soundnessError (ω := ω) schedule 32 l θ δ : ℝ) ≤
      1135616882508609131 / Fintype.card F + (1 - θ) ^ l := by
  have h := soundnessError_le_of ω θ δ (by linarith) hδ l (johnson_le_zero ω θ hθ)
    (johnson_le_one ω θ hθ) (johnson_le_two ω θ hθ)
  have hsum : (1135616881923825356 : ℝ) + 549629263 + 35154512 = 1135616882508609131 := by
    norm_num
  rwa [hsum] at h

/-! ### Soundness with a numeric error, and non-vacuity -/

/-- Soundness with any error `c` above a bound on the FRI error. -/
theorem soundness_of_le (ω : SmoothCosetFftDomain 10 F) (θ δ : ℝ) (l : ℕ) {c : ℝ≥0}
    (hc : (soundnessError (ω := ω) schedule 32 l θ δ : ℝ) ≤ c) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction (ω := ω) 2 schedule 32 domain_bound l).verifier.toVerifier.soundness init impl
      ((initialOracle (ω := ω) schedule) ⁻¹' proximityLanguage schedule 32 δ) Set.univ c :=
  Verifier.soundness_error_mono init impl (NNReal.coe_le_coe.mp hc)
    (soundness_proximity schedule 32 l domain_bound θ δ init impl)

omit [Fintype F] [SampleableType F] in
/-- Inputs outside the (strict) proximity language exist for every `δ ≤ 3/4`. -/
theorem exists_far_word_of_le (ω : SmoothCosetFftDomain 10 F) (δ : ℝ) (hδ : δ ≤ 3 / 4) :
    ∃ f : (ω.subdomain 0).toFinset → F, f ∉ proximityLanguage (ω := ω) schedule 32 δ := by
  obtain ⟨f, hf⟩ := G512.FriThreeFold.exists_far_word ω
  refine ⟨f, ?_⟩
  rintro ⟨u, hu, hdist⟩
  exact hf ⟨u, hu, hdist.trans_le hδ⟩

end G512.FriThreeFoldTheta
