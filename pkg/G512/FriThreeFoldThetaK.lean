import G512.FriOneFoldK
import G512.FriThreeFoldTheta

/-!
# Three-fold FRI at `K`: our witnesses and the Johnson baseline at `δ = θ`

`K = GaloisField p 3`, schedule `(1, 1, 1)`, initial code `RS[1024, 256]`, target error `2 ^ (-128)`.
`ours_*` and `johnson_127` use `δ = θ`. Below `θ` each bound uses `1 - δ` in the query term,
so it does not stop at `θ`; the `*_delta_*` statements use other `δ`.

* `ours_117`: our witnesses at `θ = 273/512`, `117` queries.
* `ours_116`: our witnesses at `θ = 4383/8192` (`1 - θ = 3809/8192`), `116` queries.
* `johnson_127`: ArkLib's Johnson line bound at `θ = 1031/2048` (`1 - θ = 1017/2048`),
  `127` queries.
* `johnson_127_delta_4383`, `same_delta`: both bounds at the common `δ = 4383/8192`.
* `ours_116_delta_4382`, `johnson_127_delta_4382`, `same_delta_4382`: both at `δ = 4382/8192`.
* `johnson_127_delta_4121`: Johnson at `θ = δ = 4121/8192`.
* `far_*`: inputs outside the proximity language at each of these `δ`.
-/

namespace G512.FriThreeFoldThetaK

open Domain OracleSpec OracleComp Fri.Spec G512.FriOneFoldK G512.FriThreeFoldTheta
open G512.FriThreeFold (schedule domain_bound)

theorem ours_117 {g : Kˣ} (hg : IsPrimitiveRoot g 1024) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction (ω := domainOf hg) 2 schedule 32 domain_bound 117).verifier.toVerifier.soundness
      init impl ((initialOracle (ω := domainOf hg) schedule) ⁻¹'
        proximityLanguage schedule 32 (273 / 512)) Set.univ (1 / 2 ^ 128) :=
  soundness_of_le (domainOf hg) (273 / 512) (273 / 512) 117
    ((soundnessError_le_ours (domainOf hg) hchar (273 / 512) (by norm_num) (273 / 512) le_rfl
      117).trans (by
        rw [card_K, show Goldilocks.fieldSize = 2 ^ 64 - 2 ^ 32 + 1 from rfl]
        norm_num)) init impl

theorem ours_116 {g : Kˣ} (hg : IsPrimitiveRoot g 1024) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction (ω := domainOf hg) 2 schedule 32 domain_bound 116).verifier.toVerifier.soundness
      init impl ((initialOracle (ω := domainOf hg) schedule) ⁻¹'
        proximityLanguage schedule 32 (4383 / 8192)) Set.univ (1 / 2 ^ 128) :=
  soundness_of_le (domainOf hg) (4383 / 8192) (4383 / 8192) 116
    ((soundnessError_le_ours (domainOf hg) hchar (4383 / 8192) (by norm_num) (4383 / 8192) le_rfl
      116).trans (by
        rw [card_K, show Goldilocks.fieldSize = 2 ^ 64 - 2 ^ 32 + 1 from rfl]
        norm_num)) init impl

theorem johnson_127 {g : Kˣ} (hg : IsPrimitiveRoot g 1024) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction (ω := domainOf hg) 2 schedule 32 domain_bound 127).verifier.toVerifier.soundness
      init impl ((initialOracle (ω := domainOf hg) schedule) ⁻¹'
        proximityLanguage schedule 32 (1031 / 2048)) Set.univ (1 / 2 ^ 128) :=
  soundness_of_le (domainOf hg) (1031 / 2048) (1031 / 2048) 127
    ((soundnessError_le_johnson (domainOf hg) (1031 / 2048) (by norm_num) (1031 / 2048) le_rfl
      127).trans (by
        rw [card_K, show Goldilocks.fieldSize = 2 ^ 64 - 2 ^ 32 + 1 from rfl]
        norm_num)) init impl

/-- Johnson at its own `θ = 1031/2048` but at the common `δ = 4383/8192`, `127` queries. -/
theorem johnson_127_delta_4383 {g : Kˣ} (hg : IsPrimitiveRoot g 1024) {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction (ω := domainOf hg) 2 schedule 32 domain_bound 127).verifier.toVerifier.soundness
      init impl ((initialOracle (ω := domainOf hg) schedule) ⁻¹'
        proximityLanguage schedule 32 (4383 / 8192)) Set.univ (1 / 2 ^ 128) :=
  soundness_of_le (domainOf hg) (1031 / 2048) (4383 / 8192) 127
    ((soundnessError_le_johnson (domainOf hg) (1031 / 2048) (by norm_num) (4383 / 8192)
      (by norm_num) 127).trans (by
        rw [card_K, show Goldilocks.fieldSize = 2 ^ 64 - 2 ^ 32 + 1 from rfl]
        norm_num)) init impl

/-- **Same field, code, schedule, `δ = 4383/8192` and error `2 ^ (-128)`**: our witnesses at
`θ = 4383/8192` with `116` queries, the Johnson baseline at `θ = 1031/2048` with `127` queries,
and an input outside the proximity language at this `δ`. -/
theorem same_delta {g : Kˣ} (hg : IsPrimitiveRoot g 1024) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction (ω := domainOf hg) 2 schedule 32 domain_bound 116).verifier.toVerifier.soundness
        init impl ((initialOracle (ω := domainOf hg) schedule) ⁻¹'
          proximityLanguage schedule 32 (4383 / 8192)) Set.univ (1 / 2 ^ 128) ∧
      (reduction (ω := domainOf hg) 2 schedule 32 domain_bound 127).verifier.toVerifier.soundness
        init impl ((initialOracle (ω := domainOf hg) schedule) ⁻¹'
          proximityLanguage schedule 32 (4383 / 8192)) Set.univ (1 / 2 ^ 128) ∧
      ∃ f : ((domainOf hg).subdomain 0).toFinset → K,
        f ∉ proximityLanguage (ω := domainOf hg) schedule 32 (4383 / 8192) :=
  ⟨ours_116 hg init impl, johnson_127_delta_4383 hg init impl,
    exists_far_word_of_le (domainOf hg) _ (by norm_num)⟩

/-- Our witnesses at `θ = δ = 4382/8192`, `116` queries. -/
theorem ours_116_delta_4382 {g : Kˣ} (hg : IsPrimitiveRoot g 1024) {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction (ω := domainOf hg) 2 schedule 32 domain_bound 116).verifier.toVerifier.soundness
      init impl ((initialOracle (ω := domainOf hg) schedule) ⁻¹'
        proximityLanguage schedule 32 (4382 / 8192)) Set.univ (1 / 2 ^ 128) :=
  soundness_of_le (domainOf hg) (4382 / 8192) (4382 / 8192) 116
    ((soundnessError_le_ours (domainOf hg) hchar (4382 / 8192) (by norm_num) (4382 / 8192) (by norm_num)
      116).trans (by
        rw [card_K, show Goldilocks.fieldSize = 2 ^ 64 - 2 ^ 32 + 1 from rfl]
        norm_num)) init impl

/-- Johnson at `θ = 1031/2048`, `δ = 4382/8192`, `127` queries. -/
theorem johnson_127_delta_4382 {g : Kˣ} (hg : IsPrimitiveRoot g 1024) {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction (ω := domainOf hg) 2 schedule 32 domain_bound 127).verifier.toVerifier.soundness
      init impl ((initialOracle (ω := domainOf hg) schedule) ⁻¹'
        proximityLanguage schedule 32 (4382 / 8192)) Set.univ (1 / 2 ^ 128) :=
  soundness_of_le (domainOf hg) (1031 / 2048) (4382 / 8192) 127
    ((soundnessError_le_johnson (domainOf hg) (1031 / 2048) (by norm_num) (4382 / 8192) (by norm_num)
      127).trans (by
        rw [card_K, show Goldilocks.fieldSize = 2 ^ 64 - 2 ^ 32 + 1 from rfl]
        norm_num)) init impl

/-- Johnson at `θ = δ = 4121/8192`, `127` queries. -/
theorem johnson_127_delta_4121 {g : Kˣ} (hg : IsPrimitiveRoot g 1024) {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction (ω := domainOf hg) 2 schedule 32 domain_bound 127).verifier.toVerifier.soundness
      init impl ((initialOracle (ω := domainOf hg) schedule) ⁻¹'
        proximityLanguage schedule 32 (4121 / 8192)) Set.univ (1 / 2 ^ 128) :=
  soundness_of_le (domainOf hg) (4121 / 8192) (4121 / 8192) 127
    ((soundnessError_le_johnson (domainOf hg) (4121 / 8192) (by norm_num) (4121 / 8192) (by norm_num)
      127).trans (by
        rw [card_K, show Goldilocks.fieldSize = 2 ^ 64 - 2 ^ 32 + 1 from rfl]
        norm_num)) init impl

/-- Both bounds at the common `δ = 4382/8192`, with an input outside the proximity language. -/
theorem same_delta_4382 {g : Kˣ} (hg : IsPrimitiveRoot g 1024) {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction (ω := domainOf hg) 2 schedule 32 domain_bound 116).verifier.toVerifier.soundness
        init impl ((initialOracle (ω := domainOf hg) schedule) ⁻¹'
          proximityLanguage schedule 32 (4382 / 8192)) Set.univ (1 / 2 ^ 128) ∧
      (reduction (ω := domainOf hg) 2 schedule 32 domain_bound 127).verifier.toVerifier.soundness
        init impl ((initialOracle (ω := domainOf hg) schedule) ⁻¹'
          proximityLanguage schedule 32 (4382 / 8192)) Set.univ (1 / 2 ^ 128) ∧
      ∃ f : ((domainOf hg).subdomain 0).toFinset → K,
        f ∉ proximityLanguage (ω := domainOf hg) schedule 32 (4382 / 8192) :=
  ⟨ours_116_delta_4382 hg init impl, johnson_127_delta_4382 hg init impl,
    exists_far_word_of_le (domainOf hg) _ (by norm_num)⟩

theorem far_273 {g : Kˣ} (hg : IsPrimitiveRoot g 1024) :
    ∃ f : ((domainOf hg).subdomain 0).toFinset → K,
      f ∉ proximityLanguage (ω := domainOf hg) schedule 32 (273 / 512) :=
  exists_far_word_of_le (domainOf hg) _ (by norm_num)

theorem far_4383 {g : Kˣ} (hg : IsPrimitiveRoot g 1024) :
    ∃ f : ((domainOf hg).subdomain 0).toFinset → K,
      f ∉ proximityLanguage (ω := domainOf hg) schedule 32 (4383 / 8192) :=
  exists_far_word_of_le (domainOf hg) _ (by norm_num)

theorem far_1031 {g : Kˣ} (hg : IsPrimitiveRoot g 1024) :
    ∃ f : ((domainOf hg).subdomain 0).toFinset → K,
      f ∉ proximityLanguage (ω := domainOf hg) schedule 32 (1031 / 2048) :=
  exists_far_word_of_le (domainOf hg) _ (by norm_num)

end G512.FriThreeFoldThetaK

#print axioms G512.FriThreeFoldTheta.soundnessError_le_ours
#print axioms G512.FriThreeFoldTheta.johnson_le
#print axioms G512.FriThreeFoldTheta.soundnessError_le_johnson
#print axioms G512.FriThreeFoldTheta.soundness_of_le
#print axioms G512.FriThreeFoldTheta.exists_far_word_of_le
#print axioms G512.FriThreeFoldThetaK.ours_117
#print axioms G512.FriThreeFoldThetaK.ours_116
#print axioms G512.FriThreeFoldThetaK.johnson_127
#print axioms G512.FriThreeFoldThetaK.far_273
#print axioms G512.FriThreeFoldThetaK.far_4383
#print axioms G512.FriThreeFoldThetaK.far_1031
#print axioms G512.FriThreeFoldThetaK.johnson_127_delta_4383
#print axioms G512.FriThreeFoldThetaK.same_delta
#print axioms G512.FriThreeFoldThetaK.ours_116_delta_4382
#print axioms G512.FriThreeFoldThetaK.johnson_127_delta_4382
#print axioms G512.FriThreeFoldThetaK.johnson_127_delta_4121
#print axioms G512.FriThreeFoldThetaK.same_delta_4382
