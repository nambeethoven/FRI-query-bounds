import G512.FriOneFold
import CompPoly.Fields.Goldilocks.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# One-fold FRI at the cubic extension of the Goldilocks field

The hypotheses of `G512.FriOneFold` hold for `K = GaloisField p 3`,
`p = 2 ^ 64 - 2 ^ 32 + 1`: they are proved here, not assumed. `K` is not of characteristic `2`,
its characteristic exceeds `280`, and the powers of a primitive `1024`-th root of unity form a
smooth coset domain of `2 ^ 10` points. At `δ = 3/4` and one query the error is below one, and an
input outside the proximity language exists.
-/

namespace G512.FriOneFoldK

open Domain OracleSpec OracleComp Fri.Spec G512.FriOneFold
open scoped NNReal

/-- The cubic extension of the Goldilocks field. -/
abbrev K := GaloisField Goldilocks.fieldSize 3

noncomputable instance : Fintype K := Fintype.ofFinite _
noncomputable instance : DecidableEq K := Classical.decEq _
noncomputable instance : SampleableType K := SampleableType.ofFintype _

theorem card_K : Fintype.card K = Goldilocks.fieldSize ^ 3 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card _ _ (by norm_num)]

theorem ringChar_K : ringChar K = Goldilocks.fieldSize := ringChar.eq K _

noncomputable instance : NonBinaryField K where
  toField := inferInstance
  char_neq_2 := fun h ↦ by
    have hdvd : ringChar K ∣ 2 := (ringChar.spec K 2).mp (by exact_mod_cast h)
    rw [ringChar_K] at hdvd
    exact absurd hdvd (by decide +kernel)

theorem hchar : ringChar K = 0 ∨ 280 < ringChar K :=
  Or.inr (by rw [ringChar_K]; decide +kernel)

/-- `1024` divides `p ^ 3 - 1 = |Kˣ|`, and `Kˣ` is cyclic. -/
theorem exists_primitiveRoot : ∃ g : Kˣ, IsPrimitiveRoot g 1024 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hdvd : 1024 ∣ Nat.card Kˣ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, card_K]; decide +kernel
  obtain ⟨c, hc⟩ := hdvd
  have hpr : IsPrimitiveRoot g (Nat.card Kˣ) := hg ▸ IsPrimitiveRoot.orderOf g
  exact ⟨g ^ c, hpr.pow Nat.card_pos (by rw [hc, mul_comm])⟩

/-- The powers of a primitive `1024`-th root of unity, as a smooth coset domain. -/
noncomputable def domainOf {g : Kˣ} (hg : IsPrimitiveRoot g 1024) : SmoothCosetFftDomain 10 K where
  subgroupDomain :=
    { toFun := fun i ↦ g ^ (Multiplicative.toAdd i).val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have h2 : (2 : ℕ) ^ 10 = 1024 := by norm_num
        simp only [toAdd_mul, Fin.val_add, h2]
        rw [← pow_add]
        conv_rhs => rw [← pow_mod_orderOf, ← hg.eq_orderOf] }
  subgroupDomain_inj := fun a b h ↦ by
    have hv := hg.pow_inj (Multiplicative.toAdd a).isLt (Multiplicative.toAdd b).isLt h
    exact Multiplicative.toAdd.injective (Fin.ext hv)
  cosetGenerator := 1

theorem error_lt_one {g : Kˣ} (hg : IsPrimitiveRoot g 1024) :
    (soundnessError (ω := domainOf hg) schedule 128 1 (273 / 512) (3 / 4) : ℝ) < 1 := by
  have h := soundnessError_le (domainOf hg) hchar (3 / 4) (by norm_num) 1
  rw [card_K] at h
  have hp : (968363869378722615 : ℝ) / (Goldilocks.fieldSize ^ 3 : ℕ) + (239 / 512) ^ 1 < 1 := by
    rw [show Goldilocks.fieldSize = 2 ^ 64 - 2 ^ 32 + 1 from rfl]
    norm_num
  linarith

example {g : Kˣ} (hg : IsPrimitiveRoot g 1024) :
    ∃ f : ((domainOf hg).subdomain 0).toFinset → K,
      f ∉ proximityLanguage (ω := domainOf hg) schedule 128 (3 / 4) :=
  exists_far_word (domainOf hg)

example {g : Kˣ} (hg : IsPrimitiveRoot g 1024) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction (ω := domainOf hg) 0 schedule 128 domain_bound 1).verifier.toVerifier.soundness
      init impl ((initialOracle (ω := domainOf hg) schedule) ⁻¹'
        proximityLanguage schedule 128 (3 / 4)) Set.univ
      (soundnessError (ω := domainOf hg) schedule 128 1 (273 / 512) (3 / 4)) :=
  G512.FriOneFold.soundness (domainOf hg) (3 / 4) 1 init impl

end G512.FriOneFoldK

#print axioms G512.FriOneFold.foldingError_le
#print axioms G512.FriOneFold.soundnessError_le
#print axioms G512.FriOneFold.soundness
#print axioms G512.FriOneFold.exists_far_word
#print axioms G512.FriOneFoldK.domainOf
#print axioms G512.FriOneFoldK.error_lt_one
