/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.DirectionGraphCI.ModCase64

/-! # Proof of the main theorem -/

@[expose] public section

namespace MPY2612Sec1

/-- Every direction graph is a CI-graph for its translation–scalar group. -/
theorem everyDirectionGraphIsCI : EveryDirectionGraphIsCI := by
  apply everyDirectionGraphIsCI_of_core
  intro F _ _ D D' hD4 hcard_eq h2D hiso
  obtain ⟨M, hM⟩ := exists_addEquiv_connSet_of_iso (by omega) hcard_eq h2D hiso
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  obtain ⟨d, hq_p⟩ : ∃ d : ℕ, Nat.card F = ringChar F ^ d :=
    ⟨Module.finrank (ZMod (ringChar F)) F, natCard_eq_ringChar_pow_finrank F⟩
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hcardF : Fintype.card F = ringChar F ^ d := Nat.card_eq_fintype_card.symm.trans hq_p
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, pow_zero] at hcardF
    exact absurd hcardF (ne_of_gt Fintype.one_lt_card)
  let K₁ : Subfield F := subfieldOfPow F 1
  have hK₁_card : Nat.card K₁ = ringChar F := by
    have := natCard_subfieldOfPow (le_refl 1) hq_p (one_dvd d)
    rwa [pow_one] at this
  let M₁ : (F × F) ≃ₗ[K₁] (F × F) := addEquivToPrimeSubfieldLinearEquiv M
  rcases eq_or_lt_of_le hd1 with hd_eq1 | hd_gt1
  · -- Prime field case `d = 1`: `K₁ = ⊤`, so `M` is already `F`-linear!
    subst hd_eq1
    have hK₁_top : K₁ = ⊤ := by
      apply subfield_eq_of_natCard_eq
      rw [hK₁_card, ← pow_one (ringChar F), ← hcardF, ← Nat.card_eq_fintype_card]
      exact (Nat.card_congr (Equiv.Set.univ F)).symm
    let M_F : (F × F) ≃ₗ[F] (F × F) :=
      { toAddEquiv := M
        map_smul' := fun x v => by
          have hxK : x ∈ K₁ := by rw [hK₁_top]; trivial
          exact M₁.map_smul ⟨x, hxK⟩ v }
    exact ⟨M, linearEquiv_isSemilinearPerm M_F, hM⟩
  · rcases eq_or_lt_of_le (show 2 ≤ d by omega) with hd_eq2 | hd_gt2
    · -- Quadratic prime-square case `d = 2`: Lemma 4 (`quadratic_semilinear`)!
      subst hd_eq2
      have hq_sq : Fintype.card F = Nat.card K₁ ^ 2 := by rw [hcardF, hK₁_card]
      exact quadratic_semilinear (by omega) hq_p K₁ hq_sq (by omega) hcard_eq h2D M₁ hM
    · -- General degree `d ≥ 3`: split on `(p, d) = (2, 6)` vs Zsigmondy + Lemma 3(i)!
      by_cases hex64 : ringChar F = 2 ∧ d = 6
      · obtain ⟨hp2, hd6⟩ := hex64
        have hq64 : Fintype.card F = 64 := by rw [hcardF, hp2, hd6]; decide
        exact case64_semilinear hp2 hq64 hD4 hcard_eq h2D M hM
      · obtain ⟨r, hr_prime, hr_dvd, hr_not⟩ :=
          Zsigmondy.exists_zsigmondy_prime_of_ge_three hp.two_le (by omega : 3 ≤ d) hex64
        have hz : Zsigmondy.IsZsigmondyPrime (ringChar F) d r :=
          ⟨by have := hp.two_le; omega, by omega, hr_prime, hr_dvd, hr_not⟩
        let _ : Fintype K₁ := Fintype.ofFinite K₁
        have hdim_K₁ : Module.finrank K₁ F = d := by
          have hpow := Module.natCard_eq_pow_finrank (K := K₁) (V := F)
          rw [hq_p, hK₁_card] at hpow
          exact (Nat.pow_right_injective hp.two_le) hpow.symm
        exact sylow_rigidity_semilinear hd1 hq_p K₁ hK₁_card hdim_K₁ hp.two_le (by omega)
          hcardF hz M₁ hM (Or.inl ⟨rfl, rfl, rfl⟩)

end MPY2612Sec1
