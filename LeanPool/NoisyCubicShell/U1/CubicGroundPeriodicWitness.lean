/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicGroundSeparating

/-! # Cubic Ground Periodic Witness -/

@[expose] public section

namespace U1.Chi
open Finset Polynomial
noncomputable section

/-- For a nonzero Laurent parity of the original cubic experiment, every sufficiently
large period of the exact form 2^j−1 has a ground word realizing that parity as one.
The size threshold is the degree of the explicit cleared witness polynomial. -/
theorem periodic_ground_detects_native_parity (S : Finset Site) (hs : (∑ p ∈ S, siteM p) ≠ 0)
    (j : ℕ) (hj : j ≠ 0) (hLarge : (groundWitnessPoly S).natDegree < 2 ^ j) :
    ∃ h : Site → ZMod 2,
      cubicGroundChecks h ∧ cubicPeriod (2 ^ j - 1) h ∧ (∑ p ∈ S, h p) = 1 :=
  by
  classical
  let K := GaloisField 2 j
  let : Fintype K := Fintype.ofFinite K
  have hCard : Fintype.card K = 2 ^ j :=
    by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 j hj
  obtain ⟨t, hBad⟩ :=
    exists_ground_specialization_avoiding (K := K) _ (groundWitnessPoly_nonzero S hs)
      (hCard.symm ▸ hLarge)
  have ht : t ≠ 0 := by
    intro he
    apply hBad
    simp [groundWitnessPoly, he]
  have hx : t + 1 ≠ 0 := by
    intro he
    apply hBad
    simp [groundWitnessPoly, map_mul, map_add, map_pow, aeval_X, map_one, he]
  have hy : t ^ 2 + t + 1 ≠ 0 := by
    intro he
    apply hBad
    simp [groundWitnessPoly, map_mul, map_add, map_pow, aeval_X, map_one, he]
  have hSum : (∑ p ∈ S, groundSpecialization t p) ≠ 0 :=
    by
    intro he
    apply hBad
    have hsum' :
      ∑ p ∈ S, aeval t (groundPoly (p + groundClear S)) =
        (∑ p ∈ S, groundSpecialization t p) * groundSpecialization t (groundClear S) :=
      by
      rw [sum_mul]
      apply sum_congr rfl
      intro p hp
      rw [groundPoly_aeval_of_nonneg t _ (groundClear_nonneg S p hp)]
      exact groundSpecialization_add t ht hx hy p (groundClear S)
    simp only [groundWitnessPoly, map_mul, map_sum]
    rw [hsum', he, zero_mul, zero_mul, zero_mul, zero_mul]
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hSum
  refine ⟨specializedGroundWord t ℓ, specializedGroundWord_checks t ht hx hy ℓ, ?_, ?_⟩
  · simpa [hCard] using specializedGroundWord_period t ht hx hy ℓ
  · simpa only [specializedGroundWord, ← map_sum] using hℓ

end
end U1.Chi
