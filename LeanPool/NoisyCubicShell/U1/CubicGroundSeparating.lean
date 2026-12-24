/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicGroundFiniteField
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Cubic Ground Separating -/

@[expose] public section

namespace U1.Chi
open Finset Polynomial
noncomputable section

/-- Genuine polynomial after clearing the three Laurent denominators by one common
lattice shift. All used exponents will be nonnegative; toNat is only a representation. -/
def groundPoly (p : Site) : BinaryPoly :=
  Polynomial.X ^ p.1.toNat * (Polynomial.X + 1) ^ p.2.1.toNat *
    (Polynomial.X ^ 2 + Polynomial.X + 1) ^ p.2.2.toNat

/-- A uniform shift sends a finite signed site set into the three nonnegative coordinates. -/
def groundClear (S : Finset Site) : Site :=
  let N : ℕ := ∑ p ∈ S, (p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs)
  ((N : ℤ), (N : ℤ), (N : ℤ))

theorem groundClear_nonneg (S : Finset Site) (p : Site) (hp : p ∈ S) :
    0 ≤ (p + groundClear S).1 ∧ 0 ≤ (p + groundClear S).2.1 ∧ 0 ≤ (p + groundClear S).2.2 :=
  by
  have hN :
    p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs ≤
      (∑ q ∈ S, (q.1.natAbs + q.2.1.natAbs + q.2.2.natAbs)) :=
    single_le_sum (f := fun q : Site => q.1.natAbs + q.2.1.natAbs + q.2.2.natAbs)
      (fun _ _ => Nat.zero_le _) hp
  have hz (z : ℤ) : -(z.natAbs : ℤ) ≤ z := by rcases Int.natAbs_eq z with hz | hz <;> omega
  simp only [groundClear, Prod.fst_add, Prod.snd_add]
  have h₁ := hz p.1
  have h₂ := hz p.2.1
  have h₃ := hz p.2.2
  omega

theorem groundPoly_aeval_of_nonneg {K : Type*} [Field K] [Algebra (ZMod 2) K] (t : K)
    (p : Site) (h : 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) :
    Polynomial.aeval t (groundPoly p) = groundSpecialization t p :=
  by
  simp only [groundPoly, groundSpecialization, map_mul, map_pow, map_add, aeval_X, map_one]
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg h.1,
    Int.toNat_of_nonneg h.2.1, Int.toNat_of_nonneg h.2.2]

theorem groundPoly_ratFunc_of_nonneg (p : Site) (h : 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) :
    algebraMap BinaryPoly RF (groundPoly p) = siteM p :=
  by
  simp only [groundPoly, siteM, map_mul, map_pow, map_add, RatFunc.algebraMap_X, map_one]
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg h.1,
    Int.toNat_of_nonneg h.2.1, Int.toNat_of_nonneg h.2.2]

/-- Nonzero polynomial whose root-avoidance simultaneously avoids bad units and
preserves the desired nonzero original Laurent parity. -/
def groundWitnessPoly (S : Finset Site) : BinaryPoly :=
  (∑ p ∈ S, groundPoly (p + groundClear S)) * Polynomial.X * (Polynomial.X + 1) *
    (Polynomial.X ^ 2 + Polynomial.X + 1)

theorem groundWitnessPoly_nonzero (S : Finset Site) (h : (∑ p ∈ S, siteM p) ≠ 0) :
    groundWitnessPoly S ≠ 0 :=
  by
  have hShift :
    (∑ p ∈ S, siteM (p + groundClear S)) = (∑ p ∈ S, siteM p) * siteM (groundClear S) :=
    by
    rw [sum_mul]
    apply sum_congr rfl
    intro p _
    exact
      groundSpecialization_add RatFunc.X
        (by simpa [primeLabel, primePoly, RatFunc.algebraMap_X] using primeLabel_ne_zero .x)
        (by simpa [primeLabel, primePoly, RatFunc.algebraMap_X] using primeLabel_ne_zero .y)
        (by simpa [primeLabel, primePoly, RatFunc.algebraMap_X] using primeLabel_ne_zero .z) p
        (groundClear S)
  have hSum : ∑ p ∈ S, groundPoly (p + groundClear S) ≠ 0 :=
    by
    intro he
    have he' := congrArg (algebraMap BinaryPoly RF) he
    rw [map_sum, map_zero] at he'
    have hh :
      (∑ p ∈ S, algebraMap BinaryPoly RF (groundPoly (p + groundClear S))) =
        ∑ p ∈ S, siteM (p + groundClear S) :=
      sum_congr rfl (fun p hp => groundPoly_ratFunc_of_nonneg _ (groundClear_nonneg S p hp))
    rw [hh, hShift] at he'
    exact (mul_ne_zero h (siteM_nonzero _)) he'
  unfold groundWitnessPoly
  exact
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero hSum Polynomial.X_ne_zero) (primePoly_irreducible .y).ne_zero)
      (primePoly_irreducible .z).ne_zero

theorem exists_ground_specialization_avoiding {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] (Q : BinaryPoly) (hQ : Q ≠ 0)
    (hCard : Q.natDegree < Fintype.card K) : ∃ t : K, Polynomial.aeval t Q ≠ 0 := by
  classical
  by_contra! h
  have hSub : (univ : Finset K) ⊆ (Q.aroots K).toFinset :=
    by
    intro t _
    exact Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr ⟨hQ, h t⟩)
  have hc :=
    (card_le_card hSub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots_map_le_natDegree Q))
  rw [card_univ] at hc
  omega

end
end U1.Chi
