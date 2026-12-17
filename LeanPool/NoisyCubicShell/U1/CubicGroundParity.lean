/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicGroundReadback
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Cubic Ground Parity -/

@[expose] public section

namespace U1.Chi
open Finset Polynomial Filter
noncomputable section

theorem siteM_add_cubic (p q : Site) : siteM (p + q) = siteM p * siteM q := by
  exact
    groundSpecialization_add RatFunc.X
      (by simpa [primeLabel, primePoly, RatFunc.algebraMap_X] using primeLabel_ne_zero .x)
      (by simpa [primeLabel, primePoly, RatFunc.algebraMap_X] using primeLabel_ne_zero .y)
      (by simpa [primeLabel, primePoly, RatFunc.algebraMap_X] using primeLabel_ne_zero .z) p q

/-- The exact local checks remain true under a common shift, including shifts to
negative coordinates. -/
theorem cubicGroundChecks_shift (g : Site → ZMod 2) (hg : cubicGroundChecks g) (q : Site) :
    cubicGroundChecks (fun p => g (p - q)) :=
  by
  intro p
  have he (a : Site) : p + a - q = (p - q) + a := by abel
  simpa only [he] using hg (p - q)

/-- Every actual cubic ground configuration has all Laurent-label parity identities.
This holds without periodicity and does not assume an algebraic kernel description. -/
theorem ground_kills_native_zero_parity (S : Finset Site) (hs : (∑ p ∈ S, siteM p) = 0)
    (g : Site → ZMod 2) (hg : cubicGroundChecks g) : (∑ p ∈ S, g p) = 0 :=
  by
  let Q := groundClear S
  have hP : (∑ p ∈ S, groundPoly (p + Q)) = 0 :=
    by
    apply RatFunc.algebraMap_injective (ZMod 2)
    rw [map_sum, map_zero]
    calc
      _ = ∑ p ∈ S, siteM (p + Q) :=
        sum_congr rfl (fun p hp => groundPoly_ratFunc_of_nonneg _ (groundClear_nonneg S p hp))
      _ = (∑ p ∈ S, siteM p) * siteM Q := by simp_rw [siteM_add_cubic, sum_mul]
      _ = 0 := by rw [hs, zero_mul]
  let g' : Site → ZMod 2 := fun p => g (p - Q)
  have hg' : cubicGroundChecks g' := cubicGroundChecks_shift g hg Q
  have hh : groundAxisLinear g' (∑ p ∈ S, groundPoly (p + Q)) = 0 := by rw [hP, map_zero]
  rw [map_sum] at hh
  calc
    _ = ∑ p ∈ S, groundAxisLinear g' (groundPoly (p + Q)) :=
      by
      apply sum_congr rfl
      intro p hp
      rw [ground_readback_nonneg g' hg' _ (groundClear_nonneg S p hp)]
      change g p = g (p + Q - Q)
      rw [add_sub_cancel_right]
    _ = _ := hh

/-- Full parity agreement for the exact torus period 2^j−1 at all sufficiently
large j. The uniform finite kernel may therefore have no extra constraint on a
fixed finite observed set. -/
theorem periodic_ground_parity_iff (S : Finset Site) (j : ℕ) (hj : j ≠ 0)
    (hLarge : (groundWitnessPoly S).natDegree < 2 ^ j) :
    (∀ g, cubicGroundChecks g → cubicPeriod (2 ^ j - 1) g → (∑ p ∈ S, g p) = 0) ↔
      (∑ p ∈ S, siteM p) = 0 :=
  by
  refine ⟨fun h => ?_, fun h g hg _ => ground_kills_native_zero_parity S h g hg⟩
  by_contra he
  obtain ⟨g, hg, hper, hs⟩ := periodic_ground_detects_native_parity S he j hj hLarge
  exact one_ne_zero (hs.symm.trans (h g hg hper))

/-- One common finite upper bound on the necessary extension size gives parity
agreement for every subset of the same observed set, including overlapping parities. -/
theorem periodic_ground_fixed_observation_parity (O : Finset Site) (j : ℕ) (hj : j ≠ 0)
    (hLarge : (∑ S ∈ O.powerset, (groundWitnessPoly S).natDegree) < 2 ^ j) :
    ∀ S ⊆ O,
      (∀ g, cubicGroundChecks g → cubicPeriod (2 ^ j - 1) g → (∑ p ∈ S, g p) = 0) ↔
        (∑ p ∈ S, siteM p) = 0 :=
  by
  intro S hS
  apply periodic_ground_parity_iff S j hj
  exact
    (single_le_sum (f := fun T => (groundWitnessPoly T).natDegree) (fun _ _ => Nat.zero_le _)
          (mem_powerset.mpr hS)).trans_lt
      hLarge

end
end U1.Chi
