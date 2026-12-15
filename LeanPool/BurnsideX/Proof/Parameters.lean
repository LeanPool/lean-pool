/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import Mathlib.Data.Rat.Defs
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Parameters

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

/-- The integral measure threshold for immediate canonicality. For odd
exponents at least 153, it is half the exponent minus 153/2. -/
def rankImmediateThreshold (n : ℕ) : ℕ := (n - 153) / 2

theorem rankImmediateThreshold_le_half (n : ℕ) :
    (rankImmediateThreshold n : ℚ) ≤ (n : ℚ) / 2 := by
  apply (le_div_iff₀ zero_lt_two).mpr
  have h : rankImmediateThreshold n * 2 ≤ n :=
    (Nat.div_mul_le_self (n - 153) 2).trans (Nat.sub_le n 153)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr h

/-- The two ends of the same original orientation leave room to compare
the complementary row at those neighbour bits. -/
theorem rankImmediateThreshold_complement_budget (n : ℕ) (hn : 153 ≤ n) :
    ((rankImmediateThreshold n : ℚ) + 61) + ((rankImmediateThreshold n : ℚ) + 61) ≤
      (n : ℚ) - 30 := by
  let k := rankImmediateThreshold n
  have hDouble : k * 2 + 153 ≤ n := by
    rw [← Nat.sub_add_cancel hn]
    exact Nat.add_le_add_right (Nat.div_mul_le_self (n - 153) 2) 153
  have hSum : (k + 61) + (k + 61) + 30 ≤ n := calc
    _ = k * 2 + 152 := by
      rw [add_add_add_comm k 61 k 61, Nat.add_assoc, ← Nat.mul_two]
    _ ≤ k * 2 + 153 := Nat.add_le_add_left (Nat.le_succ 152) _
    _ ≤ n := hDouble
  apply (le_sub_iff_add_le).mpr
  simpa only [Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr hSum

/-- The former rational short-word bound still implies the integral gate. -/
theorem old_immediate_bound_le_rankImmediateThreshold (n : ℕ) :
    (n : ℚ) / 2 - 77 ≤ (rankImmediateThreshold n : ℚ) := by
  let k := rankImmediateThreshold n
  have hNat : n ≤ k * 2 + 154 := by
    by_cases hn : 153 ≤ n
    · have hResidue : (n - 153) % 2 ≤ 1 :=
        Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos 1))
      calc
        n = (n - 153) + 153 := (Nat.sub_add_cancel hn).symm
        _ = (k * 2 + (n - 153) % 2) + 153 := by
          rw [Nat.mul_comm k 2, Nat.add_comm (2 * k)]
          exact congrArg (fun i : ℕ => i + 153) (Nat.mod_add_div (n - 153) 2).symm
        _ ≤ (k * 2 + 1) + 153 :=
          Nat.add_le_add_right (Nat.add_le_add_left hResidue _) _
        _ = k * 2 + 154 := Nat.add_assoc _ _ _
    · exact (le_of_lt (lt_of_not_ge hn)).trans
        ((Nat.le_succ 153).trans (Nat.le_add_left 154 (k * 2)))
  have hQ : (n : ℚ) ≤ (k : ℚ) * 2 + 154 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℚ)).mpr hNat
  have hNum : (77 : ℚ) * 2 = 154 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x : ℚ)) (show 77 * 2 = 154 from rfl)
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ zero_lt_two).mpr
  change (n : ℚ) ≤ ((k : ℚ) + 77) * 2
  rwa [add_mul, hNum]

/-- A count whose double fits the available numerator is below the
integral immediate threshold. -/
theorem le_rankImmediateThreshold_of_twice_add_le {n k : ℕ}
    (h : k * 2 + 153 ≤ n) : k ≤ rankImmediateThreshold n :=
  (Nat.le_div_iff_mul_le (Nat.succ_pos 1)).mpr (Nat.le_sub_of_add_le h)

/-- The 180-period one-cap bound reaches immediate canonicality at 513. -/
theorem no_accumulation_threshold (n : ℕ) (hbound : 513 ≤ n) :
    (180 : ℚ) ≤ (rankImmediateThreshold n : ℚ) := by
  have hNat : 180 ≤ rankImmediateThreshold n :=
    le_rankImmediateThreshold_of_twice_add_le (show 180 * 2 + 153 ≤ n from hbound)
  simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr hNat

/-- The auxiliary equivalence band lies inside the reversible-turn range. -/
theorem auxiliary_turn_band_bound (n : ℕ) (hbound : 491 ≤ n) :
    (n : ℚ) / 2 + 77 ≤ ((n - 46 : ℕ) : ℚ) := by
  have h46 : 46 ≤ n := (show 46 ≤ 491 from Nat.le_add_right 46 445).trans hbound
  rw [Nat.cast_sub h46]
  exact auxiliary_half_add_le_sub (a := 77) (b := 46)
    ((show 246 ≤ 491 from Nat.le_add_right 246 245).trans hbound)

/-- The wide auxiliary band leaves 140 periods after the signed-change loss. -/
theorem auxiliary_high_turn_complement_floor (n : ℕ) (hbound : 494 ≤ n) :
    (140 : ℚ) ≤ (n : ℚ) - 30 - ((n : ℚ) / 2 + 77) := by
  simpa only [Nat.cast_ofNat] using (auxiliary_high_turn_complement_iff n 77).mpr hbound

end BurnsideX.Proof
