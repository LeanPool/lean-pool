/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! Numerical multiplicity bound for the grid fibers in (o:number). -/

public section

namespace FPPCurvature

theorem encounter_grid_multiplicity_bound {n β w W : ℝ} {ρ : ℕ} (hn : 0 < n)
    (hρ : 1 ≤ ρ) (hratio : (ρ : ℝ) ≤ n ^ (2 * β)) (hw : 2 ≤ w) (hW : 0 ≤ W)
    (hWU : W ≤ (ρ : ℝ) * w) :
    ((ρ * (⌈(⌊W⌋₊ : ℝ) / ⌊w⌋₊⌉₊ + 2) : ℕ) : ℝ) ≤ 4 * n ^ (4 * β) := by
  let d := ⌊w⌋₊
  let D := ⌊W⌋₊
  have hd : 0 < d := Nat.floor_pos.mpr (by linarith only [hw])
  have hd' : w ≤ 2 * (d : ℝ) := by
    have hh := Nat.lt_floor_add_one w
    change w < (d : ℝ) + 1 at hh
    linarith only [hh, hw]
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hceil : ⌈(D : ℝ) / d⌉₊ ≤ 2 * ρ := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (div_le_iff₀ hdp).mpr ((Nat.floor_le hW).trans (hWU.trans (by
      have h := mul_le_mul_of_nonneg_left hd' (show (0 : ℝ) ≤ ρ by positivity)
      linarith only [h])))
  have hbound : ρ * (⌈(D : ℝ) / d⌉₊ + 2) ≤ 4 * ρ ^ 2 := by
    have hh : ⌈(D : ℝ) / d⌉₊ + 2 ≤ 4 * ρ := by omega
    exact (Nat.mul_le_mul_left _ hh).trans_eq (by ring)
  refine (show ((ρ * (⌈(D : ℝ) / d⌉₊ + 2) : ℕ) : ℝ) ≤ 4 * (ρ : ℝ) ^ 2 by
    exact_mod_cast hbound).trans ?_
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 2)
    (show (0 : ℝ) ≤ 4 by norm_num)
  rwa [← Real.rpow_natCast (n ^ (2 * β)) 2, ← Real.rpow_mul hn.le,
    show 2 * β * (2 : ℕ) = 4 * β by push_cast; ring] at hp

end FPPCurvature
