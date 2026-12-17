/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LogWeight.Marked
public import LeanPool.OrdinaryChowla.Mellin.Factors

/-! # The low-frequency estimate on the actual cofactor block -/

@[expose] public noncomputable section
open Finset Filter Complex
open scoped ArithmeticFunction.vonMangoldt
namespace Chowla.LogWeight

open ErdosGRH Chowla.PrimeTwist.Spectrum

theorem eventually_cofactor (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ} {P D H Y : ℝ} {j q : ℕ} [NeZero q]
      (χ : DirichletCharacter ℂ q) (s : ℝ),
      MarkedArithmetic.BandBounds S P D H → (2 * (⌈D⌉₊:ℝ)) ^ j ≤ X ^ (1 / 10 : ℝ) →
      X ^ (1 / 2 : ℝ) ≤ Y → (q : ℝ) ≤ (Real.log X) ^ (1 / 100 : ℝ) →
      |s| ≤ (Real.log X) ^ (1 / 100 : ℝ) →
      ‖Mellin.cofactor S Y j χ s‖ ≤ 4 * Y / (Real.log X) ^ (1 / 2 : ℝ) := by
  filter_upwards [eventually_marked hGRH, eventually_ge_atTop 1]
    with X h hX S P D H Y j q hq χ s hS hj hY hq' hs
  have hY₁ := (Real.one_le_rpow hX (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hY
  have hY₀ := zero_lt_one.trans_le hY₁
  have hfloor := Nat.lt_floor_add_one (4 * Y)
  have hright : Y ≤ (⌊4 * Y⌋₊:ℝ) := by linarith only [hfloor, hY₁]
  have hleft : 1 ≤ ⌈Y / 4⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hab : ⌈Y / 4⌉₊ ≤ ⌊4 * Y⌋₊ := Nat.ceil_le.mpr (by linarith only [hright, hY₀])
  have hp (p) (h : p ∈ S) : p.Prime ∧ p ≤ 2 * ⌈D⌉₊ := by
    have h' := (hS.span _ h).2.le.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil D)
      (by norm_num : (0 : ℝ) ≤ 2))
    exact ⟨hS.prime _ h, by exact_mod_cast h'⟩
  have hw := h q χ s S ⌈D⌉₊ j _ _ hq' hs hp hj hleft hab (hY.trans hright)
  have hl := Real.log_nonneg hX
  refine le_trans ?_ (hw.trans (div_le_div_of_nonneg_right
    (Nat.floor_le (by positivity)) (by positivity)))
  apply le_of_eq
  unfold Mellin.cofactor Mellin.block
  congr 1
  refine sum_congr rfl fun n hn => ?_
  rw [Mellin.coeff, osc_log_nat s (Mellin.block_pos (C := 4) hY₀ hn).ne']

end Chowla.LogWeight
