/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedWeightedRays

/-! # The moving radial envelope in fixed lattice coordinates -/

@[expose] public section

namespace C19Madelung

open Finset LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining
noncomputable section

theorem macroTaxicab_nonneg (x : MacroPoint) : 0 ≤ macroTaxicab x :=
  sum_nonneg fun j _ => abs_nonneg (x j)

theorem macroTaxicab_add_le (x y : MacroPoint) :
    macroTaxicab (x + y) ≤ macroTaxicab x + macroTaxicab y := by
  unfold macroTaxicab
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => abs_add_le (x j) (y j)

theorem macroTaxicab_smul (c : ℝ) (x : MacroPoint) :
    macroTaxicab (c • x) = |c| * macroTaxicab x := by
  simp only [macroTaxicab, Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_sum]

theorem shifted_radial_weight (x y : MacroPoint) (L C : ℝ)
    (hL : macroTaxicab (x - y) ≤ L) (hC : 0 ≤ C) (j : ℕ) :
    C / (1 + macroTaxicab y) ^ j ≤ (C * (1 + L) ^ j) / (1 + macroTaxicab x) ^ j := by
  have hX := macroTaxicab_nonneg x
  have hY := macroTaxicab_nonneg y
  have hL₀ := (macroTaxicab_nonneg (x - y)).trans hL
  have h := macroTaxicab_add_le (x - y) y
  rw [sub_add_cancel] at h
  have hD : 1 + macroTaxicab x ≤ (1 + L) * (1 + macroTaxicab y) := by
    have hProd := mul_nonneg hL₀ hY
    nlinarith only [h, hL, hProd]
  have he : 0 < 1 + macroTaxicab x := by linarith
  have hf : 0 < 1 + macroTaxicab y := by linarith
  apply (div_le_div_iff₀ (pow_pos hf _) (pow_pos he _)).mpr
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hD _) hC

theorem offset_taxicab_le_three (d : C19Neighbor) : macroTaxicab (offsetVector d) ≤ 3 := by
  have hcoord (j : Fin 3) : |offsetVector d j| ≤ 1 := by
    fin_cases d <;> fin_cases j <;> norm_num [offsetVector, c19Coord]
  unfold macroTaxicab
  calc
    _ ≤ ∑ _ : Fin 3, (1 : ℝ) := sum_le_sum fun j _ => hcoord j
    _ = _ := by simp

theorem shifted_boost_ray_weight (x : MacroPoint) (k τ s T M C : ℝ)
    (hτ : |τ| ≤ T) (hs : |s| ≤ M) (hC : 0 ≤ C) (j : ℕ) (d : C19Neighbor) :
    C / (1 + macroTaxicab (x - τ • boostVelocity k + s • offsetVector d)) ^ j ≤
      (C * (1 + T * macroTaxicab (boostVelocity k) + 3 * M) ^ j) / (1 + macroTaxicab x) ^ j := by
  have hy : x - (x - τ • boostVelocity k + s • offsetVector d) =
    τ • boostVelocity k + (-s) • offsetVector d := by rw [neg_smul]; abel
  have hM := (abs_nonneg s).trans hs
  have hbound : macroTaxicab (x - (x - τ • boostVelocity k + s • offsetVector d)) ≤
      T * macroTaxicab (boostVelocity k) + 3 * M := by
    rw [hy]
    refine (macroTaxicab_add_le _ _).trans ?_
    rw [macroTaxicab_smul, macroTaxicab_smul, abs_neg]
    refine add_le_add (mul_le_mul_of_nonneg_right hτ (macroTaxicab_nonneg _)) ?_
    simpa only [mul_comm 3 M] using mul_le_mul hs (offset_taxicab_le_three d)
      (macroTaxicab_nonneg _) hM
  simpa only [add_assoc] using shifted_radial_weight x _ _ C hbound hC j

end
end C19Madelung
