/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Loss
public import LeanPool.OrdinaryChowla.Paths.Choices
public import LeanPool.OrdinaryChowla.Paths.Scale

/-! # Polynomial dependence on the density of the prescribed graph -/

@[expose] public section

namespace Chowla.Lift

open Filter Chowla.Paths Chowla.PrimeTwist.Spectrum
noncomputable section

/-- The universal choices are deliberately small. -/
def densityGap : ℝ := 1 / 10 ^ 12

/-- Fraction of the arithmetic budget reserved for cutting the graph. -/
def cutFraction : ℝ := 1 / (1000 * arithmeticConst)

/-- Cutoff used by the arithmetic test at density `δ`. -/
def cutoff (δ : ℝ) := testCut arithmeticConst cutFraction (δ / 8) 0

/-- Degree threshold remaining after two halvings. -/
def degree (δ : ℝ) := (floorDeg arithmeticConst (δ / 8) (cutoff δ) / 2) / 2

theorem arith_ge : 1 ≤ arithmeticConst := by unfold arithmeticConst; norm_num
theorem cut_pos : 0 < cutFraction := by
  have := arithmeticConst_pos
  unfold cutFraction
  positivity

theorem cut_small : 192 * cutFraction ≤ 1 ∧ 4 * arithmeticConst * cutFraction ≤ 1 := by
  unfold cutFraction arithmeticConst
  norm_num

variable {δ : ℝ}

theorem cutoff_bounds (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    0 < cutoff δ ∧ arithmeticConst * cutoff δ ≤ (side arithmeticConst (δ / 8) / 2) / 2 :=
  testCut_small arith_ge (by positivity) (by linarith) cut_pos cut_small.2 le_rfl

theorem degree_le_one (hδ : 0 < δ) (hδ' : δ ≤ 1) : degree δ ≤ 1 := by
  have hs := side_le_one arith_ge (by positivity : 0 < δ / 8) (by linarith)
  unfold degree
  linarith [show floorDeg arithmeticConst (δ / 8) (cutoff δ) ≤ side arithmeticConst (δ / 8)
    from min_le_left _ _]

theorem degree_lower : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    c * δ ^ 256 ≤ degree δ := by
  obtain ⟨A, hA, h⟩ := testCut_range arithmeticConst_pos cut_pos
  obtain ⟨c, hc, hc'⟩ := ((bound_floorDeg hA 29 arithmeticConst_pos).div
    (by norm_num : (0 : ℝ) < 2)).div (by norm_num : (0 : ℝ) < 2)
  refine ⟨c / 8 ^ 256, by positivity, ?_⟩
  intro δ hδ hδ'
  rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
  exact hc' (δ / 8) _ (h _ 0 (by positivity) (by linarith) le_rfl (by linarith))

theorem eventually_degree :
    ∀ᶠ N : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → N ^ (-densityGap) ≤ δ →
      N ^ (-(1 : ℝ) / 10) ≤ degree δ := by
  obtain ⟨A, hA, h⟩ := testCut_range arithmeticConst_pos cut_pos
  have hp := ((bound_floorDeg hA 29 arithmeticConst_pos).div
    (by norm_num : (0 : ℝ) < 2)).div (by norm_num : (0 : ℝ) < 2)
  have hg : densityGap * ((24 + 8 * 29 : ℕ) : ℝ) < 1 / 10 := by
    unfold densityGap; norm_num
  filter_upwards [hp.absorb hg] with N hN
  intro δ hδ hδ' hlo
  have hh := hN (δ / 8) (cutoff δ)
    (h _ 0 (by positivity) (by linarith) le_rfl (by linarith)) (by linarith)
  simpa only [neg_div, degree] using hh

end
end Chowla.Lift
