/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.PowDeduce
public import LeanPool.FPPFluctuations.Lattice.PowWidth.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.PowShrink.DualPower
import LeanPool.FPPFluctuations.Lattice.PowShrink.Power
import LeanPool.FPPFluctuations.Lattice.PowWidth.Regularity
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Tactic.Linarith

/-! The power tangent bound and dual regularity from exponential decay of the derivative widths. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

private theorem pow_shrink_rpow_le_twice {r α β : ℝ} (hr : 0 ≤ r) (hr₂ : r ≤ 2)
    (hβ : 0 < β) (hβα : β ≤ α) (hα : α ≤ 1) : r ^ α ≤ 2 * r ^ β := by
  rcases hr.eq_or_lt with rfl | hr₀
  · rw [Real.zero_rpow (hβ.trans_le hβα).ne', Real.zero_rpow hβ.ne', mul_zero]
  · by_cases hr₁ : r ≤ 1
    · exact (Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ hβα).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hr _) (by norm_num))
    · have h₁ : 1 ≤ r := le_of_lt (lt_of_not_ge hr₁)
      calc
        r ^ α ≤ r := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h₁ hα
        _ ≤ 2 := hr₂
        _ ≤ _ := le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow h₁ hβ.le)

/-- power.tex, lines 745–753. An exponential width bound gives the shape estimates. -/
theorem pow_shape_of_width_of_inputs
    (h_isC1HolderOnCircle_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
            ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → IsC1HolderOnCircle μ (1 / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hwidth : ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ᶠ l : ℝ in atTop, ∀ t : Set.Icc (-1 : ℝ) 1, powWidth μ t l ≤ C * Real.exp (-α * l)) :
    ∃ p c α C : ℝ, 2 ≤ p ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      (∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, |u| ≤ 1 →
        c * |u| ^ p ≤ slopeCost μ (t + u) - slopeCost μ t - deriv (slopeCost μ) t * u) ∧
      IsC1HolderOnCircle μ α ∧
      (∀ z : Pt 1, z ≠ 0 → DifferentiableAt ℝ (powDualCost μ) z) ∧
      (∀ z z' : Pt 1, ‖z‖ = 1 → ‖z'‖ = 1 →
        ‖fderiv ℝ (powDualCost μ) z - fderiv ℝ (powDualCost μ) z'‖ ≤ C * ‖z - z'‖ ^ α) := by
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    convert h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4) (by norm_num)
      (by norm_num) using 1
    norm_num
  have hS := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨C, α, hC, hα, hα₁, hw⟩ := hwidth
  obtain ⟨hd, _⟩ := pow_slopeCost_deriv_holder μ hC1
  obtain ⟨p, c, hp, hc, htan⟩ :=
    pow_shrink_tangent_power μ hd (pow_slopeCost_deriv_strictMono μ hS hd) hC hα hα₁ hw
  obtain ⟨A, hA, hinv⟩ := pow_shrink_circle_power μ hS hC1
    (timeConstant_swap F P hP μ hμ) (timeConstant_refl F P hP μ hμ) hC hα hw
  obtain ⟨hddual, K, hK, hdual⟩ := pow_shrink_dual_holder μ hS hC1.1 hA hinv
  let β := min α (1 / 4)
  have hβ : 0 < β := lt_min hα (by norm_num)
  have hβα : β ≤ α := min_le_left ..
  have hβ' : β ≤ 1 / 4 := min_le_right ..
  have hβreg : IsC1HolderOnCircle μ β := by
    convert h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 2 - β)
      (by linarith only [hβ']) (by linarith only [hβ]) using 1
    ring
  refine ⟨p, c, β, 2 * K, hp, hc, hβ, hβα.trans hα₁, by positivity, htan, hβreg, hddual, ?_⟩
  intro z z' hz hz'
  have hzdist : ‖z - z'‖ ≤ 2 := by simpa only [hz, hz', one_add_one_eq_two] using norm_sub_le z z'
  exact (hdual z z' hz hz').trans (by
    rw [mul_comm 2 K, mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_shrink_rpow_le_twice (norm_nonneg _) hzdist hβ hβα hα₁)
      hK.le)

end FPPLattice
