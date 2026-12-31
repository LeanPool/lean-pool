/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
public import LeanPool.FPPFluctuations.Lattice.PowDeduce
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.PowShrink.DualPower
import LeanPool.FPPFluctuations.Lattice.PowShrink.Power
import LeanPool.FPPFluctuations.Lattice.PowWidth.Regularity
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Power curvature and dual regularity

The exponential planar derivative-window estimate gives the power tangent bound
and circle regularity in pl:1631–1637 by the argument of pl:1796–1804.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem shape_derivWindow_subset_Icc (μ : PtNorm 1)
    (hm : StrictMono (deriv (slopeCost μ))) :
    ∀ᶠ l : ℝ in atTop, ∀ t : Icc (-1 : ℝ) 1,
      derivWindow μ (deriv (slopeCost μ) t) l ⊆ Icc (-2 : ℝ) 2 := by
  let g := deriv (slopeCost μ)
  have hlo : 0 < g (-1) - g (-2) := sub_pos.mpr (hm (by norm_num))
  have hhi : 0 < g 2 - g 1 := sub_pos.mpr (hm (by norm_num))
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (gt_mem_nhds (lt_min hlo hhi))] with l hl t s hs
  change |g s - g t| ≤ Real.exp (-l) at hs
  have hlowGap := hl.trans_le (min_le_left (g (-1) - g (-2)) (g 2 - g 1))
  have huppGap := hl.trans_le (min_le_right (g (-1) - g (-2)) (g 2 - g 1))
  constructor
  · by_contra! h
    have h₁ := hm.monotone t.property.1
    have h₂ := hm h
    have h₃ := (neg_le_abs (g s - g t)).trans hs
    linarith only [h₁, h₂, h₃, hlowGap]
  · by_contra! h
    have h₁ := hm.monotone t.property.2
    have h₂ := hm h
    have h₃ := (le_abs_self (g s - g t)).trans hs
    linarith only [h₁, h₂, h₃, huppGap]

private theorem shape_powWidth_eq_windowWidth (μ : PtNorm 1)
    (hm : StrictMono (deriv (slopeCost μ))) :
    ∀ᶠ l : ℝ in atTop, ∀ t : Icc (-1 : ℝ) 1,
      powWidth μ t l = windowWidth μ (deriv (slopeCost μ) t) l := by
  filter_upwards [shape_derivWindow_subset_Icc μ hm] with l hl t
  have hwin : powDerivativeWindow μ t l = derivWindow μ (deriv (slopeCost μ) t) l :=
    Subset.antisymm (fun _ hs => hs.2) (fun _ hs => ⟨hl t hs, hs⟩)
  rw [powWidth, windowWidth, hwin]

/-- `f:shape` / `f:power` (pl:1631–1637), conditional on the published inputs. -/
theorem slopeCost_power_of_useful_of_inputs
    (h_contactBound_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (a : ℝ) (_ha : 0 < a),
        ContactBound P μ a)
    (h_windowWidth_final_of_contactBound :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (_h200 : ContactBound P μ 200),
        ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ α ≤ 1 ∧ ∀ᶠ l : ℝ in atTop, ∀ s₀ : ℝ, |s₀| ≤ 1 →
          windowWidth μ (deriv (slopeCost μ) s₀) l ≤ C * Real.exp (-α * l))
    (h_strictConvex_timeConstant_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε) (_hε' : ε < 1 / 2),
        (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
        IsC1HolderOnCircle μ (1 / 2 - ε) ∧
        (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ Pw c α C : ℝ, 2 ≤ Pw ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      Differentiable ℝ (slopeCost μ) ∧
      (∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, |u| ≤ 1 →
        c * |u| ^ Pw ≤ slopeCost μ (t + u) - slopeCost μ t - deriv (slopeCost μ) t * u) ∧
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1} ∧
      IsC1HolderOnCircle μ α ∧
      (∀ z : Pt 1, z ≠ 0 → DifferentiableAt ℝ (powDualCost μ) z) ∧
      (∀ z z' : Pt 1, ‖z‖ = 1 → ‖z'‖ = 1 →
        ‖fderiv ℝ (powDualCost μ) z - fderiv ℝ (powDualCost μ) z'‖ ≤ C * ‖z - z'‖ ^ α) := by
  have hS := h_strictConvex_timeConstant_of_useful F hU P hP μ hμ
  have h200 := h_contactBound_of_useful F hU P hP μ hμ 200 (by norm_num)
  obtain ⟨C, α, hC, hα, hα₁, hw⟩ :=
    h_windowWidth_final_of_contactBound F hU P hP μ hμ h200
  obtain ⟨_, hC1, hd, _⟩ :=
    h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ (1 / 4)
      (by norm_num) (by norm_num)
  norm_num at hC1
  have hm := pow_slopeCost_deriv_strictMono μ hS hd
  let β := min α (1 / 4)
  have hβ : 0 < β := lt_min hα (by norm_num)
  have hβα : β ≤ α := min_le_left _ _
  have hβ₁ := hβα.trans hα₁
  have hwidth : ∀ᶠ l : ℝ in atTop, ∀ t : Icc (-1 : ℝ) 1,
      powWidth μ t l ≤ C * Real.exp (-β * l) := by
    filter_upwards [hw, shape_powWidth_eq_windowWidth μ hm, eventually_ge_atTop (0 : ℝ)]
      with l hl heq hl₀ t
    rw [heq t]
    exact (hl t (abs_le.mpr t.property)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hβα) hl₀)) hC.le)
  obtain ⟨Pw, c, hPw, hc, htan⟩ := pow_shrink_tangent_power μ hd hm hC hβ hβ₁ hwidth
  obtain ⟨A, hA, hinv⟩ := pow_shrink_circle_power μ hS hC1
    (timeConstant_swap F P hP μ hμ) (timeConstant_refl F P hP μ hμ) hC hβ hwidth
  obtain ⟨hddual, K, hK, hdual⟩ := pow_shrink_dual_holder μ hS hC1.1 hA hinv
  have hβquarter : β ≤ 1 / 4 := min_le_right _ _
  have hβreg := (h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ (1 / 2 - β)
    (by linarith only [hβquarter]) (by linarith only [hβ])).2.1
  rw [sub_sub_cancel] at hβreg
  exact ⟨Pw, c, β, K, hPw, hc, hβ, hβ₁, hK, hd, htan, hS, hβreg, hddual, hdual⟩

end FPPCurvature
