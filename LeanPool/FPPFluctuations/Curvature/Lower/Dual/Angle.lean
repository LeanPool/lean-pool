/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Lattice.Dual
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import Mathlib.Tactic.Linarith

/-! A small triangle excess controls the supporting functionals of comparable displacements. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance FPPLattice

/-- The s:angle estimate (pl:1297–1301), using the s:dual bound at pl:1283–1287. -/
theorem norm_fderiv_sub_le_of_triangle_excess (μ : PtNorm 1)
    (hC1 : IsC1HolderOnCircle μ (1 / 4)) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ ∀ (r δ : ℝ) (a b : Pt 1), 0 < r → 0 < δ → δ ≤ δ₀ →
      1 ≤ δ * r → r ≤ ‖a‖ → ‖a‖ ≤ B * r → ‖b‖ ≤ B * r →
      μ.val a + μ.val b - μ.val (a + b) ≤ B * δ * r + 3 →
      a + b ≠ 0 ∧
      ‖fderiv ℝ (fun z => μ.val z) a - fderiv ℝ (fun z => μ.val z) (a + b)‖ ≤
        C * δ ^ ((1 : ℝ) / 5) := by
  obtain ⟨K, hK, hdual⟩ :=
    exists_norm_fderiv_sub_le_triangle μ (by norm_num) (by norm_num) hC1
  norm_num at hdual
  obtain ⟨lo, _, hlo, _, hbounds⟩ := CurvatureVariance.Infra.FPP.PtNorm.exists_bounds μ
  have hB₃ : 0 < B + 3 := by linarith only [hB]
  refine ⟨K * (B + 3) ^ (1 / 5 : ℝ), lo / (2 * (B + 3)),
    mul_pos hK (Real.rpow_pos_of_pos hB₃ _), by positivity, ?_⟩
  intro r δ a b hr hδ hδ₀ hdr ha _ _ hexcess
  have han : 0 < ‖a‖ := hr.trans_le ha
  have hgap : μ.val a + μ.val b - μ.val (a + b) ≤ (B + 3) * δ * r := by
    have hthree := mul_le_mul_of_nonneg_left hdr (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith only [hexcess, hthree]
  have hsmall : (B + 3) * δ ≤ lo / 2 := by
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hB₃)).mp hδ₀
    nlinarith only [hh]
  have hab : a + b ≠ 0 := by
    intro hz
    rw [hz, map_zero, sub_zero] at hgap
    have hlow := (mul_le_mul_of_nonneg_left ha hlo.le).trans (hbounds a).1
    have hup := mul_le_mul_of_nonneg_right hsmall hr.le
    nlinarith only [hgap, hlow, hup, apply_nonneg μ.val b, mul_pos hlo hr]
  refine ⟨hab, ?_⟩
  have hnonneg : 0 ≤ μ.val a + μ.val b - μ.val (a + b) :=
    sub_nonneg.mpr (map_add_le_add μ.val a b)
  have hquot : (μ.val a + μ.val b - μ.val (a + b)) / ‖a‖ ≤ (B + 3) * δ := by
    apply (div_le_iff₀ han).mpr
    exact hgap.trans (mul_le_mul_of_nonneg_left ha (mul_nonneg hB₃.le hδ.le))
  have hd := hdual a (a + b) (norm_pos_iff.mp han) hab
  rw [add_sub_cancel_left] at hd
  refine hd.trans ?_
  rw [mul_assoc, ← Real.mul_rpow hB₃.le hδ.le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hnonneg han.le) hquot (by norm_num)) hK.le

end FPPCurvature
