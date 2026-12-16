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
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Probability.IdentDistrib
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.Fields

/-!
# Symmetries of the reduced strip minimum

Translation acts on the entire field of terminal costs. Central reflection
reverses the traversal direction and preserves the forward displacement.
-/

public section

open MeasureTheory ProbabilityTheory CurvatureVariance
open scoped NNReal ENNReal

namespace FPPLattice

private theorem regStripCost_eq_sub_charge (μ : PtNorm 1) (t b : ℝ)
    (a a' x y : ℤ) (ω : Config 1) :
    regStripCost μ t b a a' x y ω =
      (stripTime (min a a') (max a a') ω (vtx a x) (vtx a' y) : EReal) -
        (regForwardCharge μ t b a a' x y : EReal) := by
  by_cases h : a ≤ a'
  · simp only [regStripCost, regForwardCharge, ite_eq_left h]
  · simp only [regStripCost, regForwardCharge, ite_eq_right h]

/-- An inaccessible terminal vertex retains infinite cost after subtraction. -/
theorem regStripCost_eq_top_of_stripTime_eq_top (μ : PtNorm 1) (t b : ℝ)
    (a a' x y : ℤ) (ω : Config 1)
    (h : stripTime (min a a') (max a a') ω (vtx a x) (vtx a' y) = ⊤) :
    regStripCost μ t b a a' x y ω = ⊤ := by
  rw [regStripCost_eq_sub_charge, h]
  simp [sub_eq_add_neg, ← EReal.coe_neg]

private theorem reg_vtx_add_vertical (a x h : ℤ) : vtx a (x + h) = vtx a x + vtx 0 h := by
  apply Prod.ext
  · exact (add_zero a).symm
  · funext i
    fin_cases i
    rfl

private theorem reg_vtx_neg (a x : ℤ) : vtx (-a) (-x) = -vtx a x := rfl

private theorem regForwardCharge_add_vertical (μ : PtNorm 1) (t b : ℝ)
    (a a' x y h : ℤ) :
    regForwardCharge μ t b a a' (x + h) (y + h) = regForwardCharge μ t b a a' x y := by
  by_cases ha : a ≤ a'
  · simp only [regForwardCharge, ite_eq_left ha, regLinear_vtx, Int.cast_add]
    ring
  · simp only [regForwardCharge, ite_eq_right ha, regLinear_vtx, Int.cast_add]
    ring

private theorem regForwardCharge_neg (μ : PtNorm 1) (t b : ℝ)
    {a a' : ℤ} (ha : a ≠ a') (x y : ℤ) :
    regForwardCharge μ t b (-a) (-a') (-x) (-y) = regForwardCharge μ t b a a' x y := by
  rcases lt_or_gt_of_ne ha with h | h
  · have hn : ¬ -a ≤ -a' := by omega
    simp only [regForwardCharge, ite_eq_left h.le, ite_eq_right hn, regLinear_vtx, Int.cast_neg]
    ring
  · have hn : -a ≤ -a' := by omega
    simp only [regForwardCharge, ite_eq_right (not_le_of_gt h), ite_eq_left hn, regLinear_vtx,
      Int.cast_neg]
    ring

private noncomputable def regFlatFromField (μ : PtNorm 1) (t b : ℝ)
    (a a' x : ℤ) (G : Vertex 1 × Vertex 1 → ℝ≥0∞) : EReal :=
  ⨅ y : ℤ, (G (vtx a x, vtx a' y) : EReal) - (regForwardCharge μ t b a a' x y : EReal)

private theorem regFlatFromField_measurable (μ : PtNorm 1) (t b : ℝ) (a a' x : ℤ) :
    Measurable (regFlatFromField μ t b a a' x) :=
  Measurable.iInf fun y => (measurable_pi_apply (vtx a x, vtx a' y)).coe_ereal_ennreal.add_const _

private theorem regFlatFromField_eq (μ : PtNorm 1) (t b : ℝ) (a a' x : ℤ) (ω : Config 1) :
    regFlatFromField μ t b a a' x
      (fun uv => stripTime (min a a') (max a a') ω uv.1 uv.2) = regFlat μ t b a a' x ω := by
  simp only [regFlatFromField, regFlat, regStripCost_eq_sub_charge]

/-- Vertically shifting the starting site preserves the law of the reduced minimum. -/
theorem identDistrib_regFlat_add_vertical (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b : ℝ) (a a' x h : ℤ) :
    IdentDistrib (regFlat μ t b a a' (x + h)) (regFlat μ t b a a' x) P P := by
  have H := (identDistrib_stripTime_add F P hP (min a a') (max a a') (vtx 0 h)).comp
    (regFlatFromField_measurable μ t b a a' x)
  have he (ω : Config 1) :
      regFlatFromField μ t b a a' x
        (fun uv => stripTime (min a a' + (vtx 0 h).1) (max a a' + (vtx 0 h).1) ω
          (uv.1 + vtx 0 h) (uv.2 + vtx 0 h)) = regFlat μ t b a a' (x + h) ω := by
    conv_rhs => rw [regFlat, ← Equiv.iInf_comp (Equiv.addRight h)]
    have hcol : (vtx 0 h).1 = 0 := rfl
    have hadd (y : ℤ) : Equiv.addRight h y = y + h := rfl
    simp only [regFlatFromField, hadd, regStripCost_eq_sub_charge,
      regForwardCharge_add_vertical, ← reg_vtx_add_vertical, hcol, add_zero]
  simpa only [Function.comp_def, he, regFlatFromField_eq] using H

/-- Central reflection preserves the law and reverses the order of traversal. -/
theorem identDistrib_regFlat_neg (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b : ℝ) {a a' : ℤ} (ha : a ≠ a') (x : ℤ) :
    IdentDistrib (regFlat μ t b (-a) (-a') (-x)) (regFlat μ t b a a' x) P P := by
  have H := (identDistrib_stripTime_neg F P hP (min a a') (max a a')).comp
    (regFlatFromField_measurable μ t b a a' x)
  have hmin : min (-a) (-a') = -max a a' := by omega
  have hmax : max (-a) (-a') = -min a a' := by omega
  have he (ω : Config 1) :
      regFlatFromField μ t b a a' x
        (fun uv => stripTime (-max a a') (-min a a') ω (-uv.1) (-uv.2)) =
        regFlat μ t b (-a) (-a') (-x) ω := by
    conv_rhs => rw [regFlat, ← Equiv.iInf_comp (Equiv.neg ℤ)]
    simp only [regFlatFromField, Equiv.neg_apply,
      regStripCost_eq_sub_charge, regForwardCharge_neg μ t b ha, reg_vtx_neg, hmin, hmax]
  simpa only [Function.comp_def, he, regFlatFromField_eq] using H

end FPPLattice
