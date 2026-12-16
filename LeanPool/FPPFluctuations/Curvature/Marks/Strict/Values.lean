/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options

/-! Assigning charged option minima to the strict labels of their decision cuts. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The selected class, with label one assigned to class `A`. -/
noncomputable def strictLabelClass (p : Prop) : Cls := by
  classical
  exact if p then .A else .B

/-- The selected displacement, with label one displaced. -/
noncomputable def strictLabelBit (p : Prop) : Bool := by
  classical
  exact if p then true else false

/-- The lag charged to a class. -/
def strictCharge (b : ℝ) (J : Cls) : ℝ :=
  match J with
  | .A => 0
  | .B => b

theorem strict_labelShift_eq_boolShift {μ : PtNorm 1} {t : ℝ} {L d i : ℕ}
    {pr : LayerProblem} {ω : Config 1} {b : ℝ} {y : ℤ} :
    labelShift μ t L d pr ω i b y =
      boolShift d (strictLabelBit (LabelOne μ t L pr ω i b y)) := by
  classical
  by_cases h : LabelOne μ t L pr ω i b y <;>
    simp only [labelShift, strictLabelBit, boolShift, h, ite_true, ite_false, Bool.false_eq_true]

theorem strict_classMin_eq_charge {μ : PtNorm 1} {t : ℝ} {L i : ℕ} {pr : LayerProblem}
    {ω : Config 1} {b : ℝ} {y : ℤ} (hi : 1 ≤ i) :
    classMin μ t L pr ω i b y =
      arrival μ t L pr (strictLabelClass (LabelOne μ t L pr ω i b y)) ω i y +
        (strictCharge b (strictLabelClass (LabelOne μ t L pr ω i b y)) : EReal) := by
  classical
  have hn : i ≠ 0 := by omega
  by_cases h : arrival μ t L pr .A ω i y < arrival μ t L pr .B ω i y + (b : EReal)
  · have hl : LabelOne μ t L pr ω i b y := Or.inr ⟨hn, h⟩
    simp only [classMin, strictLabelClass, hl, ite_true, strictCharge, EReal.coe_zero, add_zero,
      min_eq_left h.le]
  · have hl : ¬LabelOne μ t L pr ω i b y := fun h' => h ((h'.resolve_left fun h₀ => hn h₀.1).2)
    simp only [classMin, strictLabelClass, hl, ite_false, strictCharge, min_eq_right (le_of_not_gt
      h)]

theorem strict_classMin_le_charge {μ : PtNorm 1} {t : ℝ} {L i : ℕ} {pr : LayerProblem}
    {ω : Config 1} {b : ℝ} {y : ℤ} (J : Cls) :
    classMin μ t L pr ω i b y ≤ arrival μ t L pr J ω i y + (strictCharge b J : EReal) := by
  cases J with
  | A => simpa only [classMin, strictCharge, EReal.coe_zero, add_zero] using
      (min_le_left (arrival μ t L pr .A ω i y) (arrival μ t L pr .B ω i y + (b : EReal)))
  | B => exact min_le_right ..

/-- The minus value minimizes charged options with class and displacement selected at the entrance.
-/
theorem strict_vMinus_eq_iInf (μ : PtNorm 1) (t : ℝ) (L d n : ℕ)
    (pr : LayerProblem) (ω : RSample) (i : ℕ) (b : ℝ) (hi : 1 ≤ i) :
    vMinus μ t L d n pr ω i b =
      ⨅ y : ℤ, ⨅ w : ℤ,
        optionMin μ t L d pr (strictLabelClass (LabelOne μ t L pr (primaryField ω) i b y))
          (primaryField ω) (auxField ω) i
          ⟨some (truncCut n (cutoff μ t L pr (primaryField ω) i b)), strictLabelBit
            (LabelOne μ t L pr (primaryField ω) i b y), false⟩ y w +
          (strictCharge b (strictLabelClass (LabelOne μ t L pr (primaryField ω) i b y)) : EReal) :=
            by
  rw [vMinus]
  refine iInf_congr fun y => iInf_congr fun w => ?_
  rw [strict_classMin_eq_charge hi, strict_labelShift_eq_boolShift]
  simp only [optionMin, OptionKind.field, lagModField, boolShift, Bool.false_eq_true,
    ite_false, sub_zero]
  ac_rfl

end FPPCurvature
