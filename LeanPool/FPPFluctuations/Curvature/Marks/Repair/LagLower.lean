/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Continuation
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Linarith

/-! Lower bounds on both displaced lag values by dropping the label constraints. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem repair_cutoff_discrete {μ : PtNorm 1} {t : ℝ} {L i : ℕ} {pr : LayerProblem}
    {ω : Config 1} {b : ℝ} :
    cutoff μ t L pr ω i b = ⊤ ∨ cutoff μ t L pr ω i b = ⊥ ∨
      ∃ y : ℤ, cutoff μ t L pr ω i b = ((y : ℝ) : EReal) := by
  by_cases hi : i = 0
  · exact Or.inr (Or.inr ⟨initCutoff pr, by simp only [cutoff, hi, ite_true]⟩)
  rw [cutoff, ite_eq_right hi]
  let p := LabelOne μ t L pr ω i b
  let S := {z : EReal | ∃ y : ℤ, p y ∧ z = ((y : ℝ) : EReal)}
  change sSup S = ⊤ ∨ sSup S = ⊥ ∨ ∃ y : ℤ, sSup S = ((y : ℝ) : EReal)
  by_cases ht : sSup S = ⊤
  · exact Or.inl ht
  by_cases hn : ∃ y, p y
  · have hb : ∃ z : ℤ, ∀ y, p y → y ≤ z := by
      obtain ⟨z, hz⟩ := exists_int_ge (sSup S).toReal
      refine ⟨z, fun y hy => ?_⟩
      have hh := (le_sSup (s := S) (a := ((y : ℝ) : EReal)) ⟨y, hy, rfl⟩).trans
        (EReal.le_coe_toReal ht)
      exact_mod_cast (EReal.coe_le_coe_iff.mp hh).trans hz
    obtain ⟨z, hz, hzmax⟩ := Int.exists_greatest_of_bdd hb hn
    refine Or.inr (Or.inr ⟨z, le_antisymm ?_ (le_sSup ⟨z, hz, rfl⟩)⟩)
    exact sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact_mod_cast (hzmax y hy))
  · exact Or.inr (Or.inl (le_bot_iff.mp (sSup_le fun z ⟨y, hy, _⟩ => (hn ⟨y, hy⟩).elim)))

theorem repair_lagKind_admissible (μ : PtNorm 1) (t : ℝ) (L n : ℕ) (pr : LayerProblem)
    (ω : Config 1) (i : ℕ) (b : ℝ) (e : Bool) :
    (⟨some (truncCut n (cutoff μ t L pr ω i b)), e, false⟩ : OptionKind).IsExtAdmissible n := by
  refine Or.inr ⟨_, rfl, rfl, ?_⟩
  unfold truncCut
  split
  · exact Or.inl rfl
  split
  · exact Or.inr (Or.inl rfl)
  rename_i hhi hlo
  rcases repair_cutoff_discrete (μ := μ) (t := t) (L := L) (pr := pr) (ω := ω) (i := i) (b :=
    b) with
    hh | hh | ⟨y, hh⟩
  · exact Or.inl hh
  · exact Or.inr (Or.inl hh)
  · refine Or.inr (Or.inr ⟨y, abs_le.mpr ⟨?_, ?_⟩, hh⟩)
    · rw [hh] at hlo
      exact EReal.coe_le_coe_iff.mp (le_of_not_gt hlo)
    · rw [hh] at hhi
      exact EReal.coe_le_coe_iff.mp (le_of_not_gt hhi)

private theorem repair_labelShift_bool (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (ω : Config 1) (i : ℕ) (b : ℝ) (y : ℤ) :
    ∃ e : Bool, labelShift μ t L d pr ω i b y = boolShift d e := by
  unfold labelShift
  split
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

private theorem repair_lag_min_le_add (M : Cls → ℝ) (b E : ℝ)
    (a c k h : EReal)
    (ha : ((M .A - E : ℝ) : EReal) ≤ a + k + h)
    (hb : ((M .B - E : ℝ) : EReal) ≤ c + k + h) :
    ((min (M .A) (M .B + b) - E : ℝ) : EReal) ≤ min a (c + (b : EReal)) + k + h := by
  rcases le_total a (c + (b : EReal)) with hab | hba
  · rw [min_eq_left hab]
    exact (EReal.coe_le_coe_iff.mpr (sub_le_sub_right (min_le_left _ _) _)).trans ha
  · rw [min_eq_right hba]
    have h := add_le_add_left hb (b : EReal)
    have h₀ : min (M .A) (M .B + b) - E ≤ M .B - E + b := by
      have := sub_le_sub_right (min_le_right (M .A) (M .B + b)) E
      linarith
    refine (EReal.coe_le_coe_iff.mpr h₀).trans ?_
    simpa only [EReal.coe_add, add_assoc, add_comm, add_left_comm] using h

/-- On the option-minimum event, both lag values are bounded below uniformly in the lag. -/
theorem repair_lag_values_lower {μ : PtNorm 1} {t : ℝ} {L d n : ℕ} {pr : LayerProblem}
    {ω : RSample} {i : ℕ} (b E : ℝ) (M : Cls → ℝ)
    (hH : ∀ w : ℤ, continuation μ t L pr (primaryField ω) (i + 1) w ≠ ⊤)
    (hmin : ∀ J κ, κ.IsExtAdmissible n →
      ((M J - E : ℝ) : EReal) ≤
        ⨅ (y : ℤ) (w : ℤ), optionMin μ t L d pr J (primaryField ω) (auxField ω) i κ y w) :
    ((min (M .A) (M .B + b) - E : ℝ) : EReal) ≤ vPlus μ t L d pr ω i b ∧
    ((min (M .A) (M .B + b) - E : ℝ) : EReal) ≤ vMinus μ t L d n pr ω i b := by
  constructor
  · unfold vPlus dispMin
    apply le_iInf
    intro w
    obtain ⟨e, he⟩ := repair_labelShift_bool μ t L d pr (primaryField ω) (i + 1) b w
    rw [he]
    let κ : OptionKind := ⟨none, false, e⟩
    have hk : κ.IsExtAdmissible n := Or.inl ⟨rfl, rfl⟩
    have hh (J : Cls) : ((M J - E : ℝ) : EReal) ≤
        arrival μ t L pr J (primaryField ω) (i + 1) w +
          continuation μ t L pr (primaryField ω) (i + 1) (w - boolShift d e) := by
      rw [arrival, tel_iInf_add _ _ (fun h => (hH _ h).elim)]
      apply le_iInf
      intro y
      have hl := (hmin J κ hk).trans ((iInf_le _ y).trans (iInf_le _ w))
      simpa only [optionMin, κ, OptionKind.field, boolShift, Bool.false_eq_true, ite_false,
        sub_zero]
        using hl
    simpa only [classMin, add_zero] using repair_lag_min_le_add M b E
      (arrival μ t L pr .A (primaryField ω) (i + 1) w)
      (arrival μ t L pr .B (primaryField ω) (i + 1) w) 0
      (continuation μ t L pr (primaryField ω) (i + 1) (w - boolShift d e))
      (by simpa only [add_zero] using hh .A) (by simpa only [add_zero] using hh .B)
  · unfold vMinus
    apply le_iInf₂
    intro y w
    obtain ⟨e, he⟩ := repair_labelShift_bool μ t L d pr (primaryField ω) i b y
    rw [he]
    let κ : OptionKind := ⟨some (truncCut n (cutoff μ t L pr (primaryField ω) i b)), e, false⟩
    have hk : κ.IsExtAdmissible n := repair_lagKind_admissible μ t L n pr (primaryField ω) i b e
    have hh (J : Cls) : ((M J - E : ℝ) : EReal) ≤ arrival μ t L pr J (primaryField ω) i y +
        layerKernel μ t L i (lagModField μ t L d n pr ω i b) (y - boolShift d e) w +
          continuation μ t L pr (primaryField ω) (i + 1) w := by
      have hl := (hmin J κ hk).trans ((iInf_le _ y).trans (iInf_le _ w))
      simpa only [optionMin, κ, OptionKind.field, lagModField, boolShift, Bool.false_eq_true,
        ite_false, sub_zero] using hl
    exact repair_lag_min_le_add M b E _ _ _ _ (hh .A) (hh .B)

end FPPCurvature
