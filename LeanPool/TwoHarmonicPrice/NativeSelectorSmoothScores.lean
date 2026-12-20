/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorCircle
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Real smooth periodic scores with positive strict-win regions and null tie sets. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal Topology ContDiff

namespace C201.AppendixB.Selector.Patches

instance selectorHaar_isHaar : selectorHaar.IsAddHaarMeasure := by
  unfold selectorHaar
  infer_instance

/-- The real part of the circle coordinate on the unit complex circle. -/
def height (s : SelectorCircle) :=
  (AddCircle.toCircle s : ℂ).re

theorem height_coe (x : ℝ) : height (x : SelectorCircle) = Real.cos (2 * Real.pi * x) := by
  simp [height, AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_re]

theorem height_fiber (s t : SelectorCircle) (h : height s = height t) : s = t ∨ s = -t := by
  have norm (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, sq] using Circle.normSq_coe z
  have hi : (AddCircle.toCircle s : ℂ).im ^ 2 = (AddCircle.toCircle t : ℂ).im ^ 2 := by
    unfold height at h
    have e := norm (AddCircle.toCircle s)
    rw [h] at e
    exact add_left_cancel (e.trans (norm (AddCircle.toCircle t)).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with e | e
  · exact .inl (AddCircle.injective_toCircle one_ne_zero (Circle.ext (Complex.ext h e)))
  · right
    apply AddCircle.injective_toCircle one_ne_zero
    apply Circle.ext
    rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
    exact Complex.ext h e

theorem height_null (x : ℝ) : ∀ᵐ s ∂selectorHaar, height s ≠ x := by
  by_cases hx : ∃ t, height t = x
  · obtain ⟨t, rfl⟩ := hx
    have hn (s : SelectorCircle) : ∀ᵐ u ∂selectorHaar, u ≠ s := by simp [ae_iff]
    filter_upwards [hn t, hn (-t)] with s h₁ h₂
    exact fun e => (height_fiber s t e).elim h₁ h₂
  exact ae_of_all _ fun s h => hx ⟨s, h⟩

variable {ι : Type*} [Fintype ι]

/-- The cell’s enumerated index divided by one more than the number of cells. -/
def center (i : ι) : ℝ :=
  ((Fintype.equivFin ι i).val : ℝ) / ((Fintype.card ι : ℝ) + 1)

theorem center_injective : Injective (@center ι _) := by
  intro i j h
  have he := (div_left_inj₀ (by positivity : (Fintype.card ι : ℝ) + 1 ≠ 0)).mp h
  apply (Fintype.equivFin ι).injective
  apply Fin.ext
  exact_mod_cast he

theorem center_exists (i : ι) : ∃ s, height s = center i := by
  have h : (center i) ≤ 1 := by
    have lt : ((Fintype.equivFin ι i).val : ℝ) < Fintype.card ι := by
      exact_mod_cast (Fintype.equivFin ι i).isLt
    unfold center
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have lo : 0 ≤ center i := by unfold center; positivity
  refine ⟨((Real.arccos (center i) / (2 * Real.pi) : ℝ) : SelectorCircle), ?_⟩
  rw [height_coe, mul_div_cancel₀ _ (by positivity), Real.cos_arccos (by linarith) h]

/-- The squared distance from the selector height to the cell’s center. -/
def score (i : ι) (s : SelectorCircle) : ℝ :=
  (height s - center i) ^ 2

theorem score_continuous (i : ι) : Continuous (score i) := by
  unfold score height
  fun_prop

theorem score_smooth (i : ι) : ContDiff ℝ ∞ (fun x : ℝ => score i (x : SelectorCircle)) := by
  simp only [score, height_coe]
  fun_prop

theorem scores_distinct : ∀ᵐ s ∂selectorHaar, Injective (fun i : ι => score i s) := by
  have h (i j : ι) := height_null ((center i + center j) / 2)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with s hs
  intro i j he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e | e
  · exact center_injective (sub_right_inj.mp e)
  · exact (hs i j (by linarith)).elim

theorem strict_winner (i : ι) : ∃ s, ∀ j, j ≠ i → score i s < score j s := by
  obtain ⟨s, h⟩ := center_exists i
  refine ⟨s, fun j hj => ?_⟩
  rw [score, score, h, sub_self, zero_pow (by decide)]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr (center_injective.ne hj.symm))

end C201.AppendixB.Selector.Patches
