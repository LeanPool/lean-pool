/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Group.Basic

/-! # Reflection geometry used by C181's strict common-quota comparison -/
@[expose] public section
open Set
open scoped Pointwise

namespace C181Broader

/-- A bounded non-singleton real normed set can be positively homothetic to its
reflection only with scale one. Thus such a homothety is a translation. -/
theorem reflection_homothety_scale_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set E} (hbdd : Bornology.IsBounded F) (hnt : F.Nontrivial)
    {b : ℝ} (hb : 0 < b) {v : E} (h : -F = (fun x : E ↦ b • x + v) '' F) :
    b = 1 := by
  have hneg : Metric.diam (-F) = Metric.diam F := by
    rw [← image_neg_eq_neg]
    exact (isometry_neg : Isometry (fun x : E ↦ -x)).diam_image F
  have him : (fun x : E ↦ b • x + v) '' F = (fun y : E ↦ y + v) '' (b • F) := by
    rw [← image_smul, image_image]
  have ht : Isometry (fun y : E ↦ y + v) :=
    isometry_iff_dist_eq.2 fun x y ↦ dist_add_right x y v
  have he := congrArg Metric.diam h
  rw [hneg, him, ht.diam_image, diam_smul₀, Real.norm_of_nonneg hb.le] at he
  have hp := Metric.diam_pos hnt hbdd
  apply mul_right_cancel₀ hp.ne'
  rw [one_mul, ← he]

/-- Non-central symmetry, expressed as not being a translate of the negative,
rules out exactly the positive-homothety equality case for F versus −F. -/
theorem reflection_not_positive_homothetic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set E} (hbdd : Bornology.IsBounded F) (hnt : F.Nontrivial)
    (hn : ¬∃ v : E, -F = (fun x : E ↦ x + v) '' F) :
    ¬∃ (b : ℝ) (v : E), 0 < b ∧ -F = (fun x : E ↦ b • x + v) '' F := by
  rintro ⟨b, v, hb, h⟩
  have hb₁ := reflection_homothety_scale_one hbdd hnt hb h
  apply hn
  exact ⟨v, by simpa only [hb₁, one_smul] using h⟩

end C181Broader
