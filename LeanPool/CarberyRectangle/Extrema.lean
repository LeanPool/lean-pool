/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

/-! The quantities in the introduction. Null-measurability for volume means
measurability in the completion of planar Borel Lebesgue measure. -/

@[expose] public section
namespace Carbery
open Set MeasureTheory

/-- Supremum of the supported axis-parallel rectangle areas, with zero included. -/
noncomputable def maxRectangleArea (E : Set (ℝ × ℝ)) : ℝ :=
  sSup (insert 0 {a | ∃ x₁ x₂ y₁ y₂ : ℝ,
    {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ E ∧
    a = |x₁ - x₂| * |y₁ - y₂|})

/-- The infimum for sets of exactly the specified Lebesgue area. -/
noncomputable def extremalArea (α : ℝ) : ℝ :=
  sInf {A | ∃ E : Set (ℝ × ℝ), NullMeasurableSet E volume ∧
    E ⊆ Icc 0 1 ×ˢ Icc 0 1 ∧ (volume E).toReal = α ∧ A = maxRectangleArea E}

theorem maxRectangleArea_le {E : Set (ℝ × ℝ)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x₁ x₂ y₁ y₂ : ℝ, {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ E →
      |x₁ - x₂| * |y₁ - y₂| ≤ B) : maxRectangleArea E ≤ B := by
  apply csSup_le (insert_nonempty _ _)
  rintro a (rfl | ⟨x₁, x₂, y₁, y₂, hm, rfl⟩)
  · exact hB
  · exact h _ _ _ _ hm

private theorem one_bounds {E : Set (ℝ × ℝ)} (hs : E ⊆ Icc 0 1 ×ˢ Icc 0 1) :
    (1 : ℝ) ∈ upperBounds (insert 0 {a | ∃ x₁ x₂ y₁ y₂ : ℝ,
      {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ E ∧ a = |x₁ - x₂| * |y₁ - y₂|}) := by
  rintro _ (rfl | ⟨x₁, x₂, y₁, y₂, h, rfl⟩)
  · exact zero_le_one
  have h₁ := hs (h (show (x₁, y₁) ∈ _ by simp))
  have h₂ := hs (h (show (x₂, y₂) ∈ _ by simp))
  obtain ⟨⟨hx₁, hx₁'⟩, hy₁, hy₁'⟩ := h₁
  obtain ⟨⟨hx₂, hx₂'⟩, hy₂, hy₂'⟩ := h₂
  have hx : |x₁ - x₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy : |y₁ - y₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa using mul_le_mul hx hy (abs_nonneg _) zero_le_one

theorem area_le_maxRectangleArea {E : Set (ℝ × ℝ)} (hs : E ⊆ Icc 0 1 ×ˢ Icc 0 1)
    {x₁ x₂ y₁ y₂ : ℝ} (h : {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ E) :
    |x₁ - x₂| * |y₁ - y₂| ≤ maxRectangleArea E :=
  le_csSup (show BddAbove _ from ⟨1, one_bounds hs⟩) (Or.inr ⟨x₁, x₂, y₁, y₂, h, rfl⟩)

theorem maxRectangleArea_nonneg {E : Set (ℝ × ℝ)} (hs : E ⊆ Icc 0 1 ×ˢ Icc 0 1) :
    0 ≤ maxRectangleArea E := le_csSup (show BddAbove _ from ⟨1, one_bounds hs⟩) (Or.inl rfl)

theorem maxRectangleArea_le_one {E : Set (ℝ × ℝ)} (hs : E ⊆ Icc 0 1 ×ˢ Icc 0 1) :
    maxRectangleArea E ≤ 1 := csSup_le (insert_nonempty _ _) (one_bounds hs)

theorem extremalArea_le {E : Set (ℝ × ℝ)} (hm : NullMeasurableSet E volume)
    (hs : E ⊆ Icc 0 1 ×ˢ Icc 0 1) : extremalArea (volume E).toReal ≤ maxRectangleArea E := by
  unfold extremalArea
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨B, _, hb, _, rfl⟩
    exact maxRectangleArea_nonneg hb
  · exact ⟨E, hm, hs, rfl, rfl⟩

end Carbery
