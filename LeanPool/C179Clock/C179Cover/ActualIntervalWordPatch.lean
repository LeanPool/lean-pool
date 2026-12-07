/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.UnmarkedTrain
public import LeanPool.C179Clock.C179Cover.CalibratedAcquisition

/-! Appendix E: Actual Interval Word Patch. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Set A62U5.Deck C179Cover.CalibratedAcquisition
open C179Ax.UnmarkedTrain (marks)
open scoped MatrixGroups UpperHalfPlane

/-- The exact physical windows eligible for the Appendix E word patches. -/
def GeometryWindow (D : ℝ) (I : Set ℝ) : Prop :=
  I = Icc 0 (171 * D) ∨ ∃ a : ℝ, 0 ≤ a ∧ I = Icc a (a + 344 * D)

theorem original_intervals_supply_actual_translated_word_patch
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v' : ℍ) {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 < D)
    {I : Set ℝ} (hI : GeometryWindow D I) (hSubset : marks Λ u' v' ∩ I ⊆ marks Γ u v) :
    ∃ s t : Λ, ∀ g ∈ wordBall (alphabet Λ (s • v') D) 85,
      ∃ b : Γ, dist u' ((g * t) • (s • v')) = dist u (b • v) := by
  obtain ⟨s, hS⟩ := actual_calibrated_depth85_acquisition Λ hD h0.le u' v'
  obtain ⟨_, _, _, hPrefix, hLate⟩ := hS
  have hOriginal (g t : Λ) : dist u' ((g * t) • (s • v')) ∈ marks Λ u' v' := by
    exact ⟨g * t * s, by simp only [mul_smul]⟩
  rcases hI with rfl | ⟨a, ha, rfl⟩
  · refine ⟨s, 1, ?_⟩
    intro g hg
    obtain ⟨b, hb⟩ := hSubset ⟨hOriginal g 1, by simpa only [mul_one] using hPrefix g hg⟩
    exact ⟨b, hb.symm⟩
  · obtain ⟨t, ht⟩ := hLate a ha
    refine ⟨s, t, ?_⟩
    intro g hg
    obtain ⟨b, hb⟩ := hSubset ⟨hOriginal g t, by simpa only [mul_smul] using ht g hg⟩
    exact ⟨b, hb.symm⟩

end C179Cover
