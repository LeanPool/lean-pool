/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.CalibratedAcquisition

/-! Appendix E: Actual Interval Word Patch. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Set A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane

/-- The set of physical distances from the first lift to the deck orbit of the second lift. -/
noncomputable def nativeCalibratedArrivals (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) : Set ℝ :=
  Set.range (fun g : Γ => dist u (g • v))

theorem original_intervals_supply_actual_translated_word_patch
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v' : ℍ) {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 < D)
    (hBand :
      (nativeCalibratedArrivals Λ u' v' ∩ Icc 0 (171 * D) ⊆ nativeCalibratedArrivals Γ u v) ∨
      ∃ a : ℝ, 0 ≤ a ∧
        nativeCalibratedArrivals Λ u' v' ∩ Icc a (a + 344 * D) ⊆ nativeCalibratedArrivals Γ u v) :
    ∃ s t : Λ, ∀ g ∈ wordBall (alphabet Λ (s • v') D) 85,
      ∃ b : Γ, dist u' ((g * t) • (s • v')) = dist u (b • v) := by
  obtain ⟨s, hS⟩ := actual_calibrated_depth85_acquisition Λ hD h0.le u' v'
  obtain ⟨_, _, _, hPrefix, hLate⟩ := hS
  have hOriginal (g t : Λ) : dist u' ((g * t) • (s • v')) ∈ nativeCalibratedArrivals Λ u' v' := by
    exact ⟨g * t * s, by simp only [mul_smul]⟩
  rcases hBand with hEarly | ⟨a, ha, hLater⟩
  · refine ⟨s, 1, ?_⟩
    intro g hg
    have hBound : dist u' ((g * (1 : Λ)) • (s • v')) ∈ Icc 0 (171 * D) := by
      simpa only [mul_one] using hPrefix g hg
    obtain ⟨b, hb⟩ := hEarly ⟨hOriginal g 1, hBound⟩
    exact ⟨b, hb.symm⟩
  · obtain ⟨t, ht⟩ := hLate a ha
    refine ⟨s, t, ?_⟩
    intro g hg
    have hBound : dist u' ((g * t) • (s • v')) ∈ Icc a (a + 344 * D) := by
      simpa only [mul_smul] using ht g hg
    obtain ⟨b, hb⟩ := hLater ⟨hOriginal g t, hBound⟩
    exact ⟨b, hb.symm⟩

end C179Cover
