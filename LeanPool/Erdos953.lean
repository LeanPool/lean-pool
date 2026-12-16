/-
Copyright (c) 2026 ProofMesh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ProofMesh contributors
-/
module

public import LeanPool.Erdos953.Configuration
public import LeanPool.Erdos953.Thickening

/-!
# A square-root area lower bound for Erdős Problem 953

Source: url:https://github.com/OurGoldbachProofs/erdos-p953/tree/55193b89e8e40d000c30ceb302d329c4d84727c2
Authors: ProofMesh contributors
Status: verified
Main declarations: `Erdos953.square_root_area_lower_bound`
Tags: extremal geometry, distance avoidance, Lebesgue measure
MSC: 52C10, 05B40
-/

/-!
Lean Pool adapted this file from the upstream monolithic proof by moving lattice, scaling, and
thickening lemmas into separate modules and preserving the original endpoint here.
-/

@[expose] public noncomputable section

namespace Erdos953

/-- Obtain a rational lower-bound constant and a natural radius threshold. -/
theorem rational_area_lower_bound : (
  ∃ q : ℚ, (0 : ℚ) < q ∧ ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ r : ℝ, (R₀ : ℝ) ≤ r →
    ∃ A : Set (ℝ × ℝ), MeasurableSet A ∧
      (∀ x ∈ A, Real.sqrt (x.1 ^ 2 + x.2 ^ 2) < r) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b →
        ¬ ∃ m : ℤ, (m : ℝ) = Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)) ∧
      (q : ℝ) * Real.sqrt r ≤ (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).real A
) :=
  by
    obtain ⟨q, hq, R₀, hR₀, hpoints⟩ := robust_configuration
    refine ⟨q, hq, R₀, hR₀, fun r hr ↦ ?_⟩
    obtain ⟨δ, P, hδ, hδsmall, hball, hdist, hmass⟩ := hpoints r hr
    obtain ⟨A, hA, hrad, hint, hAvol⟩ := thicken_separated_points r δ P hδ hδsmall hball hdist
    refine ⟨A, hA, ?_, hint, hmass.trans hAvol⟩
    simpa using hrad

/-- A measurable subset of every sufficiently large disk avoids all integer distances
and has area bounded below by an absolute positive multiple of the square root of the radius. -/
theorem square_root_area_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ radiusThreshold : ℝ, 1 ≤ radiusThreshold ∧
      ∀ radius : ℝ, radiusThreshold ≤ radius →
        ∃ A : Set (ℝ × ℝ), MeasurableSet A ∧
          (∀ x ∈ A, Real.sqrt (x.1 ^ 2 + x.2 ^ 2) < radius) ∧
          (∀ a ∈ A, ∀ b ∈ A, a ≠ b →
            ¬ ∃ m : ℤ, (m : ℝ) = Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)) ∧
          c * Real.sqrt radius ≤ MeasureTheory.volume.real A := by
  obtain ⟨q, hq, threshold, hthreshold, hbound⟩ := rational_area_lower_bound
  exact ⟨(q : ℝ), by exact_mod_cast hq, (threshold : ℝ),
    by exact_mod_cast hthreshold, hbound⟩

end Erdos953
