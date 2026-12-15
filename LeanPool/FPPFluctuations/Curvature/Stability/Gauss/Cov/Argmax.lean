/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Cov.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! Optimality and monotonicity of the largest maximizer. -/

public section

open Set

namespace FPPCurvature

private theorem finite_argmax (s : Finset ℝ) (φ : ℝ → ℝ) :
    {y | y ∈ s ∧ ∀ y' ∈ s, φ y' ≤ φ y}.Finite :=
  s.finite_toSet.subset fun _ h => h.1

theorem largestArgmax_mem (s : Finset ℝ) (hs : s.Nonempty) (φ : ℝ → ℝ) :
    largestArgmax s φ ∈ s ∧ ∀ y' ∈ s, φ y' ≤ φ (largestArgmax s φ) := by
  obtain ⟨y, hy, hmax⟩ := s.exists_max_image φ hs
  have hn : {z | z ∈ s ∧ ∀ z' ∈ s, φ z' ≤ φ z}.Nonempty := ⟨y, hy, hmax⟩
  exact hn.csSup_mem (finite_argmax s φ)

private theorem le_largestArgmax (s : Finset ℝ) (φ : ℝ → ℝ) {y : ℝ}
    (hy : y ∈ s) (hmax : ∀ y' ∈ s, φ y' ≤ φ y) : y ≤ largestArgmax s φ :=
  le_csSup (finite_argmax s φ).bddAbove ⟨hy, hmax⟩

theorem largestArgmax_mono (s : Finset ℝ) (hs : s.Nonempty) (φ a : ℝ → ℝ) (ha : MonotoneOn a s)
    {g g' : ℝ} (hgg' : g ≤ g') :
    largestArgmax s (fun y => φ y + g * a y) ≤ largestArgmax s (fun y => φ y + g' * a y) := by
  rcases hgg'.eq_or_lt with rfl | hlt
  · exact le_rfl
  let y := largestArgmax s (fun y => φ y + g * a y)
  let y' := largestArgmax s (fun y => φ y + g' * a y)
  change y ≤ y'
  by_contra! h
  obtain ⟨hy, hmax⟩ := largestArgmax_mem s hs (fun y => φ y + g * a y)
  obtain ⟨hy', hmax'⟩ := largestArgmax_mem s hs (fun y => φ y + g' * a y)
  have h₁ : φ y' + g * a y' ≤ φ y + g * a y := hmax y' hy'
  have h₂ : φ y + g' * a y ≤ φ y' + g' * a y' := hmax' y hy
  have heq : a y' = a y := by
    apply (ha hy' hy h.le).antisymm
    by_contra! hlt'
    have hpos := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hlt')
    linarith only [h₁, h₂, show 0 < (g' - g) * (a y - a y') from hpos]
  rw [heq] at h₁ h₂
  have hφ : φ y = φ y' := by linarith only [h₁, h₂]
  apply h.not_ge
  apply le_largestArgmax s (fun z => φ z + g' * a z) hy
  intro z hz
  rw [hφ, ← heq]
  exact hmax' z hz

end FPPCurvature
