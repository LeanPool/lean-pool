/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Segments

/-! The endpoints of the central piece are fixed by the row boxes. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set

/-- The two indices defining the option's central piece depend only on the walks and boxes.
Two decompositions may differ in their curve labels without affecting the height conclusion. -/
theorem hit_row_decomposition_core_indices_unique (μ : PtNorm 1) (t r : ℝ) (L d : ℕ)
    (o : Site) (S : Fin 4 → ℝ) (Hs εv : ℝ) (box : Fin 4 → Set (Vertex 1))
    (y₁ x₁ y₂ x₂ : Cls → ℝ) (y₃ z₃ y₄ z₄ : ℝ) (ω : Config 1)
    {m i : ℕ} {κ : OptionKind} (W : OptionWalk L d m i κ) {l l' : Fin 2}
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ a₀' b₀' a₁' b₁' a₂' b₂' a₃' b₃' : ℕ}
    (h : IsRowDecomposition μ t r L d o S Hs εv box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω
      W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃)
    (h' : IsRowDecomposition μ t r L d o S Hs εv box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω
      W l' a₀' b₀' a₁' b₁' a₂' b₂' a₃' b₃') :
    b₁ = b₁' ∧ a₂ = a₂' := by
  obtain ⟨_, _, _, hLeft, hRight, _⟩ := h
  obtain ⟨_, _, _, hLeft', hRight', _⟩ := h'
  obtain ⟨hab, _, _, _, _, hLast, _, hPost, _⟩ := hLeft
  obtain ⟨hab', _, _, _, _, hLast', _, hPost', _⟩ := hLeft'
  obtain ⟨_, _, _, _, hFirst, _, hPre, _⟩ := hRight
  obtain ⟨_, _, _, _, hFirst', _, hPre', _⟩ := hRight'
  exact ⟨hit_visit_end_unique W.pre (Nat.zero_lt_of_lt hab) (Nat.zero_lt_of_lt hab')
    hLast hPost hLast' hPost', hit_visit_start_unique W.post hFirst hPre hFirst' hPre'⟩

end FPPCurvature
