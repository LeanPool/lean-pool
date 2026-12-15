/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PlanarCrossingAux

/-!
# Planar separation

Source: Part V, Section 4.1 ("Planar separation gives an intersection."), the step of the proof of
Lemma 4.1 that two road portions crossing a rectangle in the two transverse senses meet. Generic and
deterministic (no FPP carrier). A path from the left face to the right face of a rectangle, kept in
its horizontal
extent `[y₀, y₁]`, meets a path from the bottom face to the top face, kept in its vertical extent
`[x₀, x₁]` (the
two-dimensional Poincare-Miranda theorem applied to `(a, b) ↦ α a - β b`; Mathlib has no
Brouwer-type theorem).
Proof: for `h = 1/j` take nets `p_k = α (a₀ + k (a₁ - a₀)/K)`,
`q_l = β (b₀ + l (b₁ - b₀)/L)` with steps at most `h` (uniform continuity on the compact intervals),
apply `planarCrossing_net`
(`planarCrossing_net`, which uses `hexBoard`) to get `k_j, l_j` with `‖α a_j - β b_j‖ ≤ 4h`, extract
a convergent subsequence of
`(a_j, b_j)` in the compact set `[a₀, a₁] × [b₀, b₁]` and pass to the limit by continuity. Uses:
`planarCrossing_net`.
Used by `commonPoint_exists` and `wallCrossing`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement

/-- Two continuous paths crossing a rectangle in transverse senses intersect (Part V, Section 4.1).
-/
theorem planarCrossing (α β : ℝ → ℝ × ℝ) (a₀ a₁ b₀ b₁ x₀ x₁ y₀ y₁ : ℝ)
    (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hα : ContinuousOn α (Icc a₀ a₁)) (hβ : ContinuousOn β (Icc b₀ b₁))
    (hα₀ : (α a₀).1 ≤ x₀) (hα₁ : x₁ ≤ (α a₁).1)
    (hαy : ∀ a ∈ Icc a₀ a₁, (α a).2 ∈ Icc y₀ y₁)
    (hβ₀ : (β b₀).2 ≤ y₀) (hβ₁ : y₁ ≤ (β b₁).2)
    (hβx : ∀ b ∈ Icc b₀ b₁, (β b).1 ∈ Icc x₀ x₁) :
    ∃ a ∈ Icc a₀ a₁, ∃ b ∈ Icc b₀ b₁, α a = β b := by
  exact PlanarCrossingAux.planarCrossing_aux α β a₀ a₁ b₀ b₁ x₀ x₁ y₀ y₁ ha hb hα hβ hα₀ hα₁ hαy
    hβ₀ hβ₁ hβx

end AhlbergHoffman.Strict.Improvement
