/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! Transfer the option's index-wise height bound to the support of a core walk. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The suffix after the first inner row is entirely in the central height range. -/
theorem restore_drop_support_height {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) (i : ℕ)
    (hi : i ≤ p.length) (Y : Vertex 1 → ℝ) (M : ℝ)
    (h : ∀ j : ℕ, i ≤ j → j ≤ p.length → |Y (p.getVert j)| ≤ M) :
    ∀ v ∈ (p.drop i).support, |Y v| ≤ M := by
  intro v hv
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  rw [Walk.drop_getVert]
  rw [Walk.drop_length] at hj
  exact h (i + j) (by omega) (by omega)

/-- The prefix up to the second inner row is entirely in the central height range. -/
theorem restore_take_support_height {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) (i : ℕ)
    (Y : Vertex 1 → ℝ) (M : ℝ) (h : ∀ j : ℕ, j ≤ i → |Y (p.getVert j)| ≤ M) :
    ∀ v ∈ (p.take i).support, |Y v| ≤ M := by
  intro v hv
  obtain ⟨j, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  rw [Walk.take_getVert]
  exact h _ (min_le_left ..)

/-- Replacing the three corrected pieces and the hole adds only their correction costs and
the cost of discarding the two trims and three old hole pieces. -/
theorem restore_trimmed_cost (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x₀ x₁ x₂ x₃ x₄ x₅ y₀ y₁ y₂ y₃ y₄ y₅ : Vertex 1}
    (trimL : (latticeGraph 1).Walk x₀ x₁) (first : (latticeGraph 1).Walk x₁ x₂)
    (keepL : (latticeGraph 1).Walk x₂ x₃) (holeL : (latticeGraph 1).Walk x₃ x₄)
    (mid : (latticeGraph 1).Walk x₅ y₀)
    (holeR : (latticeGraph 1).Walk y₁ y₂) (adjust : (latticeGraph 1).Walk y₂ y₃)
    (keepR : (latticeGraph 1).Walk y₃ y₄) (last : (latticeGraph 1).Walk y₄ y₅)
    {z : Vertex 1} (trimR : (latticeGraph 1).Walk y₅ z)
    (E : ℝ)
    (hTL : -E ≤ kernelCost μ t ω trimL) (hHL : -E ≤ kernelCost μ t ω holeL)
    (hM : -E ≤ kernelCost μ t ω mid) (hHR : -E ≤ kernelCost μ t ω holeR)
    (hTR : -E ≤ kernelCost μ t ω trimR) :
    kernelCost μ t ω first + kernelCost μ t ω keepL + kernelCost μ t ω adjust +
      kernelCost μ t ω keepR + kernelCost μ t ω last ≤
      kernelCost μ t ω (trimL.append (first.append (keepL.append holeL))) + kernelCost μ t ω mid +
      kernelCost μ t ω (holeR.append (adjust.append (keepR.append (last.append trimR)))) + 5 * E :=
      by
  simp only [sep_kernelCost_append]
  linarith only [hTL, hHL, hM, hHR, hTR]

end FPPCurvature
