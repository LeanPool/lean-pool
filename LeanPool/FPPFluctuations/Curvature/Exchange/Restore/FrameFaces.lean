/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Cuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.FrameGaps
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.RowLayers
import Mathlib.Tactic.Ring

/-! The two row segments adjacent to the core give the exact layer bounds at its trimming faces. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- All prefix darts through the inner incoming row end before the negative half-radius cut.
All suffix darts from the inner outgoing row start at the positive half-radius cut or later. -/
theorem restore_frame_outer_core_faces {L d m : ℕ} (hL : 1 ≤ L) {o : Site} {r : ℝ} {s : ℕ}
    (hr : r = 2 * s * L)
    (μ : PtNorm 1) (t : ℝ) (S : Fin 4 → ℝ) (Hs εv : ℝ)
    (box : Fin 4 → Set (Vertex 1)) (y₁ x₁ y₂ x₂ : Cls → ℝ) (y₃ z₃ y₄ z₄ : ℝ)
    (ω : Config 1) {κ : OptionKind} (W : OptionWalk L d m o.1 κ) (l : Fin 2)
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hrows : IsRowDecomposition μ t r L d o S Hs εv box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω
      W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃) :
    IsLayeredWalk L 0 (scaledCut L r o (-1 / 2)) (W.pre.take b₁) ∧
    IsLayeredWalk L (scaledCut L r o (1 / 2)) m (W.post.drop a₂) := by
  obtain ⟨hl, hu⟩ := restore_frame_row_layers hL o s hr
  have h₁ := hrows.2.2.2.1
  have h₂ := hrows.2.2.2.2.1
  have hp := restore_take_through_row W.pre W.pre_layered h₁.1 h₁.2.1 h₁.2.2.1
  have hq := restore_drop_from_row W.post W.post_layered h₂.1 h₂.2.1 h₂.2.2.1
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hcut₁ : scaledCut L r o (-1 / 2) = (o.1 : ℤ) + (-(s : ℤ)) := by
    apply restore_scaledCut_eq_of_mul hL₀
    rw [hr, Int.cast_neg, Int.cast_natCast]
    ring
  have hcut₂ : scaledCut L r o (1 / 2) = (o.1 : ℤ) + s := by
    apply restore_scaledCut_eq_of_mul hL₀
    rw [hr, Int.cast_natCast]
    ring
  constructor
  · rw [hcut₁, hu] at *
    simpa using hp
  · rw [hcut₂, hl] at *
    simpa using hq

end FPPCurvature
