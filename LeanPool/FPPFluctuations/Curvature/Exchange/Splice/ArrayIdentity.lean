/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Decide.Match
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-! The two real shifts obtained from the lexicographic splice inequality (pl:4885–4894). -/

public section

namespace FPPCurvature

open Set

/-- Swap the two window heights in the splice inequality to obtain constant differences in both
coordinates. This also covers an empty window. -/
theorem splice_arraysMatchOn_of_cross_le (W : Set ℤ)
    (a a₂ b b₂ : ℤ → ℝ)
    (h : ∀ x ∈ W, ∀ y ∈ W,
      toLex (b y + a x, b₂ y + a₂ x) ≤ toLex (b x + a y, b₂ x + a₂ y)) :
    ArraysMatchOn W (fun x => (a x : EReal)) (fun x => (b x : EReal)) ∧
      ArraysMatchOn W (fun x => (a₂ x : EReal)) (fun x => (b₂ x : EReal)) := by
  by_cases hn : W.Nonempty
  · obtain ⟨x, hx⟩ := hn
    have hc (y : ℤ) (hy : y ∈ W) :
        (b y + a x, b₂ y + a₂ x) = (b x + a y, b₂ x + a₂ y) :=
      congrArg ofLex (le_antisymm (h x hx y hy) (h y hy x hx))
    refine ⟨⟨b x - a x, ?_⟩, ⟨b₂ x - a₂ x, ?_⟩⟩
    · intro y hy
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
      linarith only [congrArg Prod.fst (hc y hy)]
    · intro y hy
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
      linarith only [congrArg Prod.snd (hc y hy)]
  · exact ⟨⟨0, fun y hy => (hn ⟨y, hy⟩).elim⟩, ⟨0, fun y hy => (hn ⟨y, hy⟩).elim⟩⟩

end FPPCurvature
