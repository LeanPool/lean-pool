/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Decide.Match
public import Mathlib.Order.Prod.Lex.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.ArrayIdentity

/-! Array identities with finiteness required only at the tested window heights. -/

public section

namespace FPPCurvature

open Set

/-- Attainment supplies finite real array values on the window, where the cross comparison
implies the two exact shifts. -/
theorem splice_ereal_arraysMatchOn (W : Set ℤ)
    (a a₂ b b₂ : ℤ → EReal)
    (ha : ∀ x ∈ W, a x = ((a x).toReal : EReal))
    (ha₂ : ∀ x ∈ W, a₂ x = ((a₂ x).toReal : EReal))
    (hb : ∀ x ∈ W, b x = ((b x).toReal : EReal))
    (hb₂ : ∀ x ∈ W, b₂ x = ((b₂ x).toReal : EReal))
    (h : ∀ x ∈ W, ∀ y ∈ W,
      toLex ((b y).toReal + (a x).toReal, (b₂ y).toReal + (a₂ x).toReal) ≤
        toLex ((b x).toReal + (a y).toReal, (b₂ x).toReal + (a₂ y).toReal)) :
    ArraysMatchOn W a b ∧ ArraysMatchOn W a₂ b₂ := by
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := splice_arraysMatchOn_of_cross_le W
    (fun x => (a x).toReal) (fun x => (a₂ x).toReal)
    (fun x => (b x).toReal) (fun x => (b₂ x).toReal) h
  refine ⟨⟨c, fun x hx => ?_⟩, ⟨d, fun x hx => ?_⟩⟩
  · exact (hb x hx).trans ((hc x hx).trans (congrArg (· + (c : EReal)) (ha x hx).symm))
  · exact (hb₂ x hx).trans ((hd x hx).trans (congrArg (· + (d : EReal)) (ha₂ x hx).symm))

end FPPCurvature
