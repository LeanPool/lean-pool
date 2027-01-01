/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Plots

/-! # Spaces of maps preserving plots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
variable {g : Scale} {A : Arena g}

universe u v

attribute [rich_side] Pt.d_nonneg Pt.norm_nonneg Pt.owe_nonneg Pt.tail_nonneg

/-- The space of the club of functions on the fibres of `dom` that preserve plots into the club `t`
via `f`. -/
def gates {α : Type u} {β : Type v} (dom : α → A.Obj) (t : Club β)
    (f : ∀ a, (dom a).Pt → β) : Space :=
  (Club.guard (X := fun a => (dom a).Pt)
    (A.ptClub.map (fun p => ⟨_,p.2⟩)) (t.map (fun p => f _ p.2))).space

end OAI.NumberTheory.RankCircuits.Arena
