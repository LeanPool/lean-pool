/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: fair boat. Prune geometry moved to Basin -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Engine.Paints
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Pruning painted endomorphisms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

open HX Params

namespace Boat

variable {z : Boat} [Fair z] {p : HPrime} {X : z.Stage} {K L : z.soil p}

lemma Paints.prunes {g : X.obj ⟶ₕ X.obj} {f}
    (h : Paints X X g K (z.prune (z.placeFlag f)))
    (s : Fits X K L) (U : X.Sub) :
    g.image U ≤ U := by
  rw [g.image_le]
  rintro o _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,t⟩ := z.color_prune s.hp (U.hi.trans s.master) hx f
  rw [g.mem_preimage, show g (X.view x (U.hi hx)) = X.view y (U.hi hy) from
    (h.iff s _ _).mpr (Tint.mono t s.low), HX.Obj.Sub.view_mem]
  exact hy

end Boat
end OAI.NumberTheory.RankCircuits.Square
