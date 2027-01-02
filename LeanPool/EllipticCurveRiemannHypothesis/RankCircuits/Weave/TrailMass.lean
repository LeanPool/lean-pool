/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Weave.Trailing
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Weave.Sisters

/-! # Masses given by trails -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth

namespace Slot.RadMass
open Trailing

variable {s : Slot} {g G : Scale} {D : Slot → G.R → G.R}

/-- Additivity via integration (cost = primitive at zero). -/
theorem of_trails {F : Slot → G.R}
    (h : ∀ v, v.RadSub s → Trails g (F v) (D v))
    (m : ∀ t : G.R, g.Mod t → s.RadMass g (fun v => D v t))
    (lf : Legal F := by legal) : s.RadMass g F where
  legal := lf
  sisters sub p :=
    ((h _ (p.left.then_sub sub)).add (h _ (p.right.then_sub sub))).aeq
      (h _ sub) (fun t n _ => (m t n).sisters sub p)

theorem of_trail {F : Slot → G.R → G.R}
    (h : ∀ v, v.RadSub s → Trail g (F v) (D v))
    (m : ∀ t : G.R, g.Mod t → s.RadMass g (fun v => D v t))
    {b : G.R} (mb : g.Mod b)
    (lf : Legal (fun v => F v b) := by legal) : s.RadMass g (fun v => F v b) where
  legal := lf
  sisters sub p :=
    ((h _ (p.left.then_sub sub)).add (h _ (p.right.then_sub sub))).aeq
      (h _ sub) _ mb (fun t n _ => (m t n).sisters sub p)

end Slot.RadMass
end OAI.NumberTheory.RankCircuits.Square
