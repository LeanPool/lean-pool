/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Action
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Mesh
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Delivery
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Solver

/-! # Delivery of requests -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

/-- For each menu: band, compile, apply veto and XTR, get delivery. -/
theorem delivers (pt : Plate.Theorem) (xt : Solver) (r : p.toRequest.Setup)
    (t : Template m.C) : d.Delivery t := by
  obtain ⟨b⟩ := d.band
  obtain ⟨k⟩ := pt b.plate
  let w : b.Port := ⟨k⟩
  exact w.delivery (xt (w.noPort r) w.equipped) t

end Menu
end Job
end OAI.NumberTheory.EllipticRank.Flux
