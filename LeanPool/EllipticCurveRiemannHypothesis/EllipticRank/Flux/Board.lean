/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Fold

/-! # Board costs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

variable {m : Mill z} {α : Type*} {X : m.C.Obj}

/-- Single-noise cost. -/
def costOne (N U : X.Sub) :=
  charge m U + m.lip * U.travel N

@[legal] theorem legal_costOne : Legal (@costOne z m) := by unfold costOne; legal

/-- Cost quote restricted to cuts of a given layout. -/
structure Solo (a : Mold m α) (N : a.carrier.Sub) (v : z.G.R) : Prop where
  upper (x) : v ≤ costOne N (a.cut x) + m.δ * charge m (a.cut x)
  lower : ∃ x, costOne N (a.cut x) ≤ v

/-- Legal quotation on layout-restricted cuts for noise with PP recipe. -/
def Board (r : Pool z) (a : Mold m α) :=
  ∀ {T : NSA.Obj.{0}} {N : T → a.carrier.Sub} (d : ∀ t, Shade r (N t)),
    Legal N → Legal d → ∃ v : T → z.G.R, Legal v ∧ ∀ t, Solo a (N t) (v t)

end OAI.NumberTheory.EllipticRank.Flux
