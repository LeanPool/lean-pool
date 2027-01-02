/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Request
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Template
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Goal

/-! # Targets -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

namespace Request
open Housing ScaleSeq

variable {m : Mill z} (a : Request m)

/-- Housing data: veto and action with compatibility and approximate activation. -/
structure Setup where
  /-- The environment of the housing data. -/
  e : ★(Env)
  /-- The stock in dimension `e.d`. -/
  S : ★(Stock e.d)
  /-- The real tolerance parameter used for the veto and gate readiness. -/
  tolInv : ℝˢ
  veto : Geo.Veto tolInv e S
  /-- The action of the environment and stock on the object `a.V`. -/
  action : Action e S a.V
  good_scalar : ∀ s : ★(S.Scalar), ★(Scalar S s) → a.Good (action.scalar s)
  good_gate : ∀ g : ★(S.Table), ★(Gate S g) → a.Good (action.gate g)
  activate : ∀ g : ★(S.Table), ★(Gate S g) → ★(Ready e S tolInv⁻¹ g) →
    activateScale.Tiny (action.gate g).ker.dim.val
  /-- Doubling map on the stock has no kernel. -/
  double : (Hom.id a.V + Hom.id a.V).Injective

variable [Regime z]

/-- Sector of the total with low price increments in all tests simultaneously;
endpoints and lifted signals synchronized, penalty low relative to sector width.
This is the output type for MIX and all of Flux. -/
def Answer (t : Template m.C) : Prop :=
  ∃ (s : a.total.Sector) (u : t.N → s.obj.Sub),
    a.Sync s.lo ∧ a.Sync s.hi ∧
    (∀ j, a.price j s.hi - a.price j s.lo ≤
       10 * a.target j * s.obj.dim) ∧
    1 ≤ s.obj.dim ∧
    Legal u ∧
    (∀ i, a.Sync (s.up (t.emit u i))) ∧
    t.penalty u ≤ s.obj.dim / 100

end Request

/-- Flux target: PP prediction; simultaneously low price increments on an interval supporting
a good approximation to an XTR output (`Template`, `Answer`). -/
def Theorem : Prop :=
  (∀ {z : FQ.Input} (m : Mill z) (r : Pool z), r.Prediction m) ∧
  ∀ {z : FQ.Input} [Regime z] {m : Mill z} (r : Pool z)
    (a : Request m), a.Valid r → a.Setup → ∀ t : Template m.C, a.Answer t

end OAI.NumberTheory.EllipticRank.Flux
