/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Input
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Output

/-! # Solvers -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux
open OAI.NumberTheory.RankCircuits NSA HX XTR

/-- Black box to XTR: `NoPort` on a normalized stone, equipped with a lift
  to a recipient, yields output for that recipient. -/
def Solver : Prop :=
  ∀ {G H : Scale} {κ : Sig G} {κ' : Sig H} {C : HX G κ} {E : HX H κ'}
    {O : C.Obj} {P : Recipient E}, NoPort O → Equipped O P → Output P

end OAI.NumberTheory.EllipticRank.Flux
