/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Predict
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Answer
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Delivers

/-! # Reduction theorem -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

theorem reduction (pt : Plate.Theorem) (xt : Solver) : Theorem := by
  refine ⟨prediction,?_⟩
  intro z _ m r a ok setup t
  let p : Job m := ⟨a,r,ok,setup.double⟩
  exact Job.Mix.answer (p := p) (fun d => d.delivers pt xt setup t)

end OAI.NumberTheory.EllipticRank.Flux
