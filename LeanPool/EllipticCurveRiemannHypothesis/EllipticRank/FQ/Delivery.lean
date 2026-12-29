/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Plant
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Chute
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.Compiler

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth

/-- Full output. -/
structure Yield (z : Input) extends Plant z where
  compiler : Low.Pairing C H (@red) (@ht)
  budget : compiler.cold.A = z.A

/-- Factory, with compatibility across precisions. -/
structure Delivery where
  gives (z) : Yield z
  chute {z} (r : Zoom z) : Chute r (gives z).toMill (gives r.high).toMill
