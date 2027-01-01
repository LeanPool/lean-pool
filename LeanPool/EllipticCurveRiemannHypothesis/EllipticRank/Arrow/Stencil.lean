/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Ready
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Action

/-! # Stencil operations on tables and scalars -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing.Stencil
open OAI.NumberTheory.RankCircuits NSA

variable (e : ★(Env))
/-- The object of stocks `Stock e.d` of the environment `e`. -/
@[internal] abbrev Stocks : NSA.Obj.{1} := ★(Stock e.d)

variable (S : ★(Stock e.d))

/-- The object of tables of the stencil `S`. -/
@[internal] abbrev Tables : NSA.Obj.{0} := ★(S.Table)
/-- The object of scalars of the stencil `S`. -/
@[internal] abbrev Scalars : NSA.Obj.{0} := ★(S.Scalar)

/-- The proposition `Gate S a` that the table `a` is valid. -/
@[internal] abbrev Valid (a : ★(S.Table)) := ★(Gate S a)
/-- The proposition `Scalar S a` that the scalar `a` is admissible. -/
@[internal] abbrev Admits (a : ★(S.Scalar)) := ★(Scalar S a)

/-- The proposition `Ready e S tol a` that the table `a` is ready up to `tol`. -/
@[internal] abbrev ReadyAt (tol : ℝˢ) (a : ★(S.Table)) := ★(Ready e S tol a)

/-- The identity scalar `S.identity`. -/
@[internal] abbrev Identity : ★(S.Scalar) := ★(S.identity)
/-- The product `S.mul a b` of the scalars `a` and `b`. -/
@[internal] abbrev Mul (a b : ★(S.Scalar)) : ★(S.Scalar) := ★(S.mul a b)
/-- The sum `a + b` of the scalars `a` and `b`. -/
@[internal] abbrev Plus (a b : ★(S.Scalar)) : ★(S.Scalar) := ★(a+b)
/-- The sum `a + b` of the tables `a` and `b`. -/
@[internal] abbrev Sum (a b : ★(S.Table)) : ★(S.Table) := ★(a+b)
/-- The table `S.post u a` obtained by postmultiplying the table `a` by `u`. -/
@[internal] abbrev Post (u : ★(S.Scalar)) (a : ★(S.Table)) : ★(S.Table) := ★(S.post u a)
/-- The table `S.pre a u` obtained by premultiplying the table `a` by `u`. -/
@[internal] abbrev Pre (a : ★(S.Table)) (u : ★(S.Scalar)) : ★(S.Table) := ★(S.pre a u)

/-- The proposition `Missing e S a` about the table `a`. -/
@[internal] abbrev Miss (a : ★(S.Table)) := ★(Missing e S a)
/-- The proposition `Square e S a b c d` that the four tables form a commuting square. -/
@[internal] abbrev Comm (a b c d : ★(S.Table)) := ★(Square e S a b c d)

end OAI.NumberTheory.EllipticRank.Housing.Stencil
