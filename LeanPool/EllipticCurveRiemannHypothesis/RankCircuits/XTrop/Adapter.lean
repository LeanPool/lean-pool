/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.XTrop.Grid
public import LeanPool.EllipticCurveModularity.RankCircuits.Cash.ParseLemmas
public meta import LeanPool.EllipticCurveModularity.RankCircuits.Trop.Builder

/-! Lifting comparisons along a Cash embedding. -/
namespace OAI.NumberTheory.RankCircuits.Tropic.X

@[expose] public section
namespace Map

universe u v

variable (k : Kit.{u}) (X : Type v) (e : Cash.Embedding X k.K)

/-- The relation `≤` for the order given by `e`. -/
abbrev le : X → X → Prop := letI := e.order; (· ≤ ·)
/-- The relation `<` for the order given by `e`. -/
abbrev lt : X → X → Prop := letI := e.order; (· < ·)
/-- The relation `≥` for the order given by `e`. -/
abbrev ge : X → X → Prop := letI := e.order; (· ≥ ·)
/-- The relation `>` for the order given by `e`. -/
abbrev gt : X → X → Prop := letI := e.order; (· > ·)

variable (x y : X)

theorem eq : (x = y) ↔ e.send x - e.send y = 0 :=
  letI := e.order
  (sub_eq_zero.trans e.mono.injective.eq_iff).symm

theorem weak : le k X e x y ↔ e.send x - e.send y ≤ 0 :=
  letI := e.order
  (sub_nonpos.trans e.mono.le_iff_le).symm

theorem strict : lt k X e y x ↔ ¬ e.send x - e.send y ≤ 0 :=
  letI := e.order
  not_le.symm.trans (not_congr (weak k X e x y))

theorem gap (hd : e.discrete = true) : Gap k (e.send x - e.send y) := by
  let := e.order
  constructor
  · intro h
    exact le_sub_iff_add_le'.mpr (e.gap hd y x (e.mono.lt_iff_lt.mp (sub_pos.mp h)))
  · intro h
    rw [le_neg,neg_sub]
    exact le_sub_iff_add_le'.mpr (e.gap hd x y (e.mono.lt_iff_lt.mp (sub_neg.mp h)))

end Map
end

public meta section
open Lean Meta

/-- Metadata of an embedding: universe level, source type, embedding term, `send` map and whether it
is discrete. -/
structure Adapter where
  /-- The universe level of the embedding. -/
  u : Level
  /-- The expression for the source type of the embedding. -/
  src : Expr
  /-- The expression for the embedding term. -/
  emb : Expr
  /-- The expression for the `send` map of the embedding. -/
  send : Expr
  /-- The flag indicating whether the embedding is discrete. -/
  discrete : Bool

/-- Applies the constant `n` to the field kit, source type and embedding of the adapter. -/
def Adapter.ap (f : FieldCtx) (a : Adapter) (n : Name) : Expr :=
  mkApp3 (mkConst n [f.u,a.u]) f.kit a.src a.emb

-- As in Cash.Parse.adapter.
/-- Tries to synthesize a `Cash.Embedding` of `X` into the field and returns it as an `Adapter`. -/
def adapter? (f : FieldCtx) (X : Expr) : MetaM (Option Adapter) := do
  let some u ← getDecLevel? X | return none
  let type := mkApp4 (mkConst ``Cash.Embedding [f.u,u]) X f.type
    (f.kit.getArg! 1) (f.kit.getArg! 2)
  let .some e ← trySynthInstance type | return none
  let term ← withTransparency .all <| whnf e
  unless term.isAppOfArity ``Cash.Embedding.mk 9 do return none
  let disc ← whnf (term.getArg! 7)
  return some ⟨u,X,e,term.getArg! 5,disc.isConstOf ``Bool.true⟩

end
end OAI.NumberTheory.RankCircuits.Tropic.X
