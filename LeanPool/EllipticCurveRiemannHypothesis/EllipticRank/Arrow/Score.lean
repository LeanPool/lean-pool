/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Arrow.Stencil
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Arrow.Screen
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Arrow.Refrain
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Ore

/-! # Environment, tables and marks of a score -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow

variable (z : Performance)

open HX

/-- The housing environment `P.dial.toEnv`. -/
@[internal] def env : ★(Housing.Env) := ℙᵖ(P.dial.toEnv)
/-- The stencil stocks `P.stock` over the environment. -/
@[internal] def stock : Housing.Stencil.Stocks z.env := ℙᵖ(P.stock)

/-- The type of tables `Housing.Stencil.Tables z.env z.stock`. -/
@[internal, implicit_reducible] def Table := Housing.Stencil.Tables z.env z.stock
/-- The type of scalars `Housing.Stencil.Scalars z.env z.stock`. -/
@[internal, implicit_reducible] def Scalar := Housing.Stencil.Scalars z.env z.stock

/-- The validity predicate on tables `Housing.Stencil.Valid z.env z.stock a`. -/
@[internal, implicit_reducible] def Valid (a : z.Table) := Housing.Stencil.Valid z.env z.stock a
/-- The admissibility predicate on scalars `Housing.Stencil.Admits z.env z.stock a`. -/
@[internal, implicit_reducible] def Admits (a : z.Scalar) := Housing.Stencil.Admits z.env z.stock a

/-- The predicate `Housing.Stencil.ReadyAt z.env z.stock tol a` that the table `a` is ready up to
the tolerance `tol`. -/
@[internal, implicit_reducible] def Ready (tol : ℝˢ) (a : z.Table) :=
  Housing.Stencil.ReadyAt z.env z.stock tol a

theorem ready_valid {tol a} (h : z.Ready tol a) : z.Valid a := by
  standardize with h; exact h.gate

/-- The object `P.U` of index values. -/
@[internal] def U : NSA.Obj.{0} := ℙᵖ(P.U)
/-- The object `P.script.Mark` of marks. -/
@[internal] def Mark : NSA.Obj.{0} := ℙᵖ(P.script.Mark)

/-- The full mark `.mask none`. -/
@[internal] def full : z.Mark := ℙᵖ(.mask none)
/-- The mark `.mask (some u)` for `u : z.U`. -/
@[internal] def mask (u : z.U) : z.Mark := ℙᵖ(.mask (some u))
/-- The mark `.gate a` of the table `a`. -/
@[internal] def gate (a : z.Table) : z.Mark := ℙᵖ(.gate a)

/-- The rate `P.frame.rate (.key (.mark x))` of the mark `x`. -/
@[internal] def rate (x : z.Mark) : ℝˢ := ℙᵖ(P.frame.rate (.key (.mark x)))
/-- The cost `P.frame.cost (.key (.mark x))` of the mark `x`. -/
@[internal] def cost (x : z.Mark) : ℝˢ := ℙᵖ(P.frame.cost (.key (.mark x)))

theorem rate_gate (a) : z.rate (z.gate a) = z.volume := by
  pstd; exact P.cast.quality.gate_rate _

theorem cost_gate (a) : z.cost (z.gate a) = 0 := by pstd; exact P.cast.quality.gate_cost _

theorem rate_full : z.rate z.full = z.volume+z.volume := by
  pstd
  exact P.cast.quality.fresh_rate.trans (Shape.vol_prod ..)

theorem cost_full : z.cost z.full = 0 := by pstd; exact P.cast.quality.fresh_cost

/-- The proposition `P.script.Limit P.shard (P.script.item u) b`. -/
@[internal] def Limit (u : z.U) (b : ℝˢ) :=
  ℙᵖ(P.script.Limit P.shard (P.script.item u) b)

/-- Eligible to use the preservation lemma for all keys. -/
def Sharp (u : z.U) :=
  ∃ b, z.Limit u b ∧ b ≤ₐ[z.G.v] z.rate (z.mask u)

variable [z.Airy]

attribute [local implicit_reducible] FQ.Input.pairShape

/-- The arrow on the pad wire given by the slot multiplication `P.stage.slotMul P.shard s`. -/
@[internal] def slot (s : z.Scalar) : z.input.sig.Arr z.padWire z.padWire :=
  ℙᵖ(P.stage.slotMul P.shard s)

/-- The pair wire `z.input.pair z.padWire z.padWire`. -/
abbrev pairWire := z.input.pair z.padWire z.padWire

/-- Single mark primitive. -/
@[internal] def note (x : z.Mark) : z.input.Ore z.pairWire :=
  ℙᵖ(P.script.note P.shard x)

theorem fine_note (x) : z.input.Fine (z.note x) := by
  have : z.input.countOre (z.note x) = 1 := by
    pstd; simp [Script.note,Bundle.single,SlotList.ofFamily,SlotList.single,SlotList.size]
  trop

theorem norm_note (x) : z.input.normOre (z.note x) = z.rate x := by
  pstd; simp [FQ.Frame.normOre,Bundle.single,SlotList.total,SlotList.ofFamily,SlotList.single]

theorem fee_note (x) : z.input.feeOre (z.note x) = z.cost x := by
  pstd; simp [FQ.Frame.feeOre,Bundle.single,SlotList.total,SlotList.ofFamily,SlotList.single]

end OAI.NumberTheory.EllipticRank.Casting.Performance
