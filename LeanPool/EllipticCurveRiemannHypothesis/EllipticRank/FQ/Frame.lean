/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Contract
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oracle.Defs

/-! # Admissible bands and qualified tests -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth

namespace Gems

open OAI.NumberTheory.RankCircuits.Flow

/-- A band is admitted by `book` if it is exact or a probe whose label satisfies `book`. -/
def Admits {P : Ports} (book : P.Label → Prop) : Band P → Prop
  | .exact _ => True
  | .probe e => book e

/-- The test `t` is qualified: every band in it is admitted by `book`. -/
def Qualified {P : Ports} {Ω : Type} (book : P.Label → Prop) (t : Test P Ω) :=
  ∀ r ∈ t, Admits book r.band

end Gems

namespace FQ

/-- Which probe labels may be used. -/
abbrev Book (K : Clock) := (v : K.V) → (K.hot v).Label → Prop

/-- The admissibility predicate at a mode: trivial for `none` and `book v` for `some v`. -/
abbrev admits {K : Clock} (book : Book K) : (v : Option K.V) → (K.ports v).Label → Prop
  | none => fun _ => True
  | some v => book v

/-- We will need every kind of ticket, except some of the joint law tickets. -/
def Requested {P : Inv.Palette} (book : Book P.K) : P.Ticket → Prop
  | .add j => ∀ i, Qualified (admits book j.v) (j.list.slot i).t
  | _ => True

/-- A compilation for the oracle. -/
structure Reader (P : Inv.Palette) (E : P.Extra) (book : Book P.K) where
  /-- The table of the palette `P` assigned to each oracle world. -/
  table : Oracle.World → P.Table
  /-- The real fee on tokens assigned to each oracle world. -/
  fee : Oracle.World → P.C.Tok → ℝ
  blanket (w) : Inv.Palette.Blanket (table w)
  cap (w) : Inv.Palette.Cap (fee w)
  honors (t : P.Ticket) (q : Requested book t) :
    ∃ x : Oracle.Ticket, ∀ w : Oracle.World, w.card ≤ P.s.M → x ∈ w →
      Inv.Palette.Holds E (table w) (fee w) t

namespace Reader

variable {P : Inv.Palette} {E : P.Extra} {b : Book P.K} (r : Reader P E b)

/-- Quote on token catalog (arbitrary queries). -/
def quote (u : Query P.C.tokens.Sym P.K) : Oracle.Reader :=
  fun w => r.table w u

/-- Fee reader on tokens. -/
def spend (t : P.C.Tok) : Oracle.Reader :=
  fun w => r.fee w t

/-- Quote on primitives. -/
def fresh (u : Query P.C.Sym P.K) : Oracle.Reader :=
  r.quote (P.C.offer.query u)

/-- Primitive query cost reader. -/
def ask (v) (d : Block P.C.Sym (P.K.ports v)) : Oracle.Reader :=
  r.fresh ⟨d.c, v, d.s, d.t⟩

end Reader

/-- Including the raw depth of reduction and the grouping of places. -/
structure Frame extends Inv.Palette where
  /-- The extra data of the underlying palette. -/
  extra : toPalette.Extra
  key_small : Countable C.Key
  /-- The book over `K` used by the frame. -/
  book : Book K
  /-- The reader of the palette and `extra`, relative to `book`. -/
  reader : Reader toPalette extra book
  /-- The nonnegative raw depth of reduction. -/
  depth : ℝ
  depth_nn : 0 ≤ depth
  depth_le : depth ≤ s.B
  /-- The type of labels of the frame. -/
  Label : Type
  /-- The finite set of labels in use. -/
  labels : Finset Label
  /-- The finite set of places in `K.V` grouped under each label, of total weight one. -/
  group : Label → Finset K.V
  grouped (p) (hp : p ∈ labels) : (∑ v ∈ group p, K.wt v) = 1
  disjoint (p q) (hp : p ∈ labels) (hq : q ∈ labels) (h : p ≠ q) :
    Disjoint (group p) (group q)

end FQ
end OAI.NumberTheory.EllipticRank
