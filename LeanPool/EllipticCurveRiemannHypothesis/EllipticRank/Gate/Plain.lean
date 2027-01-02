/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Cast

/-! # Price, cue contexts and messages of a script -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv OAI.NumberTheory.RankCircuits

/-- The type `Db` over the token symbols of the catalog of `r` and the clock of `t`. -/
abbrev Script.Price (t : Script) (r : Shard) := Db (t.cat r).tokens.Sym t.clock

namespace Cast

variable {t : Script} {r : Shard} (x : Cast t r)

/-- The flow context built from the desks of the packets at the slots of `c`. -/
abbrev cues (c : Ctx (t.cat r).Sym) : Flow.Ctx t.P.flow :=
  .ofFamily fun i => (x.packet (c.slot i)).desk

/-- The symbol context sample whose entry at each slot of `c` is the signal of that slot's packet at
`a`. -/
abbrev messages (c : Ctx (t.cat r).Sym) (a : (x.cues c).Ω) : c.Ω :=
  c.symbols.symm fun i => (x.packet (c.slot i)).signal (a i)

/-- Ordinary price on packets. -/
def physical : Db (t.cat r).Sym t.clock := fun q =>
  (x.cues q.c).Q (t.mode q.v) (fun i => t.n * q.s i)
    (((t.toTest q.v q.t).retime (t.n * ·)).pull (x.messages q.c)) /
    t.Z r + ∑ i, q.s i * x.rate (q.c.slot i)

/-- Plain packet prices agree for all tests (on tuples within the size
bound). Also records cash optimizer inequalities on winning keys. -/
structure Direct (p : t.Price r) : Prop where
  plain (q : Query (t.cat r).Sym t.clock)
      (h : q.c.size ≤ t.I.M ^ 5)
      (good : ∀ i, t.plain r (q.c.slot i)) :
    p ((t.cat r).offer.query q) = x.physical q
  winner (j : t.J) :
    x.score j ≤ - x.cost (.key (.win j)) +
      t.I.L * p.rkey (.seed (.win j)) -
      2 * t.I.L * (x.award j).ask (t.cat r).offer p
        (.single (t.cat r).tokens (.seed (.win j))) + t.I.dust

end Cast

end OAI.NumberTheory.EllipticRank.Gate
