/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Production
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Arrow.Refrain
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Unwrap
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Good
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Ore

/-! # Broadcast of oracle tables -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Production
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow

variable (P : Production)

/-- The lyrics `P.script.lyr P.shard (P.reader.table w)` of the oracle world `w`. -/
abbrev db (w : Oracle.World) := P.script.lyr P.shard (P.reader.table w)

theorem voice {w} (hw : P.frame.Good w) :
    P.script.Voice P.shard (P.reader.table w) :=
  (Cast.unwrap (m := P.cast.meets) hw).2

theorem on_rate (w x) :
    (P.db w).rate x ≤ P.frame.rate (.key (.mark x)) + (P.dial.I.M : ℝ)⁻¹ :=
  sub_le_iff_le_add'.mp <| (abs_le.mp ((P.reader.blanket w).fresh (.key (.mark x)))).2

theorem on_chorus (w x y a b c d) (L : Lyric (P.stage.S P.shard)) :
    P.frame.feeMap (P.script.chorus P.shard x y a b c d) L.chord w =
      L.ent (P.db w) (Lyric.Col.tuple x y a b c d) :=
  P.script.chorus_ent _ (P.reader.blanket w).toInvariant L x y a b c d

theorem on_plain (w u s) :
    let n := P.script.note P.shard (.mask (some u))
    P.frame.feeMap (n.prod n) (P.script.gong P.shard s) w =
      P.script.PlainSum P.shard (P.reader.table w) u s :=
  P.script.gong_ent _ (P.reader.blanket w).toInvariant u s

end OAI.NumberTheory.EllipticRank.Casting.Production
