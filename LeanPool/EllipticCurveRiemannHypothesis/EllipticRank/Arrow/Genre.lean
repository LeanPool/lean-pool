/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Arrow.Chime
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Arrow.Refrain
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Wire

/-! # Genres and chords -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ.Input
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow

open HX Obj
attribute [local implicit_reducible] Knobs.prod Input.pairShape

variable (z : Input) {C : HX z.G z.sig} {V : C.Obj}

/-- The object of lyrics `Lyric a.val` of the register `a`. -/
@[internal] def Genre (a : z.Reg) : NSA.Obj.{0} := ★[a := a.val](Lyric a)

/-- Chime as lyric. -/
@[internal] def tune (L : Chime V) : z.Genre V.wire :=
  ★[ua := L.ua, ub := L.ub, uc := L.uc, ac := L.ac,
    x := L.x, a := L.a, b := L.b, c := L.c, d := L.d](
    ({ ua, ub, uc, ac, x, a, b, c, d } : Lyric _))

/-- The choir on `a`: the pair of the pair `r` of two pairs of `a` with the pair of two copies of
`r`. -/
abbrev choir (a) :=
  let d := z.pair a a
  let r := z.pair d d
  z.pair r (z.pair r r)

/-- The bell on `a`: the pair of the pair of two pairs `z.pair a a` with one more pair `z.pair a a`.
-/
abbrev bell (a) :=
  let d := z.pair a a
  z.pair (z.pair d d) d

/-- The map from `z.choir a` to `z.bell a` given by the chord of the lyric `l`. -/
@[internal] def chord {a} (l : z.Genre a) : z.Map (z.choir a) (z.bell a) := ★(l.chord)

theorem tune_chord (L : Chime V) :
    L.matrix = z.chord (z.tune L) := by
  cases L
  standardize
  exact LinearMap.ext fun _ => rfl

end OAI.NumberTheory.EllipticRank.FQ.Input
