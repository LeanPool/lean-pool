/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Gallery.Cue
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Unwrap
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Good
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Current

/-! # Plain ore and readouts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Production
variable (P : Production) {R T : P.Shape}

/-- The proposition that the ore `x` is a cue and has size at most `P.frame.s.M ^ 5`. -/
structure Plain (x : P.Ore R) : Prop where
  cue : P.Cue x
  size : x.l.size ≤ P.frame.s.M ^ 5

lemma fresh {x : P.Ore R} (h : P.Plain x) {w} (hw : P.frame.Good w)
    (v d t) :
    P.reader.fresh ⟨x.ctx,v,d,t⟩ w = P.cast.x.physical ⟨x.ctx,v,d,t⟩ :=
  (Cast.unwrap (m := P.cast.meets) hw).1.plain _ h.size h.cue

open Flow (Test)
open DeskTheory DeskTheory.Proof

/-- The entry unit `P.stage.E P.shard`. -/
abbrev entryUnit := P.stage.E P.shard

/-- As in Gate.Cash.Direct physical_ent. -/
lemma cold {x : P.Ore R} (h : P.Plain x) {w} (hw : P.frame.Good w)
    {A : Type} (f : R.Label → A) :
    P.reader.fresh ⟨x.ctx,none,0,.exact 1 f⟩ w =
      (P.floor x).ent (f ∘ P.call x) / P.entryUnit := by
  rw [P.fresh h hw]
  simp only [Cast.physical,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  have e := Kit.cold_scale (P.floor x) 0 (Test.exact 1 (f ∘ P.call x)) P.stage.n_pos.le
  calc
    _ = (P.stage.n : ℝ) * (P.floor x).ent (f ∘ P.call x) / P.stage.Z P.shard :=
      congrArg (· / P.stage.Z P.shard) e
    _ = _ := by
      rw [Stage.Z, entryUnit]
      field_simp [P.stage.n_pos.ne']

/-- Audience-normalized entropy of an output read. -/
def heardEnt (x : P.Ore R) (f : R.Hom T) :=
  (P.floor x).ent (P.hear x f) / P.entryUnit

lemma cold_heard {x : P.Ore R} (h : P.Plain x) {w} (hw : P.frame.Good w)
    (f : R.Hom T) : P.frame.feeMap x f w = P.heardEnt x f :=
  P.cold h hw (fun z i => f (z i))

end Production

end OAI.NumberTheory.EllipticRank.Casting
