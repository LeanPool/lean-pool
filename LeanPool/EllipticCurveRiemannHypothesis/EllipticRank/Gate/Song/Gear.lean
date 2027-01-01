/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Song.Track
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Move.Thrust

/-! # Listening and additivity of gears -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart

namespace Frame
variable {t : Theater} {r : Shard} {F : t.Frame r}

open Track

variable {a b : Shape (t.g r)}

open scoped Classical in
/-- Live translator fuel. -/
structure Gear (F : t.Frame r) where
  /-- The motor over the shard `r`, whose symbol is live for the frame. -/
  motor : t.Motor r
  live : F.τ.Live F.deck motor.sym

namespace Gear
variable (g : F.Gear)

open scoped Classical in
/-- Translator on tracks. -/
def go (x : F.Track a) : F.Track a :=
  ⟨_,x.tune.pass _,pass_live g.motor x.tune x.live g.live⟩

open scoped Classical in
lemma listen (x : F.Track a) : (g.go x).Listen (t.s^8*a.vol) x := by
  have i := (pass_unit _ x.tune F.τ).trans
      ((May.le Test.snd_le).add ((g.live.at_depth 0).up Test.fst_le))
  simp only [add_zero] at i
  exact i

open scoped Classical in
lemma go_add (x y : F.Track a) :
    Agree (g.go (x+y)).sig (g.go x + g.go y).sig :=
  pass_add _ x.tune y.tune

open scoped Classical in
lemma go_sub (x y : F.Track a) :
    Agree (g.go (x-y)).sig (g.go x - g.go y).sig := by
  have h := g.go_add (x-y) y
  rw [sub_add_cancel] at h
  rw [← add_sub_cancel_right (g.go (x-y)) (g.go y)]
  exact h.symm.sub (.refl _)

open scoped Classical in
lemma go_map (x : F.Track a) (e : a.Hom b) :
    Agree (g.go (x.map e)).sig ((g.go x).map e).sig :=
  pass_map _ x.tune _

open scoped Classical in
lemma go_pair (x : F.Track a) (y : F.Track b) :
    g.go (x.pair y) = (g.go x).pair (g.go y) := by
  apply Subtype.ext
  funext u
  apply (t.see _).injective
  apply funext
  rintro ⟨i,z|z⟩
  · change t.ear (a.prod b) (i,Sum.inl z) (t.pass g.motor _ (x.pair y).sig) u =
      t.ear _ (i,z) (t.pass g.motor _ x.sig) u
    rw [pass_ear,pass_ear]
    rfl
  · change t.ear (a.prod b) (i,Sum.inr z) (t.pass g.motor _ (x.pair y).sig) u =
      t.ear _ (i,z) (t.pass g.motor _ y.sig) u
    rw [pass_ear,pass_ear]
    rfl

open scoped Classical in
lemma go_dist (x y : F.Track a) :
    (g.go x-g.go y).H ≤ (x-y).H + t.s^8*a.vol :=
  ((g.listen _).change (g.go_sub x y)).entropy

end Gear
end Frame
end Theater
end OAI.NumberTheory.EllipticRank.Gate
