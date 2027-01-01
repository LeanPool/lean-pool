/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Move.Tune

/-! # Recoding stations and open air conditions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
variable {ι : Type} [Fintype ι] {E : Studio ι}

variable {A B : Type}

open scoped Classical in
/-- The station `x` with its labels renamed along the equivalence `e`. -/
abbrev recode (e : A ≃ B) (x : Station E.C B) : Station E.C A :=
  ((Reel.rename_iso _ e (.refl _)).ready x.ready).box

open scoped Classical in
lemma OpenAir.recode (e : A ≃ B) {x : Station E.C B} {c : ℝ}
    (h : OpenAir E x c) : OpenAir E (Gate.recode e x) c where
  rate := by
    rw [← h.rate]
    exact congrArg (· * _) ((Reel.rename_iso ..).e x.ready.roll)
  height :=
    ((Gate.recode e x).ready.ht_iso x.ready (Reel.rename_iso ..)).trans h.height

open scoped Classical in
lemma hue_recode {x : Station E.C B} {k : Sector ι} {D : Type} (e : A ≃ B)
    (f : B → D) (h : Hue E.a x k f) :
    Hue E.a (recode e x) k (f ∘ e) :=
  (hue_iso E.a (recode e x) x (Reel.rename_iso ..) f).mpr h

namespace Theater
open Gems
variable (t : Theater) {r : Shard} (a : Shape (t.g r))

open scoped Classical in
/-- Full-rate source. -/
def spring : Station t.C a.Label :=
  recode (E := t.space r) (t.see a).toEquiv (piAir (F := t.space r)
    (fun x => sectorStation t.C t.frame (t.air a x) t.R))

open scoped Classical in
lemma spring_open : OpenAir (t.space r) (t.spring a) a.vol := by
  rw [← t.caps a]
  unfold spring
  refine .recode _ (.pi fun _ => ?_)
  rw [Stage.cap, div_eq_mul_inv, ← t.DZ]
  exact .sector ..

open scoped Classical in
lemma spring_hue (x) :
    Hue t.frame (t.spring a) (t.air a x) (fun f => t.see a f x) := by
  unfold spring
  refine hue_recode (E := t.space r) (t.see a).toEquiv (fun f => f x) ?_
  exact hueAir x id (fresh_hue _ _ _ _)

open scoped Classical in
lemma spring_tune (w : (t.lab r).Seat (t.spring a)) :
    t.Tune a w.sym :=
  fun x => Hue.seat (E := t.space r) w (t.spring_hue a x)

end Theater
end OAI.NumberTheory.EllipticRank.Gate
