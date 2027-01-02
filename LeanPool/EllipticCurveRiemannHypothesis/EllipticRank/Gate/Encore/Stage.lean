/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Encore.Soloist
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Song.Response
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Tag.Poster
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # Halls and bands -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

open Arrow Housing

namespace Chorus
variable {q} {p : t.Price r} {F : t.Frame r} (k : q.Chorus p F)

variable {s : Finset (t.lab r).Root} (d : Disjoint F.τ.roots s)

open scoped Classical in
/-- The frame with a good-wings witness for the deck `d`. -/
abbrev hall : t.Frame r :=
  ⟨_,_,good_wings F.good d⟩

open scoped Classical in
/-- The band of `hall d` given by the horn of `t` and `r`. -/
abbrev band : (hall d).Band :=
  ⟨horn t r,left_Lw k.live⟩

open scoped Classical in
/-- Issue as track on enlarged frame. -/
abbrev sing (a) (x : q.roleSeat a) (m : x.root ∈ s) : (hall d).Duet :=
  ⟨q.part a x,q.issue_typed (.mark a) x,q.part_live k.live a x m⟩

include k

open scoped Classical in
lemma solo (a) (x : q.roleSeat a) (fresh : x.root ∉ F.τ.roots)
    {A : Type} (f : (t.Pair r).Label → A) :
    (t.lyr r p).ent (.single _ a) f = Hw F.τ F.deck {x.root} (f ∘ q.part a x) := by
  let c := Ctx.single (Names t r) a
  let z : q.Casts c := ⟨fun _ => x,fun _ _ _ => rfl⟩
  have : Finite (q.cast.cues (marks c)).I := inferInstanceAs (Finite Unit)
  have e : z.roots = {x.root} := by
    ext; rw [Batch.mem_iff]
    rw [Finset.mem_singleton]
    exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨(),h.symm⟩⟩
  rw [← e]
  have len : c.size ≤ t.I.M^5 := by
    change Fintype.card Unit ≤ _
    rw [Fintype.card_unit]
    gpay t
  exact k.ent c len z (by rw [e];simpa) f

open scoped Classical in
lemma rate (a) (x : q.roleSeat a) (m : x.root ∈ s) :
    (k.sing d a x m).H = (t.lyr r p).rate a :=
  (Hw_subset F.good d (Finset.singleton_subset_iff.mpr m)
      (q.part_live k.live a x (Finset.mem_singleton_self _))).trans
    (k.solo a x (Finset.disjoint_right.mp d m) id).symm

open scoped Classical in
lemma sealed (est : Estate t.kit)
    (u) (x : q.roleSeat (.mask (some u))) (m : x.root ∈ s) :
    Seal (t.item u) (k.sing d _ x m) :=
  (q.m.set u).seal est x (k.sing d _ x m).live

variable {a : t.stock.Table}

open scoped Classical in
lemma sing_graph (ha : Gate t.stock a) (x : q.roleSeat (.gate a)) (m : x.root ∈ s) :
    k.sing d _ x m = (k.band d).graph a (k.sing d _ x m).fst := by
  calc
    _ = (k.band d).graph (fix a) (k.sing d _ x m).fst := rfl
    _ = _ := by rw [fix,ite_eq_left ha]

open scoped Classical in
lemma graph (ha : Gate t.stock a) : IsGraph (t.lyr r p) t.s (.gate a) := by
  obtain ⟨x,fresh⟩ := Pile.Seat.fresh (t.sourcePile r) F.τ.roots
  have d' : Disjoint F.τ.roots {x.root} := by simpa
  have m : x.root ∈ ({x.root} : Finset _) := Finset.mem_singleton_self _
  constructor
  · rw [← k.rate d' (.gate a) x m,k.sing_graph d' ha x m]
    exact ((k.band d').graph_cap ha _).trans (add_le_add (Track.cap _) (by gpay t))
  · rw [Arrow.face,k.solo (.gate a) x fresh]
    exact ((Hw_mem x F.good d' m).trans (t.spring_open _).rate).ge.trans
      (le_add_of_nonneg_right (show 0 ≤ t.s from by gpay t))

open scoped Classical in
/-- Activation from mic entropy floor. -/
lemma active (sp : Spirit (t.space r)) {tol} (nn : 0 ≤ tol)
    (h : Housing.Ready t.toEnv t.stock tol a) :
    Active (t.lyr r p) (tol*(t.S r).vol + t.s) (.gate a) := by
  apply festival _ sp h nn F.good k.live k.rich
  intro x fresh
  rw [Arrow.face,k.solo (.gate a) x fresh]
  change _ ≤ Hw _ _ _ (t.wave _ (fix a) x.sym)
  rw [fix,ite_eq_left h.gate]
  exact le_rfl

end Chorus
end Script.Play
end OAI.NumberTheory.EllipticRank.Gate
