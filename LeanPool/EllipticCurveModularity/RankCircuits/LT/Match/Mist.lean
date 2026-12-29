/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Match.Head
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Match.Tickets
import LeanPool.EllipticCurveModularity.RankCircuits.LT.Arch.Tune
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Arch.Symphony
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Finite.Proven

/-! Matched smoothing blocks; chime ticket. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

open scoped Classical in
/-- The list of all archimedean spots of `K`. -/
def skyList (K : Type) [Field K] [NumberField K] : List (Spot K none) :=
  Finset.univ.toList

open scoped Classical in
/-- The product of the knob amplitudes `h.ade v` over the spots `v` in `l`. -/
def fog (h : Knob) (l : List (Spot K none)) : Parcel K :=
  (l.map h.ade).prod

namespace Side
variable (P : Side m K)

open scoped Classical in
lemma gate_fog (h : Knob) (l) : P.Gate (fog h l) 1 :=
  Gate.list (fun _ => P.gate_knob ..) l

open scoped Classical in
include P in
lemma rough_fog (h : Knob) {v} {l : List (Spot K none)} (hv : v ∈ l) :
    (fog h l).Rough (Spot.place v).postG := by
  induction l with
  | nil => cases hv
  | cons w l ih =>
    have : fog h (w::l) = h.ade w * fog h l := by simp [fog]
    rw [this]
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (h.rough_ade v).mul _
    rw [((P.gate_knob w h).comm (P.gate_fog h l).quiet).eq]
    exact (ih hv).mul _

open scoped Classical in
/-- The condition that `A` is a knob product over all archimedean spots times a gate with response
one. -/
def Mist (A : Parcel K) : Prop :=
  ∃ h X, P.Gate X 1 ∧ A = fog h (skyList K) * X

variable {P} {A : Parcel K}

open scoped Classical in
lemma Mist.gate (a : P.Mist A) : P.Gate A 1 := by
  obtain ⟨h,X,g,rfl⟩ := a
  simpa only [mul_one] using (P.gate_fog h (skyList K)).mul g

open scoped Classical in
lemma Mist.rough (a : P.Mist A) (v : Spot K none) :
    A.Rough v.place.postG := by
  obtain ⟨h,X,_,rfl⟩ := a
  exact (P.rough_fog h (by simp [skyList])).mul X

end Side

namespace Setup
variable {t : Flight K E} (p : Setup t S)

open scoped Classical in
lemma mist_pair :
    ∃ A B, p.up.Mist A ∧ p.down.Mist B ∧ p.desk.Safe ∅ A B := by
  obtain ⟨h⟩ := Arch.knobs_exist
  let d := p.down.arch
  choose u e using p.down.arch_onto
  let l := skyList E
  let n := skyList K
  refine ⟨fog h l * fog h (n.map u), fog h (l.map d) * fog h n,
    ⟨h,_, p.up.gate_fog ..,rfl⟩,
    ⟨h,_, p.down.gate_fog h (l.map d),
      ((p.down.gate_fog ..).comm (p.down.gate_fog ..).quiet).eq⟩, ?_⟩
  simp only [fog,List.map_map,Function.comp_def]
  apply Desk.Safe.mul
  · exact .list fun v _ => p.knob_ticket v h
  · refine .list fun v _ => ?_
    conv_rhs => rw [← e v]
    exact p.knob_ticket (u v) h

open scoped Classical in
lemma chime_ticket {j} (hs : p.score.plain j) (b) :
    p.desk.Safe ∅ (p.up.chime b j) (p.down.chime b j) := by
  have beat : p.desk.Safe ∅ (Arch.Chimes.beat (p.up.dest j).v)
      (Arch.Chimes.beat (p.down.dest j).v) :=
    ((p.plain_ticket hs .t).add (p.plain_ticket hs .adj)).smul _
  refine Desk.Safe.sum fun i _ => Desk.Safe.smul ((beat.pow _).mul ?_) _
  exact .list fun a _ => p.knob_ticket a.1 a.2

end Setup

end OAI.NumberTheory.RankCircuits.LT.Match
