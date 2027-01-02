/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Radio.Relay
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Tide.Delay
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Probe.Blend

/-! # Reception of relayed commands -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField WPrism DeskTheory Gate Gems FQ Spectrum
open Flow (Test)

namespace Production
/-- The `Fintype` instance on the outcomes `c.Ω` of a flow context, obtained from finiteness. -/
abbrev finCtx {F : Flow} (c : Flow.Ctx F) : Fintype c.Ω :=
  Fintype.ofFinite _

/-- Finiteness of the outcome type of the production floor `P.floor x`. -/
scoped instance floorFinite (P : Production) {R : P.Shape} (x : P.Ore R) :
    Fintype (P.floor x).Ω := finCtx (P.floor x)

variable (P : Production) {p : Nat.Primes} (A : P.Port p) {R : P.Shape}

/-- Trial on a specific production floor, sampled at one seat. -/
structure Trial (x : P.Ore R) (T : Type) where
  /-- The chip of `A` used by the trial. -/
  c : A.Chip
  /-- The world of the trial, over the floor of `x` at `p`. -/
  w : World P.scene p (P.floor x).Ω
  /-- The sheet of the trial, over the floor of `x` at `p`. -/
  t : Sheet P.scene p (P.floor x).Ω
  att : Attest (P.floor x) c.v t w
  /-- A function on the floor with values in `c.P.R`, lying in the ray's palette by `mem`. -/
  hue : (P.floor x).Ω → c.P.R
  mem : hue ∈ ((P.horn A c.v).ray c.i).palette P.scanTime w
  /-- The seat of type `T` at which the trial is sampled. -/
  seat : T

variable {P A} {x : P.Ore R} {I T : Type} {r : Voice R}

namespace Trial
variable (D : P.Trial A x T)

/-- The predicate that every earshot value of `a` for `x` at the cell's place lies in the set `D.t`.
-/
def Sees (a : P.frame.Cmd r) :=
  ∀ q ∈ P.earshot x a D.c.v, q ∈ D.t

lemma sees_add (a b : P.frame.Cmd r) : D.Sees (a+b) ↔ D.Sees a ∧ D.Sees b := by
  simp only [Sees,earshot_add,Test.mem_add]; grind

/-- The vector in `D.c.Vec I` obtained by blending the hue of `D` with the values `y i D.seat`. -/
def val (y : (P.floor x).Ω → T → I → 𝓞 P.K) : D.c.Vec I :=
  D.c.P.blend D.hue (fun i => y i D.seat)

end Trial

variable [Fintype I] {X : A.Land I}

variable (P) in
lemma reads (h : A.sea I ≤ X) (y : (P.floor x).Ω → I → 𝓞 P.K)
    (v : FinEmb P.K p) (w : World P.scene p (P.floor x).Ω) :
    (P.horn A v).Reads P.scanTime w (P.kit.coord I ∘ y) (P.quay A X v) ↔
      ∀ i, ∀ hue ∈ ((P.horn A v).ray i).palette P.scanTime w,
        (A.P v).blend hue y ∈ X ⟨v,i⟩ := by
  refine forall_congr' fun i => ?_
  have hr := Ray.hears_iff ((P.horn A v).ray i) (A.fits v P.wf i)
    (P.quay_floor A h v i) w (P.kit.coord I ∘ y)
  refine hr.trans (forall_congr' fun hue => forall_congr' fun _ => ?_)
  rw [show (P.kit.coord I ∘ y) = fun a => stave P.kit.b (y a) by
    ext; simp [Kit.coord,stave]]
  rw [Scenery.quay, ← (A.P v).ink_coord, xray_flat]
  rfl

variable [Finite T] {S : P.Shape} {s : Voice S}
    {g : R.Hom S} {a : P.frame.Cmd r} {f : P.BandRead T I s}

variable (P) in
/-- The tapes of the band read `f` applied to the codes of the hearing `P.hear x g i`, decoded by
`P.kit.coord I`. -/
abbrev audibleTapes (x : P.Ore R) (g : R.Hom S) (f : P.BandRead T I s) :=
  fun i j => (P.kit.coord I).symm (f (s.code (P.hear x g i)) j)

variable (hp : p ∈ P.primes)
include hp

omit [Fintype I] in
lemma Relay.klaxon [Finite I] (e : P.Relay g a (P.siren A f X)) (x : P.Ore R) (v : FinEmb P.K p) :
    P.earshot x a v = P.klaxon A X v P.scanTime
      (fun i j => P.kit.coord I (P.audibleTapes x g f i j)) := by
  cases nonempty_fintype I
  simp only [audibleTapes, AddEquiv.apply_symm_apply]
  rw [e.heard hp,siren_emb]
  change (((P.klaxon A X v 0 f).shift _).retime _).pull _ = _
  rw [Scenery.klaxon_shift,zero_add,Scenery.klaxon_retime,mul_comm,
    Scenery.klaxon_pull]
  rfl

variable [Laws P.theater.P] (h : A.sea I ≤ X)
include h

omit [Fintype I] in
lemma Relay.sees [Finite I] (e : P.Relay g a (P.siren A f X))
    (D : P.Trial A x T) (seen : D.Sees a) :
    D.val (P.audibleTapes x g f) ∈ X D.c := by
  cases nonempty_fintype I
  rw [Trial.Sees,e.klaxon hp] at seen
  have hear := (P.checks A (A.fits _ P.wf) _ _).forces D.att seen D.seat
  exact (P.reads h (P.audibleTapes x g f · D.seat) _ _).mp hear _ _ D.mem

omit [Fintype I] in
lemma Relay.free [Finite I] (e : P.Relay g a (P.siren A f X))
    (b : P.frame.Cmd r)
    (read : ∀ D : P.Trial A x T, D.Sees b → D.val (P.audibleTapes x g f) ∈ X D.c) :
    P.Bonus x p b a := by
  cases nonempty_fintype I
  have : Probing P.script.P := (‹Laws P.theater.P›).toProbing
  intro v
  obtain ⟨w,k⟩ := attest (P.floor x) v (P.earshot x b v)
  rw [e.klaxon hp]
  refine (P.checks A (A.fits v P.wf) _ _).free k (fun j =>
    (P.reads h (P.audibleTapes x g f · j) v w).mpr (fun i hue hm => ?_))
  exact read ⟨⟨v,i⟩,w,_,k,hue,hm,j⟩ (fun _ => id)

end Production

end OAI.NumberTheory.EllipticRank.Casting
