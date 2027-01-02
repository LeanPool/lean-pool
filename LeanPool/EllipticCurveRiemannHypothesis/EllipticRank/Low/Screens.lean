/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.Schedule

/-! # Screening films by low zones -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

variable {s : Spool h} [Sized h t] [s.Ready t]

/-- The film `U` realizes the low zone `u` for the playbill of the spool. -/
def Screens (U : Film h a) (u : (s.low t).Zone a) : Prop :=
  Plays (p := s.bill t) U u

namespace Screens
variable {U V : Film h a} {u v : (s.low t).Zone a}

theorem mem (e : Screens U u) {o : Obs r.L} (x : (s.low t).Pin o a) :
    x ∈ₕ u ↔ x ∈ₕ U.montage :=
  Plays.watch e x

theorem size (e : Screens U u) : u.dim = U.len t := Plays.size e

theorem dim (e : Screens U u) : t.Span U.montage.dim u.dim := by
  rw [e.size]; exact U.span_dim

theorem le_iff (e : Screens U u) (k : Screens V v) :
    u ≤ v ↔ U.montage ⊆[t.zoom ⊤] V.montage :=
  Zone.le_iff.trans (Plays.incl e k _)

theorem eq_iff (e : Screens U u) (k : Screens V v) :
    u = v ↔ U.Same t V :=
  Plays.equate e k

theorem unique (e : Screens U u) (k : Screens U v) : u = v :=
  Plays.eq e k

theorem same (e : Screens U u) (k : Screens V u) : U.Same t V := Plays.same e k

theorem change (e : Screens U u) (k : U.Same t V) : Screens V u :=
  Plays.of_same e k

theorem dubs (e : Screens U u) : s.Dubs t U := Plays.ok e

theorem exists_rep (u : (s.low t).Zone a) : ∃ U, Screens U u :=
  ⟨_, Slide.play _⟩

theorem of_mem (k : ∀ x : (s.low t).Pin ⊤ a, x ∈ₕ u ↔ x ∈ₕ U.montage) : Screens U u :=
  let ⟨_,e⟩ := exists_rep u
  e.change (Film.same_of_mem (fun x => (e.mem x).symm.trans (k x)))

theorem lag (e : Screens U u) (k : s.Script U) : Screens (s.lag U) u :=
  e.change (Spool.Ready.lag k).symm

theorem bot : Screens ⊥ (⊥ : (s.low t).Zone a) := Slide.plays_bot

theorem prod (e : Screens U u) {V : Film h b} {v : (s.low t).Zone b} (k : Screens V v) :
    Screens (U.prod V) (u.prod v) := Slide.plays_prod e k

theorem image (e : Screens U u) (f : r.sig.Arr a b) :
    Screens (U.image f) (u.image f) := Slide.plays_image e _

theorem ker (e : Screens U u) (f : r.sig.Arr a b) :
    Screens (U.ker f) (u.ker f) := Slide.plays_ker e _

theorem inf (e : Screens U u) (k : Screens V v) : Screens (U ⊓ V) (u ⊓ v) :=
  of_mem (by
      simp only [Zone.mem_inf, e.mem, k.mem, Film.montage_inf]; exact fun x =>
        Sub.mem_inf.symm)

theorem leak (e : Screens U u) (k : Screens V v) :
    t.Span (U.montage.leak V.montage) (u.leak v) := by
  rw [Zone.leak, e.size, (e.inf k).size]
  exact U.span_leak V

theorem plot {I : Probe} {A : I → r.sig.Wire} {u : ∀ i, (s.low t).Zone (A i)} :
    Plot u ↔ ∃ U, Plot U ∧ ∀ i, Screens (U i) (u i) :=
  Plays.plot

theorem legal {I : NSA.Obj} [Testable I] {A : I → r.sig.Wire}
    {u : ∀ i, (s.low t).Zone (A i)} :
    Legal u ↔ ∃ U : ∀ i, Film h (A i), Legal U ∧ ∀ i, Screens (U i) (u i) :=
  Plays.legal

theorem rplot {I : NSA.Obj.{3}} {A : I → r.sig.Wire}
    {u : ∀ i, (s.low t).Zone (A i)} :
    (s.low t).rplot u ↔ ∃ U, s.Stock U ∧ ∀ i, Screens (U i) (u i) := Iff.rfl

section
variable {I : NSA.Obj.{0}} [r.L.Small I] {A : I → r.sig.Wire}
  {U : ∀ i, Film h (A i)} {u : ∀ i, (s.low t).Zone (A i)}

theorem piZone (e : ∀ i, Screens (U i) (u i)) (hA : Legal A) (hU : Legal U) :
    Screens (Film.pi U) ((s.low t).piZone u) :=
  Slide.plays_pi hA hU e

theorem pi (e : ∀ i, Screens (U i) (u i)) (hA : Legal A) (hU : Legal U) :
    Screens (Film.pi U) (Zone.pi u) := by
  rw [Zone.pi, ite_eq_left (And.intro hA (Screens.legal.mpr ⟨_,hU,e⟩))]
  exact piZone e hA hU

end

end Screens

namespace Spool

/-- The zone of the spool's low complex obtained by casting a dubbed film `U` through the bill. -/
def project (s : Spool h) (t : Tune r.G r.L) [Sized h t] [s.Ready t]
    (U : Film h a) (ok : s.Dubs t U) : (s.low t).Zone a :=
  (s.bill t).cast U ok

theorem screens (s : Spool h) (t : Tune r.G r.L) [Sized h t] [s.Ready t]
    (U : Film h a) (ok : s.Dubs t U) :
    Screens U (s.project t U ok) :=
  (s.bill t).plays U ok

@[legal] theorem legal_project : Legal (fun a => s.project (a := a) t) :=
  (s.bill t).legal_cast

/-- The projection to the low complex of the top film at wire `a`. -/
def roof (s : Spool h) (t : Tune r.G r.L) [Sized h t] [s.Ready t]
    (a : r.sig.Wire) : (s.low t).Zone a :=
  s.project t ⊤ s.cheap_top.dubs

@[legal] theorem legal_roof : Legal (s.roof t) := by unfold roof; legal

theorem roof_screens : Screens ⊤ (s.roof t a) := s.screens ..

theorem mem_roof {o} (x : (s.low t).Pin o a) : x ∈ₕ s.roof t a := by
  rw [roof_screens.mem,Film.montage_top]; exact Sub.mem_top

theorem roof_all (u : (s.low t).Zone a) : u ≤ s.roof t a := by
  rw [Zone.le_iff]; exact fun x _ => mem_roof x

end Spool

end OAI.NumberTheory.EllipticRank.Low
