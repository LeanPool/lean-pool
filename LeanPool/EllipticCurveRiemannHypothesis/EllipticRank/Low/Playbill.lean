/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.FilmSize

/-! # Playbills and slides of films -/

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

/-- A predicate `OK` on films, invariant under tuned sameness and closed under top, bottom, image,
kernel, product and further operations. -/
structure Playbill (h : Hall r) (t : Tune r.G r.L) where
  /-- The predicate selecting the admissible films, closed under the playbill operations. -/
  OK : ∀ {a : r.sig.Wire}, Film h a → Prop
  sat {a' : r.sig.Wire} {U V : Film h a'} : U.Same t V → OK U → OK V
  bot {a' : r.sig.Wire} : OK (⊥ : Film h a')
  top {a' : r.sig.Wire} : OK (⊤ : Film h a')
  image {x y} {U : Film h x} (f : r.sig.Arr x y) : OK U → OK (U.image f)
  ker {x y} {U : Film h x} (f : r.sig.Arr x y) : OK U → OK (U.ker f)
  prod {x y} {U : Film h x} {V : Film h y} : OK U → OK V → OK (U.prod V)
  pi {I : NSA.Obj.{0}} [r.L.Small I] {A : I → r.sig.Wire} {U : ∀ i, Film h (A i)} :
    Legal A → Legal U → (∀ i, OK (U i)) → OK (Film.pi U)

  /-- The predicate on families of films over index types in the playbill. -/
  Stock : ∀ {I : NSA.Obj.{3}} {A : I → r.sig.Wire}, (∀ i, Film h (A i)) → Prop

/-- Pins. -/
abbrev Hall.seat (h : Hall r) (t : Tune r.G r.L) (s : Obs r.L) (a : r.sig.Wire) :=
  (h.box a).El (t.zoom s)

/-- The additive subgroup of elements of the box lying in the montage of the film `U`. -/
def Film.seen (U : Film h a) (t : Tune r.G r.L) (s : Obs r.L) :
    AddSubgroup (h.seat t s a) where
  carrier := {x | x ∈ₕ U.montage}
  add_mem' := U.montage.add_mem
  zero_mem' := U.montage.zero_mem
  neg_mem' := U.montage.neg_mem

/-- A family of element subgroups and a length that are realized by some `OK` film of the playbill.
-/
@[ext] structure Slide (p : Playbill h t) (a : r.sig.Wire) : Type 1 where
  /-- The family of element subgroups of the seats represented by the slide. -/
  repr : ∀ s, AddSubgroup (h.seat t s a)
  /-- The length of the slide, an element of `r.L.R` realized by an `OK` film. -/
  length : r.L.R
  source : ∃ U : Film h a, p.OK U ∧ repr = U.seen t ∧ length = U.len t

variable {p : Playbill h t}

/-- The representative relation. -/
structure Plays (U : Film h a) (u : Slide p a) : Prop where
  repr : u.repr = U.seen t
  size : u.length = U.len t

/-- A chosen film realizing the slide `u`. -/
def Slide.out (u : Slide p a) : Film h a := u.source.choose

theorem Slide.play (u : Slide p a) : Plays u.out u :=
  ⟨u.source.choose_spec.2.1, u.source.choose_spec.2.2⟩

theorem Slide.out_ok (u : Slide p a) : p.OK u.out :=
  u.source.choose_spec.1

instance : Law (Slide p a) h.filmSpace.witness :=
  Law.present Plays

instance : AllLegal (Slide p a) :=
  ⟨fun u => legal_present (legal_all u.out) u.play⟩

theorem Plays.plot {I : Probe} {A : I → r.sig.Wire} {u : ∀ i, Slide p (A i)} :
    Plot u ↔ ∃ U : ∀ i, Film h (A i), Plot U ∧ ∀ i, Plays (U i) (u i) :=
  plot_present _ u

theorem Plays.legal {I : NSA.Obj} [Testable I] {A : I → r.sig.Wire} {u : ∀ i, Slide p (A i)} :
    Legal u ↔ ∃ U : ∀ i, Film h (A i), Legal U ∧ ∀ i, Plays (U i) (u i) :=
  legal_family_present_iff _ u

/-- The slide represented by an `OK` film `U`. -/
def Playbill.cast (p : Playbill h t) (U : Film h a) (ok : p.OK U) : Slide p a :=
  ⟨_,_,U,ok,rfl,rfl⟩

theorem Playbill.plays (p : Playbill h t) (U : Film h a) (ok : p.OK U) :
    Plays U (p.cast U ok) :=
  ⟨rfl,rfl⟩

@[legal] theorem Playbill.legal_cast (p : Playbill h t) : Legal (fun a => p.cast (a := a)) := by
  legal_intro P a ha U hU ok hok
  exact Plays.plot.mpr ⟨_,hU,fun _ => p.plays ..⟩

namespace Plays
variable {U V : Film h a} {u v : Slide p a}

theorem watch (e : Plays U u) {s} (x : h.seat t s a) :
    x ∈ u.repr s ↔ x ∈ₕ U.montage := by
  rw [e.repr]; rfl

theorem eq (e : Plays U u) (k : Plays U v) : u = v :=
  Slide.ext (e.repr.trans k.repr.symm) (e.size.trans k.size.symm)

theorem incl (e : Plays U u) (k : Plays V v) (s) :
    u.repr s ≤ v.repr s ↔ U.montage ⊆[t.zoom s] V.montage := by
  rw [e.repr, k.repr]; rfl

theorem same_of (e : Plays U u) (k : Plays V v) (h : u.repr ⊤ = v.repr ⊤) :
    U.Same t V :=
  ⟨(e.incl k _).mp h.le,(k.incl e _).mp h.ge⟩

theorem same (e : Plays U u) (k : Plays V u) : U.Same t V :=
  e.same_of k rfl

theorem ok (e : Plays U u) : p.OK U := p.sat (u.play.same e) u.out_ok

variable [Sized h t]

theorem of_same (e : Plays U u) (k : U.Same t V) : Plays V u :=
  ⟨funext fun _ => SetLike.ext fun x => (e.watch x).trans (k.mem x),
    e.size.trans k.len⟩

theorem equate (e : Plays U u) (k : Plays V v) : u = v ↔ U.Same t V :=
  ⟨fun h => e.same_of k (by rw [h]), fun g => (e.of_same g).eq k⟩

end Plays

variable [Sized h t]

theorem Slide.by_top (u v : Slide p a) (e : u.repr ⊤ = v.repr ⊤) : u = v :=
  (u.play.equate v.play).mpr (u.play.same_of v.play e)

@[legal] theorem Slide.legal_length : Legal (@length r h t p) := by
  legal_intro P a ha u hu
  obtain ⟨U,hU,e⟩ := Plays.plot.mp hu
  simp only [(e _).size]
  legal

end OAI.NumberTheory.EllipticRank.Low
