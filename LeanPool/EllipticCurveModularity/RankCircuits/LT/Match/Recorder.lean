/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Match.Engine
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Match.Listen
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Match.Clef
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Kernel.Done

/-! Record and read live states with lines. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

open scoped Classical in
/-- A tape for the panel over `S` together with a gate engine for `A` and a positive length `N`. -/
structure Recorder (P : Side m K) (A : Parcel K) (r : ℂ) (N : ℕ)
    extends Kernel.Tape P.s P.spin (P.D A) (panel K S) N where
  engine : P.Engine A r
  pos : 0 < N

variable {P : Side m K} {A : Parcel K} {r : ℂ} {N : ℕ}

open scoped Classical in
lemma Side.Engine.record (e : P.Engine A r) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Recorder P A r (2*n)) := by
  filter_upwards [eventually_gt_atTop 0, Kernel.records (σ:=P.spin)
    e.ready e.gate.panel (.inr ⟨P.σ,rfl⟩)] with n hn tape
  exact ⟨⟨tape.some, e, by omega⟩⟩

namespace Recorder
variable (w : Recorder P A r N)

open scoped Classical in
/-- The condition that the `i`-th vector is fixed by the spherical projector at the spot of `P.e`.
-/
def live (i : w.I) : Prop := Note (w.v i) P.e.v.eK 1

open scoped Classical in
/-- The indices of the tape whose vectors are `live`. -/
abbrev Live := {i : w.I // w.live i}

open scoped Classical in
lemma tun (i : w.I) : Tuned S (w.v i) where
  ne := w.nonzero i
  eig h := by
    obtain ⟨x,u,v⟩ := w.eigen h i
    exact ⟨x,⟨w.cont i,u⟩,w.cont i,v⟩

open scoped Classical in
lemma dead {i} (h : ¬ w.live i) : Note (w.v i) P.e.v.eK 0 :=
  ((w.tun i).split _).resolve_right h

open scoped Classical in
lemma main_note (i : w.I) : Note (w.v i) (P.D A) (w.t i) :=
  ⟨w.cont i,w.tone i⟩

open scoped Classical in
lemma project {X} (h : X * P.Q = P.Q) (i : w.I) : Note (w.v i) X 1 :=
  (w.main_note i).project (w.tone_ne i) (w.engine.gate.hold h)

open scoped Classical in
lemma pad (i : w.I) : P.W.act (w.v i) = w.v i :=
  (w.project P.Q_W i).play

open scoped Classical in
lemma performed (i : w.Live) : ∃ l : Line K S, Plays (w.v i) l :=
  (w.tun i).line (fun j => by
    by_cases h : j = P.e
    · subst j; exact i.property
    exact w.project (P.Q_ball h) i)

open scoped Classical in
/-- A chosen line performed by the live index `i`. -/
def line (i : w.Live) : Line K S := (w.performed i).choose

open scoped Classical in
lemma performs (i : w.Live) : Plays (w.v i) (w.line i) := (w.performed i).choose_spec

open scoped Classical in
lemma root (i : w.Live) : P.Root (w.line i) :=
  P.rooted (w.performs i) (w.nonzero i)
    (P.D_core (w.periodic i) (w.main_note i) (w.tone_ne i))

open scoped Classical in
/-- The weight `w.ξ i * w.t i ^ N` of the `i`-th vector. -/
def weight (i : w.I) : ℂ := w.ξ i * w.t i ^ N

open scoped Classical in
/-- The weighted family over live indices whose readings are the values of their lines on each
channel. -/
def feed : Tape (Chan E S) w.Live where
  w i := w.weight i
  summable := w.toTape.summable.comp_injective Subtype.val_injective
  read i := P.read (w.line i)
  bdd c := by
    obtain ⟨C,b⟩ := Kernel.response_bound (P.raw c)
    exact ⟨C,fun i => b _ (w.cont i) (w.bounded i) (w.nonzero i) _
      (P.raw_note (w.performs i) c).eqn⟩
  real i c := (w.tun i).real P (w.performs i) (w.root i) c

open scoped Classical in
/-- The live indices whose readings equal the target of the score. -/
abbrev Hit := {i : w.Live // w.feed.read i = m.target}

open scoped Classical in
lemma clef (i : w.Hit) : P.Clef (w.line i.val) (w.v i.val) :=
  ⟨w.performs _,⟨w.root _,i.property⟩,w.nonzero _,w.bounded _,w.periodic _,w.cusp _,w.pad _⟩

open scoped Classical in
lemma tag (i : w.Hit) : w.t i.val = r :=
  (w.main_note _).unique
    (w.engine.gate.D_note (w.performs _) (w.clef i).mark (w.pad _))
    (w.nonzero _)

open scoped Classical in
lemma wake {l f} (h : P.Clef l f) : ∃ i : w.Hit, w.line i.val = l := by
  obtain ⟨j,_,e⟩ := w.covers h.plays.cont h.bounded h.periodic h.ne
    (w.engine.gate.D_note h.plays h.mark h.pad).eqn w.engine.loud
  have a : Plays (w.v j) l :=
    h.plays.transfer fun _ hx _ n => ⟨w.cont j,e _ hx _ n.eqn⟩
  let i : w.Live := ⟨j,a.sphere _⟩
  have eq := (w.performs i).unique a (w.nonzero j)
  refine ⟨⟨i,?_⟩,eq⟩
  change P.read (w.line i) = _
  rw [eq,h.mark.read]

open scoped Classical in
lemma atom (fix : ∀ i : w.Hit, ∀ g, w.v i.val (P.spin g) = w.v i.val g) :
    w.feed.atom m.target = Nat.card w.Hit * r ^ N := by
  apply Tape.atom_eq
  intro i hi
  let j : w.Hit := ⟨i,hi⟩
  change w.ξ j.val * w.t j.val ^ N = _
  rw [w.tag j,w.fixed (fix j),one_mul]

end Recorder

end OAI.NumberTheory.RankCircuits.LT.Match
