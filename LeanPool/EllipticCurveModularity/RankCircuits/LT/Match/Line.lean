/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Match.Score
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Match.Note
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Finite.Within

/-! Performance and readings. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes}

open scoped Classical in
/-- A central character together with a scalar for each finite key and each archimedean knob: a
system of eigenvalues. -/
@[ext]
structure Line (K : Type) [Field K] [NumberField K] (S : Set Nat.Primes) where
  /-- The character of the ideles giving the central eigenvalues. -/
  center : (Ade K)ˣ →* ℂ
  /-- The eigenvalue assigned to each finite key. -/
  tone : Key K S → ℂ
  /-- The eigenvalue assigned to each archimedean knob at each infinite spot. -/
  knob : Spot K none → Knob → ℂ

open scoped Classical in
/-- The condition that `f` is an eigenfunction for the central, spherical, `T` and knob amplitudes
with the eigenvalues of `l`. -/
structure Plays (f : GL2 (Ade K) → ℂ) (l : Line K S) : Prop where
  center (z) : Note f (point (GL2.scalar z)) (l.center z)
  sphere (j : Key K S) : Note f j.v.eK 1
  tone (j : Key K S) : Note f j.v.T (l.tone j)
  knob (v : Spot K none) (h : Knob) : Note f (h.ade v) (l.knob v h)

namespace Plays
variable {f : GL2 (Ade K) → ℂ} {l : Line K S}

open scoped Classical in
lemma cont (h : Plays f l) : Continuous f := (h.center 1).cont

open scoped Classical in
lemma unique {l' : Line K S} (a : Plays f l) (b : Plays f l') (hn : f ≠ 0) : l = l' :=
  Line.ext (DFunLike.ext _ _ fun z => (a.center z).unique (b.center z) hn)
    (funext fun j => (a.tone j).unique (b.tone j) hn)
    (funext fun v => funext fun h => (a.knob v h).unique (b.knob v h) hn)

open scoped Classical in
lemma zed (a : Plays f l) (j : Key K S) :
    Note f j.v.Z (l.center j.v.P) := a.center _

open scoped Classical in
lemma center_eq (a : Plays f l) (z) (g) :
    f (g * GL2.scalar z) = l.center z * f g := by
  rw [← point_act _ a.cont, (a.center z).eqn]; rfl

end Plays

namespace Side

variable {m : Score E S} (P : Side m K) {l : Line K S} {f : GL2 (Ade K) → ℂ}

open scoped Classical in
/-- Triviality of the central character of `l` on the subgroup `P.H`. -/
def Root (l : Line K S) : Prop := ∀ z ∈ P.H, l.center z = 1

open scoped Classical in
lemma core (a : Plays f l) (h : P.Root l) : Core P.H f := by
  intro z hz g
  rw [(GL2.scalar_commute g z).eq, a.center_eq, h z hz, one_mul]

open scoped Classical in
lemma rooted (a : Plays f l) (hn : f ≠ 0) (h : Core P.H f) : P.Root l := by
  intro z hz
  refine (a.center z).unique (.played a.cont ?_) hn
  funext g
  rw [point_act _ a.cont, ← (GL2.scalar_commute g z).eq, h z hz]

open scoped Classical in
/-- The value of the line `l` on each channel: a knob eigenvalue, or an `adams` power of the tone at
the destination key. -/
def read (l : Line K S) : Chan E S → ℂ
  | .sky v h => l.knob (P.arch v) h
  | .land j => adams (P.k j) (l.tone (P.dest j)) (l.center (P.dest j).v.P)

open scoped Classical in
/-- The amplitude attached to each channel: a knob amplitude, or the `adams` polynomial in the local
`T` and central elements. -/
def raw : Chan E S → Parcel K
  | .sky v h => h.ade (P.arch v)
  | .land j => adams (P.k j) (P.dest j).v.T (P.dest j).v.Z

open scoped Classical in
lemma raw_note (a : Plays f l) (c) : Note f (P.raw c) (P.read l c) := by
  cases c with
  | sky v h => exact a.knob _ _
  | land j => exact (a.tone _).trace (a.zed _) _

open scoped Classical in
/-- The condition that `l` has trivial central character on `P.H` and reads as the target on every
channel. -/
structure Mark (l : Line K S) : Prop where
  root : P.Root l
  read : P.read l = m.target

variable {P}

open scoped Classical in
lemma Root.pow (h : P.Root l) (j) :
    l.center (P.dest j).v.P ^ P.k j = 1 := by
  rw [← map_pow]
  exact h _ (P.reach j)

open scoped Classical in
lemma Root.plain (h : P.Root l) {j} (hj : m.plain j) :
    l.center (P.dest j).v.P = 1 := by
  simpa only [P.short hj, pow_one] using h.pow j

open scoped Classical in
lemma Mark.knob (h : P.Mark l) (v) (b) : l.knob v b = 1 := by
  obtain ⟨w,rfl⟩ := P.arch_onto v
  exact congrFun h.read (.sky w b)

open scoped Classical in
lemma Mark.tone (h : P.Mark l) {j} (hj : m.plain j) : l.tone (P.dest j) = m.freq j := by
  simpa only [Side.read, P.short hj, adams_one, Score.target] using congrFun h.read (.land j)

end Side

end OAI.NumberTheory.RankCircuits.LT.Match
