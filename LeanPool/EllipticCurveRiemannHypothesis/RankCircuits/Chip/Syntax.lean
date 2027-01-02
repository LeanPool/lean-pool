/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectrum.Test
public import Mathlib.Algebra.MvPolynomial.Variables
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Chip.Book

/-! # Signals, extras and sensor readings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Chip

open Set
open scoped RealInnerProductSpace

variable {X Y : Type}

/-- Shape of a split: new variable on B; remaining signal at `lo`. -/
@[ext] structure Split (X : Type) where
  /-- The book of the split, on which the new variable is introduced. -/
  B : Book X
  /-- The pair giving the remaining signal of the split, with score below that of `B.row`. -/
  lo : Pair X
  strict : lo.score < B.row.score

/-- The split with its book and low pair mapped by `f`. -/
def Split.map (f : X → Y) (s : Split X) : Split Y :=
  ⟨s.B.map f, s.lo.map f, s.strict⟩

variable {S : Scene} {K R α β L : Type} [Field K] [Field L]

/-- Multivariate polynomials over `R` with coefficients functions `α → L`. -/
abbrev Signal (R L α : Type) [Field L] := MvPolynomial R (α → L)

/-- The constant signal given by a function `f`. -/
def ofFun (f : α → L) : Signal R L α :=
  MvPolynomial.C f

/-- The signal given by the variable `r`. -/
def variableAt (r : R) : Signal R L α :=
  MvPolynomial.X r

/-- The set of variables of a signal. -/
def vars (z : Signal R L α) : Set R :=
  z.vars

/-- Additional syntax. Pairs and shapes may depend on an outer
steepness parameter n. -/
inductive Extra (S : Scene) (R L α : Type) [Field L] where
| tap (z : Signal R L α) (p : ℕ → Pair S.Site)
| split (r : R) (z : Signal R L α) (s : ℕ → Split S.Site)

/-- The variables used by an extra: those of its signal, plus the new variable for a split. -/
def Extra.vars : Extra S R L α → Set R
| .tap z _ => Chip.vars z
| .split r z _ => insert r (Chip.vars z)

/-- The ring homomorphism pulling a signal back along `f : β → α`. -/
def signalPull (f : β → α) : Signal R L α →+* Signal R L β :=
  MvPolynomial.map (RingHom.pi (fun b => Pi.evalRingHom _ (f b)))

/-- The extra with its signal pulled back along `f`. -/
def Extra.pull (f : β → α) : Extra S R L α → Extra S R L β
| .tap z p => .tap (signalPull f z) p
| .split r z s => .split r (signalPull f z) s

/-- Multisets of extras over a scene. -/
abbrev Extras (S : Scene) (R L α : Type) [Field L] := Multiset (Extra S R L α)

/-- The set of variables used by some extra of the multiset. -/
def used (t : Extras S R L α) : Set R := ⋃ e ∈ t, e.vars

/-- A tap available from this Extra at the n-th level. -/
def Extra.Has (n : ℕ) (z : Signal R L α) (p : Pair S.Site) :
    Extra S R L α → Prop
| .tap w q => z = w ∧ p.Fits (q n)
| .split r w s =>
    (z = variableAt r ∧ ∃ q ∈ (s n).B.pairs, p.Fits q) ∨
    (z = w - variableAt r ∧ p.Fits (s n).lo)

/-- Predicate that some extra in `t` has the signal `z` and pair `p` at level `n`. -/
def Has (t : Extras S R L α) (n : ℕ) (z : Signal R L α) (p : Pair S.Site) : Prop :=
  ∃ e ∈ t, e.Has n z p

/-- Predicate that every pair of the book `A` is realised by an extra in `t` at level `n` for `z`.
-/
def HasBook (t : Extras S R L α) (n : ℕ) (z : Signal R L α) (A : Book S.Site) : Prop :=
  ∀ p ∈ A.pairs, Has t n z p

/-- Moving core taps. -/
inductive Mix (u : ℝ) : Extras S R L α → Extras S R L α → Extras S R L α → Prop where
  | refl (x) : Mix u x x x
  | add {x y z x' y' z'} : Mix u x y z → Mix u x' y' z' →
      Mix u (x+x') (y+y') (z+z')
  | tap {z x y a b} :
      Mix u {.tap z (fun _ => ⟨S.core x,a⟩)}
            {.tap z (fun _ => ⟨S.core y,b⟩)}
            {.tap z (fun _ => ⟨S.core ((1-u)*x+u*y),(1-u)*a+u*b⟩)}

section Sensor

variable {m : Sensor K α}

/-- The pair at the core of the lower sensor point with score `b * size`. -/
def minus (S : Scene) (m : Sensor K α) : Pair S.Site :=
  ⟨S.core m.minus, m.band.b*m.size⟩

/-- The pair at the core of the upper sensor point with score `-(a * size)`. -/
def plus (S : Scene) (m : Sensor K α) : Pair S.Site :=
  ⟨S.core m.plus, -(m.band.a*m.size)⟩

/-- The split whose book is the lower pair of the sensor and whose low pair is the upper pair. -/
def sensorSplit (S : Scene) (hm : 0 < m.size) : Split S.Site where
  B := .single (minus S m)
  lo := plus S m
  strict := lt_trans (neg_lt_zero.mpr (mul_pos m.band.pos hm)) (mul_pos m.band.pos' hm)

/-- The signal of the readings of a sensor, mapped through the field homomorphism `v`. -/
def reading (v : K →+* L) (m : Sensor K α) : Signal R L α :=
  ofFun fun a => v (m.read a)

end Sensor

end OAI.NumberTheory.RankCircuits.Chip
