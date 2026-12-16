/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.SA.ComplexDefs
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.AlgDefs
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.MoreData
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Effective semialgebraic descriptions

This is a representation for maps between semialgebraic spaces via
Boolean formulas and **integer** polynomials.

On general domains we allow descriptions in terms of real variables
which are arbitrary queries; the descriptions only have to be valid on
actual points. Thus, for instance, we can handle large spaces given by
inductive or projective systems. For finitary spaces we also define what
it means to have a presentation, identifying the space with a subset
of real Cartesian space given by a semialgebraic formula.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective
open Geo

/-- Disjunctive normal form. Atoms are polynomial sign conditions
`0 < p`, positive or negative (i.e. negated). -/
abbrev DNF (V : Type) := List (List (MvPolynomial V ℤ × Bool))

/-- Evaluate a disjunction of conjunctions of signed strict polynomial tests at the supplied
coordinates. -/
def DNF.eval {V : Type} (f : DNF V) (x : V → ℝ) : Prop :=
  ∃ l ∈ f, ∀ i ∈ l, i.2 = true ↔ 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x i.1

/-- Node: effective elimination of an existential quantifier. -/
class EffQE : Prop where
  elim : Can (ALL (V : Type) [ERep V],
    INPUT f : DNF (V ⊕ Unit), FIND g : DNF V,
    ∀ x, g.eval x ↔ ∃ y, f.eval (Sum.elim x (fun _ => y)))

/-- Designate real variables/queries on `X`. Each query comes with an
algorithmic task of producing it (`ERep`).

Not tied to `SACoord X`; typically all queries are designated coordinates,
but one need not have codes for all designated coordinates. Instead of an
a priori compatibility condition we ensure that on *presented* spaces
(`saData`), solutions to `esa` exist exactly for semialgebraic maps over
the real algebraic numbers. -/
class SACode (X : Type) where
  /-- The effective coordinate index type used to describe the semialgebraic values. -/
  vars : Type
  rep : ERep vars
  /-- Send a value to its vector of real coordinates. -/
  eval : X → vars → ℝ

attribute [implicit_reducible] SACode.rep
attribute [instance] SACode.rep

variable {X Y : Type} [SACode X] [SACode Y]

namespace SACode

instance : SACode Unit where
  vars := Empty
  rep := inferInstance
  eval _ := Empty.elim

instance : SACode ℝ where
  vars := Unit
  rep := inferInstance
  eval x _ := x

open Classical in
instance : SACode Prop where
  vars := Unit
  rep := inferInstance
  eval p _ := if p then 1 else 0

instance : SACode ℂ where
  vars := Unit ⊕ Unit
  rep := inferInstance
  eval z := Sum.elim (eval z.re) (eval z.im)

instance (p : X → Prop) : SACode (Subtype p) where
  vars := vars X
  rep := inferInstance
  eval x := eval x.val

instance : SACode (X × Y) where
  vars := vars X ⊕ vars Y
  rep := inferInstance
  eval x := Sum.elim (eval x.1) (eval x.2)

instance {ι : Type} [ERep ι] {X : ι → Type} [∀ i, SACode (X i)] :
    SACode (∀ i, X i) where
  vars := Σ i, vars (X i)
  rep := inferInstance
  eval x q := eval (x q.1) q.2

end SACode

open SACode

/-- Produce a formula for a predicate, using queries on the domain. -/
def eraw (p : X → Prop) : ETask :=
  FIND g : DNF (vars X), ∀ x, g.eval (eval x) ↔ p x

/-- Unfolded form of `esa`. -/
def esaImpl (f : X → Y) : ETask :=
  INPUT q : vars Y,
    eraw (fun p : X × ℝ => eval (f p.1) q = p.2)

/-- Give a semialgebraic description of a map.

Given an output query, the algorithm must produce a formula describing
the graph of that real output as a function of the inputs. -/
def esa (f : X → Y) : ETask :=
  -- η-expanded to let automation treat this as an atomic task
  ⟨(esaImpl f).criterion⟩

/-- Give the description for a constant. On the reals: provide an exact
algebraic number. -/
def esaC (x : X) := esa (fun _ : Unit => x)

variable (X : Type) [SACoord X] [SACode X]

/-- An identification of X with a semialgebraic set, semialgebraic in
both directions. -/
structure SAChart where
  /-- The finite number of real coordinates in the chart. -/
  n : ℕ
  /-- The semialgebraic set of coordinate vectors in the chart. -/
  carrier : Set (Fin n → ℝ)
  /-- The coordinate equivalence from the type to the chart's semialgebraic set. -/
  equiv : X ≃ carrier
  sa_mem : SA ∅ (fun x => x ∈ carrier)
  sa : SA ∅ equiv
  sa_symm : SA ∅ equiv.symm

instance : ERep (SAChart X) :=
  ⟨fun c => getE c.n ∧ₑ esa (fun x => x ∈ c.carrier) ∧ₑ esa c.equiv ∧ₑ esa c.equiv.symm⟩

/-- Produce a presentation as a semialgebraic set. -/
def saData : ETask :=
  SOME c : SAChart X, getE c

/-- Produce a presentation as a semialgebraic space. -/
def spaceData [TopologicalSpace X] : ETask :=
  FIND c : SAChart X, Continuous c.equiv ∧ Continuous c.equiv.symm

end OAI.NumberTheory.Transcendence.Effective
