/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.Data.Fin.VecNotation

/-!
# Four-term plane curves

We work on the affine chart `[1:x:y:-1-x-y]`, which contains the boundary
complement. The irreducible projective curves not contained in the boundary
are thus specified by irreducible bivariate polynomials whose loci meet the
boundary complement (take the projective closure). We normalize leading
coefficient lex to one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

/-- The polynomial ring in two variables over the fixed algebraic closure. -/
abbrev Poly := MvPolynomial (Fin 2) K

/-- The four zero-sum coordinates of the affine chart with first coordinate equal to one. -/
def coords {R : Type} [CommRing R] (x : Fin 2 → R) : Fin 4 → R :=
  ![1, x 0, x 1, -1 - x 0 - x 1]

/-- The affine chart restricted to tuples whose four coordinates are all nonzero. -/
def U (x : Fin 2 → K) : Prop :=
  ∀ i, coords x i ≠ 0

/-- The zero set of the polynomial inside the open affine chart. -/
def locus (p : Poly) : Set (Fin 2 → K) :=
  {x | U x ∧ MvPolynomial.eval x p = 0}

/-- An irreducible plane equation normalized to have lexicographic leading coefficient one. -/
structure PlaneCurve (p : Poly) : Prop where
  irr : Irreducible p
  monic : MonomialOrder.lex.leadingCoeff p = 1
  meets : (locus p).Nonempty

/-- Curves encoded as above. -/
@[ext] structure Curve where
  /-- The normalized irreducible equation defining the curve. -/
  poly : Poly
  valid : PlaneCurve poly

/-- Plane degree. -/
def Curve.m (s : Curve) : ℕ := s.poly.totalDegree

end OAI.NumberTheory.Vojta.Unbounded.Four
