/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PolynomialSignTableDeletion

/-! The real-polynomial kernel interface for Cohen–Hörmander elimination. -/

@[expose] public section


/-! Exact concrete-real CH lifting contract. This module defines a proposition;
it does not assert that proposition, add an axiom, or assume generic QE.
The analytic/combinatorial proof must furnish an actual term of `CHLifting`.
Symbolic finite-test induction may be developed with that term as an explicit
theorem parameter, so its remaining dependency stays visible. -/

noncomputable section

namespace C149.CohenHormander

open Polynomial C149.PolynomialSignTable

/-- The retained polynomials followed by the derivative of the current polynomial. -/
def lowerFamily (p : ℝ[X]) (rest : List ℝ[X]) : List ℝ[X] :=
  rest ++ [p.derivative]

/-- A remainder indexed by every lower-family member, with no assertion needed
at an identically-zero member. Multiplication by a positive scalar is allowed:
only exact sign equality at each actual root is used by the real kernel. -/
def RootRemainders (p : ℝ[X]) (qs : List ℝ[X])
    (rs : Fin qs.length → ℝ[X]) : Prop :=
  ∀ i : Fin qs.length, qs.get i ≠ 0 → ∀ t : ℝ,
    (qs.get i).eval t = 0 →
      SignType.sign (p.eval t) = SignType.sign ((rs i).eval t)

/-- The sole concrete-real lifting kernel required by the symbolic induction.
It has no coefficient degree, nonvanishing leading-coefficient, generic-root,
distinct-root or extra tail hypotheses. The augmented table supplies every
retained-boundary observation; real polynomial calculus supplies the cells. -/
def CHLifting : Prop :=
  ∀ (p p' : ℝ[X]) (rest rest' : List ℝ[X])
    (rs : Fin (lowerFamily p rest).length → ℝ[X])
    (rs' : Fin (lowerFamily p' rest').length → ℝ[X]),
    p.natDegree ≠ 0 → p'.natDegree ≠ 0 → rest.length = rest'.length →
    RootRemainders p (lowerFamily p rest) rs →
    RootRemainders p' (lowerFamily p' rest') rs' →
    SameTable (lowerFamily p rest ++ List.ofFn rs)
      (lowerFamily p' rest' ++ List.ofFn rs') →
    SameTable (p :: rest) (p' :: rest')


end C149.CohenHormander
