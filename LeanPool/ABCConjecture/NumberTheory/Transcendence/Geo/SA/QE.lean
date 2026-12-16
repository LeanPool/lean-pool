/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.SA.Defs
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Quantifier-free formulas and the QE node -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Geo.SA

/-- Finite Boolean combination of polynomial sign conditions over the
coefficient ring. This is the direct definition of semialgebraic. -/
inductive QF {R : Type*} [CommRing R] (e : R →+* ℝ)
    {ι : Type*} : ((ι → ℝ) → Prop) → Prop where
  | pos (f : MvPolynomial ι R) : QF e (fun x => 0 < f.eval₂ e x)
  | and {p q} : QF e p → QF e q → QF e (fun x => p x ∧ q x)
  | not {p} : QF e p → QF e (fun x => ¬p x)

/-- Node for real quantifier elimination. -/
class QE : Prop where
  elim {n : ℕ} {k : Set ℝ} {p : (Fin n → ℝ) → Prop} :
    Raw k p → QF (Subring.closure k).subtype p

end OAI.NumberTheory.Transcendence.Geo.SA
