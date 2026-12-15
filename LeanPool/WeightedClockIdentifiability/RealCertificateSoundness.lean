/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# C109 DRE20: soundness of real polynomial certificates

This module proves the algebraic certificate interface of DRE20, Sections 4 and 6.
The arbitrary coordinate is real. Coefficients may be rational or real algebraic
embedded into `ℝ`, but no root list, rationality condition, or square-free
condition is assumed for a competing coordinate.

The physical-model-to-polynomial implications and fixture arithmetic are separate
obligations; no such implication is assumed to follow from this module.
-/

@[expose] public section

namespace C109DRE20

open Polynomial

/-- A complete factor identity for a quadratic over `ℝ`. The factorization is
an identity of polynomials, not merely a check at the listed roots. The roots
may coincide and may be irrational. -/
structure QuadraticCover (Q : Polynomial ℝ) where
  /-- The first candidate root of the certificate equation. -/
  root₀ : ℝ
  /-- The second candidate root of the certificate equation. -/
  root₁ : ℝ
  coeff_two_ne : Q.coeff 2 ≠ 0
  factor : Q = C (Q.coeff 2) * (X - C root₀) * (X - C root₁)

/-- Every real zero of a fully factored quadratic is one of the two listed
factors, with no square-free or rational-root assumption. -/
theorem QuadraticCover.eval_eq_zero_iff {Q : Polynomial ℝ}
    (cover : QuadraticCover Q) (x : ℝ) :
    Q.eval x = 0 ↔ x = cover.root₀ ∨ x = cover.root₁ := by
  have hfactor : Q.eval x = (Q.coeff 2) * (x - cover.root₀) * (x - cover.root₁) := by
    simpa only [eval_mul, eval_C, eval_sub, eval_X] using
      congrArg (Polynomial.eval x) cover.factor
  rw [hfactor]
  constructor
  · intro hz
    rcases mul_eq_zero.mp hz with hleft | hright
    · rcases mul_eq_zero.mp hleft with hcoeff | hroot
      · exact False.elim (cover.coeff_two_ne hcoeff)
      · exact Or.inl (sub_eq_zero.mp hroot)
    · exact Or.inr (sub_eq_zero.mp hright)
  · intro hroot
    rcases hroot with hroot | hroot
    · rw [hroot]
      simp
    · rw [hroot]
      simp

/-- A declared polynomial division identity. Soundness requires the identity
itself; it does not depend on a computed root list or on the degree of `P`. -/
structure NecessaryRow (P F : Polynomial ℝ) where
  /-- The polynomial quotient in the certificate's division identity. -/
  quotient : Polynomial ℝ
  /-- The constant remainder term of the division identity. -/
  r0 : ℝ
  /-- The linear remainder term of the division identity. -/
  r1 : ℝ
  identity : F = P * quotient + C r0 + C r1 * X

/-- A necessary source polynomial and modulus imply the declared linear row
at every real coordinate, including irrational and repeated roots. -/
theorem NecessaryRow.sound {P F : Polynomial ℝ}
    (row : NecessaryRow P F) (u : ℝ)
    (hP : P.eval u = 0) (hF : F.eval u = 0) :
    row.r0 + row.r1 * u = 0 := by
  have hEval : F.eval u = P.eval u * row.quotient.eval u + row.r0 + row.r1 * u := by
    simpa only [eval_add, eval_mul, eval_C, eval_X] using
      congrArg (Polynomial.eval u) row.identity
  rw [hP, hF] at hEval
  simpa using hEval.symm

/-- Two necessary rows whose constant/linear coefficient determinant is
nonzero exclude every real zero of the modulus and both source polynomials. -/
structure RejectLeaf (P F G : Polynomial ℝ) where
  /-- The necessary row from the first source polynomial. -/
  rowA : NecessaryRow P F
  /-- The necessary row from the second source polynomial. -/
  rowB : NecessaryRow P G
  determinant_ne : rowA.r0 * rowB.r1 - rowB.r0 * rowA.r1 ≠ 0

theorem RejectLeaf.no_real_solution {P F G : Polynomial ℝ}
    (leaf : RejectLeaf P F G) (u : ℝ)
    (hP : P.eval u = 0) (hF : F.eval u = 0) (hG : G.eval u = 0) : False := by
  have hA := leaf.rowA.sound u hP hF
  have hB := leaf.rowB.sound u hP hG
  have hdet : leaf.rowA.r0 * leaf.rowB.r1 - leaf.rowB.r0 * leaf.rowA.r1 = 0 := by
    linear_combination leaf.rowB.r1 * hA - leaf.rowA.r1 * hB
  exact leaf.determinant_ne hdet

/-- A nonzero linear coefficient isolates any real coordinate satisfying the
modulus and source. Recovery guards are separate explicit obligations. -/
structure IsolateLeaf (P F : Polynomial ℝ) where
  /-- The indexed row of the certificate system. -/
  row : NecessaryRow P F
  slope_ne : row.r1 ≠ 0

/-- The candidate value checked against the real certificate equations. -/
noncomputable def IsolateLeaf.candidate {P F : Polynomial ℝ} (leaf : IsolateLeaf P F) : ℝ :=
  -leaf.row.r0 / leaf.row.r1

theorem IsolateLeaf.forces_candidate {P F : Polynomial ℝ}
    (leaf : IsolateLeaf P F) (u : ℝ)
    (hP : P.eval u = 0) (hF : F.eval u = 0) :
    u = leaf.candidate := by
  have hrow := leaf.row.sound u hP hF
  dsimp [candidate]
  apply (eq_div_iff leaf.slope_ne).2
  nlinarith

/-- Once separately checked at the isolated candidate, any recovery guard
transfers to an arbitrary real competitor satisfying the necessary equations. -/
theorem IsolateLeaf.guard_of_candidate {P F : Polynomial ℝ}
    (leaf : IsolateLeaf P F) (safe : ℝ → Prop)
    (hSafe : safe leaf.candidate) (u : ℝ)
    (hP : P.eval u = 0) (hF : F.eval u = 0) : safe u := by
  rw [leaf.forces_candidate u hP hF]
  exact hSafe

end C109DRE20
