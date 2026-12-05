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
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# DRE9 §7: simultaneous polynomial nonvanishing in the positive orthant

Separate real witnesses certify that each polynomial is nonzero. Their
finite product cannot vanish on a box with infinite sides, in particular
on the strictly positive orthant. This file proves the abstract polynomial
ingredient only; it does not polynomialize physical branch certificates,
clear cofactor denominators, or prove a graph embedding witness.
-/

@[expose] public section

namespace CXS6106n.PositiveGenericSet

open scoped BigOperators
noncomputable section

variable {σ ι : Type*}

/-- A nonzero real multivariate polynomial cannot vanish on an entire
Cartesian box whose coordinate sets are infinite. Variable types may even
be infinite: each individual polynomial still has finite support. -/
theorem nonzero_has_nonzero_eval_in_box (p : MvPolynomial σ ℝ) (hp : p ≠ 0)
    (S : σ → Set ℝ) (hS : ∀ j, (S j).Infinite) :
    ∃ x : σ → ℝ, (∀ j, x j ∈ S j) ∧ MvPolynomial.eval x p ≠ 0 := by
  by_contra h
  push Not at h
  apply hp
  apply MvPolynomial.funext_set S hS
  intro x hx
  simpa using h x (fun j => hx j (Set.mem_univ j))

/-- Witnesses may differ and may have zero or negative coordinates. They
are used solely to certify the individual polynomial factors are nonzero. -/
theorem finite_product_nonzero (s : Finset ι) (P : ι → MvPolynomial σ ℝ)
    (hw : ∀ i ∈ s, ∃ x : σ → ℝ, MvPolynomial.eval x (P i) ≠ 0) :
    (∏ i ∈ s, P i) ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  obtain ⟨x, hx⟩ := hw i hi
  intro hP
  apply hx
  simp [hP]

/-- Separate witnesses suffice for simultaneous nonvanishing in EVERY box
with infinite sides. No simultaneous witness is a premise. -/
theorem simultaneous_nonvanishing_in_box (s : Finset ι)
    (P : ι → MvPolynomial σ ℝ)
    (hw : ∀ i ∈ s, ∃ x : σ → ℝ, MvPolynomial.eval x (P i) ≠ 0)
    (S : σ → Set ℝ) (hS : ∀ j, (S j).Infinite) :
    ∃ x : σ → ℝ, (∀ j, x j ∈ S j) ∧
      ∀ i ∈ s, MvPolynomial.eval x (P i) ≠ 0 := by
  classical
  obtain ⟨x, hx, hp⟩ := nonzero_has_nonzero_eval_in_box
    (∏ i ∈ s, P i) (finite_product_nonzero s P hw) S hS
  refine ⟨x, hx, ?_⟩
  have he : MvPolynomial.eval x (∏ i ∈ s, P i) =
      ∏ i ∈ s, MvPolynomial.eval x (P i) := map_prod _ _ _
  rw [he] at hp
  exact Finset.prod_ne_zero_iff.mp hp

/-- The finite-factor positive-orthant ingredient in DRE9 §7. In particular,
the individual real witnesses need not belong to the positive orthant. -/
theorem simultaneous_positive_nonvanishing (s : Finset ι)
    (P : ι → MvPolynomial σ ℝ)
    (hw : ∀ i ∈ s, ∃ x : σ → ℝ, MvPolynomial.eval x (P i) ≠ 0) :
    ∃ x : σ → ℝ, (∀ j, 0 < x j) ∧
      ∀ i ∈ s, MvPolynomial.eval x (P i) ≠ 0 :=
  simultaneous_nonvanishing_in_box s P hw (fun _ => Set.Ioi 0)
    (fun _ => Set.Ioi_infinite 0)

/-- A finite family version with the exact arbitrary-real witness premise. -/
theorem finite_family_simultaneous_positive [Finite ι]
    (P : ι → MvPolynomial σ ℝ)
    (hw : ∀ i, ∃ x : σ → ℝ, MvPolynomial.eval x (P i) ≠ 0) :
    ∃ x : σ → ℝ, (∀ j, 0 < x j) ∧
      ∀ i, MvPolynomial.eval x (P i) ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  simpa using simultaneous_positive_nonvanishing Finset.univ P (fun i _ => hw i)

/-- The actual set of positive assignments where all the chosen factors
are nonzero. Its Euclidean openness needs only finite variable/factor types. -/
def positiveGoodSet (P : ι → MvPolynomial σ ℝ) : Set (σ → ℝ) :=
  {x | (∀ j, 0 < x j) ∧ ∀ i, MvPolynomial.eval x (P i) ≠ 0}

theorem positiveGoodSet_isOpen [Finite σ] [Finite ι]
    (P : ι → MvPolynomial σ ℝ) : IsOpen (positiveGoodSet P) := by
  have hpos : IsOpen {x : σ → ℝ | ∀ j, 0 < x j} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have hpoly : IsOpen {x : σ → ℝ | ∀ i, MvPolynomial.eval x (P i) ≠ 0} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_ne_fun (MvPolynomial.continuous_eval (P i)) continuous_const
  exact hpos.inter hpoly

theorem positiveGoodSet_nonempty [Finite ι]
    (P : ι → MvPolynomial σ ℝ)
    (hw : ∀ i, ∃ x : σ → ℝ, MvPolynomial.eval x (P i) ≠ 0) :
    (positiveGoodSet P).Nonempty :=
  finite_family_simultaneous_positive P hw

/-- One substantial joined conclusion: the finite family has a nonempty
open positive locus, using only separately supplied real nonzero witnesses. -/
theorem nonempty_open_positive_locus [Finite σ] [Finite ι]
    (P : ι → MvPolynomial σ ℝ)
    (hw : ∀ i, ∃ x : σ → ℝ, MvPolynomial.eval x (P i) ≠ 0) :
    IsOpen (positiveGoodSet P) ∧ (positiveGoodSet P).Nonempty :=
  ⟨positiveGoodSet_isOpen P, positiveGoodSet_nonempty P hw⟩

end
end CXS6106n.PositiveGenericSet
