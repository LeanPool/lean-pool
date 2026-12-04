/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import Mathlib.Tactic.TypeStar
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Batch 3 file, repaired.
-/

@[expose] public section

open Polynomial

namespace ExpAlpha

theorem natDegree_det_le {K : Type*} [Field K] {d : ℕ} (A : Matrix (Fin d) (Fin d) K[X]) (H : ℕ)
    (hA : ∀ i j, (A i j).natDegree ≤ H) : A.det.natDegree ≤ d * H := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i : Fin d, (A (σ i) i).natDegree ≤ ∑ _i : Fin d, H :=
        Finset.sum_le_sum (fun i _ => hA _ _)
    _ = d * H := by simp

/-- The differential operator `P ↦ P′ + ωP` for an exponential with exponent `ω`. -/
noncomputable def twist {K : Type*} [Field K] (ω : K) (P : K[X]) : K[X] :=
  derivative P + C ω * P

theorem natDegree_twist_le {K : Type*} [Field K] (ω : K) (P : K[X]) :
    (twist ω P).natDegree ≤ P.natDegree := by
  unfold twist
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)
  · exact Polynomial.natDegree_C_mul_le ω P

theorem natDegree_iterate_twist_le {K : Type*} [Field K] (ω : K) (P : K[X]) (m : ℕ) :
    ((twist ω)^[m] P).natDegree ≤ P.natDegree := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (natDegree_twist_le ω _).trans ih

end ExpAlpha
