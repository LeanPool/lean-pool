/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeFiniteCoordinateGeometry
import Mathlib.Tactic.FinCases

/-! # Exact insertion of a native coordinate direction in a coefficient table -/
@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every native increment decomposes in the actual trap, spring and
quartic coordinate directions. -/
theorem nativeGraphBasis_expansion (v : NativeGraphParams) :
    (∑ i : Fin 3, nativeGraphCoord i v • nativeGraphBasis i) = v := by
  rw [Fin.sum_univ_three]
  rcases v with ⟨a, k, u⟩
  ext <;> simp [nativeGraphCoord, nativeGraphBasis]

/-- Equality of continuous linear fields can be tested on the three
literal native physical coordinate directions. -/
theorem nativeGraphCLM_ext_basis {A B : NativeGraphParams →L[ℝ] F}
    (h : ∀ i, A (nativeGraphBasis i) = B (nativeGraphBasis i)) : A = B := by
  apply DFunLike.ext
  intro v
  rw [← nativeGraphBasis_expansion v]
  simp only [map_sum, map_smul]
  exact sum_congr rfl (fun i _ ↦ by rw [h i])

/-- Inserting the new physical coordinate at the head of the assembled
multilinear map is exactly the finite-coordinate table with that prefix.
This seats the derivative insertion expected by the joint Taylor API. -/
theorem nativeGraphAssemble_curry_basis (n : ℕ) (C : (Fin (n + 1) → Fin 3) → F) (i : Fin 3) :
    (nativeGraphAssemble (n + 1) C).curryLeft (nativeGraphBasis i) =
      nativeGraphAssemble n (fun j ↦ C (Fin.cons i j)) := by
  classical
  apply DFunLike.ext
  intro v
  change nativeGraphAssemble (n + 1) C (Fin.cons (α := fun _ : Fin (n + 1) ↦
    NativeGraphParams) (nativeGraphBasis i) v) = _
  rw [nativeGraphAssemble_apply, nativeGraphAssemble_apply]
  let f (a : Fin (n + 1) → Fin 3) :=
    (∏ j, nativeGraphCoord (a j) ((Fin.cons (α := fun _ : Fin (n + 1) ↦ NativeGraphParams)
      (nativeGraphBasis i) v) j)) • C a
  change (∑ a, f a) = _
  have h : (∑ a, f a) = ∑ ij : Fin 3 × (Fin n → Fin 3), f (Fin.cons ij.1 ij.2) := by
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 3)
    apply Fintype.sum_equiv e.symm
    intro x
    exact congrArg f (e.apply_symm_apply x).symm
  rw [h, Fintype.sum_prod_type]
  simp only [f, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, nativeGraphCoord_basis]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, one_mul]
  · intro j _ hj
    simp only [ite_eq_right hj, zero_mul, zero_smul, Finset.sum_const_zero]
  · simp

end C173.Call47
