/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualHostGround
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots

/-! Appendix E: Actual Host Field. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Set Polynomial
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- The relative algebraic closure of the host ground field in the reals. -/
def actualHostField (Γ : Subgroup PGL(2, ℝ)) : IntermediateField (actualHostGround Γ) ℝ :=
  algebraicClosure (actualHostGround Γ) ℝ

private theorem countable_polynomials_from_coefficients (K : Type*) [Field K] [Countable K] :
    Countable (Polynomial K) := by
  let strata (n : ℕ) : Set (Polynomial K) := {p | p.natDegree ≤ n}
  have hs (n : ℕ) : (strata n).Countable := by
    let encode (p : strata n) : Fin (n + 1) → K := fun i => p.val.coeff i
    have hinj : Function.Injective encode := by
      intro p q hpq
      apply Subtype.ext
      apply (Polynomial.ext_iff_natDegree_le
        (show p.val.natDegree ≤ n from p.property)
        (show q.val.natDegree ≤ n from q.property)).2
      intro i hi
      exact congrFun hpq (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (n + 1))
    exact Set.countable_coe_iff.mp hinj.countable
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion hs).mono
  intro p _
  exact Set.mem_iUnion.2 ⟨p.natDegree, show p.natDegree ≤ p.natDegree from le_rfl⟩

private theorem countable_algebraic_reals_from_finite_roots (K : Type*) [Field K] [Countable K]
    [Algebra K ℝ] : ({x : ℝ | IsAlgebraic K x} : Set ℝ).Countable := by
  let _ : Countable (Polynomial K) := countable_polynomials_from_coefficients K
  let P := {p : Polynomial K // p ≠ 0}
  have hr (p : P) : (p.val.rootSet ℝ).Countable := (p.val.rootSet_finite ℝ).countable
  apply (Set.countable_iUnion hr).mono
  intro x hx
  obtain ⟨p, hp, hEval⟩ := (show IsAlgebraic K x from hx)
  have hMap : p.map (algebraMap K ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K ℝ).injective).2 hp
  exact Set.mem_iUnion.2 ⟨⟨p, hp⟩, Polynomial.mem_rootSet'.2 ⟨hMap, hEval⟩⟩

theorem actual_host_field_countable (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] : Countable (actualHostField Γ) := by
  let _ : Countable (actualHostGround Γ) := actual_host_ground_countable Γ
  have hs : (actualHostField Γ : Set ℝ).Countable :=
    (countable_algebraic_reals_from_finite_roots (actualHostGround Γ)).mono
      fun _ hx => mem_algebraicClosure_iff.mp hx
  exact hs.to_subtype

theorem actual_host_entry_mem (Γ : Subgroup PGL(2, ℝ)) (g : Γ) (i j : Fin 3) :
    actualDeckMatrix (g : PGL(2, ℝ)) i j ∈ actualHostField Γ :=
  (actualHostField Γ).algebraMap_mem
    (⟨actualDeckMatrix (g : PGL(2, ℝ)) i j, actual_host_ground_entry_mem Γ g i j⟩ :
      actualHostGround Γ)

theorem actual_host_field_relatively_closed (Γ : Subgroup PGL(2, ℝ)) (x : ℝ)
    (hx : IsAlgebraic (actualHostField Γ) x) : x ∈ actualHostField Γ := by
  change IsAlgebraic (algebraicClosure (actualHostGround Γ) ℝ) x at hx
  change x ∈ algebraicClosure (actualHostGround Γ) ℝ
  exact mem_algebraicClosure_iff'.2
    (isIntegral_trans (R := actualHostGround Γ)
      (A := algebraicClosure (actualHostGround Γ) ℝ) x hx.isIntegral)

theorem actual_host_field_nonzero_scalar (Γ : Subgroup PGL(2, ℝ))
    (X : Matrix (Fin 3) (Fin 3) (actualHostField Γ)) (hX : X ≠ 0) :
    ∃ u v : ℍ, coverScalar u v (X.map (fun x => (x : ℝ))) ≠ 0 := by
  apply original_scalar_not_identically_zero
  intro h
  apply hX
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  exact congrArg (fun M : CoverMatrix => M i j) h

end
end C179Cover
