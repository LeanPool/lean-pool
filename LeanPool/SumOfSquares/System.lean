/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.SumSq

/-!
# Systems of polynomial constraints

A system `A : SoS.System σ` consists of polynomial inequalities `p ≥ 0`, one for each `p` in the
set `A.ineq`, and polynomial equalities `h = 0`, one for each `h` in the set `A.eq`, in the
variables `σ` with real coefficients. Sets, rather than lists, make the order and repetitions of
the constraints irrelevant.

* `SoS.System.ineqs s` and `SoS.System.eqs s`: the inequalities `p ≥ 0`, respectively the
  equalities `p = 0`, for `p ∈ s`. Systems combine with `∪`; `A ⊆ B` when every constraint of `A`
  is one of `B` (a partial order); `∅` has no constraints.
* `SoS.System.map φ A`: the system obtained by substituting the polynomials `φ j` for the
  variables.
* `SoS.sphereSystem ι`: the unit sphere `‖v‖² = 1`; `SoS.cubeSystem ι`: the hypercube `xᵢ² = 1`
  (`SoS.X_sq_sub_one_mem_cubeSystem`).
-/

@[expose] public section

namespace SoS

open MvPolynomial

/-- A system of polynomial constraints with real coefficients in the variables `σ`: the
inequalities `p ≥ 0` for `p ∈ A.ineq` and the equalities `h = 0` for `h ∈ A.eq`. -/
@[ext, use_set_notation_for_order] structure System (σ : Type*) where
  /-- The inequality constraints `p ≥ 0`. -/
  ineq : Set (MvPolynomial σ ℝ)
  /-- The equality constraints `h = 0`. -/
  eq : Set (MvPolynomial σ ℝ)

namespace System

variable {σ τ : Type*}

/-- The system with no constraints. -/
instance : EmptyCollection (System σ) := ⟨⟨∅, ∅⟩⟩

/-- The constraints of both systems. -/
instance : Max (System σ) := ⟨fun A B ↦ ⟨A.ineq ∪ B.ineq, A.eq ∪ B.eq⟩⟩

/-- `A ⊆ B`: every constraint of `A` is a constraint of `B`. -/
instance : PartialOrder (System σ) where
  le A B := A.ineq ⊆ B.ineq ∧ A.eq ⊆ B.eq
  le_refl _ := ⟨subset_rfl, subset_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := System.ext (h₁.1.antisymm h₂.1) (h₁.2.antisymm h₂.2)

/-- The inequalities `p ≥ 0` for `p ∈ s`. -/
def ineqs (s : Set (MvPolynomial σ ℝ)) : System σ := ⟨s, ∅⟩

/-- The equalities `p = 0` for `p ∈ s`. -/
def eqs (s : Set (MvPolynomial σ ℝ)) : System σ := ⟨∅, s⟩

/-- Substituting the polynomials `φ j` for the variables `j` in every constraint. -/
noncomputable def map (φ : σ → MvPolynomial τ ℝ) (A : System σ) : System τ :=
  ⟨aeval φ '' A.ineq, aeval φ '' A.eq⟩

variable {A B C : System σ} {s : Set (MvPolynomial σ ℝ)}

@[simp] theorem ineq_empty : (∅ : System σ).ineq = ∅ := rfl

@[simp] theorem eq_empty : (∅ : System σ).eq = ∅ := rfl

@[simp] theorem ineq_union : (A ∪ B).ineq = A.ineq ∪ B.ineq := rfl

@[simp] theorem eq_union : (A ∪ B).eq = A.eq ∪ B.eq := rfl

@[simp] theorem ineq_ineqs : (ineqs s).ineq = s := rfl

@[simp] theorem eq_ineqs : (ineqs s).eq = ∅ := rfl

@[simp] theorem ineq_eqs : (eqs s).ineq = ∅ := rfl

@[simp] theorem eq_eqs : (eqs s).eq = s := rfl

@[simp] theorem ineq_map (φ : σ → MvPolynomial τ ℝ) : (A.map φ).ineq = aeval φ '' A.ineq := rfl

@[simp] theorem eq_map (φ : σ → MvPolynomial τ ℝ) : (A.map φ).eq = aeval φ '' A.eq := rfl

@[simp] theorem map_empty (φ : σ → MvPolynomial τ ℝ) : (∅ : System σ).map φ = ∅ := by
  ext <;> simp [map]

@[simp] theorem map_ineqs (φ : σ → MvPolynomial τ ℝ) :
    (ineqs s).map φ = ineqs (aeval φ '' s) := by
  ext <;> simp [map, ineqs]

@[simp] theorem map_eqs (φ : σ → MvPolynomial τ ℝ) : (eqs s).map φ = eqs (aeval φ '' s) := by
  ext <;> simp [map, eqs]

@[simp] theorem map_union (φ : σ → MvPolynomial τ ℝ) : (A ∪ B).map φ = A.map φ ∪ B.map φ := by
  ext <;> simp [map, Set.image_union]

theorem subset_def : A ⊆ B ↔ A.ineq ⊆ B.ineq ∧ A.eq ⊆ B.eq := Iff.rfl

@[simp] theorem subset_union_left : A ⊆ A ∪ B := ⟨Set.subset_union_left, Set.subset_union_left⟩

@[simp] theorem subset_union_right : B ⊆ A ∪ B := ⟨Set.subset_union_right, Set.subset_union_right⟩

theorem union_subset (h₁ : A ⊆ C) (h₂ : B ⊆ C) : A ∪ B ⊆ C :=
  ⟨Set.union_subset h₁.1 h₂.1, Set.union_subset h₁.2 h₂.2⟩

@[simp] theorem union_subset_iff : A ∪ B ⊆ C ↔ A ⊆ C ∧ B ⊆ C :=
  ⟨fun h ↦ ⟨subset_union_left.trans h, subset_union_right.trans h⟩, fun h ↦ union_subset h.1 h.2⟩

@[simp] theorem empty_subset : (∅ : System σ) ⊆ A := ⟨Set.empty_subset _, Set.empty_subset _⟩

@[simp] theorem ineqs_subset_iff : ineqs s ⊆ A ↔ s ⊆ A.ineq := by
  simp [subset_def, ineqs]

@[simp] theorem eqs_subset_iff : eqs s ⊆ A ↔ s ⊆ A.eq := by
  simp [subset_def, eqs]

end System

/-- The unit sphere `‖v‖² = 1`. -/
noncomputable def sphereSystem (ι : Type*) [Fintype ι] : System ι :=
  System.eqs {∑ i, X i ^ 2 - 1}

/-- `‖v‖² - 1` is the equality of `SoS.sphereSystem ι`. -/
theorem sum_X_sq_sub_one_mem_sphereSystem {ι : Type*} [Fintype ι] :
    (∑ i, X i ^ 2 - 1 : MvPolynomial ι ℝ) ∈ (sphereSystem ι).eq :=
  rfl

/-- The hypercube `xᵢ² = 1`, for the variables `xᵢ = X i`. -/
noncomputable def cubeSystem (ι : Type*) : System ι :=
  System.eqs (Set.range fun i ↦ X i ^ 2 - 1)

/-- Every `xᵢ² - 1` is an equality of `SoS.cubeSystem ι`. -/
theorem X_sq_sub_one_mem_cubeSystem {ι : Type*} (i : ι) :
    (X i ^ 2 - 1 : MvPolynomial ι ℝ) ∈ (cubeSystem ι).eq :=
  ⟨i, rfl⟩

end SoS
