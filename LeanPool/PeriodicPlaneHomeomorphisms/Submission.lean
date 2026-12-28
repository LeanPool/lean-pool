/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PeriodicPlaneHomeomorphisms.FiniteGroups
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanPool.PeriodicPlaneHomeomorphisms
open Complex Filter Topology

public theorem problem_degree_eq_iff :
    ∀ {g : ℂ ≃ₜ ℂ} {u : ℤˣ},
      degree g = u ↔ HasWindingNumber (cocompact ℂ) 0 g (u : ℤ) :=
  degree_eq_iff

public theorem problem_hasWindingNumber_nhdsNE_degree :
    ∀ (g : ℂ ≃ₜ ℂ) (a : ℂ),
      HasWindingNumber (𝓝[≠] a) a (fun w => g w - g a) (degree g : ℤ) :=
  hasWindingNumber_nhdsNE_degree

public theorem problem_degree_conj :
    degree conjCLE.toHomeomorph = -1 :=
  degree_conj

public theorem problem_eq_one_of_two_fixed :
    ∀ {g : ℂ ≃ₜ ℂ}, IsOfFinOrder g → degree g = 1 →
      ∀ {a x : ℂ}, x ≠ a → g a = a → g x = x → g = 1 :=
  eq_one_of_two_fixed

public theorem problem_eq_one_of_forall_mem_open :
    ∀ {g : ℂ ≃ₜ ℂ}, IsOfFinOrder g → ∀ {U : Set ℂ},
      IsOpen U → U.Nonempty → (∀ z ∈ U, g z = z) → g = 1 :=
  eq_one_of_forall_mem_open

public theorem problem_existsUnique_fixed :
    ∀ {g : ℂ ≃ₜ ℂ},
      IsOfFinOrder g → degree g = 1 → g ≠ 1 → ∃! z, g z = z :=
  existsUnique_fixed

public theorem problem_mul_self_of_degree_eq_neg_one :
    ∀ {g : ℂ ≃ₜ ℂ},
      IsOfFinOrder g → degree g = -1 → g * g = 1 :=
  mul_self_of_degree_eq_neg_one

public theorem problem_existsUnique_smul_eq :
    ∀ {D : Type*} [TopologicalSpace D] (φ : D ≃ₜ ℂ)
      (Γ : Type*) [Group Γ] [MulAction Γ D] [ContinuousConstSMul Γ D] [Finite Γ] [FaithfulSMul Γ D],
      orientationPreserving φ Γ ≠ ⊥ → ∃! x : D, ∀ γ : Γ, γ • x = x :=
  existsUnique_smul_eq

public theorem problem_isCyclic_orientationPreserving :
    ∀ {D : Type*} [TopologicalSpace D] (φ : D ≃ₜ ℂ)
      (Γ : Type*) [Group Γ] [MulAction Γ D] [ContinuousConstSMul Γ D] [Finite Γ] [FaithfulSMul Γ D],
      IsCyclic (orientationPreserving φ Γ) :=
  isCyclic_orientationPreserving

public theorem problem_nonempty_mulEquiv_dihedralGroup :
    ∀ {D : Type*} [TopologicalSpace D] (φ : D ≃ₜ ℂ)
      (Γ : Type*) [Group Γ] [MulAction Γ D] [ContinuousConstSMul Γ D] [Finite Γ] [FaithfulSMul Γ D],
      orientationPreserving φ Γ ≠ ⊤ →
        Nonempty (Γ ≃* DihedralGroup (Nat.card (orientationPreserving φ Γ))) :=
  nonempty_mulEquiv_dihedralGroup

public theorem problem_isCyclic_or_dihedral :
    ∀ {D : Type*} [TopologicalSpace D] (_ : D ≃ₜ ℂ)
      (Γ : Type*) [Group Γ] [MulAction Γ D] [ContinuousConstSMul Γ D] [Finite Γ] [FaithfulSMul Γ D],
      IsCyclic Γ ∨ ∃ n, 0 < n ∧ Nonempty (Γ ≃* DihedralGroup n) :=
  isCyclic_or_dihedral
