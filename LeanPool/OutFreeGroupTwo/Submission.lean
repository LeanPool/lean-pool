/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.OutFreeGroupTwo.OuterAutomorphisms
public import LeanPool.OutFreeGroupTwo.ModularPresentation
public import LeanPool.OutFreeGroupTwo.Commutator
public import LeanPool.OutFreeGroupTwo.FiniteOrder
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanPool.OutFreeGroupTwo
open ModularGroup (S T)
open scoped MatrixGroups

public theorem problem_closure_moves :
    Subgroup.closure {swap, invFirst, move} = ⊤ :=
  closure_moves

public theorem problem_toGL_surjective :
    Function.Surjective (toGL (α := Fin 2)) :=
  toGL_surjective

public theorem problem_ker_toGL :
    (toGL (α := Fin 2)).ker = (MulAut.conj (G := FreeGroup (Fin 2))).range :=
  ker_toGL

public theorem problem_outEquiv_mk :
    ∀ φ : MulAut (FreeGroup (Fin 2)), outEquiv (QuotientGroup.mk φ) = toGL φ :=
  outEquiv_mk

public theorem problem_abelianizationEquiv_T :
    abelianizationEquiv (Group.Abelianization.of ModularGroup.T) = .ofAdd 1 :=
  abelianizationEquiv_T

public theorem problem_exists_apply_commutator :
    ∀ φ : MulAut (FreeGroup (Fin 2)),
      ∃ w, φ commutator = w * commutator ^ detAut φ * w⁻¹ :=
  exists_apply_commutator

public theorem problem_mem_commutatorStabilizer_iff :
    ∀ {φ : MulAut (FreeGroup (Fin 2))},
      φ ∈ commutatorStabilizer ↔
        (Subgroup.zpowers commutator).map φ.toMonoidHom = Subgroup.zpowers commutator :=
  mem_commutatorStabilizer_iff

public theorem problem_stabilizerToGL_surjective :
    Function.Surjective stabilizerToGL :=
  stabilizerToGL_surjective

public theorem problem_ker_stabilizerToGL :
    stabilizerToGL.ker =
      Subgroup.zpowers ⟨MulAut.conj commutator, conj_commutator_mem⟩ :=
  ker_stabilizerToGL

public theorem problem_zpow_conj_commutator_injective :
    Function.Injective fun k : ℤ => MulAut.conj commutator ^ k :=
  zpow_conj_commutator_injective

public theorem problem_mul_conj_commutator_mul_inv :
    ∀ {φ : MulAut (FreeGroup (Fin 2))}, φ ∈ commutatorStabilizer →
      φ * MulAut.conj commutator * φ⁻¹ = MulAut.conj commutator ^ detAut φ :=
  mul_conj_commutator_mul_inv

public theorem problem_isConj_of_isOfFinOrder :
    ∀ {A : SL(2, ℤ)}, IsOfFinOrder A →
      A = 1 ∨ A = -1 ∨ IsConj A S ∨ IsConj A S⁻¹ ∨ IsConj A (T * S) ∨ IsConj A (T * S)⁻¹ ∨
        IsConj A ((T * S) ^ 2) ∨ IsConj A ((T * S) ^ 2)⁻¹ :=
  isConj_of_isOfFinOrder

public theorem problem_isConj_S_xor :
    ∀ {A : SL(2, ℤ)}, orderOf A = 4 →
      Xor (IsConj A S) (IsConj A S⁻¹) :=
  isConj_S_xor

public theorem problem_isConj_U_xor :
    ∀ {A : SL(2, ℤ)}, orderOf A = 6 →
      Xor (IsConj A (T * S)) (IsConj A (T * S)⁻¹) :=
  isConj_U_xor

public theorem problem_isConj_U_sq_xor :
    ∀ {A : SL(2, ℤ)}, orderOf A = 3 →
      Xor (IsConj A ((T * S) ^ 2)) (IsConj A ((T * S) ^ 2)⁻¹) :=
  isConj_U_sq_xor
