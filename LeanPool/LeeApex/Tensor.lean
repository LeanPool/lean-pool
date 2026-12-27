/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Palette
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Random symmetric sums indexed by the univariate functions on a vertex. -/

@[expose] public section

noncomputable section
open Finset Module
namespace Apex

variable {n : ℕ} {K H : Type} [CommSemiring K] [AddCommMonoid H] [Module K H] [Fintype H]

open scoped Classical in
/-- Colouring of vertex sets by evaluating a function against a tensor of linear forms. -/
def tensor (v : Fin n → Dual K H) (c : H → K) : Colouring n K :=
  fun e => ∑ g, c g * ∏ x ∈ e, v x g

open scoped Classical in
/-- Linear map extracting the three functions associated with the triangle's rows. -/
def restrictRows (v : Fin 9 → Dual K H) : (H → K) →ₗ[K] (Fin 3 → H) where
  toFun c i := ∑ g, (c g * ∏ j ∈ row i, v j g) • g
  map_add' c d := by
    funext i
    simp only [Pi.add_apply, add_mul, add_smul, sum_add_distrib]
  map_smul' b c := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc,
      Finset.smul_sum, mul_smul]

end Apex
