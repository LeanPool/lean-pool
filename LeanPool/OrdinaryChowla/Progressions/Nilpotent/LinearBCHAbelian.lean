/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import Mathlib.Algebra.Lie.BaseChange
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHNonlinearRemainder

/-! # Linear BCH Abelian -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

theorem linearMap_lieBCH_eq_add {L V : Type*} [LieRing L] [LieAlgebra ℚ L]
    [AddCommGroup V] [Module ℚ V] (f : L →ₗ[ℚ] V)
    (hf : ∀ x y : L, f ⁅x, y⁆ = 0) {s : ℕ} (hs : 1 ≤ s) (a b : L) :
    f (lieBCH s a b) = f a + f b := by
  let : LieRing V := {
    toAddCommGroup := inferInstance
    bracket := fun _ _ => 0
    add_lie := fun _ _ _ => (add_zero 0).symm
    lie_add := fun _ _ _ => (add_zero 0).symm
    lie_self := fun _ => rfl
    leibniz_lie := fun _ _ _ => (add_zero 0).symm }
  let : LieAlgebra ℚ V := {
    toModule := inferInstance
    lie_smul := fun t _ _ => (smul_zero t).symm }
  let : IsLieAbelian V := ⟨fun _ _ => rfl⟩
  let φ : L →ₗ⁅ℚ⁆ V := { f with map_lie' := fun {x y} => hf x y }
  exact (map_lieBCH φ s a b).trans (lieBCH_eq_add_of_isLieAbelian hs (f a) (f b))

theorem linearMap_baseChange_lie_eq_zero {L V : Type*} [LieRing L] [LieAlgebra ℚ L]
    [AddCommGroup V] [Module ℚ V] (f : L →ₗ[ℚ] V)
    (hf : ∀ x y : L, f ⁅x, y⁆ = 0) (a b : ℝ ⊗[ℚ] L) :
    f.baseChange ℝ ⁅a, b⁆ = 0 := by
  induction a using TensorProduct.inductionOn with
  | tmul a x =>
    induction b using TensorProduct.inductionOn with
    | tmul b y =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.baseChange_tmul, hf,
        TensorProduct.tmul_zero]
    | add b c hb hc => rw [lie_add, map_add, hb, hc, add_zero]
  | add a b ha hb => rw [add_lie, map_add, ha, hb, add_zero]

theorem linearMap_baseChange_lieBCH_eq_add {L V : Type*} [LieRing L] [LieAlgebra ℚ L]
    [AddCommGroup V] [Module ℚ V] (f : L →ₗ[ℚ] V)
    (hf : ∀ x y : L, f ⁅x, y⁆ = 0) {s : ℕ} (hs : 1 ≤ s) (a b : ℝ ⊗[ℚ] L) :
    f.baseChange ℝ (lieBCH s a b) = f.baseChange ℝ a + f.baseChange ℝ b :=
  linearMap_lieBCH_eq_add ((f.baseChange ℝ).restrictScalars ℚ)
    (linearMap_baseChange_lie_eq_zero f hf) hs a b

end Erdos3

end

end OAI
