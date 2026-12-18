/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Geometry.SupportedCubeEquivTransport

/-! # Unit bounds on normalized Gowers norms -/

@[expose] public section
open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype B] [DecidableEq B]
  {φ : A →+ B} {Q : Finset A}

omit [DecidableEq B] [Fintype B] in
/-- Unit-bounded entries give a unit-bounded normalized Gowers power.
The interval or finite support may be empty. -/
theorem finiteSupportGowersNorm_pow_le_one_of_embedding [Finite B]
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (f : A → ℂ)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) :
    finiteSupportGowersNorm (j + 1) Q f ^ (2 ^ (j + 1)) ≤ 1 := by
  classical
  let _ := Fintype.ofFinite B
  rw [finiteSupportGowersNorm_eq_restricted hφ, restrictedGowersNorm_imageExtension_pow hφ]
  let X := SupportedCube (j + 1) (Q : Set A)
  by_cases hX : Nat.card X = 0
  · rw [hX, Nat.cast_zero, div_zero]
    exact zero_le_one
  have hpos : (0 : ℝ) < Nat.card X := by exact_mod_cast Nat.pos_of_ne_zero hX
  rw [div_le_iff₀ hpos, one_mul]
  apply (Complex.re_le_norm _).trans
  unfold supportedCubeSum
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _p : X, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      simp only [mixedCubeProduct, norm_prod, conjugationPower_norm]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun ω _ => hf _ (p.property ω))
    _ = _ := by simp [Nat.card_eq_fintype_card]

omit [DecidableEq B] [Fintype B] in
/-- The normalized Gowers norm of a one-bounded sequence is at most one. -/
theorem finiteSupportGowersNorm_le_one_of_embedding [Finite B]
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (f : A → ℂ)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) :
    finiteSupportGowersNorm (j + 1) Q f ≤ 1 := by
  classical
  let _ := Fintype.ofFinite B
  apply le_of_pow_le_pow_left₀ (pow_ne_zero (j + 1) (by decide : (2 : ℕ) ≠ 0)) zero_le_one
  rw [one_pow]
  exact finiteSupportGowersNorm_pow_le_one_of_embedding hφ j f hf

end Chowla.Direct
