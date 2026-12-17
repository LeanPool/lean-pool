/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahil Banthia
-/
/-
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the Lean module system and Lean Pool’s Dirichlet nonvanishing statement.
-/

module

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Sandwich
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Orthogonality of characters, at the level of `ψ₁`

`residueClass a n = φ(q)⁻¹ ∑_χ χ(a)⁻¹ χ(n) Λ(n)` (Mathlib `residueClass_apply`), so `ψ₁` of the
residue class is the character average of the `ψ₁(·, χ)`. Averages of uniformly bounded errors
stay bounded by the same constant (there are `φ(q)` characters).
-/

@[expose] public noncomputable section

open Complex
open scoped ArithmeticFunction.vonMangoldt

namespace ErdosGRH

theorem psi1R_residueClass_eq {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (y : ℝ) :
    (psi1R (ArithmeticFunction.vonMangoldt.residueClass a) y : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * psi1 (fun n ↦ χ n *
        (Λ n : ℂ)) y := by
  unfold psi1R psi1
  push_cast
  simp_rw [ArithmeticFunction.vonMangoldt.residueClass_apply ha]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun χ _ ↦ Finset.sum_congr rfl (fun n _ ↦ ?_))
  ring

theorem card_dirichletCharacter (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

theorem norm_average_le {q : ℕ} [NeZero q] (a : ZMod q) (z : DirichletCharacter ℂ q → ℂ) {B : ℝ}
    (hz : ∀ χ, ‖z χ‖ ≤ B) :
    ‖(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * z χ‖ ≤ B := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hsum : ‖∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * z χ‖ ≤ q.totient * B := by
    calc ‖∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * z χ‖
        ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ a⁻¹ * z χ‖ := norm_sum_le _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, B := by
          refine Finset.sum_le_sum (fun χ _ ↦ ?_)
          rw [norm_mul]
          calc ‖χ a⁻¹‖ * ‖z χ‖ ≤ 1 * B :=
                mul_le_mul (χ.norm_le_one _) (hz χ) (norm_nonneg _) zero_le_one
            _ = B := one_mul B
      _ = q.totient * B := by
          rw [Finset.sum_const, Finset.card_univ, card_dirichletCharacter, nsmul_eq_mul]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (q.totient : ℝ)⁻¹ * ‖∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * z χ‖
      ≤ (q.totient : ℝ)⁻¹ * (q.totient * B) := by gcongr
    _ = B := by field_simp

/-- Only `χ = 1` carries the main term. -/
theorem sum_char_inv_mul_ite_one {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (if χ = 1 then (1 : ℂ) else 0) = 1 := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (1 : DirichletCharacter ℂ q), ite_eq_left (Finset.mem_univ _)]
  obtain ⟨u, rfl⟩ := ha
  apply MulChar.one_apply
  rw [ZMod.inv_coe_unit]
  exact Units.isUnit _

end ErdosGRH
