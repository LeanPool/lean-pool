/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187NativeGraphBasics

/-! Positive real ambient inverses on the native bounded-cutoff graph. -/

@[expose] public section

open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "Graph" => oscillatorHilbertGraph N M ωx ωy
local notation "State" => ConfigurationL2 N M
local notation "J" => oscillatorHilbertState N M ωx ωy

private theorem exists_cutoff_mass_inverse {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (j : E →L[ℝ] H) (hProj : ∀ x, ‖j x‖ ≤ ‖x‖)
    {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ z, (1 / 4 : ℝ) * ‖z‖ * ‖z‖ ≤ B z z)
    (hSym : ∀ x y, B x y = B y x) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C : E →L[ℝ] E →L[ℝ] ℝ, ∃ S : H →L[ℝ] E,
      (∀ x y, C x y = B x y + q * ⟪j x, j y⟫_ℝ) ∧
      (∀ x y, C x y = C y x) ∧
      (∀ z, (1 / 4 : ℝ) * ‖z‖ * ‖z‖ ≤ C z z) ∧
      (∀ f y, C (S f) y = ⟪f, j y⟫_ℝ) := by
  let Q : LinearMap.BilinForm ℝ E := weakGraphInnerPull (j).toLinearMap
  have hBound (x y : E) : ‖Q x y‖ ≤ 1 * ‖x‖ * ‖y‖ := by
    have hRead : Q x y = ⟪j x, j y⟫_ℝ := weakGraphInnerPull_apply (j).toLinearMap x y
    rw [hRead, Real.norm_eq_abs, one_mul]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hProj x) (hProj y) (norm_nonneg _) (norm_nonneg _))
  let P : E →L[ℝ] E →L[ℝ] ℝ := Q.mkContinuous₂ 1 hBound
  let C : E →L[ℝ] E →L[ℝ] ℝ := B + q • P
  have hRead (x y : E) : C x y = B x y + q * ⟪j x, j y⟫_ℝ := by
    have hP : P x y = ⟪j x, j y⟫_ℝ := weakGraphInnerPull_apply (j).toLinearMap x y
    change B x y + q * P x y = B x y + q * ⟪j x, j y⟫_ℝ
    exact congrArg (fun a : ℝ => B x y + q * a) hP
  have hC (z : E) : (1 / 4 : ℝ) * ‖z‖ * ‖z‖ ≤ C z z :=
    (hB z).trans ((le_add_of_nonneg_right (mul_nonneg hq real_inner_self_nonneg)).trans_eq
      (hRead z z).symm)
  have hCcoer : IsCoercive C := ⟨1 / 4, by norm_num, hC⟩
  have hSolver := exists_weakGraphBilin_solver (X := E) (H := H) hCcoer j
  rcases hSolver with ⟨S, hS⟩
  have hCSym (x y : E) : C x y = C y x := by
    have hmass : q * ⟪j x, j y⟫_ℝ = q * ⟪j y, j x⟫_ℝ :=
      congrArg (q * ·) (real_inner_comm _ _)
    exact (hRead x y).trans ((congrArg₂ (· + ·) (hSym x y) hmass).trans (hRead y x).symm)
  exact ⟨C, S, hRead, hCSym, hC, hS⟩

/-- A larger mass shift has an exact weak inverse for the same bounded physical form. -/
theorem exists_native_cutoff_mass_inverse
    {B : Graph →L[ℝ] Graph →L[ℝ] ℝ}
    (hB : ∀ z, (1 / 4 : ℝ) * ‖z‖ * ‖z‖ ≤ B z z)
    (hSym : ∀ x y, B x y = B y x) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C : Graph →L[ℝ] Graph →L[ℝ] ℝ, ∃ S : State →L[ℝ] Graph,
      (∀ x y, C x y = B x y + q * ⟪J x, J y⟫_ℝ) ∧
      (∀ x y, C x y = C y x) ∧
      (∀ z, (1 / 4 : ℝ) * ‖z‖ * ‖z‖ ≤ C z z) ∧
      (∀ f y, C (S f) y = ⟪f, J y⟫_ℝ) := by
  have hProj (x : Graph) : ‖J x‖ ≤ ‖x‖ := by
    change ‖x.val.fst‖ ≤ ‖x.val‖
    exact WithLp.norm_fst_le _ x.val
  exact exists_cutoff_mass_inverse J hProj hB hSym hq

end C187.PassB
