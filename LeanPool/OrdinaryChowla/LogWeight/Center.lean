/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LogWeight.Estimate
public import LeanPool.OrdinaryChowla.LogWeight.Rates
public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.PsiAP
public import LeanPool.OrdinaryChowla.PrimeTwist.Regular

/-! # Centering the character-twisted kernel

The term at the pole is canceled by the period mean of the principal
character. All higher prime powers together are absorbed by the
three-quarter-power majorant. The conductor cost is at most quadratic.
-/

@[expose] public noncomputable section
open Finset Filter Complex
open scoped ArithmeticFunction.vonMangoldt
namespace Chowla.LogWeight

open ErdosGRH
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

private theorem mean_one_lower : 1 / (q : ℝ) ≤ ‖charMean (1 : DirichletCharacter ℂ q)‖ := by
  let χ : DirichletCharacter ℂ q := 1
  have h0 (a : ZMod q) : 0 ≤ (χ a).re := by
    by_cases hu : IsUnit a
    · rw [show χ = 1 by rfl, MulChar.one_apply hu]
      simp
    rw [χ.map_nonunit hu]
    simp
  have h₁ : 1 ≤ (∑ a, χ a).re := by
    rw [Complex.re_sum]
    have h := single_le_sum (f := fun a => (χ a).re)
      (fun a _ => h0 a) (mem_univ (1 : ZMod q))
    simpa using h
  rw [charMean, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (h₁.trans (Complex.re_le_norm _)) (by positivity)

/-- Reciprocal of the character mean used for centering. -/
def center : ℂ := (charMean χ)⁻¹

theorem center_norm : ‖center χ‖ ≤ q := by
  by_cases he : χ = 1
  · subst χ
    rw [center, norm_inv, ← one_div]
    have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have h := mean_one_lower (q := q)
    rw [div_le_iff₀ ((one_div_pos.mpr hq).trans_le h)]
    rw [div_le_iff₀ hq, mul_comm] at h
    exact h
  simp [center, charMean_eq_zero χ he]

theorem center_mean : center χ * charMean χ = if χ = 1 then 1 else 0 := by
  by_cases he : χ = 1
  · subst χ
    have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have hm := (one_div_pos.mpr hq).trans_le (mean_one_lower (q := q))
    rw [center, inv_mul_cancel₀ (norm_pos_iff.mp hm), ite_eq_left rfl]
  simp [center, charMean_eq_zero χ he, he]

private theorem center_prefix (x : ℕ) :
    ‖center χ * ∑ n ∈ Icc 1 x, χ n -
      (if χ = 1 then 1 else 0) * (((x : ℝ) - 1 + 1 / 2 : ℝ) : ℂ)‖ ≤ 2 * (q : ℝ) ^ 2 + 1 := by
  let p : ℂ := if χ = 1 then 1 else 0
  have hp : ‖p‖ ≤ 1 := by unfold p; split <;> simp
  have h := norm_sum_char_sub_le χ (Nat.cast_nonneg x)
  rw [Nat.floor_natCast] at h
  have he : center χ * ∑ n ∈ Icc 1 x, χ n -
      p * (((x : ℝ) - 1 + 1 / 2 : ℝ) : ℂ) =
      center χ * ((∑ n ∈ Icc 1 x, χ n) - charMean χ * ((x : ℝ) : ℂ)) + p * (1 / 2) := by
    rw [show p = center χ * charMean χ from (center_mean χ).symm]
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_mul (center_norm χ) h (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans (by norm_num)

omit [NeZero q] in
private theorem powers_prefix (x : ℕ) (hx : 1 ≤ x) :
    ‖∑ n ∈ Icc 1 x, ((L n : ℂ) + 1) * χ n * (Λ n : ℂ)‖ ≤
      4 * Real.sqrt x * Real.log x := by
  have h := Chebyshev.psi_sub_theta_le (x := (x : ℝ)) (by exact_mod_cast hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  have he : Ioc 0 x = Icc 1 x := by ext i; simp; omega
  rw [he] at h
  have hi (n : ℕ) (_ : n ∈ Icc 1 x) :
      ‖((L n : ℂ) + 1) * χ n * (Λ n : ℂ)‖ ≤ if ¬n.Prime then 2 * Λ n else 0 := by
    by_cases hp : n.Prime
    · have hl : L n = -1 := by
        simp [L, ArithmeticFunction.liouville_apply hp.ne_zero,
          ArithmeticFunction.cardFactors_apply_prime hp]
      simp [hl, hp]
    rw [ite_eq_left hp, norm_mul, norm_mul, norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    refine mul_le_mul_of_nonneg_right ?_ ArithmeticFunction.vonMangoldt_nonneg
    exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
      ((norm_add_le _ _).trans (by rw [norm_one]; linarith only [norm_L n]))
  refine (norm_sum_le_of_le _ hi).trans ?_
  rw [← sum_filter, ← mul_sum]
  linarith only [h]

private theorem kernel_eq (x : ℕ) :
    (∑ n ∈ Icc 1 x, kernel χ (center χ) n) =
      (∑ n ∈ Icc 1 x, ((L n : ℂ) + 1) * χ n * (Λ n : ℂ)) +
      (center χ * ∑ n ∈ Icc 1 x, χ n -
        (if χ = 1 then 1 else 0) * (((x : ℝ) - 1 + 1 / 2 : ℝ) : ℂ)) -
      ((∑ n ∈ Icc 1 x, χ n * (Λ n : ℂ)) -
        (if χ = 1 then 1 else 0) * (((x : ℝ) - 1 + 1 / 2 : ℝ) : ℂ)) := by
  rw [add_sub_assoc, sub_sub_sub_cancel_right, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by unfold kernel; ring

theorem saving_grh (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      Saving χ (center χ) (C * q ^ 2) := by
  obtain ⟨C, hC, h⟩ := psi1_char_diff_bound hGRH
  refine ⟨30000000 * C + 20, by positivity, ?_⟩
  intro q hq χ
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hq₂ := one_le_pow₀ hq₁ (n := 2)
  have hq₃ : (q : ℝ) ≤ q ^ 2 := le_self_pow₀ hq₁ (by decide)
  have hK : (q : ℝ) ^ 2 ≤ (30000000 * C + 20) * q ^ 2 :=
    le_mul_of_one_le_left (by positivity) (by linarith only [hC])
  refine ⟨hq₂.trans hK, (center_norm χ).trans (hq₃.trans hK), ?_⟩
  intro x hx
  have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hz := h q χ hx₁ (show (0 : ℝ) < 1 by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
  rw [PrimeTwist.psi1_diff_one, ofReal_one, div_one, div_one] at hz
  have hzp := hz.trans (scale_error hC hq₁ hx₁)
  rw [kernel_eq]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((powers_prefix χ x hx).trans
      (prime_power_error hq₁ hx₁)) (center_prefix χ x))) hzp).trans ?_)
  have h₁ := Real.one_le_rpow hx₁ (by norm_num : (0 : ℝ) ≤ 3 / 4)
  linarith only [hq₂, mul_le_mul_of_nonneg_left h₁ (sq_nonneg (q : ℝ))]

end Chowla.LogWeight
