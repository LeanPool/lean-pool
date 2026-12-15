/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.ConfluentStirling
public import Mathlib.Data.Nat.Choose.Bounds

/-! # Finite coefficient recovery with the multiplicity-weighted separation product -/

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial

namespace C153.ConfluentDual

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- The node-dependent separation product retained in the finite witness. -/
def separationProduct (s : Finset ι) (μ : ι → ℕ) (w : ι → ι → ℝ) (r : ι) : ℝ :=
  ∏ i ∈ s.erase r, w r i ^ μ i

private theorem coeffL1_fundamental_uniform (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ)
    (ha : Function.Injective a) (hnorm : ∀ i ∈ s, ‖a i‖ = 1)
    (m : ℝ) (hm : 4 ≤ m) (w : ι → ι → ℝ) (r : ι) (hr : r ∈ s)
    (hw : ∀ i ∈ s.erase r, 1 ≤ w r i) (hsep : ∀ i ∈ s.erase r, 4 / m * w r i ≤ ‖a r - a i‖)
    (hother : 0 < ∑ i ∈ s.erase r, μ i) (t : ℕ) :
    coeffL1 (fundamental s a μ r t) ≤
      (μ r : ℝ) * m ^ ((∑ i ∈ s, μ i) - 1) / separationProduct s μ w r := by
  let A := ∑ i ∈ s.erase r, μ i
  let N := ∑ i ∈ s, μ i
  let W := separationProduct s μ w r
  have hm0 : 0 < m := by linarith
  have hW : 0 < W :=
    Finset.prod_pos fun i hi => pow_pos ((zero_lt_one : (0 : ℝ) < 1).trans_le (hw i hi)) _
  have hN : N = μ r + A := (Finset.add_sum_erase _ _ hr).symm
  have hd : 0 < (4 : ℝ) / m := by positivity
  have hnorm' : ∀ i ∈ s, ‖a i‖ ≤ 1 := fun i hi => (hnorm i hi).le
  have hrow := coeffL1_fundamental_le s a μ r ha hnorm' hr (4 / m) hd (w r) hw hsep A rfl hother t
  change coeffL1 (fundamental s a μ r t) ≤ (μ r : ℝ) * m ^ (N - 1) / W
  apply hrow.trans
  change ((t.factorial : ℝ)⁻¹ * 2 ^ t) * ((2 / (4 / m)) ^ A / W) *
      (∑ k ∈ Finset.range (μ r - t), (((4 / m : ℝ)⁻¹ * 2) ^ k) * ((A + k - 1).choose k : ℝ)) ≤ _
  rw [show 2 / (4 / m) = m / 2 by field_simp; ring,
    show (4 / m : ℝ)⁻¹ * 2 = m / 2 by field_simp; ring]
  rw [Finset.mul_sum]
  have hterm (k : ℕ) (hk : k ∈ Finset.range (μ r - t)) :
      ((t.factorial : ℝ)⁻¹ * 2 ^ t) * ((m / 2) ^ A / W) *
        ((m / 2) ^ k * ((A + k - 1).choose k : ℝ)) ≤ m ^ (N - 1) / W := by
    rw [show ((t.factorial : ℝ)⁻¹ * 2 ^ t) * ((m / 2) ^ A / W) *
        ((m / 2) ^ k * ((A + k - 1).choose k : ℝ)) =
        (((t.factorial : ℝ)⁻¹ * 2 ^ t) * (m / 2) ^ A *
          ((m / 2) ^ k * ((A + k - 1).choose k : ℝ))) / W by ring]
    apply (div_le_div_iff_of_pos_right hW).2
    have hfac : (t.factorial : ℝ)⁻¹ * 2 ^ t ≤ m ^ t := by
      have ht : (1 : ℝ) ≤ t.factorial := by exact_mod_cast Nat.factorial_pos t
      calc
        _ ≤ (1 : ℝ) * 2 ^ t := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ ht) (by positivity)
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hbinom : ((A + k - 1).choose k : ℝ) ≤ (2 : ℝ) ^ (A + k) := by
      calc
        _ ≤ (2 : ℝ) ^ (A + k - 1) := by exact_mod_cast Nat.choose_le_two_pow (A + k - 1) k
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    calc
      ((t.factorial : ℝ)⁻¹ * 2 ^ t) * (m / 2) ^ A * ((m / 2) ^ k * ((A + k - 1).choose k : ℝ))
          ≤ m ^ t * (m / 2) ^ A * ((m / 2) ^ k * (2 : ℝ) ^ (A + k)) := by
        gcongr
      _ = m ^ (t + (A + k)) := by
        rw [pow_add m]
        calc
          _ = m ^ t * (((m / 2) ^ A * (m / 2) ^ k) * (2 : ℝ) ^ (A + k)) := by ring
          _ = _ := by rw [← pow_add, ← mul_pow, div_mul_cancel₀ _ (by norm_num)]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by have := Finset.mem_range.mp hk; omega)
  calc
    _ ≤ (∑ _k ∈ Finset.range (μ r - t), m ^ (N - 1) / W) := Finset.sum_le_sum hterm
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hnon : 0 ≤ m ^ (N - 1) / W := by positivity
      have hcast : ((μ r - t : ℕ) : ℝ) ≤ μ r := by exact_mod_cast Nat.sub_le (μ r) t
      calc
        _ ≤ (μ r : ℝ) * (m ^ (N - 1) / W) := mul_le_mul_of_nonneg_right hcast hnon
        _ = _ := by ring

/-- The finite inverse bound for multiplicity-weighted gaps and the original power
coefficients. The constant is at least as strong as (A8), before specialization of the grid. -/
theorem sum_norm_le_powerSample (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ) (b : ι → ℕ → ℂ)
    (ha : Function.Injective a) (hnorm : ∀ i ∈ s, ‖a i‖ = 1)
    (Q N : ℕ) (hNpos : 0 < N) (hN : (∑ i ∈ s, μ i) = N) (hμ : ∀ i ∈ s, 0 < μ i ∧ μ i ≤ Q + 1)
    (hother : ∀ r ∈ s, 0 < ∑ i ∈ s.erase r, μ i)
    (m : ℝ) (hm : 4 ≤ m) (γ : ℂ) (hγ : m⁻¹ ≤ ‖γ‖)
    (w : ι → ι → ℝ) (W : ℝ) (hW : 0 < W)
    (hw : ∀ r ∈ s, ∀ i ∈ s.erase r, 1 ≤ w r i)
    (hsep : ∀ r ∈ s, ∀ i ∈ s.erase r, 4 / m * w r i ≤ ‖a r - a i‖)
    (hWmin : ∀ r ∈ s, W ≤ separationProduct s μ w r)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ∀ j < N, ‖powerSample s a μ b γ j‖ ≤ ε) :
    (∑ i ∈ s, ∑ n ∈ Finset.range (μ i), ‖b i n‖) ≤
      ((2 * (N : ℝ) * (Q + 1) * Q.factorial * m ^ (N + Q - 1)) / W) * ε := by
  let C₀ := (((Q : ℝ) + 1) * m ^ (N - 1) / W) * ε
  have hm0 : 0 < m := by linarith
  have hrow (r : ι) (hr : r ∈ s) (t : ℕ) (ht : t < μ r) :
      ‖stirlingCoeff (μ r) γ (b r) t‖ ≤ C₀ := by
    have hsample (j : ℕ) (hj : j < ∑ i ∈ s, μ i) :
        ‖sample s a μ (fun i k => (a i) ^ k * stirlingCoeff (μ i) γ (b i) k) j‖ ≤ ε := by
      rw [← powerSample_eq_sample]
      exact hε j (hN ▸ hj)
    have hrow := norm_coefficient_le_sample_error s a μ _ ha hr ht ε hsample
    rw [norm_mul, norm_pow, hnorm r hr, one_pow, one_mul,
      ← coeffL1_eq_range (degree_fundamental_lt s a μ r hr t ht)] at hrow
    refine hrow.trans (mul_le_mul_of_nonneg_right ?_ hε0)
    rw [← hN]
    refine (coeffL1_fundamental_uniform s a μ ha hnorm m hm w r hr (hw r hr)
      (hsep r hr) (hother r hr) t).trans ?_
    have hsep0 : 0 < separationProduct s μ w r := hW.trans_le (hWmin r hr)
    refine (div_le_div_of_nonneg_left (by positivity) hW (hWmin r hr)).trans ?_
    apply (div_le_div_iff_of_pos_right hW).2
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (hμ r hr).2
  have hγpow (n : ℕ) (hn : n ≤ Q) : 1 ≤ m ^ Q * ‖γ‖ ^ n := by
    calc
      1 = m ^ n * (m⁻¹) ^ n := by rw [← mul_pow, mul_inv_cancel₀ hm0.ne', one_pow]
      _ ≤ m ^ Q * ‖γ‖ ^ n := by
        exact mul_le_mul (pow_le_pow_right₀ (by linarith) hn)
          (pow_le_pow_left₀ (by positivity) hγ _) (by positivity) (by positivity)
  calc
    _ ≤ ∑ i ∈ s, m ^ Q * ∑ n ∈ Finset.range (μ i), ‖b i n‖ * ‖γ‖ ^ n := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have hnQ : n ≤ Q := by have := (hμ i hi).2; have := Finset.mem_range.mp hn; omega
      calc
        _ = ‖b i n‖ * 1 := (mul_one _).symm
        _ ≤ ‖b i n‖ * (m ^ Q * ‖γ‖ ^ n) := mul_le_mul_of_nonneg_left (hγpow n hnQ) (norm_nonneg _)
        _ = _ := by ring
    _ ≤ ∑ i ∈ s, m ^ Q * ∑ k ∈ Finset.range (μ i), C₀ * Q.factorial := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (sum_norm_weighted_le_stirling (μ i) (hμ i hi).1 γ (b i)).trans ?_
      apply Finset.sum_le_sum
      intro t ht
      have htt := Finset.mem_range.mp ht
      have htQ : t ≤ Q := by have := (hμ i hi).2; omega
      refine mul_le_mul (hrow i hi t htt) ?_ (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le htQ
    _ = ((N : ℝ) * (Q + 1) * Q.factorial * m ^ (N + Q - 1) / W) * ε := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp_rw [mul_left_comm (m ^ Q), ← Finset.sum_mul, ← Nat.cast_sum, hN]
      rw [show N + Q - 1 = (N - 1) + Q by omega, pow_add]
      unfold C₀
      ring
    _ ≤ _ := by
      have hnon : 0 ≤ ((N : ℝ) * (Q + 1) * Q.factorial * m ^ (N + Q - 1) / W) * ε := by positivity
      calc
        _ = 1 * (((N : ℝ) * (Q + 1) * Q.factorial * m ^ (N + Q - 1) / W) * ε) := by ring
        _ ≤ 2 * (((N : ℝ) * (Q + 1) * Q.factorial * m ^ (N + Q - 1) / W) * ε) :=
          mul_le_mul_of_nonneg_right (by norm_num) hnon
        _ = _ := by ring

end

end C153.ConfluentDual
