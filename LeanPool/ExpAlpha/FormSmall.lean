/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.TailId2
public import LeanPool.ExpAlpha.Family

/-!
# Smallness of the approximating forms, after applying an embedding τ : K → ℂ.
-/

@[expose] public section

open Polynomial

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]

theorem map_coeff_mul_E (τ : K →+* ℂ) (Qp : K[X]) (w : K) (j : ℕ) :
    τ (PowerSeries.coeff j ((Qp : PowerSeries K) * E w))
      = PowerSeries.coeff j (((Qp.map τ : ℂ[X]) : PowerSeries ℂ) * E (τ w)) := by
  classical
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Polynomial.coeff_coe, Polynomial.coeff_coe, coeff_E, coeff_E, Polynomial.coeff_map,
    map_mul, map_div₀, map_pow, map_natCast]

/-- If `∑ lam_a P_a exp(ω_a x)` vanishes at `0` to order `T`, then the value at `1` of its `m`-th
derivative, transported by `τ`, is at most `|ι| Lb B e^R (1+R)^(T-m) / (T-m)!`. -/
theorem norm_form_le (τ : K →+* ℂ) (ω : ι → K) (P : ι → K[X]) (lam : ι → K) (T m : ℕ)
    (hv : lam ∈ vanishG ω P 0 T) (B R Lb : ℝ)
    (hdeg : ∀ a, (Q ω P m a).natDegree ≤ T - m)
    (hB : ∀ a k, ‖τ ((Q ω P m a).coeff k)‖ ≤ B / (k.factorial : ℝ))
    (hR : ∀ a, ‖τ (ω a)‖ ≤ R) (hR0 : 0 ≤ R) (hL : ∀ a, ‖τ (lam a)‖ ≤ Lb) :
    ‖∑ a, τ (lam a) * (τ ((Q ω P m a).eval 1) * Complex.exp (τ (ω a)))‖
      ≤ (Fintype.card ι : ℝ) *
        (Lb * (B * Real.exp R / ((T - m).factorial : ℝ) * (1 + R) ^ (T - m))) := by
  classical
  have hv' : ∀ m' < T, ∑ α, lam α * (Q ω P m' α).coeff 0 = 0 := by
    intro m' hm'
    have h2 := hv m' hm'
    simpa only [Polynomial.coeff_zero_eq_eval_zero] using h2
  have hdvd := X_pow_dvd_gps ω P lam T hv' m
  have hK : ∀ j < T - m,
      ∑ a, lam a * PowerSeries.coeff j (((Q ω P m a : K[X]) : PowerSeries K) * E (ω a)) = 0 := by
    intro j hj
    have h1 := PowerSeries.X_pow_dvd_iff.mp hdvd j hj
    unfold gps fps at h1
    rw [map_sum] at h1
    refine Eq.trans ?_ h1
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul, smul_eq_mul]
  have hzero : ∀ j < T - m, ∑ a, τ (lam a) * PowerSeries.coeff j
      ((((Q ω P m a).map τ : ℂ[X]) : PowerSeries ℂ) * E (τ (ω a))) = 0 := by
    intro j hj
    have h := congrArg τ (hK j hj)
    rw [map_sum, map_zero] at h
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro a _
    rw [τ.map_mul, map_coeff_mul_E]
  have hS0 : ∑ a, τ (lam a) * ∑ j ∈ Finset.range (T - m), PowerSeries.coeff j
      ((((Q ω P m a).map τ : ℂ[X]) : PowerSeries ℂ) * E (τ (ω a))) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun j hj => hzero j (Finset.mem_range.mp hj))
  have e1 : ∀ a, τ ((Q ω P m a).eval 1) = ((Q ω P m a).map τ).eval 1 :=
    fun a => (Polynomial.eval_one_map τ _).symm
  have e : ∑ a, τ (lam a) * (τ ((Q ω P m a).eval 1) * Complex.exp (τ (ω a)))
      = ∑ a, τ (lam a) * (((Q ω P m a).map τ).eval 1 * Complex.exp (τ (ω a))
          - ∑ j ∈ Finset.range (T - m), PowerSeries.coeff j
            ((((Q ω P m a).map τ : ℂ[X]) : PowerSeries ℂ) * E (τ (ω a)))) := by
    have e2 : ∑ a, τ (lam a) * (((Q ω P m a).map τ).eval 1 * Complex.exp (τ (ω a))
          - ∑ j ∈ Finset.range (T - m), PowerSeries.coeff j
            ((((Q ω P m a).map τ : ℂ[X]) : PowerSeries ℂ) * E (τ (ω a))))
        = ∑ a, τ (lam a) * (((Q ω P m a).map τ).eval 1 * Complex.exp (τ (ω a)))
          - ∑ a, τ (lam a) * ∑ j ∈ Finset.range (T - m), PowerSeries.coeff j
            ((((Q ω P m a).map τ : ℂ[X]) : PowerSeries ℂ) * E (τ (ω a))) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_sub]
    rw [e2, hS0, sub_zero]
    apply Finset.sum_congr rfl
    intro a _
    rw [e1 a]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ a ∈ (Finset.univ : Finset ι),
      ‖τ (lam a) * (((Q ω P m a).map τ).eval 1 * Complex.exp (τ (ω a))
          - ∑ j ∈ Finset.range (T - m), PowerSeries.coeff j
            ((((Q ω P m a).map τ : ℂ[X]) : PowerSeries ℂ) * E (τ (ω a))))‖
        ≤ Lb * (B * Real.exp R / ((T - m).factorial : ℝ) * (1 + R) ^ (T - m)) := by
    intro a _
    rw [norm_mul]
    have hd : ((Q ω P m a).map τ).natDegree ≤ T - m := by
      refine le_trans ?_ (hdeg a)
      exact Polynomial.natDegree_map_le
    have hb := norm_eval_one_mul_exp_le' ((Q ω P m a).map τ) (τ (ω a)) (T - m) hd B R
      (fun k => by rw [Polynomial.coeff_map]; exact hB a k) (hR a) hR0
    exact mul_le_mul (hL a) hb (norm_nonneg _) ((norm_nonneg _).trans (hL a))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ExpAlpha
