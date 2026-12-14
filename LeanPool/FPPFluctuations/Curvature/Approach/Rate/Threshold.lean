/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! The finite logarithmic pigeonhole argument and the exponential error budget
in the saving construction (pl:3888–3898). -/

public section

open Filter
open scoped Topology

namespace FPPCurvature

/-- Some adjacent pair in a grid of saving probabilities satisfies the square estimate. -/
theorem approach_rate_log_grid {N : ℕ} {C c K : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hN : C ≤ (N : ℝ) * (c / 2)) (f : ℕ → ℝ)
    (hlo : ∀ i ≤ N, Real.exp (-(C * K)) ≤ f i)
    (hhi : ∀ i ≤ N, f i ≤ Real.exp (-(c * K))) :
    ∃ i < N, f i ^ 2 ≤ Real.exp (-(c * K / 2)) * f (i + 1) := by
  by_contra! h
  have hf (i : ℕ) (hi : i ≤ N) : 0 < f i := (Real.exp_pos _).trans_le (hlo i hi)
  have hloglo (i : ℕ) (hi : i ≤ N) : -(C * K) ≤ Real.log (f i) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hlo i hi)
  have hloghi (i : ℕ) (hi : i ≤ N) : Real.log (f i) ≤ -(c * K) := by
    simpa only [Real.log_exp] using Real.log_le_log (hf i hi) (hhi i hi)
  have hstep (i : ℕ) (hi : i < N) : Real.log (f (i + 1)) ≤ Real.log (f i) - c * K / 2 := by
    have hh := Real.log_le_log (mul_pos (Real.exp_pos _) (hf (i + 1) hi))
      (h i hi).le
    rw [Real.log_mul (Real.exp_ne_zero _) (hf _ hi).ne', Real.log_exp,
      Real.log_pow, Nat.cast_ofNat] at hh
    linarith only [hh, hloghi i hi.le]
  have hsum (i : ℕ) (hi : i ≤ N) :
      Real.log (f i) ≤ -(c * K) - i * (c * K / 2) := by
    induction i with
    | zero => simpa only [Nat.cast_zero, zero_mul, sub_zero] using hloghi 0 (Nat.zero_le N)
    | succ i ih =>
      have hh := ih (Nat.le_of_succ_le hi)
      have hs := hstep i hi
      push_cast
      linarith only [hh, hs]
  have hb := mul_le_mul_of_nonneg_right hN hK.le
  nlinarith only [hsum N le_rfl, hloglo N le_rfl, hb, mul_pos hc hK]

/-- At sufficiently large integer trial counts, a polynomial prefactor uses at most
half the exponential rate. -/
theorem approach_rate_exp_absorb {A c : ℝ} (hc : 0 < c) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      A * (K : ℝ) ^ 2 * Real.exp (-(c * K)) ≤ Real.exp (-(c / 2 * K)) := by
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ)
    (c / 2) (by positivity)).const_mul A).comp tendsto_natCast_atTop_atTop
  rw [mul_zero] at hlim
  have he := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp he
  refine ⟨K₀, fun K hK => ?_⟩
  have h := hK₀ K hK
  change A * ((K : ℝ) ^ (2 : ℝ) * Real.exp (-(c / 2) * K)) < 1 at h
  rw [Real.rpow_two] at h
  have hsplit : -(c * (K : ℝ)) = -(c / 2) * K + -(c / 2 * K) := by ring
  rw [hsplit, Real.exp_add, ← mul_assoc, mul_assoc A]
  exact mul_le_of_le_one_left (Real.exp_pos _).le h.le

/-- Both error terms in the conditional-probability bound vanish as the trial count grows. -/
theorem approach_rate_errors_eventually {C c ξ : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hξ : 0 < ξ) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      1250 * Real.exp (-(c * K / 2)) + 3 * Real.exp (-(2 * C * K)) ≤ ξ / 2 := by
  have hlim (d : ℝ) (hd : 0 < d) :
      Tendsto (fun K : ℕ => Real.exp (-(d * (K : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hd)
  have hlim₁ := (hlim (c / 2) (by positivity)).const_mul (1250 : ℝ)
  have hlim₂ := (hlim (2 * C) (by positivity)).const_mul (3 : ℝ)
  have hlim₃ := hlim₁.add hlim₂
  rw [mul_zero, mul_zero, add_zero] at hlim₃
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (hlim₃.eventually (gt_mem_nhds (show (0 : ℝ) < ξ / 2 by positivity)))
  refine ⟨K₀, fun K hK => ?_⟩
  have h := (hK₀ K hK).le
  change 1250 * Real.exp (-(c / 2 * (K : ℝ))) + 3 * Real.exp (-(2 * C * K)) ≤ _ at h
  rwa [show c / 2 * (K : ℝ) = c * K / 2 by ring] at h

/-- Applying the square estimate and absorbing the wider-band exception. -/
theorem approach_rate_mul_error_bound {f g p η δ ξ : ℝ}
    (hf : 0 ≤ f) (hp : 0 ≤ p) (hpf : p ≤ f) (hp₁ : p ≤ 1)
    (hδ : 0 ≤ δ) (hδp : δ ≤ p ^ 3) (hη : g ^ 2 ≤ η * f)
    (hξ : 1250 * η + 3 * p ^ 2 ≤ ξ / 2) :
    δ + (25 * g + δ) ^ 2 ≤ ξ / 2 * f := by
  have hp₃ : p ^ 3 ≤ p ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg p) hp₁
  have hp₂ : p ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hp hp₁ 2
  have hδ₁ := (hδp.trans hp₃).trans hp₂
  have hδ₂ : δ ^ 2 ≤ δ := by
    rw [pow_two]
    exact mul_le_of_le_one_right hδ hδ₁
  have hδf : δ ≤ p ^ 2 * f := hδp.trans (by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hpf (sq_nonneg _))
  have hsquare : (25 * g + δ) ^ 2 ≤ 1250 * g ^ 2 + 2 * δ ^ 2 := by
    nlinarith only [sq_nonneg (25 * g - δ)]
  have he := mul_le_mul_of_nonneg_right hξ hf
  have hgf := mul_le_mul_of_nonneg_left hη (by norm_num : (0 : ℝ) ≤ 1250)
  nlinarith only [hsquare, he, hgf, hδ₂, hδf]

end FPPCurvature
