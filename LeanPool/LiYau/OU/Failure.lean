/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.OU.Mehler

/-! # The Mehler kernel violates every finite Li–Yau bound at each positive time -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
namespace LiYau.OU
noncomputable section

/-- The spatial logarithmic derivative in the final variable of the Mehler kernel. -/
def score (t x y : ℝ) := y - (y-a t*x)/v t
/-- The time derivative of the logarithmic Mehler kernel. -/
def rate (t x y : ℝ) := -(a t)^2/v t - (y-a t*x)*a t*x/v t +
  (y-a t*x)^2*(a t)^2/(v t)^2

theorem space_deriv {t : ℝ} (h : 0 < t) (x y : ℝ) :
    HasDerivAt (fun z => log (kernel t x z)) (score t x y) y := by
  simp only [kernel,log_exp,logK]
  convert (hasDerivAt_const y (-(log (v t))/2) |>.add
    (((hasDerivAt_id' y).pow 2).div_const 2)).sub
    ((((hasDerivAt_id' y).sub_const (a t*x)).pow 2).div_const (2*v t)) using 1
  unfold score
  have := v_pos h
  field_simp
  ring

theorem time_deriv {t : ℝ} (h : 0 < t) (x y : ℝ) :
    HasDerivAt (fun r => log (kernel r x y)) (rate t x y) t := by
  have A : HasDerivAt a (-a t) t := by unfold a;simpa using (hasDerivAt_id' t).neg.exp
  have V : HasDerivAt v (2*(a t)^2) t := by
    convert (A.pow 2).const_sub 1 using 1
    · rfl
    ring
  have j := v_pos h
  simp only [kernel,log_exp,logK]
  convert ((((V.log j.ne').neg.div_const 2).add_const (y^2/2)).sub
    ((((A.mul_const x).const_sub y).pow 2).div (V.const_mul 2) (by positivity))) using 1
  unfold rate
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem no_bound {t : ℝ} (h : 0 < t) {δ : ℝ} (d : 0 ≤ δ) (C : ℝ) :
    ¬ ∀ x : ℝ, ∀ᵐ y ∂γ, (deriv (fun z => log (kernel t x z)) y)^2 ≤
      δ * deriv (fun s => log (kernel s x y)) t + C := by
  intro H
  let x := (|C|+1)/a t
  have B : ∀ᵐ y ∂(volume : Measure ℝ), score t x y ^ 2 ≤ δ * rate t x y + C := by
    apply (gaussianReal_absolutelyContinuous' 0 (one_ne_zero)).ae_le
    filter_upwards [H x] with y hy
    rwa [← (space_deriv h x y).deriv,← (time_deriv h x y).deriv]
  have F : Continuous (fun y => score t x y ^ 2) := by unfold score;fun_prop
  have G : Continuous (fun y => δ * rate t x y + C) := by unfold rate;fun_prop
  have E : score t x (a t*x)^2 ≤ δ * rate t x (a t*x) + C :=
    closure_minimal Subset.rfl (isClosed_le F G) (Measure.dense_of_ae B (a t*x))
  simp only [score,rate,sub_self,zero_mul,zero_div,zero_pow (by decide : 2 ≠ 0),
    sub_zero,add_zero] at E
  have L : δ * (-(a t)^2/v t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos d (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (v_pos h).le)
  rw [show a t*x = |C|+1 from mul_div_cancel₀ _ (a_pos t).ne'] at E
  nlinarith [abs_nonneg C,le_abs_self C]

theorem no_li_yau (A Λ δ : ℝ) (d : 0 ≤ δ) :
    ¬ ∀ t > 0, ∀ x : ℝ, ∀ᵐ y ∂γ, (deriv (fun z => log (kernel t x z)) y)^2 ≤
      δ * deriv (fun s => log (kernel s x y)) t + A/t + Λ :=
  fun H => no_bound one_pos d (A/1+Λ) (by simpa only [add_assoc] using H 1 one_pos)
end
end LiYau.OU
