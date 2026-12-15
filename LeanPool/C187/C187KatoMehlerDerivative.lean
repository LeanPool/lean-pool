/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187GaussianDerivativeBound
public import LeanPool.C187.C187KatoMehlerShortTimeLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Kato Mehler derivative -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

/-- The printed mixed derivative acts on the normalized anisotropic Gaussian,
with order k on the first axis and order two on the second. -/
noncomputable def mehlerMixedGaussianDerivative (k : ℕ) (sx sy : ℝ)
    (q : KatoPlane) : ℝ :=
  iteratedDeriv k (Mehler.density sx) q.1 * iteratedDeriv 2 (Mehler.density sy) q.2

theorem mehlerMixedGaussianDerivative_eq_iteratedDeriv (k : ℕ)
    {sx sy : ℝ} (hx : 0 < sx) (q : KatoPlane) :
    mehlerMixedGaussianDerivative k sx sy q =
      iteratedDeriv k
        (fun x => iteratedDeriv 2 (Mehler.gaussian sx sy x) q.2) q.1 := by
  have hprod (x : ℝ) : Mehler.gaussian sx sy x = fun y =>
      Mehler.density sx x * Mehler.density sy y := by
    funext y
    unfold Mehler.gaussian Mehler.density
    rw [sub_eq_add_neg (_ / _) (y ^ 2 / (4 * sy)), ← neg_div, Real.exp_add,
      Real.sqrt_mul hx.le, div_div, div_div, ← mul_div_mul_comm]
    congr 1
    rw [show (Real.sqrt sx * (2 * Real.sqrt Real.pi)) *
        (Real.sqrt sy * (2 * Real.sqrt Real.pi)) =
        4 * (Real.sqrt Real.pi) ^ 2 * (Real.sqrt sx * Real.sqrt sy) by ring,
      Real.sq_sqrt Real.pi_pos.le]
  unfold mehlerMixedGaussianDerivative
  have hyderiv : (fun x => iteratedDeriv 2 (Mehler.gaussian sx sy x) q.2) =
      fun x => Mehler.density sx x * iteratedDeriv 2 (Mehler.density sy) q.2 := by
    funext x
    rw [hprod, iteratedDeriv_const_mul_field]
  rw [hyderiv, iteratedDeriv_mul_const_field]

private lemma mehler_scale_le_time {ω t : ℝ} (hω : 0 < ω) :
    Mehler.scale ω t ≤ t := by
  unfold Mehler.scale
  apply (div_le_iff₀ (show 0 < 2 * ω by positivity)).mpr
  have h := Real.one_sub_le_exp_neg ((2 * ω) * t)
  rw [← neg_mul] at h
  linarith

private lemma mehler_scale_ge_exp_time {ω t : ℝ} (hω : 0 < ω) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    Real.exp (-(2 * ω)) * t ≤ Mehler.scale ω t := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((2 * ω) * t))
    (Real.exp_nonneg (-((2 * ω) * t)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have hx : Real.exp (-(2 * ω)) ≤ Real.exp (-((2 * ω) * t)) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ 2 * ω by positivity)]
  calc
    _ ≤ Real.exp (-((2 * ω) * t)) * t := mul_le_mul_of_nonneg_right hx ht
    _ ≤ Mehler.scale ω t := by
      unfold Mehler.scale
      apply (le_div_iff₀ (show 0 < 2 * ω by positivity)).mpr
      rw [← neg_mul] at h ⊢
      calc
        _ = ((2 * ω) * t + 1) * Real.exp (-(2 * ω) * t) -
            Real.exp (-(2 * ω) * t) := by ring
        _ ≤ _ := sub_le_sub_right h _

private lemma weighted_scale_le {k : ℕ} (hk : 2 ≤ k)
    {sx sy t c : ℝ} (hx : 0 < sx) (ht : 0 < t) (hc : 0 < c)
    (hxt : sx ≤ t) (hcy : c * t ≤ sy) :
    (sx ^ k / (Real.sqrt sx) ^ (k + 1)) / (Real.sqrt sy) ^ 3 ≤
      ((Real.sqrt c) ^ 3 * t)⁻¹ * (Real.sqrt t) ^ (k - 2) := by
  let rx := Real.sqrt sx
  let ry := Real.sqrt sy
  let u := Real.sqrt t
  let b := Real.sqrt c
  have hrx : 0 < rx := Real.sqrt_pos.mpr hx
  have hu : 0 < u := Real.sqrt_pos.mpr ht
  have hb : 0 < b := Real.sqrt_pos.mpr hc
  have hbu : b * u ≤ ry := by
    change Real.sqrt c * Real.sqrt t ≤ Real.sqrt sy
    rw [← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt hcy
  have hry : 0 < ry := (mul_pos hb hu).trans_le hbu
  have hnum : sx ^ k / rx ^ (k + 1) = rx ^ (k - 1) := by
    have hh : (k - 1) + (k + 1) = 2 * k := by omega
    calc
      _ = rx ^ (2 * k) / rx ^ (k + 1) := by rw [pow_mul, Real.sq_sqrt hx.le]
      _ = _ := by rw [← hh, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ hrx.ne')]
  have hnumle : rx ^ (k - 1) ≤ u ^ (k - 1) :=
    pow_le_pow_left₀ hrx.le (Real.sqrt_le_sqrt hxt) _
  have hden := pow_le_pow_left₀ (mul_pos hb hu).le hbu 3
  calc
    _ ≤ u ^ (k - 1) / (b * u) ^ 3 := by
      rw [hnum]
      exact (div_le_div_of_nonneg_right hnumle (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    _ = _ := by
      change u ^ (k - 1) / (b * u) ^ 3 = (b ^ 3 * t)⁻¹ * u ^ (k - 2)
      have hk' : k - 1 = (k - 2) + 1 := by omega
      have hu3 : u ^ 3 = t * u := by
        rw [pow_succ, show u ^ 2 = t from Real.sq_sqrt ht.le]
      rw [hk', pow_succ, mul_pow, hu3]
      field_simp

/-- The short-time response integrand's derivative Gaussian majorant uses the
exact normalized anisotropic kernel and preserves the small-time power
(square root of time raised to k - 2). -/
theorem mehlerMixedGaussianDerivative_short_time_bound (k : ℕ) (hk : 2 ≤ k)
    {ωx ωy δ : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 ≤ δ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ q : KatoPlane,
      ENNReal.ofReal (Real.exp (-δ * t) * Mehler.scale ωx t ^ k *
        |mehlerMixedGaussianDerivative k (Mehler.scale ωx t) (Mehler.scale ωy t) q|) ≤
        ENNReal.ofReal (Real.sqrt t ^ (k - 2)) * (C * relativeHeat (2 * t) q) := by
  obtain ⟨Cx, hCx, hxBound⟩ := gaussian_density_iteratedDeriv_bound k
  obtain ⟨Cy, hCy, hyBound⟩ := gaussian_density_iteratedDeriv_bound 2
  let c := Real.exp (-(2 * ωy))
  let b := Real.sqrt c
  let A := Cx * Cy
  let C := 8 * Real.pi * A / b ^ 3
  have hc : 0 < c := Real.exp_pos _
  have hb : 0 < b := Real.sqrt_pos.mpr hc
  have hA : 0 < A := mul_pos hCx hCy
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun t ht q => ?_⟩
  have htpos : 0 < t := ht.1
  let sx := Mehler.scale ωx t
  let sy := Mehler.scale ωy t
  have hxs : 0 < sx := Mehler.scale_pos hx ht.1
  have hys : 0 < sy := Mehler.scale_pos hy ht.1
  have hxt : sx ≤ t := mehler_scale_le_time hx
  have hyt : sy ≤ t := mehler_scale_le_time hy
  have hcy : c * t ≤ sy := mehler_scale_ge_exp_time hy ht.1.le ht.2
  let px := -(q.1 ^ 2) / (8 * sx)
  let py := -(q.2 ^ 2) / (8 * sy)
  have hδe : Real.exp (-δ * t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ht.1.le)
  have hderiv : |mehlerMixedGaussianDerivative k sx sy q| ≤
      (Cx / (Real.sqrt sx) ^ (k + 1) * Real.exp px) *
      (Cy / (Real.sqrt sy) ^ 3 * Real.exp py) := by
    rw [mehlerMixedGaussianDerivative, abs_mul]
    exact mul_le_mul (hxBound sx hxs q.1) (hyBound sy hys q.2) (abs_nonneg _) (by positivity)
  have hexp : Real.exp (px + py) ≤ Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / (4 * (2 * t))) := by
    apply Real.exp_le_exp.mpr
    have hleft : q.1 ^ 2 / (8 * t) ≤ q.1 ^ 2 / (8 * sx) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hxt (by positivity))
    have hright : q.2 ^ 2 / (8 * t) ≤ q.2 ^ 2 / (8 * sy) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hyt (by positivity))
    rw [show -(q.1 ^ 2 + q.2 ^ 2) / (4 * (2 * t)) =
        -(q.1 ^ 2 / (8 * t)) - q.2 ^ 2 / (8 * t) by ring]
    dsimp [px, py]
    rw [neg_div, neg_div]
    linarith
  unfold relativeHeat
  rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.sqrt t ^ (k - 2))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ sx ^ k * |mehlerMixedGaussianDerivative k sx sy q| := by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hδe
    _ ≤ sx ^ k * ((Cx / (Real.sqrt sx) ^ (k + 1) * Real.exp px) *
        (Cy / (Real.sqrt sy) ^ 3 * Real.exp py)) :=
      mul_le_mul_of_nonneg_left hderiv (by positivity)
    _ = (A * ((sx ^ k / (Real.sqrt sx) ^ (k + 1)) / (Real.sqrt sy) ^ 3)) *
        Real.exp (px + py) := by rw [Real.exp_add]; dsimp only [A]; ring
    _ ≤ (A * ((b ^ 3 * t)⁻¹ * (Real.sqrt t) ^ (k - 2))) *
        Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / (4 * (2 * t))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (weighted_scale_le hk hxs ht.1 hc hxt hcy)
        hA.le) hexp (by positivity) (by positivity)
    _ = _ := by dsimp only [C]; field_simp; ring

/-- The absolute translated response has uniformly vanishing short-time tails
on compact displacement sets, including the borderline order k = 2. -/
theorem tendsto_uniform_absolute_response_short_time
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (k : ℕ) (hk : 2 ≤ k) {ωx ωy δ : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 ≤ δ)
    {K : Set KatoPlane} (hK : IsCompact K) :
    Tendsto (fun T : ℝ => ⨆ a : K, ∫⁻ t in Ioc 0 T, ∫⁻ z,
      ENNReal.ofReal (Real.exp (-δ * t) * Mehler.scale ωx t ^ k *
        |mehlerMixedGaussianDerivative k (Mehler.scale ωx t) (Mehler.scale ωy t)
          (mehlerCenter ωx ωy t a - z)|) * ENNReal.ofReal |w z|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := mehlerMixedGaussianDerivative_short_time_bound k hk hx hy hδ
  refine tendsto_uniform_mehlerCenter_short_time_of_gaussian_bound hw hKato hx.le hy.le
    (c := 2) zero_lt_two hK hC (fun t a => ∫⁻ z,
      ENNReal.ofReal (Real.exp (-δ * t) * Mehler.scale ωx t ^ k *
        |mehlerMixedGaussianDerivative k (Mehler.scale ωx t) (Mehler.scale ωy t)
          (mehlerCenter ωx ωy t a - z)|) * ENNReal.ofReal |w z|) ?_
  intro a _ha t ht
  have hmeas : Measurable (fun z => relativeHeat (2 * t) (mehlerCenter ωx ωy t a - z) *
      ENNReal.ofReal |w z|) := by
    unfold relativeHeat
    fun_prop
  have hp : ENNReal.ofReal (Real.sqrt t ^ (k - 2)) ≤ 1 := by
    have ht₁ : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht.2
    have hp := pow_le_one₀ (Real.sqrt_nonneg t) ht₁ (n := k - 2)
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  unfold pairHeatAverage
  rw [← lintegral_const_mul C hmeas]
  refine lintegral_mono fun z => ?_
  rw [← mul_assoc]
  apply mul_le_mul_left
  exact (hbound t ht (mehlerCenter ωx ωy t a - z)).trans
    (mul_le_of_le_one_left' hp)

end C187.PassB
