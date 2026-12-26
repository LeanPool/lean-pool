/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The critical phase of NQR's kernels `S_{−t,−n}` and `bar(S)_{−t,n}`

With `T = t/δ³`, `n ≈ T − 2x/δ²` and `w = T + n + u/δ`, the integrand of the contour formula for
`e^{w − T/2} ψ_n(T, w)` is `klPhase T n w z = z^n e^{T(z² − 1)/2 − w(z − 1)}`. It has a double
critical point at `z = 1`; at `z = 1 + δζ` it converges to the Airy integrand
`e^{tζ³/3 + xζ² − uζ}` (`tendsto_klPhase`).
-/

public section

open Filter
open scoped Topology

namespace KPZIdentification.RBM.KernelLimit

/-- `z^n e^{T(z² − 1)/2 − w(z − 1)}`. -/
@[expose] noncomputable def klPhase (T : ℝ) (n : ℕ) (w : ℝ) (z : ℂ) : ℂ :=
  z ^ n * Complex.exp ((T : ℂ) * (z ^ 2 - 1) / 2 - (w : ℂ) * (z - 1))

private theorem kl_log_two {y : ℂ} (hy : ‖y‖ ≤ 1 / 2) :
    ‖Complex.log (1 + y) - y + y ^ 2 / 2‖ ≤ ‖y‖ ^ 3 := by
  have h := Complex.norm_log_sub_logTaylor_le 2 (lt_of_le_of_lt hy (by norm_num))
  have he : Complex.logTaylor (2 + 1) y = y - y ^ 2 / 2 := by
    simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
    ring
  rw [he, show Complex.log (1 + y) - (y - y ^ 2 / 2) = Complex.log (1 + y) - y + y ^ 2 / 2 by
    ring] at h
  refine h.trans ?_
  have hi : (1 - ‖y‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hp : 0 ≤ ‖y‖ ^ 3 := by positivity
  push_cast
  calc ‖y‖ ^ (2 + 1) * (1 - ‖y‖)⁻¹ / (2 + 1) ≤ ‖y‖ ^ (2 + 1) * 2 / (2 + 1) := by gcongr
    _ ≤ ‖y‖ ^ 3 := by norm_num; linarith

private theorem kl_log_three {y : ℂ} (hy : ‖y‖ ≤ 1 / 2) :
    ‖Complex.log (1 + y) - y + y ^ 2 / 2 - y ^ 3 / 3‖ ≤ ‖y‖ ^ 4 := by
  have h := Complex.norm_log_sub_logTaylor_le 3 (lt_of_le_of_lt hy (by norm_num))
  have he : Complex.logTaylor (3 + 1) y = y - y ^ 2 / 2 + y ^ 3 / 3 := by
    simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
    ring
  rw [he, show Complex.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3) =
    Complex.log (1 + y) - y + y ^ 2 / 2 - y ^ 3 / 3 by ring] at h
  refine h.trans ?_
  have hi : (1 - ‖y‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hp : 0 ≤ ‖y‖ ^ 4 := by positivity
  push_cast
  calc ‖y‖ ^ (3 + 1) * (1 - ‖y‖)⁻¹ / (3 + 1) ≤ ‖y‖ ^ (3 + 1) * 2 / (3 + 1) := by gcongr
    _ ≤ ‖y‖ ^ 4 := by norm_num; linarith

variable {α : Type*} {l : Filter α} {δ : α → ℝ} {ζ : α → ℂ} {ζ₀ : ℂ}

private theorem kl_small (hδ : Tendsto δ l (𝓝[>] 0)) (hζ : Tendsto ζ l (𝓝 ζ₀)) :
    Tendsto (fun a => (δ a : ℂ) * ζ a) l (𝓝 0) := by
  have h : Tendsto (fun a => (δ a : ℂ)) l (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_nhdsWithin_iff.mp hδ).1
    rw [Complex.ofReal_zero] at this
    exact this
  simpa using h.mul hζ

private theorem kl_small_le (hδ : Tendsto δ l (𝓝[>] 0)) (hζ : Tendsto ζ l (𝓝 ζ₀)) :
    ∀ᶠ a in l, ‖(δ a : ℂ) * ζ a‖ ≤ 1 / 2 := by
  have h := (kl_small hδ hζ).norm
  rw [norm_zero] at h
  exact (h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ h => h.le

private theorem kl_cube (hδ : Tendsto δ l (𝓝[>] 0)) (hζ : Tendsto ζ l (𝓝 ζ₀)) :
    Tendsto (fun a => (Complex.log (1 + δ a * ζ a) - δ a * ζ a + (δ a * ζ a) ^ 2 / 2) /
      (δ a : ℂ) ^ 3) l (𝓝 (ζ₀ ^ 3 / 3)) := by
  have hpos := (tendsto_nhdsWithin_iff.mp hδ).2
  have hδ0 := (tendsto_nhdsWithin_iff.mp hδ).1
  have hmain : Tendsto (fun a => ζ a ^ 3 / 3) l (𝓝 (ζ₀ ^ 3 / 3)) := (hζ.pow 3).div_const 3
  have herr : Tendsto (fun a => (Complex.log (1 + δ a * ζ a) - δ a * ζ a +
      (δ a * ζ a) ^ 2 / 2) / (δ a : ℂ) ^ 3 - ζ a ^ 3 / 3) l (𝓝 0) := by
    have hb : Tendsto (fun a => δ a * ‖ζ a‖ ^ 4) l (𝓝 0) := by
      simpa using hδ0.mul (hζ.norm.pow 4)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hpos, kl_small_le hδ hζ] with a ha hs
    have ha' : 0 < δ a := ha
    have hne : (δ a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha'.ne'
    have e : (Complex.log (1 + δ a * ζ a) - δ a * ζ a + (δ a * ζ a) ^ 2 / 2) / (δ a : ℂ) ^ 3 -
        ζ a ^ 3 / 3 = (Complex.log (1 + δ a * ζ a) - δ a * ζ a + (δ a * ζ a) ^ 2 / 2 -
          (δ a * ζ a) ^ 3 / 3) / (δ a : ℂ) ^ 3 := by
      field_simp
    rw [e, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha'.le,
      div_le_iff₀ (by positivity)]
    refine (kl_log_three hs).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha'.le]
    ring
  simpa using herr.add hmain

private theorem kl_square (hδ : Tendsto δ l (𝓝[>] 0)) (hζ : Tendsto ζ l (𝓝 ζ₀)) :
    Tendsto (fun a => (Complex.log (1 + δ a * ζ a) - δ a * ζ a) / (δ a : ℂ) ^ 2) l
      (𝓝 (-(ζ₀ ^ 2 / 2))) := by
  have hpos := (tendsto_nhdsWithin_iff.mp hδ).2
  have hδ0 := (tendsto_nhdsWithin_iff.mp hδ).1
  have hmain : Tendsto (fun a => -(ζ a ^ 2 / 2)) l (𝓝 (-(ζ₀ ^ 2 / 2))) :=
    ((hζ.pow 2).div_const 2).neg
  have herr : Tendsto (fun a => (Complex.log (1 + δ a * ζ a) - δ a * ζ a) / (δ a : ℂ) ^ 2 -
      -(ζ a ^ 2 / 2)) l (𝓝 0) := by
    have hb : Tendsto (fun a => δ a * ‖ζ a‖ ^ 3) l (𝓝 0) := by
      simpa using hδ0.mul (hζ.norm.pow 3)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hpos, kl_small_le hδ hζ] with a ha hs
    have ha' : 0 < δ a := ha
    have hne : (δ a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha'.ne'
    have e : (Complex.log (1 + δ a * ζ a) - δ a * ζ a) / (δ a : ℂ) ^ 2 - -(ζ a ^ 2 / 2) =
        (Complex.log (1 + δ a * ζ a) - δ a * ζ a + (δ a * ζ a) ^ 2 / 2) / (δ a : ℂ) ^ 2 := by
      field_simp
      ring
    rw [e, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha'.le,
      div_le_iff₀ (by positivity)]
    refine (kl_log_two hs).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha'.le]
    ring
  simpa using herr.add hmain

/-- The critical phase converges to the Airy integrand `e^{tζ³/3 + xζ² − uζ}`. -/
theorem tendsto_klPhase {t x u : ℝ} {n : α → ℕ} {w : α → ℝ} (hδ : Tendsto δ l (𝓝[>] 0))
    (hn : Tendsto (fun a => δ a ^ 2 * (n a - t / δ a ^ 3)) l (𝓝 (-2 * x)))
    (hw : Tendsto (fun a => δ a * (w a - t / δ a ^ 3 - n a)) l (𝓝 u))
    (hζ : Tendsto ζ l (𝓝 ζ₀)) :
    Tendsto (fun a => klPhase (t / δ a ^ 3) (n a) (w a) (1 + δ a * ζ a)) l
      (𝓝 (Complex.exp (t * ζ₀ ^ 3 / 3 + x * ζ₀ ^ 2 - u * ζ₀))) := by
  have hpos := (tendsto_nhdsWithin_iff.mp hδ).2
  have hnC := (Complex.continuous_ofReal.tendsto _).comp hn
  have hwC := (Complex.continuous_ofReal.tendsto _).comp hw
  have h := (((kl_cube hδ hζ).const_mul (t : ℂ)).add (hnC.mul (kl_square hδ hζ))).sub
    (hwC.mul hζ)
  have hlim : (t : ℂ) * (ζ₀ ^ 3 / 3) + ((-2 * x : ℝ) : ℂ) * -(ζ₀ ^ 2 / 2) - (u : ℂ) * ζ₀ =
      t * ζ₀ ^ 3 / 3 + x * ζ₀ ^ 2 - u * ζ₀ := by
    push_cast
    ring
  rw [hlim] at h
  refine ((Complex.continuous_exp.tendsto _).comp h).congr' ?_
  filter_upwards [hpos, kl_small_le hδ hζ] with a ha hs
  have ha' : 0 < δ a := ha
  have hne : (δ a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha'.ne'
  have hz : 1 + (δ a : ℂ) * ζ a ≠ 0 := by
    intro h0
    have : (δ a : ℂ) * ζ a = -1 := by linear_combination h0
    rw [this] at hs
    norm_num at hs
  have hpow : (1 + (δ a : ℂ) * ζ a) ^ n a =
      Complex.exp ((n a : ℂ) * Complex.log (1 + δ a * ζ a)) := by
    rw [Complex.exp_natCast_mul, Complex.exp_log hz]
  simp only [Function.comp_apply, klPhase]
  rw [hpow, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

end KPZIdentification.RBM.KernelLimit

end
