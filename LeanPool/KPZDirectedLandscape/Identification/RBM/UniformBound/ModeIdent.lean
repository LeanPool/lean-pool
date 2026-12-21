/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.UniformBound.ModeLimit
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
import LeanPool.KPZDirectedLandscape.Identification.RBM.UniformBound.Laplace
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.PsiBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The limit modes are NQR's `Ψ^n_k`

`ubLimitMode t s k (x − a)` is `∂^k p_t(x − a)` for `k ≥ 0` (Gaussian integral for `k = 0`, then
differentiation under the integral) and `∫ ∂^{−m}(x, y) p_t(y − a) dy` for `k = −m < 0` (Laplace
transform of `∂^{−m}` and Fubini). Together: `ubLimitMode_eq_rbmPsiInt`.
-/

public section

open Filter MeasureTheory Set Polynomial
open scoped Real Topology

namespace KPZIdentification.RBM.UniformBound

open KPZIdentification.RBM.Formula KPZIdentification.RBM.TasepLimit

private theorem ub_cpow_half {x : ℝ} (hx : 0 ≤ x) : ((x : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ)
  := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  norm_num

/-- The mode `k = 0` is the heat kernel. -/
theorem ubLimitMode_zero {t : ℝ} (ht : 0 < t) (s u : ℝ) :
    ubLimitMode t s 0 u = (rbmHeat t u : ℂ) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hπ := Real.pi_pos
  have hb : (-(t : ℂ) / 2).re < 0 := by
    rw [show (-(t : ℂ) / 2) = ((-t / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    linarith
  have hint (φ : ℝ) : ubLimitIntegrand t s 0 u φ = Complex.exp (-(t : ℂ) / 2 * φ ^ 2 +
      (-(t * s + u) * Complex.I) * φ + (t * s ^ 2 / 2 + u * s)) := by
    unfold ubLimitIntegrand ubZeta
    rw [zpow_zero, one_mul, ← Complex.exp_add]
    congr 1
    linear_combination (t * φ ^ 2 / 2 : ℂ) * Complex.I_sq
  have hexp : (t * s ^ 2 / 2 + u * s : ℂ) - (-(t * s + u) * Complex.I) ^ 2 / (4 * (-(t : ℂ) / 2)) =
      ((-u ^ 2 / (2 * t) : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow, Complex.I_sq]
    field_simp
    ring
  have hroot : ((π : ℂ) / -(-(t : ℂ) / 2)) = ((2 * π / t : ℝ) : ℂ) := by
    push_cast
    field_simp
  unfold ubLimitMode
  simp_rw [hint]
  rw [integral_cexp_quadratic hb, hexp, hroot, ub_cpow_half (by positivity), ← Complex.ofReal_exp]
  unfold rbmHeat
  have hs : (2 * π)⁻¹ * Real.sqrt (2 * π / t) = (Real.sqrt (2 * π * t))⁻¹ := by
    have h1 : 0 < 2 * π * t := by positivity
    have h2 : Real.sqrt (2 * π / t) = 2 * π / Real.sqrt (2 * π * t) := by
      rw [show 2 * π / t = (2 * π) ^ 2 / (2 * π * t) by field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    rw [h2]
    field_simp
  rw [← mul_assoc, show (2 * π : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, hs, mul_comm, ← div_eq_mul_inv]

private theorem ub_norm_limit_exp {t s : ℝ} (φ : ℝ) :
    ‖Complex.exp (t * (ubZeta s φ ^ 2 / 2))‖ = Real.exp (t * s ^ 2 / 2) *
      Real.exp (-(t / 2) * φ ^ 2) := by
  have h : (t * (ubZeta s φ ^ 2 / 2) : ℂ).re = t * s ^ 2 / 2 + -(t / 2) * φ ^ 2 := by
    have h1 : (t * (ubZeta s φ ^ 2 / 2) : ℂ) =
        ((t * s ^ 2 / 2 + -(t / 2) * φ ^ 2 : ℝ) : ℂ) + ((-(t * s * φ) : ℝ) : ℂ) * Complex.I := by
      unfold ubZeta
      push_cast
      linear_combination (t * φ ^ 2 / 2 : ℂ) * Complex.I_sq
    rw [h1, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  rw [Complex.norm_exp, h, Real.exp_add]

private theorem ub_norm_exp_mul (s u φ : ℝ) :
    ‖Complex.exp (u * ubZeta s φ)‖ = Real.exp (s * u) := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul, ubZeta_re, mul_comm]

theorem continuous_ubLimitIntegrand (t : ℝ) {s : ℝ} (hs : 0 < s) (k : ℤ) (u : ℝ) :
    Continuous (ubLimitIntegrand t s k u) := by
  have hz := continuous_ubZeta s
  unfold ubLimitIntegrand
  exact ((hz.zpow₀ k fun φ => Or.inl (ubZeta_ne_zero hs φ)).mul (by fun_prop)).mul (by fun_prop)

/-- Gaussian domination of the limit integrand for nonnegative modes. -/
theorem norm_ubLimitIntegrand_le (t : ℝ) {s : ℝ} (hs : 0 < s) (n : ℕ) (u φ : ℝ) :
    ‖ubLimitIntegrand t s n u φ‖ ≤ (n.factorial * Real.exp (2 * s) * Real.exp (t * s ^ 2 / 2)) *
      Real.exp (s * u) * ubMajorant (t / 2) φ := by
  unfold ubLimitIntegrand
  rw [norm_mul, norm_mul, ub_norm_limit_exp, ub_norm_exp_mul, zpow_natCast, norm_pow]
  have hf : (0 : ℝ) < n.factorial := by positivity
  have h1 : ‖ubZeta s φ‖ ^ n ≤ n.factorial * Real.exp (2 * s) *
      (Real.exp (2 * φ) + Real.exp (-2 * φ)) := by
    have hz : ‖ubZeta s φ‖ ≤ 2 * (s + |φ|) := by
      linarith [norm_ubZeta_le hs φ, abs_nonneg φ]
    have h := Real.pow_div_factorial_le_exp _ ((norm_nonneg _).trans hz) n
    rw [div_le_iff₀ hf] at h
    have h2 : Real.exp (2 * |φ|) ≤ Real.exp (2 * φ) + Real.exp (-2 * φ) := by
      rcases abs_cases φ with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]
        linarith [Real.exp_pos (-2 * φ)]
      · rw [h, show 2 * -φ = -2 * φ by ring]
        linarith [Real.exp_pos (2 * φ)]
    calc _ ≤ (2 * (s + |φ|)) ^ n := pow_le_pow_left₀ (norm_nonneg _) hz n
      _ ≤ Real.exp (2 * (s + |φ|)) * n.factorial := h
      _ = n.factorial * Real.exp (2 * s) * Real.exp (2 * |φ|) := by
          rw [mul_add, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc _ ≤ n.factorial * Real.exp (2 * s) * (Real.exp (2 * φ) + Real.exp (-2 * φ)) *
        (Real.exp (t * s ^ 2 / 2) * Real.exp (-(t / 2) * φ ^ 2)) * Real.exp (s * u) := by gcongr
    _ = _ := by
        unfold ubMajorant
        rw [Real.exp_add, Real.exp_add]
        ring

theorem hasDerivAt_ubLimitMode {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (n : ℕ) (u : ℝ) :
    HasDerivAt (ubLimitMode t s n) (ubLimitMode t s (n + 1 : ℕ) u) u := by
  set C := ((n + 1).factorial * Real.exp (2 * s) * Real.exp (t * s ^ 2 / 2))
  have hmaj := integrable_ubMajorant (show 0 < t / 2 by positivity)
  have hmeas (k : ℕ) (v : ℝ) : AEStronglyMeasurable (ubLimitIntegrand t s k v) volume :=
    (continuous_ubLimitIntegrand t hs k v).aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun v φ => ubLimitIntegrand t s n v φ)
    (F' := fun v φ => ubLimitIntegrand t s (n + 1 : ℕ) v φ)
    (bound := fun φ => C * Real.exp (s * (u + 1)) * ubMajorant (t / 2) φ)
    (Metric.ball_mem_nhds u zero_lt_one) (Eventually.of_forall fun v => hmeas n v)
    ((hmaj.const_mul _).mono' (hmeas n u)
      (Eventually.of_forall fun φ => norm_ubLimitIntegrand_le t hs n u φ))
    (hmeas (n + 1) u)
    (Eventually.of_forall fun φ v hv => by
      refine (norm_ubLimitIntegrand_le t hs (n + 1) v φ).trans ?_
      have hv' : v ≤ u + 1 := by
        have := (abs_lt.mp (by simpa [Real.dist_eq] using hv : |v - u| < 1)).2
        linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hv' hs.le)) (by positivity)) (ubMajorant_nonneg _ φ))
    (hmaj.const_mul _)
    (Eventually.of_forall fun φ v _ => by
      have h1 : HasDerivAt (fun w : ℝ => Complex.exp (w * ubZeta s φ))
          (Complex.exp (v * ubZeta s φ) * (1 * ubZeta s φ)) v :=
        ((Complex.ofRealCLM.hasDerivAt (x := v)).mul_const (ubZeta s φ)).cexp
      have h2 := h1.const_mul (ubZeta s φ ^ (n : ℤ) * Complex.exp (t * (ubZeta s φ ^ 2 / 2)))
      refine h2.congr_deriv ?_
      simp only [ubLimitIntegrand, zpow_natCast, pow_succ]
      ring)
  exact h.2.const_mul _

/-- Nonnegative modes: `∂^k p_t`. -/
theorem ubLimitMode_natCast {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (a : ℝ) (n : ℕ) (x : ℝ) :
    ubLimitMode t s n (x - a) =
      (((rbmHeatDerivPoly t a n).eval x * rbmHeat t (x - a) : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero => simp [ubLimitMode_zero ht, rbmHeatDerivPoly]
  | succ n ih =>
    have h1 := (hasDerivAt_ubLimitMode ht hs n (x - a)).comp_sub_const x a
    have h2 := (hasDerivAt_rbmHeatDerivPoly ht a n x).ofReal_comp
    refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
    exact ih y

/-- Negative modes: `∂^{−(m+1)} p_t`. -/
theorem ubLimitMode_neg {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (m : ℕ) (a x : ℝ) :
    ubLimitMode t s (-((m + 1 : ℕ) : ℤ)) (x - a) =
      ((∫ y, rbmInvDeriv (m + 1) x y * rbmHeat t (y - a) : ℝ) : ℂ) := by
  let G : ℝ → ℝ → ℂ := fun φ y =>
    Complex.exp (t * (ubZeta s φ ^ 2 / 2)) * ((rbmInvDeriv (m + 1) x y : ℂ) *
      Complex.exp ((y - a : ℝ) * ubZeta s φ))
  have hG (φ : ℝ) : ∫ y, G φ y = ubLimitIntegrand t s (-((m + 1 : ℕ) : ℤ)) (x - a) φ := by
    simp only [G]
    rw [integral_const_mul]
    have h := integral_rbmInvDeriv_mul_cexp (by rw [ubZeta_re]; exact hs) m x a (ζ := ubZeta s φ)
    rw [h]
    unfold ubLimitIntegrand
    rw [zpow_neg, zpow_natCast]
    ring
  have hint : Integrable (Function.uncurry G) (volume.prod volume) := by
    have h1 : Integrable fun φ : ℝ => Real.exp (t * s ^ 2 / 2) * Real.exp (-(t / 2) * φ ^ 2) :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < t / 2)).const_mul _
    have h2 := integrable_rbmInvDeriv_mul_exp hs m x a
    refine (h1.mul_prod h2).mono' ?_ (Eventually.of_forall fun z => ?_)
    · have hz := continuous_ubZeta s
      refine Measurable.aestronglyMeasurable (Measurable.mul ?_ (Measurable.mul ?_ ?_))
      · exact (by fun_prop : Continuous fun z : ℝ × ℝ =>
          Complex.exp (t * (ubZeta s z.1 ^ 2 / 2))).measurable
      · exact Complex.measurable_ofReal.comp ((measurable_rbmInvDeriv (m + 1)).comp
          (measurable_const.prodMk measurable_snd))
      · exact (by fun_prop : Continuous fun z : ℝ × ℝ =>
          Complex.exp ((z.2 - a : ℝ) * ubZeta s z.1)).measurable
    · refine le_of_eq ?_
      simp only [Function.uncurry, G]
      rw [norm_mul, norm_mul, ub_norm_limit_exp, ub_norm_exp_mul, Complex.norm_real,
        Real.norm_of_nonneg (rbmInvDeriv_nonneg _ _ _)]
  have hinner (y : ℝ) : (2 * π : ℂ)⁻¹ * ∫ φ, G φ y =
      ((rbmInvDeriv (m + 1) x y * rbmHeat t (y - a) : ℝ) : ℂ) := by
    have h := ubLimitMode_zero ht s (y - a)
    rw [Complex.ofReal_mul, ← h]
    unfold ubLimitMode
    rw [mul_left_comm, ← integral_const_mul (rbmInvDeriv (m + 1) x y : ℂ)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    simp only [G, ubLimitIntegrand, zpow_zero]
    ring
  unfold ubLimitMode
  simp_rw [← hG]
  rw [integral_integral_swap hint, ← integral_const_mul]
  simp_rw [hinner]
  exact integral_ofReal

/-- The limit modes are the modes of NQR Thm 5.1: the mode `k` of row `n` starts from the particle
`j = n − k`. -/
theorem ubLimitMode_eq_rbmPsiInt {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (X0 : ℕ → ℝ) (n j : ℕ)
    (x : ℝ) :
    ubLimitMode t s ((n : ℤ) - j) (x - X0 j) = (rbmPsiInt X0 t n ((n : ℤ) - j) x : ℂ) := by
  rcases le_or_gt j n with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : ((j + k : ℕ) : ℤ) - j = (k : ℤ) := by push_cast; ring
    rw [hk, ubLimitMode_natCast ht hs, rbmPsiInt_of_nonneg ht _ (Int.natCast_nonneg k),
      Int.toNat_natCast, Nat.add_sub_cancel]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    have hk : (n : ℤ) - (n + m + 1 : ℕ) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hk, ubLimitMode_neg ht hs, rbmPsiInt_of_neg _ _ _ (by omega), neg_neg,
      Int.toNat_natCast, add_assoc]

end KPZIdentification.RBM.UniformBound

end
