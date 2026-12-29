/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Euler's product for the cosine, and two integrals it evaluates

Adapted and generalized from EulerArchivesProofs, module `E587`.

Mathlib has Euler's product for the sine. This file derives the product for the cosine,
`cos (π z / 2) = ∏ (1 - z² / (2 j + 1)²)`, for every complex `z`. Away from the even integers it is
the quotient of the products for `sin (π z)` and `sin (π z / 2)`; the even integers are reached
from `0` by steps of `2`, under which the partial products change sign in the limit.

Taken logarithmically, the two products give, for `|a| < b`,

* `∫₀^∞ (cosh (a t) - 1) / (t sinh (b t)) dt = -log (cos (π a / (2 b)))`,
* `∫₀^∞ (cosh (a t) - 1) / (t (exp (b t) - 1)) dt = -log (sinc (π a / b)) / 2`,

both absolutely convergent. For `0 < a < b` and `x = exp (-t)` the first is half of the integral
over `(0, ∞)` of `(2 x^b - x^(b - a) - x^(b + a)) / ((1 - x^(2 b)) x log x)`, for which L. Euler,
*Observationes in aliquot theoremata illustrissimi de la Grange* (E587), §§ 35-36, gives the
value `2 log (cos (π a / (2 b)))`, with the wrong sign.

## Main statements

* `Complex.tendsto_euler_cos_prod`, `Real.tendsto_euler_cos_prod`
* `Real.integral_cosh_sub_one_div_mul_sinh`
* `Real.integral_cosh_sub_one_div_mul_exp_sub_one`
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real

/-! ### The product for the cosine -/

namespace Complex

/-- The partial products of the cosine. -/
private noncomputable def cosPartialProd (z : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - z ^ 2 / (2 * (j : ℂ) + 1) ^ 2)

private theorem two_mul_add_one_ne_zero (n : ℕ) : 2 * (n : ℂ) + 1 ≠ 0 := by
  exact_mod_cast (by omega : 2 * n + 1 ≠ 0)

private theorem cosPartialProd_add_two (z : ℂ) (n : ℕ) :
    cosPartialProd (z + 2) n * (2 * n - 1 - z) = -(cosPartialProd z n * (2 * n + 1 + z)) := by
  induction n with
  | zero => simp [cosPartialProd]; ring
  | succ n ih =>
    have h := two_mul_add_one_ne_zero n
    have e (w : ℂ) : cosPartialProd w (n + 1) =
        cosPartialProd w n * ((2 * n + 1 - w) * (2 * n + 1 + w) / (2 * n + 1) ^ 2) := by
      rw [cosPartialProd, Finset.prod_range_succ, ← cosPartialProd]
      congr 1
      field_simp
      ring
    rw [e, e]
    push_cast
    linear_combination (2 * n + 3 + z) * (2 * n + 1 - z) / (2 * n + 1) ^ 2 * ih

private theorem tendsto_cosPartialProd_add_two {z l : ℂ}
    (h : Tendsto (cosPartialProd z) atTop (𝓝 l)) :
    Tendsto (cosPartialProd (z + 2)) atTop (𝓝 (-l)) := by
  have hn : Tendsto (fun n : ℕ ↦ ((n : ℂ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hr : Tendsto (fun n : ℕ ↦ (2 + (1 + z) * (n : ℂ)⁻¹) / (2 - (1 + z) * (n : ℂ)⁻¹)) atTop
      (𝓝 1) := by
    have h := ((hn.const_mul (1 + z)).const_add 2).div ((hn.const_mul (1 + z)).const_sub 2)
      (by simp)
    rw [mul_zero, add_zero, sub_zero, div_self two_ne_zero] at h
    exact h
  have hd : ∀ᶠ n : ℕ in atTop, 2 - (1 + z) * (n : ℂ)⁻¹ ≠ 0 :=
    ((hn.const_mul (1 + z)).const_sub 2).eventually_ne (by simp)
  have h1 := (h.mul hr).neg
  rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [hd, eventually_ne_atTop 0] with n hn hn0
  have hn0' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  have e1 : 2 * (n : ℂ) - 1 - z = n * (2 - (1 + z) * (n : ℂ)⁻¹) := by field_simp; ring
  have e2 : 2 * (n : ℂ) + 1 + z = n * (2 + (1 + z) * (n : ℂ)⁻¹) := by field_simp; ring
  have h2 := cosPartialProd_add_two z n
  rw [e1, e2] at h2
  rw [← mul_div_assoc, neg_eq_iff_eq_neg, div_eq_iff hn]
  refine mul_left_cancel₀ hn0' ?_
  linear_combination h2

private theorem tendsto_cosPartialProd_two_mul_nat (m : ℕ) :
    Tendsto (cosPartialProd (2 * m)) atTop (𝓝 (cos (π * (2 * m) / 2))) := by
  induction m with
  | zero => simpa using tendsto_const_nhds.congr fun n ↦ by simp [cosPartialProd]
  | succ m ih =>
    have h := tendsto_cosPartialProd_add_two ih
    rw [← cos_add_pi] at h
    convert h using 2
    · push_cast; ring
    · push_cast; ring_nf

private theorem prod_two_mul (z : ℂ) (n : ℕ) :
    ∏ j ∈ Finset.range (2 * n), (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2) =
      cosPartialProd z n * ∏ j ∈ Finset.range n, (1 - (z / 2) ^ 2 / ((j : ℂ) + 1) ^ 2) := by
  induction n with
  | zero => simp [cosPartialProd]
  | succ n ih =>
    have h : z ^ 2 / (((2 * n + 1 : ℕ) : ℂ) + 1) ^ 2 = (z / 2) ^ 2 / ((n : ℂ) + 1) ^ 2 := by
      have : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      rw [show ((2 * n + 1 : ℕ) : ℂ) + 1 = 2 * ((n : ℂ) + 1) by push_cast; ring]
      field_simp
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, h, cosPartialProd, cosPartialProd, Finset.prod_range_succ, Finset.prod_range_succ]
    push_cast
    ring

/-- **Euler's product for the cosine.** -/
theorem tendsto_euler_cos_prod (z : ℂ) :
    Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (1 - z ^ 2 / (2 * (j : ℂ) + 1) ^ 2)) atTop
      (𝓝 (cos (π * z / 2))) := by
  change Tendsto (cosPartialProd z) atTop _
  by_cases hs : sin (π * (z / 2)) = 0
  · obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hs
    have hz : z = 2 * k := by
      have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      refine mul_left_cancel₀ this ?_
      linear_combination 2 * hk
    have h := tendsto_cosPartialProd_two_mul_nat k.natAbs
    rcases k.natAbs_eq with e | e
    · have e' : (k : ℂ) = (k.natAbs : ℂ) := by simpa using congrArg (Int.cast (R := ℂ)) e
      rwa [hz, e']
    · have e' : (k : ℂ) = -(k.natAbs : ℂ) := by simpa using congrArg (Int.cast (R := ℂ)) e
      rw [hz, e', show (π : ℂ) * (2 * -(k.natAbs : ℂ)) / 2 = -(π * (2 * k.natAbs) / 2) by ring,
        cos_neg]
      refine h.congr fun n ↦ ?_
      simp only [cosPartialProd]
      refine Finset.prod_congr rfl fun j _ ↦ by ring
  · have h1 := (tendsto_euler_sin_prod z).comp (tendsto_id.const_mul_atTop' (zero_lt_two (α := ℕ)))
    have h2 := tendsto_euler_sin_prod (z / 2)
    have h3 := h1.div (h2.const_mul 2) (mul_ne_zero two_ne_zero hs)
    have h4 : sin (π * z) / (2 * sin (π * (z / 2))) = cos (π * z / 2) := by
      rw [show (π : ℂ) * z = 2 * (π * (z / 2)) by ring, sin_two_mul,
        div_eq_iff (mul_ne_zero two_ne_zero hs)]
      ring_nf
    rw [h4] at h3
    refine h3.congr' ?_
    filter_upwards [h2.eventually_ne hs] with n hn
    simp only [Pi.div_apply, Function.comp_apply, id_eq]
    rw [prod_two_mul, div_eq_iff (mul_ne_zero two_ne_zero hn)]
    ring

end Complex

namespace Real

/-- **Euler's product for the cosine**, real form. -/
theorem tendsto_euler_cos_prod (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (1 - x ^ 2 / (2 * (j : ℝ) + 1) ^ 2)) atTop
      (𝓝 (cos (π * x / 2))) := by
  have h := (Complex.continuous_re.tendsto _).comp (Complex.tendsto_euler_cos_prod x)
  rw [show (Complex.cos (π * x / 2)).re = cos (π * x / 2) by
    rw [← Complex.ofReal_re (cos _)]; push_cast; rfl] at h
  refine h.congr fun n ↦ ?_
  rw [Function.comp_apply, ← Complex.ofReal_re (∏ j ∈ Finset.range n, _)]
  push_cast
  rfl

/-- Euler's product for the sine, divided by its first factor. -/
private theorem tendsto_euler_sinc_prod (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2)) atTop
      (𝓝 (sinc (π * x))) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h0 : π * x ≠ 0 := mul_ne_zero pi_ne_zero hx
    rw [sinc_of_ne_zero h0]
    exact ((tendsto_euler_sin_prod x).div_const (π * x)).congr fun n ↦ by field_simp

/-! ### The integrals -/

/-- Frullani's integral for the exponential, with its convergence. -/
private theorem integral_exp_sub_exp {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun t ↦ t⁻¹ * (exp (-(p * t)) - exp (-(q * t)))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t⁻¹ * (exp (-(p * t)) - exp (-(q * t))) = log (q / p) := by
  have key {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
      IntegrableOn (fun t ↦ t⁻¹ * (exp (-(p * t)) - exp (-(q * t)))) (Ioi 0) := by
    have hi : IntegrableOn (fun t ↦ (q - p) * exp (-p * t)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hp).const_mul _
    refine hi.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have ht : 0 < t := ht
    have h1 : exp (-(q * t)) = exp (-p * t) * exp (-((q - p) * t)) := by
      rw [← exp_add]; ring_nf
    have h2 := add_one_le_exp (-((q - p) * t))
    have h3 : exp (-((q - p) * t)) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (sub_nonneg.2 hpq) ht.le))
    have h4 := exp_pos (-p * t)
    rw [h1, ← neg_mul, norm_of_nonneg (mul_nonneg (inv_nonneg.2 ht.le) (by nlinarith)),
      inv_mul_le_iff₀ ht]
    nlinarith
  have hi : IntegrableOn (fun t ↦ t⁻¹ * (exp (-(p * t)) - exp (-(q * t)))) (Ioi 0) := by
    rcases le_total p q with h | h
    · exact key hp h
    · exact (key hq h).neg.congr (Eventually.of_forall fun t ↦ by simp only [Pi.neg_apply]; ring)
  refine ⟨hi, ?_⟩
  have h := Frullani.integral_Ioi_eq (f := fun t : ℝ ↦ exp (-t)) (L := 1) (R := 0)
    ((by fun_prop : Continuous fun t : ℝ ↦ exp (-t)).locallyIntegrable.locallyIntegrableOn _)
    hp hq ?_ (tendsto_exp_neg_atTop_nhds_zero) (by simpa only [smul_eq_mul] using hi)
  · simpa using h
  · have : Tendsto (fun t : ℝ ↦ exp (-t)) (𝓝 0) (𝓝 (exp (-0))) :=
      (by fun_prop : Continuous fun t : ℝ ↦ exp (-t)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds

variable {a : ℝ}

/-- One term of the expansion in exponentials. -/
private theorem integral_cosh_term {c : ℝ} (hc : |a| < c) :
    IntegrableOn (fun t ↦ t⁻¹ * (2 * (cosh (a * t) - 1)) * exp (-(c * t))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t⁻¹ * (2 * (cosh (a * t) - 1)) * exp (-(c * t)) =
        -log (1 - a ^ 2 / c ^ 2) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hc
  have h0 : 0 < c := (abs_nonneg a).trans_lt hc
  have hm : 0 < c - a := by linarith
  have hp : 0 < c + a := by linarith
  have i1 := integral_exp_sub_exp hm h0
  have i2 := integral_exp_sub_exp hp h0
  have e : (fun t ↦ t⁻¹ * (2 * (cosh (a * t) - 1)) * exp (-(c * t))) =
      fun t ↦ t⁻¹ * (exp (-((c - a) * t)) - exp (-(c * t))) +
        t⁻¹ * (exp (-((c + a) * t)) - exp (-(c * t))) := by
    funext t
    rw [cosh_eq, show -((c - a) * t) = a * t + -(c * t) by ring,
      show -((c + a) * t) = -(a * t) + -(c * t) by ring, exp_add, exp_add]
    ring
  rw [e]
  refine ⟨i1.1.add i2.1, ?_⟩
  rw [integral_add i1.1 i2.1, i1.2, i2.2, ← log_mul (by positivity) (by positivity), ← log_inv]
  congr 1
  have : c ^ 2 - a ^ 2 ≠ 0 := by
    rw [show c ^ 2 - a ^ 2 = (c - a) * (c + a) by ring]
    positivity
  field_simp
  ring

/-- If `K t = ∑ exp (-c j t)` and `∏ (1 - a² / (c j)²)` converges to `l > 0`, then `-log l` is an
integral of `K`. -/
private theorem integral_cosh_mul_of_tendsto {c : ℕ → ℝ} {K : ℝ → ℝ} {l : ℝ} (hc : ∀ j, |a| < c j)
    (hK : ∀ t, 0 < t → HasSum (fun j ↦ exp (-(c j * t))) (K t)) (hl : 0 < l)
    (hP : Tendsto (fun n ↦ ∏ j ∈ Finset.range n, (1 - a ^ 2 / c j ^ 2)) atTop (𝓝 l)) :
    IntegrableOn (fun t ↦ t⁻¹ * (2 * (cosh (a * t) - 1)) * K t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t⁻¹ * (2 * (cosh (a * t) - 1)) * K t = -log l := by
  have hc0 (j : ℕ) : 0 < c j := (abs_nonneg a).trans_lt (hc j)
  have hq (j : ℕ) : a ^ 2 / c j ^ 2 < 1 := by
    rw [div_lt_one (pow_pos (hc0 j) 2), ← sq_abs a]
    exact pow_lt_pow_left₀ (hc j) (abs_nonneg a) two_ne_zero
  have hs : HasSum (fun j ↦ -log (1 - a ^ 2 / c j ^ 2)) (-log l) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun j ↦ neg_nonneg.2 (log_nonpos
      (sub_nonneg.2 (hq j).le) (sub_le_self _ (by positivity)))]
    refine (((continuousAt_log hl.ne').tendsto.comp hP).neg).congr fun n ↦ ?_
    rw [Function.comp_apply, Finset.sum_neg_distrib,
      log_prod fun j _ ↦ (sub_pos.2 (hq j)).ne']
  have hnn : ∀ t ∈ Ioi (0 : ℝ), ∀ j,
      0 ≤ t⁻¹ * (2 * (cosh (a * t) - 1)) * exp (-(c j * t)) := fun t ht j ↦
    mul_nonneg (mul_nonneg (inv_nonneg.2 (le_of_lt ht))
      (mul_nonneg zero_le_two (sub_nonneg.2 (one_le_cosh _)))) (exp_pos _).le
  have hn (j : ℕ) : ∫ t in Ioi (0 : ℝ), ‖t⁻¹ * (2 * (cosh (a * t) - 1)) * exp (-(c j * t))‖ =
      -log (1 - a ^ 2 / c j ^ 2) := by
    rw [← (integral_cosh_term (hc j)).2]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ norm_of_nonneg (hnn t ht j)
  have hI := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun j ↦ (integral_cosh_term (hc j)).1) (by simpa only [hn] using hs.summable)
  simp only [(integral_cosh_term (hc _)).2] at hI
  have hv : ∫ t in Ioi (0 : ℝ), t⁻¹ * (2 * (cosh (a * t) - 1)) * K t = -log l := by
    rw [hs.unique hI]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ((hK t ht).mul_left _).tsum_eq.symm
  refine ⟨?_, hv⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · refine Integrable.of_integral_ne_zero (hv ▸ ne_of_gt ?_)
    refine hasSum_lt (i := 0) (f := fun _ ↦ 0) (fun j ↦ ?_) ?_ hasSum_zero hs
    · exact neg_nonneg.2 (log_nonpos (sub_nonneg.2 (hq j).le) (sub_le_self _ (by positivity)))
    · have := hc0 0
      exact neg_pos.2 (log_neg (sub_pos.2 (hq 0)) (sub_lt_self _ (by positivity)))

/-- For `|a| < b`, `∫₀^∞ (cosh (a t) - 1) / (t sinh (b t)) dt = -log (cos (π a / (2 b)))`. -/
theorem integral_cosh_sub_one_div_mul_sinh {b : ℝ} (hab : |a| < b) :
    IntegrableOn (fun t ↦ (cosh (a * t) - 1) / (t * sinh (b * t))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (cosh (a * t) - 1) / (t * sinh (b * t)) =
        -log (cos (π * a / (2 * b))) := by
  have hb : 0 < b := (abs_nonneg a).trans_lt hab
  have hlt : |a / b| < 1 := by rwa [abs_div, abs_of_pos hb, div_lt_one hb]
  have hP := tendsto_euler_cos_prod (a / b)
  rw [show π * (a / b) / 2 = π * a / (2 * b) by field_simp] at hP
  have hl : 0 < cos (π * a / (2 * b)) := by
    rw [show π * a / (2 * b) = π / 2 * (a / b) by field_simp]
    obtain ⟨h1, h2⟩ := abs_lt.1 hlt
    exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have h := integral_cosh_mul_of_tendsto (a := a) (c := fun j ↦ (2 * (j : ℝ) + 1) * b)
    (K := fun t ↦ (2 * sinh (b * t))⁻¹) (fun j ↦ by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hb.le]) (fun t ht ↦ ?_) hl
    (hP.congr fun n ↦ Finset.prod_congr rfl fun j _ ↦ by field_simp)
  · have e : (fun t ↦ t⁻¹ * (2 * (cosh (a * t) - 1)) * (2 * sinh (b * t))⁻¹) =
        fun t ↦ (cosh (a * t) - 1) / (t * sinh (b * t)) := by
      funext t
      rw [mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rwa [e] at h
  · have hbt : 0 < b * t := mul_pos hb ht
    have hg := (hasSum_geometric_of_lt_one (exp_pos (-(2 * (b * t)))).le
      (exp_lt_one_iff.2 (by linarith))).mul_left (exp (-(b * t)))
    convert hg using 1
    · funext j
      rw [← exp_natCast_mul, ← exp_add]
      ring_nf
    · rw [sinh_eq, show -(2 * (b * t)) = -(b * t) + -(b * t) by ring, exp_add,
        exp_neg]
      have h1 : 1 < exp (b * t) := one_lt_exp_iff.2 hbt
      have h2 : exp (b * t) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp

/-- For `|a| < b`,
`∫₀^∞ (cosh (a t) - 1) / (t (exp (b t) - 1)) dt = -log (sinc (π a / b)) / 2`. -/
theorem integral_cosh_sub_one_div_mul_exp_sub_one {b : ℝ} (hab : |a| < b) :
    IntegrableOn (fun t ↦ (cosh (a * t) - 1) / (t * (exp (b * t) - 1))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (cosh (a * t) - 1) / (t * (exp (b * t) - 1)) =
        -log (sinc (π * a / b)) / 2 := by
  have hb : 0 < b := (abs_nonneg a).trans_lt hab
  have hlt : |a / b| < 1 := by rwa [abs_div, abs_of_pos hb, div_lt_one hb]
  have hP := tendsto_euler_sinc_prod (a / b)
  rw [← mul_div_assoc] at hP
  have hl : 0 < sinc (π * a / b) := by
    refine sinc_pos ?_
    rw [mul_div_assoc, abs_mul, abs_of_pos pi_pos]
    exact mul_lt_of_lt_one_right pi_pos hlt
  have h := integral_cosh_mul_of_tendsto (a := a) (c := fun j ↦ ((j : ℝ) + 1) * b)
    (K := fun t ↦ (exp (b * t) - 1)⁻¹) (fun j ↦ by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hb.le]) (fun t ht ↦ ?_) hl
    (hP.congr fun n ↦ Finset.prod_congr rfl fun j _ ↦ by field_simp)
  · have e : (fun t ↦ t⁻¹ * (2 * (cosh (a * t) - 1)) * (exp (b * t) - 1)⁻¹) =
        fun t ↦ 2 * ((cosh (a * t) - 1) / (t * (exp (b * t) - 1))) := by
      funext t
      rw [div_eq_mul_inv, mul_inv]
      ring
    rw [e, integral_const_mul] at h
    refine ⟨(h.1.const_mul 2⁻¹).congr (Eventually.of_forall fun t ↦ by simp), ?_⟩
    linarith [h.2]
  · have hbt : 0 < b * t := mul_pos hb ht
    have hg := (hasSum_geometric_of_lt_one (exp_pos (-(b * t))).le
      (exp_lt_one_iff.2 (by linarith))).mul_left (exp (-(b * t)))
    convert hg using 1
    · funext j
      rw [← exp_natCast_mul, ← exp_add]
      ring_nf
    · have h1 : 1 < exp (b * t) := one_lt_exp_iff.2 hbt
      have h2 : exp (b * t) - 1 ≠ 0 := by linarith
      rw [exp_neg]
      field_simp

end Real
