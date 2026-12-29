/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.CellSums
public import LeanPool.SetsOfUniqueness.Multiplier

/-!
# The large part and the rest (PROOF.md, 5.8)

The estimates behind the bound for `Φ • S`: the integral of the large cells, by the integral bound
for the multiplier (`large_part`); the integral of one of the remaining parts, expanded in the
Fourier series of `Θ` and bounded by the decay (2.1) (`rest_part`); the sum of these bounds over all
cells (`double_sum`). They are put together in `Uniq/WindowEstimate.lean`.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- If `g` is a continuous real function, then `x ↦ Θ(g(x))` is continuous. -/
theorem continuous_ev_real (Θ : Wiener) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous fun x : ℝ => ev Θ (g x : 𝕋) :=
  (continuous_ev Θ).comp ((AddCircle.continuous_mk' (2 * Real.pi)).comp hg)

/-- The multiplier on the scale of the window: `Θ_I(x) = Θ(2π (x - y₀) / d)`. -/
noncomputable def ThI (Θ : Wiener) (y₀ d x : ℝ) : ℂ := ev Θ ((2 * Real.pi * (x - y₀) / d : ℝ) : 𝕋)

/-- The function `Θ_I` is continuous. -/
theorem ThI_continuous (Θ : Wiener) (y₀ d : ℝ) : Continuous (ThI Θ y₀ d) :=
  continuous_ev_real Θ (by fun_prop)

/-- (5.8), the large part. If `|f| ≤ Bf`, `f = 0` off `[y₀ - d / 2, y₀ + d]`, `|e| = 1`,
`|Z_j| ≤ K / α_j`, and `CΘ` is the integral bound of Section 3 for `Θ`, then the integral of
`f Θ_I e ∑_j 2 i Z_j sin (2π j (x - y₀) / d)` is at most `2 Bf K CΘ d / π`. -/
theorem large_part (Θ : Wiener) (CΘ : ℝ) (J : Finset ℕ) (α : ℕ → ℝ) (hα : ∀ j ∈ J, 0 < α j)
    (hΘ : ∫ z in (0 : ℝ)..(2 * Real.pi), ‖ev Θ (z : 𝕋)‖ * ∑ j ∈ J, |Real.sin (j * z)| / α j ≤ CΘ)
    (y₀ d : ℝ) (hd : 0 < d) (f : ℝ → ℂ) (Bf : ℝ) (hBf : 0 ≤ Bf)
    (hf0 : ∀ x ∉ Icc (y₀ - d / 2) (y₀ - d / 2 + 3 * d / 2), f x = 0)
    (hf : ∀ x, ‖f x‖ ≤ Bf) (Z : ℕ → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hZ : ∀ j ∈ J, ‖Z j‖ ≤ K / α j) (e : ℝ → ℂ) (he : ∀ x, ‖e x‖ = 1) :
    ‖∫ x : ℝ, f x * ThI Θ y₀ d x * e x *
      ∑ j ∈ J, 2 * Complex.I * Z j * (Real.sin (j * (2 * Real.pi * (x - y₀) / d)) : ℂ)‖ ≤
      Bf * (2 * K) * (d / (2 * Real.pi) * (2 * CΘ)) := by
  have hpi := Real.two_pi_pos
  let h : ℝ → ℝ := fun z => ‖ev Θ (z : 𝕋)‖ * ∑ j ∈ J, |Real.sin (j * z)| / α j
  have hc : Continuous h := by
    refine (continuous_ev_real Θ continuous_id).norm.mul (continuous_finsetSum _ fun j _ => ?_)
    exact (Real.continuous_sin.comp (by fun_prop)).abs.div_const _
  have h0 : ∀ z, 0 ≤ h z := fun z => mul_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun j hj => div_nonneg (abs_nonneg _) (hα j hj).le)
  -- the integrand is bounded by `Bf * 2K * h(z)` on the support of `f`
  set a' := y₀ - d / 2 with ha'
  have step1 : ‖∫ x : ℝ, f x * ThI Θ y₀ d x * e x *
      ∑ j ∈ J, 2 * Complex.I * Z j * (Real.sin (j * (2 * Real.pi * (x - y₀) / d)) : ℂ)‖ ≤
      ∫ x in a'..(a' + 3 * d / 2), Bf * (2 * K) * h (2 * Real.pi * (x - y₀) / d) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Icc a' (a' + 3 * d / 2)) (fun x hx => by rw [hf0 x hx]; ring),
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun x => ?_)
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · rw [norm_mul, norm_mul, norm_mul, he, mul_one]
      have b1 : ‖∑ j ∈ J, 2 * Complex.I * Z j *
          (Real.sin (j * (2 * Real.pi * (x - y₀) / d)) : ℂ)‖ ≤
          2 * K * ∑ j ∈ J, |Real.sin (j * (2 * Real.pi * (x - y₀) / d))| / α j := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, mul_one]
        have := hZ j hj
        have h1 := hα j hj
        calc _ ≤ 2 * (K / α j) * |Real.sin (j * (2 * Real.pi * (x - y₀) / d))| := by gcongr
          _ = _ := by ring
      calc _ ≤ Bf * ‖ThI Θ y₀ d x‖ *
            (2 * K * ∑ j ∈ J, |Real.sin (j * (2 * Real.pi * (x - y₀) / d))| / α j) := by
            have := hf x
            gcongr
        _ = _ := by simp only [h, ThI]; ring
  -- substitution and two periods
  have per : Function.Periodic h (2 * Real.pi) := by
    intro z
    simp only [h]
    congr 1
    · congr 2
      rw [coe_eq_iff]; exact ⟨1, by push_cast; ring⟩
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_add, show (j : ℝ) * (2 * Real.pi) = ((j : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi]
  have ii : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b => hc.intervalIntegrable a b
  have step2 : ∫ x in a'..(a' + 3 * d / 2), h (2 * Real.pi * (x - y₀) / d) ≤
      d / (2 * Real.pi) * (2 * CΘ) := by
    have e1 : ∀ x : ℝ, 2 * Real.pi * (x - y₀) / d =
        (2 * Real.pi / d) * x - (2 * Real.pi / d) * y₀ := fun x => by ring
    simp only [e1]
    rw [intervalIntegral.integral_comp_mul_sub h (by positivity : (2 * Real.pi / d) ≠ 0)]
    have e2 : 2 * Real.pi / d * a' - 2 * Real.pi / d * y₀ = -Real.pi := by
      rw [ha']; field_simp; ring
    have e3 : 2 * Real.pi / d * (a' + 3 * d / 2) - 2 * Real.pi / d * y₀ = 2 * Real.pi := by
      rw [ha']; field_simp; ring
    rw [e2, e3, smul_eq_mul, inv_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e4 : ∫ z in (-(2 * Real.pi))..(2 * Real.pi), h z ≤ 2 * CΘ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii (-(2 * Real.pi)) 0) (ii 0 _)]
      have := per.intervalIntegral_add_eq (-(2 * Real.pi)) 0
      rw [neg_add_cancel, zero_add] at this
      rw [this]; linarith
    refine le_trans ?_ e4
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ii (-(2 * Real.pi)) (-Real.pi)) (ii _ _)]
    have := intervalIntegral.integral_nonneg (μ := volume) (f := h)
      (by linarith [Real.pi_pos] : -(2 * Real.pi) ≤ -Real.pi) fun z _ => h0 z
    linarith
  refine step1.trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left step2 (by positivity)

/-- (5.8), one summand of the rest. For a window function `f` of height `Bf` and an `r` with the
bounds `M'` as in `IsWindow.mul`, the integral of `f Θ_I exp (-i n x) exp (2π i j (x - y₀) / d) r`
is at most `∑_l |Θ̂(l)| 24 Bf M' d / (1 + |j + l - n d / 2π|) ^ 2`. -/
theorem rest_part (Θ : Wiener) (y₀ d : ℝ) (hd : 0 < d) (f r : ℝ → ℂ) (Bf M' : ℝ)
    (hf : IsWindow f (y₀ - d / 2) (3 * d / 2) Bf) (hr : ContDiff ℝ 2 r)
    (r0 : ∀ x, |x - y₀| ≤ d → ‖r x‖ ≤ M')
    (r1 : ∀ x, |x - y₀| ≤ d → ‖deriv r x‖ ≤ M' / (3 * d / 2))
    (r2 : ∀ x, |x - y₀| ≤ d → ‖deriv (deriv r) x‖ ≤ M' / (3 * d / 2) ^ 2) (n j : ℤ) :
    ‖∫ x : ℝ, f x * ThI Θ y₀ d x * Complex.exp (-(n * x * Complex.I)) *
      (Complex.exp ((2 * Real.pi * j / d * (x - y₀) : ℝ) * Complex.I) * r x)‖ ≤
      ∑' l : ℤ, ‖coeff Θ l‖ * (4 * (4 * Bf * M') * (3 * d / 2) *
        (1 / (1 + 1 * |(j : ℝ) - (n * d / (2 * Real.pi) - l)|) ^ 2)) := by
  have hpi := Real.two_pi_pos
  have hℓ : 0 < 3 * d / 2 := by positivity
  have mem : ∀ x ∈ Icc (y₀ - d / 2) (y₀ - d / 2 + 3 * d / 2), |x - y₀| ≤ d := fun x hx =>
    abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have w := hf.mul hℓ hr (fun x hx => r0 x (mem x hx)) (fun x hx => r1 x (mem x hx))
    (fun x hx => r2 x (mem x hx))
  have hBf := hf.height_nonneg
  have hM' : 0 ≤ M' :=
    (norm_nonneg _).trans (r0 y₀ (by simpa only [sub_self, abs_zero] using hd.le))
  let κ : ℤ → ℝ := fun l => 2 * Real.pi * l / d + 2 * Real.pi * j / d - n
  let u : ℤ → ℂ := fun l => Complex.exp ((-(2 * Real.pi * l / d + 2 * Real.pi * j / d) * y₀ : ℝ) *
    Complex.I)
  have hu : ∀ l, ‖u l‖ = 1 := fun l => Complex.norm_exp_ofReal_mul_I _
  let Fl : ℤ → ℝ → ℂ := fun l x => (coeff Θ l * u l) *
    ((f x * r x) * Complex.exp (κ l * x * Complex.I))
  -- pointwise expansion
  have ptw : ∀ x : ℝ, HasSum (fun l => Fl l x) (f x * ThI Θ y₀ d x *
      Complex.exp (-(n * x * Complex.I)) *
      (Complex.exp ((2 * Real.pi * j / d * (x - y₀) : ℝ) * Complex.I) * r x)) := by
    intro x
    have h1 := (hasSum_ev Θ ((2 * Real.pi * (x - y₀) / d : ℝ) : 𝕋)).mul_left (f x *
      Complex.exp (-(n * x * Complex.I)) *
      (Complex.exp ((2 * Real.pi * j / d * (x - y₀) : ℝ) * Complex.I) * r x))
    have e1 : (fun l : ℤ => f x * Complex.exp (-(n * x * Complex.I)) *
        (Complex.exp ((2 * Real.pi * j / d * (x - y₀) : ℝ) * Complex.I) * r x) *
        (coeff Θ l * AddCircle.fourier l ((2 * Real.pi * (x - y₀) / d : ℝ) : 𝕋))) =
          fun l => Fl l x := by
      funext l
      simp only [Fl, u, κ]
      rw [fourier_coe_two_pi]
      have :
          Complex.exp (((-(2 * Real.pi * l / d + 2 * Real.pi * j / d) * y₀ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi * l / d + 2 * Real.pi * j / d - n : ℝ) : ℂ) * x * Complex.I) =
          Complex.exp (-(n * x * Complex.I)) *
          Complex.exp ((2 * Real.pi * j / d * (x - y₀) : ℝ) * Complex.I) *
          Complex.exp ((l : ℂ) * ((2 * Real.pi * (x - y₀) / d : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      linear_combination (-(coeff Θ l * f x * r x)) * this
    rw [e1] at h1
    convert h1 using 1
    simp only [ThI]; ring
  -- the integrals
  have nFl : ∀ l x, ‖Fl l x‖ = ‖coeff Θ l‖ * ‖f x * r x‖ := by
    intro l x
    simp only [Fl]
    rw [norm_mul, norm_mul, hu, mul_one, norm_mul (f x * r x),
      show ((κ l : ℝ) : ℂ) * x * Complex.I =
      ((κ l * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have cfr : Continuous fun x => f x * r x := w.contDiff.continuous
  have ifr : Integrable fun x => f x * r x := integrable_of_support cfr w.eq_zero
  have iFl : ∀ l, Integrable (Fl l) := fun l =>
    (integrable_of_support (a := y₀ - d / 2) (ℓ := 3 * d / 2) (by fun_prop)
      fun x hx => by rw [w.eq_zero x hx, zero_mul]).const_mul _
  have sFl : Summable fun l => ∫ x, ‖Fl l x‖ := by
    have : (fun l => ∫ x, ‖Fl l x‖) = fun l => ‖coeff Θ l‖ * ∫ x, ‖f x * r x‖ := by
      funext l; simp only [nFl]; rw [integral_const_mul]
    rw [this]; exact (summable_norm_coeff Θ).mul_right _
  have hs := hasSum_integral_of_summable_integral_norm iFl sFl
  have e2 : (∫ x, ∑' l, Fl l x) = ∫ x : ℝ, f x * ThI Θ y₀ d x * Complex.exp (-(n * x * Complex.I)) *
      (Complex.exp ((2 * Real.pi * j / d * (x - y₀) : ℝ) * Complex.I) * r x) :=
    integral_congr_ae (Eventually.of_forall fun x => (ptw x).tsum_eq)
  rw [e2] at hs
  -- the bound of one integral
  set c1 := 4 * (4 * Bf * M') * (3 * d / 2) with hc1
  have hc10 : 0 ≤ c1 := by positivity
  have bd : ∀ l, ‖∫ x, Fl l x‖ ≤ ‖coeff Θ l‖ *
      (c1 * (1 / (1 + 1 * |(j : ℝ) - (n * d / (2 * Real.pi) - l)|) ^ 2)) := by
    intro l
    simp only [Fl]
    rw [integral_const_mul, norm_mul, norm_mul, hu, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (IsWindow.norm_integral_le hℓ w (κ l)).trans ?_
    rw [mul_one_div]
    refine div_le_div_of_nonneg_left hc10 (by positivity) ?_
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have e3 : (j : ℝ) - (n * d / (2 * Real.pi) - l) = d / (2 * Real.pi) * κ l := by
      simp only [κ]; field_simp; ring
    rw [e3, abs_mul, abs_of_pos (by positivity : 0 < d / (2 * Real.pi)), one_mul]
    have : d / (2 * Real.pi) ≤ 3 * d / 2 := by
      rw [div_le_div_iff₀ hpi (by norm_num)]
      nlinarith [Real.pi_gt_three]
    have := mul_le_mul_of_nonneg_right this (abs_nonneg (κ l))
    linarith
  have sb : Summable fun l => ‖coeff Θ l‖ *
      (c1 * (1 / (1 + 1 * |(j : ℝ) - (n * d / (2 * Real.pi) - l)|) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_)
      ((summable_norm_coeff Θ).mul_right c1)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine mul_le_of_le_one_right hc10 ?_
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith [abs_nonneg ((j : ℝ) - (n * d / (2 * Real.pi) - l))])
  rw [← hs.tsum_eq]
  exact tsum_of_norm_bounded sb.hasSum bd

/-- (5.8), the double sum: the bounds of `rest_part`, with `κ` for `n d / 2π` and a constant `c1`
for `24 Bf M' d`, add up over all `j` to at most `4 c1 ‖Θ‖_A`. -/
theorem double_sum (Θ : Wiener) (c1 κ : ℝ) (hc1 : 0 ≤ c1) :
    Summable (fun j : ℤ => ∑' l : ℤ, ‖coeff Θ l‖ * (c1 * (1 / (1 + 1 * |(j : ℝ) - (κ - l)|) ^ 2))) ∧
    ∑' j : ℤ, ∑' l : ℤ, ‖coeff Θ l‖ * (c1 * (1 / (1 + 1 * |(j : ℝ) - (κ - l)|) ^ 2)) ≤
      4 * c1 * wnorm Θ := by
  have T := fun l : ℤ => tsum_decay_le 1 (κ - l) one_pos
  have nn : ∀ (l j : ℤ), 0 ≤ ‖coeff Θ l‖ * (c1 * (1 / (1 + 1 * |(j : ℝ) - (κ - l)|) ^ 2)) :=
    fun l j => by positivity
  have s1 : ∀ l : ℤ, Summable fun j : ℤ => ‖coeff Θ l‖ *
      (c1 * (1 / (1 + 1 * |(j : ℝ) - (κ - l)|) ^ 2)) :=
    fun l => (((T l).1).mul_left c1).mul_left _
  have b1 : ∀ l : ℤ, ∑' j : ℤ, ‖coeff Θ l‖ * (c1 * (1 / (1 + 1 * |(j : ℝ) - (κ - l)|) ^ 2)) ≤
      4 * c1 * ‖coeff Θ l‖ := by
    intro l
    rw [tsum_mul_left, tsum_mul_left]
    have := (T l).2
    calc _ ≤ ‖coeff Θ l‖ * (c1 * (2 * (1 + 1))) := by gcongr
      _ = _ := by ring
  have s2 : Summable fun l : ℤ => ∑' j : ℤ, ‖coeff Θ l‖ *
      (c1 * (1 / (1 + 1 * |(j : ℝ) - (κ - l)|) ^ 2)) :=
    Summable.of_nonneg_of_le (fun l => tsum_nonneg (nn l)) b1 ((summable_norm_coeff Θ).mul_left _)
  have sp : Summable fun p : ℤ × ℤ => ‖coeff Θ p.1‖ *
      (c1 * (1 / (1 + 1 * |(p.2 : ℝ) - (κ - p.1)|) ^ 2)) :=
    (summable_prod_of_nonneg fun p => nn p.1 p.2).mpr ⟨s1, s2⟩
  have sp' := sp.prod_symm
  refine ⟨sp'.prod, ?_⟩
  have := sp'.tsum_comm (f := fun (j l : ℤ) =>
    ‖coeff Θ l‖ * (c1 * (1 / (1 + 1 * |(j : ℝ) - (κ - l)|) ^ 2)))
  rw [← this]
  calc _ ≤ ∑' l : ℤ, 4 * c1 * ‖coeff Θ l‖ := s2.tsum_le_tsum b1 ((summable_norm_coeff Θ).mul_left _)
    _ = _ := tsum_mul_left

end Uniq
