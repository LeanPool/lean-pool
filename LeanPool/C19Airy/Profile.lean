/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The truncated Airy profile and its cutoff estimates -/

open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology Interval

namespace C19Airy
@[expose] public noncomputable section

/-- The unit complex phase associated to a real angle. -/
def phase (z : ℝ) : ℂ := Complex.exp (I * (z : ℂ))

@[simp] theorem norm_phase (z : ℝ) : ‖phase z‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal z

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, ofReal_add, mul_add, Complex.exp_add]

/-- The cubic Fourier integrand for the Airy profile. -/
def airyKernel (y q : ℝ) : ℂ := phase (q ^ 3 / 3 + y * q)

/-- The Airy integral over the symmetric band from `-R` to `R`. -/
def truncatedAiry (R y : ℝ) : ℂ := ∫ q in -R..R, airyKernel y q

/-- The finite-band cubic-phase packet after multiplication by the free quadratic phase. -/
def freeTruncation (R t x : ℝ) : ℂ :=
  ∫ q in -R..R, phase (q ^ 3 / 3 + t * q ^ 2 + x * q)

private theorem continuous_kernel (y : ℝ) : Continuous (airyKernel y) := by
  unfold airyKernel phase
  fun_prop

/-- Translating the cubic phase's momentum variable leaves only a
unit-modulus phase and the translated Airy profile. -/
theorem freeTruncation_shift (R t x : ℝ) :
    freeTruncation R t x = phase (2 * t ^ 3 / 3 - t * x) *
      ∫ q in -R + t..R + t, airyKernel (x - t ^ 2) q := by
  unfold freeTruncation
  have h (q : ℝ) : q ^ 3 / 3 + t * q ^ 2 + x * q =
      (2 * t ^ 3 / 3 - t * x) + ((q + t) ^ 3 / 3 + (x - t ^ 2) * (q + t)) := by ring
  simp_rw [h]
  simp only [phase_add (2 * t ^ 3 / 3 - t * x)]
  change (∫ q in -R..R, phase (2 * t ^ 3 / 3 - t * x) * airyKernel (x - t ^ 2) (q + t)) = _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right]

private theorem kernel_derivative (y q : ℝ) :
    HasDerivAt (airyKernel y) (airyKernel y q * (I * ((q ^ 2 + y : ℝ) : ℂ))) q := by
  have hc : HasDerivAt (fun q : ℝ => q ^ 3 / 3 + y * q) (q ^ 2 + y) q := by
    have hp : HasDerivAt (fun r : ℝ => r ^ 3) (3 * q ^ 2) q := by
      convert (hasDerivAt_id q).pow 3 using 1
      · funext r
        rfl
      · norm_num [id]
    have hm : HasDerivAt (fun r : ℝ => y * r) y q := by
      simpa using (hasDerivAt_id q).const_mul y
    convert (hp.div_const 3).add hm using 1
    ring
  unfold airyKernel phase
  simpa using (hc.ofReal_comp.const_mul I).cexp

/-- Integration by parts on a nonstationary positive-momentum interval.
The inverse phase derivative decreases throughout either side of a stationary point. -/
theorem nonstationary_tail_bound {y a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hp : ∀ q ∈ Icc a b, q ^ 2 + y ≠ 0) :
    ‖∫ q in a..b, airyKernel y q‖ ≤
      |(b ^ 2 + y)⁻¹| + |(a ^ 2 + y)⁻¹| + ((a ^ 2 + y)⁻¹ - (b ^ 2 + y)⁻¹) := by
  let w := fun q : ℝ => (q ^ 2 + y)⁻¹
  let r := fun q : ℝ => 2 * q / (q ^ 2 + y) ^ 2
  let g := fun q : ℝ => (-I) * (w q : ℂ)
  let f := airyKernel y
  have hw (q : ℝ) (hq : q ∈ Icc a b) : HasDerivAt w (-(r q)) q := by
    have hbase : HasDerivAt (fun x : ℝ => x ^ 2 + y) (2 * q) q := by
      simpa using ((hasDerivAt_id q).pow 2).add_const y
    convert hbase.inv (hp q hq) using 1
    simp [r, div_eq_mul_inv]
  have hg (q : ℝ) (hq : q ∈ Icc a b) :
      HasDerivAt g ((-I) * ((-(r q) : ℝ) : ℂ)) q :=
    (hw q hq).ofReal_comp.const_mul (-I)
  have hrc : ContinuousOn r (Icc a b) := by
    apply ((continuous_const : Continuous (fun _ : ℝ => (2 : ℝ))).mul
        continuous_id).continuousOn.div
      ((continuous_id.pow 2 |>.add continuous_const).pow 2).continuousOn
    intro q hq
    exact pow_ne_zero _ (hp q hq)
  have hfc : Continuous f := continuous_kernel y
  have hu : [[a, b]] = Icc a b := uIcc_of_le hab
  have hterm (q : ℝ) (hq : q ∈ Icc a b) :
      (f q * (I * ((q ^ 2 + y : ℝ) : ℂ))) * g q = f q := by
    have hn : ((q ^ 2 + y : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hp q hq)
    have hh : (I * ((q ^ 2 + y : ℝ) : ℂ)) * g q = 1 := by
      unfold g w
      rw [ofReal_inv]
      field_simp
      ring_nf
      simp [I_sq]
    rw [mul_assoc, hh, mul_one]
  have hpInt :
      (∫ q in a..b, f q) + ∫ q in a..b, f q * ((-I) * ((-(r q) : ℝ) : ℂ)) =
        f b * g b - f a * g a := by
    have hib : IntervalIntegrable (fun q => f q * ((-I) * ((-(r q) : ℝ) : ℂ))) volume a b := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      exact hfc.continuousOn.mul
        (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hrc.neg))
    have hd (q : ℝ) (hq : q ∈ [[a, b]]) :
        HasDerivAt (fun q => f q * g q) (f q + f q * ((-I) * ((-(r q) : ℝ) : ℂ))) q := by
      have hq' : q ∈ Icc a b := by rwa [hu] at hq
      rw [← hterm q hq', hterm q hq']
      convert (kernel_derivative y q).mul (hg q hq') using 1
      exact (congrArg (· + f q * ((-I) * ((-(r q) : ℝ) : ℂ))) (hterm q hq')).symm
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hfc.intervalIntegrable a b).add hib)
    rwa [intervalIntegral.integral_add (hfc.intervalIntegrable a b) hib] at hi
  have hrI : (∫ q in a..b, r q) = w a - w b := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun q hq => hw q (by rwa [hu] at hq))
      (ContinuousOn.intervalIntegrable_of_Icc hab hrc.neg)
    rw [intervalIntegral.integral_neg] at hh
    linarith
  have hgn (q : ℝ) : ‖g q‖ = |w q| := by
    change ‖(-I) * ((w q : ℝ) : ℂ)‖ = |w q|
    rw [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hRn : ‖∫ q in a..b, f q * ((-I) * ((-(r q) : ℝ) : ℂ))‖ ≤ w a - w b := by
    rw [← hrI]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
    apply intervalIntegral.integral_congr
    intro q hq
    have hm : q ∈ Icc a b := by rwa [hu] at hq
    have hrq : 0 ≤ r q := div_nonneg (by linarith [ha, hm.1]) (sq_nonneg _)
    change ‖f q * ((-I) * ((-(r q) : ℝ) : ℂ))‖ = r q
    rw [norm_mul, norm_mul, show ‖f q‖ = 1 from norm_phase _, norm_neg, norm_I,
      one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hrq]
  have hdiff : (∫ q in a..b, f q) = (f b * g b - f a * g a) -
      ∫ q in a..b, f q * ((-I) * ((-(r q) : ℝ) : ℂ)) := eq_sub_of_add_eq hpInt
  rw [hdiff]
  refine (norm_sub_le ..).trans ((add_le_add (norm_sub_le ..) hRn).trans ?_)
  have hend (q : ℝ) : ‖f q * g q‖ = |w q| := by
    rw [norm_mul, show ‖f q‖ = 1 from norm_phase _, one_mul, hgn q]
  rw [hend a, hend b]

/-- Nonstationary Airy tail above the stationary momentum. -/
theorem positive_tail_bound {y a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hy : 0 < a ^ 2 + y) :
    ‖∫ q in a..b, airyKernel y q‖ ≤ 2 / (a ^ 2 + y) := by
  have h (q : ℝ) (hq : q ∈ Icc a b) : 0 < q ^ 2 + y := by
    nlinarith only [pow_le_pow_left₀ ha hq.1 2, hy]
  refine (nonstationary_tail_bound ha hab (fun q hq => (h q hq).ne')).trans ?_
  rw [abs_of_pos (inv_pos.2 (h b ⟨hab, le_rfl⟩)), abs_of_pos (inv_pos.2 hy)]
  rw [div_eq_mul_inv]
  ring_nf
  rfl

/-- Nonstationary Airy segment below the stationary momentum. -/
theorem before_stationary_tail_bound {y a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hy : b ^ 2 + y < 0) :
    ‖∫ q in a..b, airyKernel y q‖ ≤ 2 / (-(b ^ 2 + y)) := by
  have h (q : ℝ) (hq : q ∈ Icc a b) : q ^ 2 + y < 0 := by
    have hqb := pow_le_pow_left₀ (ha.trans hq.1) hq.2 2
    linarith
  refine (nonstationary_tail_bound ha hab (fun q hq => (h q hq).ne)).trans ?_
  rw [abs_of_neg (inv_lt_zero'.2 hy), abs_of_neg (inv_lt_zero'.2 (h a ⟨le_rfl, hab⟩))]
  rw [div_eq_mul_inv, inv_neg]
  ring_nf
  rfl

open scoped ComplexConjugate

theorem phase_neg (z : ℝ) : phase (-z) = conj (phase z) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp

private theorem kernel_neg (y q : ℝ) : airyKernel y (-q) = conj (airyKernel y q) := by
  unfold airyKernel
  rw [← phase_neg]
  congr 1
  ring

theorem negative_tail_bound {y a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hy : 0 < a ^ 2 + y) :
    ‖∫ q in -b.. -a, airyKernel y q‖ ≤ 2 / (a ^ 2 + y) := by
  have hflip := intervalIntegral.integral_comp_neg (f := airyKernel y) (a := a) (b := b)
  rw [← hflip]
  simp_rw [kernel_neg]
  rw [intervalIntegral.integral_of_le hab, _root_.integral_conj, Complex.norm_conj,
    ← intervalIntegral.integral_of_le hab]
  exact positive_tail_bound ha hab hy

/-- An explicit finite-band error for parabolic translation. -/
theorem freeTruncation_parabolic_error {R t y : ℝ} (ht : 0 ≤ t) (hR : t ≤ R)
    (hy : 0 < (R - t) ^ 2 + y) :
    ‖freeTruncation R t (y + t ^ 2) -
        phase (2 * t ^ 3 / 3 - t * (y + t ^ 2)) * truncatedAiry R y‖ ≤ 4 / ((R - t) ^ 2 + y) := by
  let f := airyKernel y
  let J := fun a b : ℝ => ∫ q in a..b, f q
  have hadd (a b c : ℝ) : J a b + J b c = J a c :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_kernel y).intervalIntegrable a b) ((continuous_kernel y).intervalIntegrable b c)
  have hsplit : J (-R + t) (R + t) - J (-R) R = J R (R + t) - J (-R) (-R + t) := by
    linear_combination -(hadd (-R + t) R (R + t)) + hadd (-R) (-R + t) R
  rw [freeTruncation_shift, show y + t ^ 2 - t ^ 2 = y by ring]
  change ‖phase (2 * t ^ 3 / 3 - t * (y + t ^ 2)) * J (-R + t) (R + t) -
    phase (2 * t ^ 3 / 3 - t * (y + t ^ 2)) * J (-R) R‖ ≤ _
  rw [← mul_sub, norm_mul, norm_phase, one_mul, hsplit]
  have hden : (R - t) ^ 2 + y ≤ R ^ 2 + y := by
    nlinarith only [pow_le_pow_left₀ (sub_nonneg.mpr hR) (show R - t ≤ R by linarith) 2]
  have hr := positive_tail_bound (y := y) (a := R) (b := R + t)
    (ht.trans hR) (by linarith) (hy.trans_le hden)
  have hl := negative_tail_bound (y := y) (a := R - t) (b := R)
    (sub_nonneg.mpr hR) (by linarith) hy
  have hneg : -(R - t) = -R + t := by ring
  rw [hneg] at hl
  have hr' : ‖J R (R + t)‖ ≤ 2 / ((R - t) ^ 2 + y) :=
    hr.trans (div_le_div_of_nonneg_left (by norm_num) hy hden)
  calc
    _ ≤ ‖J R (R + t)‖ + ‖J (-R) (-R + t)‖ := norm_sub_le ..
    _ ≤ 2 / ((R - t) ^ 2 + y) + 2 / ((R - t) ^ 2 + y) := add_le_add hr' hl
    _ = _ := by ring

/-- Two symmetric truncations differ by the two nonstationary tails. -/
theorem truncatedAiry_difference {a b y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hy : 0 < a ^ 2 + y) :
    ‖truncatedAiry b y - truncatedAiry a y‖ ≤ 4 / (a ^ 2 + y) := by
  let J := fun a b : ℝ => ∫ q in a..b, airyKernel y q
  have hcat (u v w : ℝ) : J u v + J v w = J u w :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_kernel y).intervalIntegrable u v) ((continuous_kernel y).intervalIntegrable v w)
  have hparts : J (-b) b - J (-a) a = J (-b) (-a) + J a b := by
    linear_combination -(hcat (-b) (-a) a) - hcat (-b) a b
  change ‖J (-b) b - J (-a) a‖ ≤ _
  rw [hparts]
  calc
    _ ≤ ‖J (-b) (-a)‖ + ‖J a b‖ := norm_add_le ..
    _ ≤ 2 / (a ^ 2 + y) + 2 / (a ^ 2 + y) :=
      add_le_add (negative_tail_bound ha hab hy) (positive_tail_bound ha hab hy)
    _ = _ := by ring

theorem truncatedAiry_cauchy (y : ℝ) : CauchySeq (fun n : ℕ => truncatedAiry n y) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 + |y| + 4 / ε)
  refine ⟨N, ?_⟩
  have lower (n : ℕ) (hn : N ≤ n) : 4 / ε < (n : ℝ) ^ 2 + y := by
    have hNN : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hdiv : 0 ≤ (4 : ℝ) / ε := by positivity
    have h1 : (1 : ℝ) ≤ n := by linarith [abs_nonneg y]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (show (0 : ℝ) ≤ n by positivity),
      hNN, hN, neg_abs_le y]
  have direct (m n : ℕ) (hm : N ≤ m) (hmn : m ≤ n) :
      dist (truncatedAiry n y) (truncatedAiry m y) < ε := by
    rw [dist_eq_norm]
    have hpositive : 0 < (m : ℝ) ^ 2 + y := (by positivity : 0 < (4 : ℝ) / ε).trans (lower m hm)
    apply (truncatedAiry_difference (by positivity) (by exact_mod_cast hmn) hpositive).trans_lt
    exact (div_lt_iff₀ hpositive).mpr (by
      have h := (div_lt_iff₀ hε).mp (lower m hm)
      linarith)
  intro m hm n hn
  rcases le_total m n with h | h
  · rw [dist_comm]
    exact direct m n hm h
  · exact direct n m hn h

/-- The oscillatory Airy profile, with Fourier normalization omitted. -/
def airyProfile (y : ℝ) : ℂ :=
  Classical.choose (cauchySeq_tendsto_of_complete (truncatedAiry_cauchy y))

theorem truncatedAiry_tendsto (y : ℝ) :
    Tendsto (fun n : ℕ => truncatedAiry n y) atTop (𝓝 (airyProfile y)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (truncatedAiry_cauchy y))

theorem airyProfile_cutoff_error {R y : ℝ} (hR : 0 ≤ R) (hy : 0 < R ^ 2 + y) :
    ‖airyProfile y - truncatedAiry R y‖ ≤ 4 / (R ^ 2 + y) := by
  apply le_of_tendsto (((truncatedAiry_tendsto y).sub tendsto_const_nhds).norm)
  obtain ⟨N, hN⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with n hn
  exact truncatedAiry_difference hR (hN.le.trans (by exact_mod_cast hn)) hy

/-- A pointwise, quantitative approach to the parabolically shifted Airy
integral, with separate errors for the moving and symmetric cutoffs. -/
theorem freeTruncation_airy_error {R t y : ℝ} (ht : 0 ≤ t) (hR : t ≤ R)
    (hy : 0 < (R - t) ^ 2 + y) :
    ‖freeTruncation R t (y + t ^ 2) - phase (2 * t ^ 3 / 3 - t * (y + t ^ 2)) * airyProfile y‖ ≤
      8 / ((R - t) ^ 2 + y) := by
  let z := phase (2 * t ^ 3 / 3 - t * (y + t ^ 2))
  have hden : (R - t) ^ 2 + y ≤ R ^ 2 + y := by
    have h := pow_le_pow_left₀ (sub_nonneg.mpr hR) (show R - t ≤ R by linarith) 2
    linarith
  have hcut := airyProfile_cutoff_error (ht.trans hR) (hy.trans_le hden)
  have h₁ := freeTruncation_parabolic_error ht hR hy
  have h₂ : ‖z * truncatedAiry R y - z * airyProfile y‖ ≤ 4 / ((R - t) ^ 2 + y) := by
    rw [← mul_sub, norm_mul, show ‖z‖ = 1 from norm_phase _, one_mul, norm_sub_rev]
    exact hcut.trans (div_le_div_of_nonneg_left (by norm_num) hy hden)
  calc
    _ ≤ ‖freeTruncation R t (y + t ^ 2) - z * truncatedAiry R y‖ +
        ‖z * truncatedAiry R y - z * airyProfile y‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ 4 / ((R - t) ^ 2 + y) + 4 / ((R - t) ^ 2 + y) := add_le_add h₁ h₂
    _ = _ := by ring

/-- The comparison profile decays on its nonstationary positive side. -/
theorem airyProfile_positive_side_bound {y : ℝ} (hy : 0 < y) :
    ‖airyProfile y‖ ≤ 4 / y := by
  have h := airyProfile_cutoff_error (R := 0) (by norm_num) (by simpa using hy)
  simpa [truncatedAiry] using h

private theorem kernel_real_zero (q : ℝ) : (airyKernel 0 q).re = Real.cos (q ^ 3 / 3) := by
  unfold airyKernel phase
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  simp only [zero_mul, add_zero]

theorem airyProfile_bright_at_origin : (1 / 2 : ℝ) < (airyProfile 0).re := by
  let a : ℝ := 3 / 2
  have ha : 0 ≤ a := by norm_num [a]
  have hreal : (truncatedAiry a 0).re = 2 * (∫ q in 0..a, Real.cos (q ^ 3 / 3)) := by
    have hc : IntervalIntegrable (airyKernel 0) volume (-a) a :=
      (continuous_kernel 0).intervalIntegrable (-a) a
    unfold truncatedAiry
    have hr : (∫ q in -a..a, (airyKernel 0 q).re) =
        (∫ q in -a..a, airyKernel 0 q).re := intervalIntegral_re hc
    rw [← hr]
    simp_rw [kernel_real_zero]
    have hcontinuous : Continuous (fun q : ℝ => Real.cos (q ^ 3 / 3)) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := 0) (hcontinuous.intervalIntegrable (-a) 0) (hcontinuous.intervalIntegrable 0 a)]
    have hflip := intervalIntegral.integral_comp_neg
      (f := fun q : ℝ => Real.cos (q ^ 3 / 3)) (a := 0) (b := a)
    simp only [neg_zero] at hflip
    rw [← hflip]
    simp_rw [show ∀ q : ℝ, (-q) ^ 3 / 3 = -(q ^ 3 / 3) from fun q => by ring, Real.cos_neg]
    ring
  have hlow : a - a ^ 7 / 126 ≤ ∫ q in 0..a, Real.cos (q ^ 3 / 3) := by
    have hint : (∫ q in (0 : ℝ)..a, 1 - q ^ 6 / 18) = a - a ^ 7 / 126 := by
      have hd (q : ℝ) (hq : q ∈ [[(0 : ℝ), a]]) :
          HasDerivAt (fun q : ℝ => q - q ^ 7 / 126) (1 - q ^ 6 / 18) q := by
        have hp : HasDerivAt (fun r : ℝ => r ^ 7) (7 * q ^ 6) q := by
          convert (hasDerivAt_id q).pow 7 using 1
          · funext r
            rfl
          · norm_num [id]
        have hi : HasDerivAt (fun r : ℝ => r) 1 q := hasDerivAt_id q
        convert hi.sub (hp.div_const 126) using 1
        ring
      have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun q : ℝ => 1 - q ^ 6 / 18)).intervalIntegrable 0 a)
      simpa using hh
    rw [← hint]
    apply intervalIntegral.integral_mono_on ha
      ((by fun_prop : Continuous (fun q : ℝ => 1 - q ^ 6 / 18)).intervalIntegrable 0 a)
      ((by fun_prop : Continuous (fun q : ℝ => Real.cos (q ^ 3 / 3))).intervalIntegrable 0 a)
    intro q _
    convert Real.one_sub_sq_div_two_le_cos (x := q ^ 3 / 3) using 1
    ring
  have herr := airyProfile_cutoff_error (y := 0) ha (by norm_num [a])
  have hre := Complex.abs_re_le_norm (airyProfile 0 - truncatedAiry a 0)
  rw [Complex.sub_re] at hre
  have hw := (abs_le.mp (hre.trans herr)).1
  norm_num [a] at hlow hw
  linarith [hreal]

end
end C19Airy
