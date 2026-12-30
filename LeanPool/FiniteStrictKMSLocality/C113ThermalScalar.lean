/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
Scalar thermal kernel dependencies for source DRE13 Theorem A §2.
The integral is the genuine Bochner set integral on `(0,∞)`. The conventional
value at the singleton zero has no effect. This kernel and its tanh transform
are established prior art, explicitly credited to Ding–Li–Lin in the source.
-/

@[expose] public section

open Real Set MeasureTheory Filter
open scoped Topology ENNReal
namespace C113.ThermalScalar
noncomputable section

/-- The sine kernel divided by a hyperbolic sine at scale `a`. -/
def kernel (a ω t : ℝ) : ℝ := Real.sin (ω * t) / Real.sinh (a * t)

lemma measurable_kernel (a ω : ℝ) : Measurable (kernel a ω) := by
  unfold kernel
  fun_prop

lemma kernel_near_bound {a : ℝ} (ha : 0 < a) (ω : ℝ) {t : ℝ} (ht : 0 < t) :
    |kernel a ω t| ≤ |ω| / a := by
  have hat : 0 < a * t := mul_pos ha ht
  rw [kernel, abs_div, abs_of_pos (Real.sinh_pos_iff.mpr hat)]
  calc
    |Real.sin (ω * t)| / Real.sinh (a * t) ≤ |ω * t| / Real.sinh (a * t) :=
      div_le_div_of_nonneg_right Real.abs_sin_le_abs (by positivity)
    _ ≤ |ω * t| / (a * t) :=
      div_le_div_of_nonneg_left (abs_nonneg _) hat (Real.self_le_sinh_iff.mpr hat.le)
    _ = |ω| / a := by rw [abs_mul, abs_of_pos ht]; field_simp

lemma sinh_exp_lower {a t : ℝ} (ha : 0 < a) (ht : 1 ≤ t) :
    Real.exp (a * t) * (1 - Real.exp (-2 * a)) / 2 ≤ Real.sinh (a * t) := by
  have hh : Real.exp (-2 * a * t) ≤ Real.exp (-2 * a) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have he : Real.exp (-(a * t)) = Real.exp (a * t) * Real.exp (-2 * a * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.sinh_eq, he]
  nlinarith [Real.exp_pos (a * t)]

lemma kernel_tail_bound {a : ℝ} (ha : 0 < a) (ω : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    |kernel a ω t| ≤ (2 / (1 - Real.exp (-2 * a))) * Real.exp (-a * t) := by
  have hd : 0 < 1 - Real.exp (-2 * a) := by
    have := Real.exp_lt_one_iff.mpr (by linarith : -2 * a < 0)
    linarith
  have hat : 0 < a * t := mul_pos ha (by linarith)
  rw [kernel, abs_div, abs_of_pos (Real.sinh_pos_iff.mpr hat)]
  calc
    |Real.sin (ω * t)| / Real.sinh (a * t) ≤ 1 / Real.sinh (a * t) :=
      div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ ≤ 1 / (Real.exp (a * t) * (1 - Real.exp (-2 * a)) / 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (sinh_exp_lower ha ht)
    _ = _ := by rw [show -a * t = -(a * t) by ring, Real.exp_neg]; field_simp

/-- Absolute integrability for arbitrary real frequency; the `1/t` singularity
is cancelled by the sine numerator. No transform identity is assumed. -/
theorem integrableOn_kernel {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    IntegrableOn (kernel a ω) (Ioi 0) := by
  have hn : IntegrableOn (kernel a ω) (Ioc 0 1) := by
    apply (integrableOn_const (C := |ω| / a) (by simp : volume (Ioc (0 : ℝ) 1) ≠ ∞)).mono'
      (measurable_kernel a ω).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [Real.norm_eq_abs] using kernel_near_bound ha ω ht.1
  have ht : IntegrableOn (kernel a ω) (Ioi 1) := by
    apply ((exp_neg_integrableOn_Ioi 1 ha).const_mul (2 / (1 - Real.exp (-2 * a)))).mono'
      (measurable_kernel a ω).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [Real.norm_eq_abs] using kernel_tail_bound ha ω ht.le
  have hu : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by ext t; simp
  rw [← hu]
  exact hn.union ht

/-- Every term of the csch geometric series has a genuine Laplace sine integral. -/
lemma integrableOn_laplaceSin {c : ℝ} (hc : 0 < c) (ω : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t) * Real.sin (ω * t)) (Ioi 0) := by
  have hz : (- (c : ℂ) + ω * Complex.I).re < 0 := by simpa using neg_neg_of_pos hc
  have h := (integrableOn_exp_mul_complex_Ioi hz 0).im
  simpa [Complex.exp_im, Complex.mul_re, Complex.mul_im] using h

lemma integral_laplaceSin {c : ℝ} (hc : 0 < c) (ω : ℝ) :
    (∫ t : ℝ in Ioi 0, Real.exp (-c * t) * Real.sin (ω * t)) = ω / (c ^ 2 + ω ^ 2) := by
  have hz : (- (c : ℂ) + ω * Complex.I).re < 0 := by simpa using neg_neg_of_pos hc
  have h := congrArg Complex.im (integral_exp_mul_complex_Ioi hz 0)
  have hi : (∫ t : ℝ in Ioi 0, Complex.exp ((-(c : ℂ) + ω * Complex.I) * t)).im =
      ∫ t : ℝ in Ioi 0, (Complex.exp ((-(c : ℂ) + ω * Complex.I) * t)).im :=
    (integral_im (integrableOn_exp_mul_complex_Ioi hz 0)).symm
  rw [hi] at h
  simpa [Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.div_im,
    Complex.normSq_apply, pow_two, neg_mul, neg_div, mul_comm, add_comm] using h

lemma hasSum_csch {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℕ ↦ 2 * Real.exp (-((2 * (n : ℝ) + 1) * s))) (1 / Real.sinh s) := by
  have hg := (hasSum_geometric_of_lt_one (Real.exp_pos (-2 * s)).le
    (Real.exp_lt_one_iff.mpr (by linarith : -2 * s < 0))).mul_left (2 * Real.exp (-s))
  have ht : (fun n : ℕ ↦ 2 * Real.exp (-((2 * (n : ℝ) + 1) * s))) =
      (fun n : ℕ ↦ (2 * Real.exp (-s)) * Real.exp (-2 * s) ^ n) := by
    funext n
    rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [ht]
  have he : Real.exp (-2 * s) = Real.exp (-s) * Real.exp (-s) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  have hd : 1 - Real.exp (-2 * s) ≠ 0 := by
    have := Real.exp_lt_one_iff.mpr (by linarith : -2 * s < 0)
    linarith
  have hsh : Real.sinh s ≠ 0 := Real.sinh_ne_zero.mpr hs.ne'
  have hr : 2 * Real.exp (-s) * (1 - Real.exp (-2 * s))⁻¹ = 1 / Real.sinh s := by
    apply (eq_div_iff hsh).mpr
    rw [Real.sinh_eq]
    simp only [neg_mul] at hd he ⊢
    field_simp [hd]
    rw [he]
    nlinarith
  rw [← hr]
  exact hg

/-- One term of the odd-rate exponential expansion of the sine kernel. -/
def seriesTerm (a ω : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (2 * Real.exp (-((2 * (n : ℝ) + 1) * (a * t)))) * Real.sin (ω * t)

/-- The absolute-value bound on each term of the sine-kernel expansion. -/
def seriesBound (a ω : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (2 * Real.exp (-((2 * (n : ℝ) + 1) * (a * t)))) * |Real.sin (ω * t)|

lemma hasSum_seriesTerm {a : ℝ} (ha : 0 < a) (ω : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n ↦ seriesTerm a ω n t) (kernel a ω t) := by
  simpa [seriesTerm, kernel, div_eq_mul_inv, mul_comm] using
    (hasSum_csch (mul_pos ha ht)).mul_right (Real.sin (ω * t))

lemma hasSum_seriesBound {a : ℝ} (ha : 0 < a) (ω : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n ↦ seriesBound a ω n t) |kernel a ω t| := by
  simpa [seriesBound, kernel, abs_div, abs_of_pos (Real.sinh_pos_iff.mpr (mul_pos ha ht)),
    div_eq_mul_inv, mul_comm] using
    (hasSum_csch (mul_pos ha ht)).mul_right |Real.sin (ω * t)|

/-- Dominated convergence justifies integration of the complete thermal series.
The summable pointwise majorant sums to the absolute value of the actual kernel. -/
lemma hasSum_integral_series {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    HasSum (fun n ↦ ∫ t : ℝ in Ioi 0, seriesTerm a ω n t)
      (∫ t : ℝ in Ioi 0, kernel a ω t) := by
  apply hasSum_integral_of_dominated_convergence (seriesBound a ω)
  · intro n
    apply Measurable.aestronglyMeasurable
    unfold seriesTerm
    fun_prop
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [seriesTerm, seriesBound, Real.norm_eq_abs]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hasSum_seriesBound ha ω ht).summable
  · apply (integrableOn_kernel ha ω).abs.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hasSum_seriesBound ha ω ht).tsum_eq.symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hasSum_seriesTerm ha ω ht

lemma integral_seriesTerm {a : ℝ} (ha : 0 < a) (ω : ℝ) (n : ℕ) :
    (∫ t : ℝ in Ioi 0, seriesTerm a ω n t) =
      2 * ω / (((2 * (n : ℝ) + 1) * a) ^ 2 + ω ^ 2) := by
  have hc : 0 < (2 * (n : ℝ) + 1) * a := by positivity
  have ht : seriesTerm a ω n =
      fun t ↦ 2 * (Real.exp (-((2 * (n : ℝ) + 1) * a) * t) * Real.sin (ω * t)) := by
    funext t
    dsimp [seriesTerm]
    rw [show -((2 * (n : ℝ) + 1) * (a * t)) = -((2 * (n : ℝ) + 1) * a) * t by ring]
    ring
  rw [ht, integral_const_mul, integral_laplaceSin hc ω]
  ring

/-- Exact convergent odd-resolvent series for the improper thermal sine transform.
The remaining evaluation of this series as a tanh function is separate. -/
theorem integral_kernel_eq_tsum {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    (∫ t : ℝ in Ioi 0, kernel a ω t) =
      ∑' n : ℕ, 2 * ω / (((2 * (n : ℝ) + 1) * a) ^ 2 + ω ^ 2) := by
  rw [← (hasSum_integral_series ha ω).tsum_eq]
  congr 1
  funext n
  exact integral_seriesTerm ha ω n

/-- A scaled integrated term with the odd frequency `2 * n + 1`. -/
def oddTerm (x : ℝ) (n : ℕ) : ℝ := 2 * x / ((2 * (n : ℝ) + 1) ^ 2 + x ^ 2)

lemma summable_oddTerm (x : ℝ) : Summable (oddTerm x) := by
  have h := hasSum_integral_series (by norm_num : (0 : ℝ) < 1) x
  have he : (fun n ↦ ∫ t : ℝ in Ioi 0, seriesTerm 1 x n t) = oddTerm x := by
    funext n
    simpa [oddTerm] using integral_seriesTerm (by norm_num : (0 : ℝ) < 1) x n
  rw [he] at h
  exact h.summable

/-- The complex argument of the cotangent identity for the odd-frequency series. -/
def cotPoint (x : ℝ) : ℂ := (1 + (x : ℂ) * Complex.I) / 2

lemma cotPoint_mem (x : ℝ) : cotPoint x ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨k, hk⟩
  have hre := congrArg Complex.re hk
  have hh : (k : ℝ) = 1 / 2 := by simpa [cotPoint] using hre
  have htwo : 2 * (k : ℝ) = 1 := by linarith
  have htwo' : 2 * k = (1 : ℤ) := by exact_mod_cast htwo
  omega

lemma cotPoint_inverse_im (x : ℝ) : (1 / cotPoint x).im = -oddTerm x 0 := by
  simp [cotPoint, Complex.div_im, Complex.normSq_apply, oddTerm]
  field_simp


lemma cotPoint_cot (x : ℝ) :
    Complex.cot ((Real.pi : ℂ) * cotPoint x) =
      -(Real.tanh (Real.pi * x / 2) : ℂ) * Complex.I := by
  have hp : (Real.pi : ℂ) * cotPoint x =
      ((Real.pi * x / 2 : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 := by
    dsimp [cotPoint]
    push_cast
    ring
  rw [hp, Complex.cot, Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two,
    Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    Real.tanh_eq_sinh_div_cosh]
  push_cast
  ring

lemma cotPoint_cot_im (x : ℝ) :
    ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * cotPoint x)).im =
      -Real.pi * Real.tanh (Real.pi * x / 2) := by
  rw [cotPoint_cot]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_mul, add_zero]
  ring

lemma cotPoint_cotTerm_im (x : ℝ) (n : ℕ) :
    (cotTerm (cotPoint x) n).im = -(oddTerm x n + oddTerm x (n + 1)) := by
  have hre : (cotPoint x).re = (2 : ℝ)⁻¹ := by simp [cotPoint]
  have him : (cotPoint x).im = x / 2 := by simp [cotPoint]
  simp only [cotTerm, Complex.normSq_apply, oddTerm, Complex.add_im, one_div,
    Complex.inv_im, Complex.sub_im, Complex.natCast_im, Complex.one_im, add_zero, sub_zero,
    neg_add_rev, Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.one_re, hre, him,
    Nat.cast_add, Nat.cast_one]
  have hd₁ : ((2 : ℝ)⁻¹ - ((n : ℝ) + 1)) * (2⁻¹ - ((n : ℝ) + 1)) + x / 2 * (x / 2) =
      ((2 * (n : ℝ) + 1) ^ 2 + x ^ 2) / 4 := by ring
  have hd₂ : ((2 : ℝ)⁻¹ + ((n : ℝ) + 1)) * (2⁻¹ + ((n : ℝ) + 1)) + x / 2 * (x / 2) =
      ((2 * ((n : ℝ) + 1) + 1) ^ 2 + x ^ 2) / 4 := by ring
  rw [hd₁, hd₂]
  field_simp (disch := positivity)
  ring

lemma tsum_oddTerm (x : ℝ) :
    (∑' n : ℕ, oddTerm x n) = Real.pi / 2 * Real.tanh (Real.pi * x / 2) := by
  have hz := cotPoint_mem x
  have hc : HasSum (cotTerm (cotPoint x))
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * cotPoint x) - 1 / cotPoint x) := by
    rw [cot_series_rep' hz]
    exact (summable_cotTerm hz).hasSum
  have hi := Complex.hasSum_im hc
  simp only [cotPoint_cotTerm_im, Complex.sub_im, cotPoint_cot_im, cotPoint_inverse_im,
    sub_neg_eq_add] at hi
  have hs := summable_oddTerm x
  have ht : HasSum (fun n ↦ oddTerm x (n + 1))
      ((∑' n : ℕ, oddTerm x n) - oddTerm x 0) := by
    simpa using (hasSum_nat_add_iff' (f := oddTerm x) (g := ∑' n : ℕ, oddTerm x n) 1).mpr hs.hasSum
  have hu := hi.unique ((hs.hasSum.add ht).neg)
  linarith

lemma scaled_oddTerm {a : ℝ} (ha : 0 < a) (ω : ℝ) (n : ℕ) :
    2 * ω / (((2 * (n : ℝ) + 1) * a) ^ 2 + ω ^ 2) =
      (1 / a) * oddTerm (ω / a) n := by
  unfold oddTerm
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : (2 * (n : ℝ) + 1) ^ 2 + (ω / a) ^ 2 ≠ 0 := by positivity
  field_simp [ha.ne']

/-- The scalar thermal sine transform for every positive inverse time scale
and arbitrary real frequency. This is the analytic dependency of DRE13 §2,
not the matrix integral or the operator-norm upper bound itself. -/
theorem integral_kernel {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    (∫ t : ℝ in Ioi 0, Real.sin (ω * t) / Real.sinh (a * t)) =
      Real.pi / (2 * a) * Real.tanh (Real.pi * ω / (2 * a)) := by
  change (∫ t : ℝ in Ioi 0, kernel a ω t) = _
  rw [integral_kernel_eq_tsum ha ω]
  simp_rw [scaled_oddTerm ha ω]
  rw [tsum_mul_left, tsum_oddTerm]
  rw [show Real.pi * (ω / a) / 2 = Real.pi * ω / (2 * a) by ring]
  ring

/-- Exact source normalization β>0, with no sign restriction on ω. -/
theorem integral_thermal_kernel {β : ℝ} (hβ : 0 < β) (ω : ℝ) :
    (∫ t : ℝ in Ioi 0, Real.sin (ω * t) / Real.sinh (2 * Real.pi * t / β)) =
      (β / 4) * Real.tanh (β * ω / 4) := by
  have ha : 0 < 2 * Real.pi / β := by positivity
  have harg : (fun t : ℝ ↦ Real.sin (ω * t) / Real.sinh (2 * Real.pi * t / β)) =
      fun t ↦ Real.sin (ω * t) / Real.sinh ((2 * Real.pi / β) * t) := by
    funext t
    congr 2
    ring
  rw [harg, integral_kernel ha ω]
  congr 1
  · field_simp [hβ.ne', Real.pi_ne_zero]
    ring
  · congr 1
    field_simp [hβ.ne', Real.pi_ne_zero]
    ring

/-- Absolute integrability in the exact source normalization. -/
theorem integrableOn_thermal_kernel {β : ℝ} (hβ : 0 < β) (ω : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.sin (ω * t) / Real.sinh (2 * Real.pi * t / β)) (Ioi 0) := by
  have ha : 0 < 2 * Real.pi / β := by positivity
  convert integrableOn_kernel ha ω using 1
  funext t
  dsimp [kernel]
  congr 2
  ring

/-- The finite interval integrals converge to the same value as the set integral.
This supplies an explicit improper-integral formulation without replacing the
singular kernel by a finite-domain or numerical example. -/
theorem tendsto_intervalIntegral_thermal_kernel {β : ℝ} (hβ : 0 < β) (ω : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ t : ℝ in 0..R,
      Real.sin (ω * t) / Real.sinh (2 * Real.pi * t / β)) atTop
      (𝓝 ((β / 4) * Real.tanh (β * ω / 4))) := by
  rw [← integral_thermal_kernel hβ ω]
  exact intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_thermal_kernel hβ ω) tendsto_id

end
end C113.ThermalScalar
