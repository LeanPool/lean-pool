/-
Copyright (c) 2026 Yoshitsugu Kojima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshitsugu Kojima
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import LeanPool.LogConcaveMoments.Endpoint
public import LeanPool.LogConcaveMoments.Sec2

/-! Normalized absolute moments of a mean-zero truncated exponential density are log-convex. -/

/- Adapted from https://github.com/YK-math/log-concave-moments/tree/bc9436889b1ed426db43155a9f9b91dbd92532ab.
   Adjusted imports and code for Lean Pool. -/

@[expose] public section

namespace LogConcaveMoments
open Real MeasureTheory Set ProbabilityTheory

/-- positive part of the signed weight -/
noncomputable def muP (a b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc a b)).withDensity (fun x => ENNReal.ofReal (x * exp (a - x))) +
    ENNReal.ofReal (b * exp (a - b)) • Measure.dirac b

/-- absolute value of the negative part of the signed weight -/
noncomputable def muN (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 a)).withDensity (fun x => ENNReal.ofReal (2 * exp a * (x * sinh x)))

lemma wn_nonneg {a x : ℝ} (hx : 0 ≤ x) : 0 ≤ 2 * exp a * (x * sinh x) := by
  have := sinh_nonneg_iff.2 hx; positivity

lemma integrable_wd {S : Set ℝ} (hS : MeasurableSet S) {w g : ℝ → ℝ} (hw : Measurable w)
    (h0 : ∀ x ∈ S, 0 ≤ w x) (hg : IntegrableOn (fun x => w x * g x) S) :
    Integrable g ((volume.restrict S).withDensity fun x => ENNReal.ofReal (w x)) := by
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  refine (integrableOn_congr_fun (fun x hx => ?_) hS).2 hg
  simp [ENNReal.toReal_ofReal (h0 x hx)]

lemma integral_wd {S : Set ℝ} (hS : MeasurableSet S) {w g : ℝ → ℝ} (hw : Measurable w)
    (h0 : ∀ x ∈ S, 0 ≤ w x) :
    ∫ x, g x ∂((volume.restrict S).withDensity fun x => ENNReal.ofReal (w x)) =
      ∫ x in S, w x * g x := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine setIntegral_congr_fun hS fun x hx => ?_
  simp [ENNReal.toReal_ofReal (h0 x hx)]

section
variable {a b : ℝ}

lemma integrable_muP (ha : 0 < a) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    Integrable g (muP a b) := by
  refine Integrable.add_measure ?_ ?_
  · refine integrable_wd measurableSet_Ioc (by fun_prop)
      (fun x hx => mul_nonneg (ha.trans hx.1).le (exp_pos _).le) ?_
    have : ContinuousOn (fun x => x * exp (a - x) * g x) (Icc a b) := by fun_prop
    exact this.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

lemma integral_muP (ha : 0 < a) (hab : a < b) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    ∫ x, g x ∂(muP a b) = (∫ x in a..b, x * exp (a - x) * g x) + b * exp (a - b) * g b := by
  have h0 : ∀ x ∈ Ioc a b, 0 ≤ x * exp (a - x) :=
    fun x hx => mul_nonneg (ha.trans hx.1).le (exp_pos _).le
  have hb : 0 < b := ha.trans hab
  rw [muP, integral_add_measure, integral_wd measurableSet_Ioc (by fun_prop) h0,
    intervalIntegral.integral_of_le hab.le, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  · refine integrable_wd measurableSet_Ioc (by fun_prop) h0 ?_
    have : ContinuousOn (fun x => x * exp (a - x) * g x) (Icc a b) := by fun_prop
    exact this.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

lemma integral_muN (ha : 0 < a) (g : ℝ → ℝ) :
    ∫ x, g x ∂(muN a) = ∫ x in (0 : ℝ)..a, 2 * exp a * (x * sinh x) * g x := by
  rw [muN, integral_wd measurableSet_Ioc (by fun_prop) (fun x hx => wn_nonneg hx.1.le),
    intervalIntegral.integral_of_le ha.le]

instance (a b : ℝ) : IsFiniteMeasure (muP a b) := by
  have : IsFiniteMeasure ((volume.restrict (Ioc a b)).withDensity
      (fun x => ENNReal.ofReal (x * exp (a - x)))) := by
    apply isFiniteMeasure_withDensity_ofReal
    have : Continuous fun x : ℝ => x * exp (a - x) := by fun_prop
    exact (this.integrableOn_Icc.mono_set Ioc_subset_Icc_self).2
  have : IsFiniteMeasure (ENNReal.ofReal (b * exp (a - b)) • Measure.dirac b) :=
    Measure.smul_finite _ (by simp)
  unfold muP; infer_instance

instance (a : ℝ) : IsFiniteMeasure (muN a) := by
  apply isFiniteMeasure_withDensity_ofReal
  have : Continuous fun x : ℝ => 2 * exp a * (x * sinh x) := by fun_prop
  exact (this.integrableOn_Icc.mono_set Ioc_subset_Icc_self).2

lemma integrable_exp_muN (ha : 0 < a) {s : ℝ} (hs : -1 < s) :
    Integrable (fun x => exp (s * (log x - log a))) (muN a) := by
  refine integrable_wd measurableSet_Ioc (by fun_prop) (fun x hx => wn_nonneg hx.1.le) ?_
  refine Measure.integrableOn_of_bounded (M := 2 * exp a * (a * sinh a) * 2) (by simp)
    (by fun_prop) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun x hx => ?_
  have hx0 := hx.1
  have hsx : 0 < sinh x := sinh_pos_iff.2 hx0
  have hsa : sinh x ≤ sinh a := sinh_le_sinh.2 hx.2
  have hX : log x - log a ≤ 0 := by linarith [log_le_log hx0 hx.2]
  have e1 : exp (-(log x - log a)) = a / x := by
    rw [neg_sub, exp_sub, exp_log ha, exp_log hx0]
  have h1 : exp (s * (log x - log a)) ≤ 1 + a / x := by
    rcases le_total 0 s with h | h
    · have : exp (s * (log x - log a)) ≤ 1 := exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos h hX)
      have : 0 ≤ a / x := by positivity
      linarith
    · have : exp (s * (log x - log a)) ≤ exp (-(log x - log a)) := exp_le_exp.2 (by nlinarith)
      rw [e1] at this; linarith
  rw [norm_of_nonneg (mul_nonneg (wn_nonneg hx0.le) (exp_pos _).le)]
  calc _ ≤ 2 * exp a * (x * sinh x) * (1 + a / x) :=
        mul_le_mul_of_nonneg_left h1 (wn_nonneg hx0.le)
    _ = 2 * exp a * ((x + a) * sinh x) := by field_simp
    _ ≤ 2 * exp a * ((a + a) * sinh a) := by have := hx.2; gcongr
    _ = _ := by ring

lemma contX (ha : 0 < a) : ContinuousOn (fun x => log x - log a) (Icc a b) :=
  (continuousOn_log.mono fun x hx => by have := hx.1; simp; linarith).sub continuousOn_const

/-- Integration by parts. -/
lemma ibp1 {s : ℝ} (hs : 0 ≤ s) (a c : ℝ) (σ : ℝ) :
    (1 + s) * ∫ x in (0 : ℝ)..c, x ^ s * exp (a + σ * x) =
      c ^ (s + 1) * exp (a + σ * c) - σ * ∫ x in (0 : ℝ)..c, x ^ (s + 1) * exp (a + σ * x) := by
  have c1 : Continuous fun x : ℝ => x ^ s := continuous_rpow_const hs
  have c2 : Continuous fun x : ℝ => x ^ (s + 1) := continuous_rpow_const (by linarith)
  have hd : ∀ x ∈ uIcc 0 c, HasDerivAt (fun x => x ^ (s + 1) * exp (a + σ * x))
      ((1 + s) * (x ^ s * exp (a + σ * x)) + σ * (x ^ (s + 1) * exp (a + σ * x))) x := by
    intro x _
    have h1 := hasDerivAt_rpow_const (x := x) (p := s + 1) (Or.inr (by linarith))
    have h2 := (((hasDerivAt_id x).const_mul σ).const_add a).exp
    refine (h1.mul h2).congr_deriv ?_
    simp; ring
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, zero_rpow (by linarith), zero_mul, sub_zero] at this
  linarith

/-- The signed-measure formula for the normalized absolute moments. -/
lemma formula (ha : 0 < a) (hab : a < b) {s : ℝ} (hs : 0 ≤ s) :
    a * exp (2 * a) + mgf (fun x => log x - log a) (muP a b) s
      - mgf (fun x => log x - log a) (muN a) s =
    exp a * exp (-(s * log a)) * ((1 + s) * ∫ x in (-a)..b, |x| ^ s * exp (-x)) := by
  have hb := ha.trans hab
  have c1 : Continuous fun x : ℝ => x ^ s := continuous_rpow_const hs
  have c2 : Continuous fun x : ℝ => x ^ (s + 1) := continuous_rpow_const (by linarith)
  have c3 : Continuous fun x : ℝ => |x| ^ s := (continuous_rpow_const hs).comp continuous_abs
  have ex : ∀ x : ℝ, 0 < x → x * exp (s * (log x - log a)) = exp (-(s * log a)) * x ^ (s + 1) := by
    intro x hx
    rw [rpow_add_one hx.ne', rpow_def_of_pos hx, mul_sub, sub_eq_add_neg, exp_add]; ring_nf
  have e1 : mgf (fun x => log x - log a) (muP a b) s = exp (-(s * log a)) *
      ((∫ x in a..b, x ^ (s + 1) * exp (a + (-1) * x)) + b ^ (s + 1) * exp (a + (-1) * b)) := by
    rw [mgf, integral_muP ha hab (((contX ha).const_mul s).rexp), mul_add,
      ← intervalIntegral.integral_const_mul]
    congr 1
    · refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hab.le] at hx
      have := ex x (ha.trans_le hx.1)
      have e : a + (-1) * x = a - x := by ring
      simp only [e]
      linear_combination exp (a - x) * this
    · have := ex b hb
      have e : a + (-1) * b = a - b := by ring
      simp only [e]
      linear_combination exp (a - b) * this
  have hdiff : ∀ x : ℝ, x ^ (s + 1) * exp (a + 1 * x) - x ^ (s + 1) * exp (a + (-1) * x) =
      x ^ (s + 1) * (2 * exp a * sinh x) := by
    intro x; rw [sinh_eq, exp_add, exp_add, one_mul, neg_one_mul]; ring
  have e2 : mgf (fun x => log x - log a) (muN a) s = exp (-(s * log a)) *
      ((∫ x in (0 : ℝ)..a, x ^ (s + 1) * exp (a + 1 * x)) - ∫ x in (0 : ℝ)..a, x ^ (s + 1)
          * exp (a + (-1)
          * x)) := by
    rw [mgf, integral_muN ha, ← intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), ← intervalIntegral.integral_const_mul]
    simp only [hdiff]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le ha.le] at hx
    have := ex x hx.1
    linear_combination 2 * exp a * sinh x * this
  have e3 : ∫ x in (-a)..b, |x| ^ s * exp (-x) =
      (∫ x in (0 : ℝ)..a, x ^ s * exp (0 + 1 * x)) + ∫ x in (0 : ℝ)..b, x ^ s * exp (0 + (-1) * x)
          := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    refine congrArg₂ (· + ·) ?_ ?_
    · have := intervalIntegral.integral_comp_neg (a := 0) (b := a) (fun x => |x| ^ s * exp (-x))
      rw [neg_zero] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le ha.le] at hx
      simp [abs_of_nonneg hx.1]
    · refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hb.le] at hx
      simp [abs_of_nonneg hx.1]
  have q : ∀ (p c σ : ℝ), ∫ x in (0 : ℝ)..c, x ^ p * exp (a + σ * x) =
      exp a * ∫ x in (0 : ℝ)..c, x ^ p * exp (0 + σ * x) := by
    intro p c σ
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [exp_add, exp_zero]; ring
  have i1 := ibp1 hs a a 1
  have i2 := ibp1 hs a b (-1)
  rw [q s] at i1 i2
  have e4 : ∫ x in (0 : ℝ)..b, x ^ (s + 1) * exp (a + (-1) * x) =
      (∫ x in (0 : ℝ)..a, x ^ (s + 1) * exp (a + (-1) * x)) + ∫ x in a..b, x ^ (s + 1) * exp (a
          + (-1)
          * x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)).symm
  rw [e4] at i2
  have e5 : exp (-(s * log a)) * a ^ (s + 1) = a := by
    have := ex a ha; simpa using this.symm
  have e6 : exp (a + 1 * a) = exp (2 * a) := by ring_nf
  rw [e6] at i1
  rw [e1, e2, e3]
  linear_combination -exp (-(s * log a)) * i1 - exp (-(s * log a)) * i2 - exp (2 * a) * e5

theorem expLC (ha : 0 < a) (hb : 0 < b) (hm : ∫ x in (-a)..b, x * exp (-x) = 0) :
    ConvexOn ℝ (Ici 0) fun s => log ((1 + s) * ∫ x in (-a)..b, |x| ^ s * exp (-x)) := by
  have hm' : (1 - a) * exp a = (1 + b) * exp (-b) := by
    have hd : ∀ x ∈ uIcc (-a) b, HasDerivAt (fun x => -(x + 1) * exp (-x)) (x * exp (-x)) x := by
      intro x _
      have h2 : HasDerivAt (fun x => exp (-x)) (exp (-x) * (-1)) x := (hasDerivAt_neg x).exp
      exact (((hasDerivAt_id x).add_const 1).neg.mul h2).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; fun_prop)] at hm
    simp only [neg_neg] at hm
    linarith
  obtain ⟨h1, hab, hR, hR2⟩ := params ha hb hm'
  set X : ℝ → ℝ := fun x => log x - log a with hX
  have Xm : Measurable X := by fun_prop
  have Xc : ContinuousOn X (Icc a b) := contX ha
  have hμ : ∀ᵐ x ∂(muP a b), 0 ≤ X x := by
    rw [muP, ae_add_measure_iff]
    constructor
    · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
      exact Filter.Eventually.of_forall fun x hx => sub_nonneg.2 (log_le_log ha hx.1.le)
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_iff (measurableSet_le measurable_const Xm)]
      exact sub_nonneg.2 (log_le_log ha hab.le)
  have hν : ∀ᵐ x ∂(muN a), X x ≤ 0 := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    exact Filter.Eventually.of_forall fun x hx => sub_nonpos.2 (log_le_log hx.1 hx.2)
  have hF : ∀ s : ℝ, 0 ≤ s → 0 < a * exp (2 * a) + mgf X (muP a b) s - mgf X (muN a) s := by
    intro s hs
    rw [formula ha hab hs]
    have c3 : Continuous fun x : ℝ => |x| ^ s := (continuous_rpow_const hs).comp continuous_abs
    have : 0 < ∫ x in (-a)..b, |x| ^ s * exp (-x) := by
      refine intervalIntegral.integral_pos (by linarith) (by fun_prop)
        (fun x _ => by positivity) ⟨b, right_mem_Icc.2 (by linarith), ?_⟩
      have : 0 < |b| := abs_pos.2 hb.ne'
      positivity
    positivity
  -- first moment of the positive part
  have hP : ∫ x, X x ∂(muP a b) = ∫ x in a..b, exp (a - x) * (log x - log a + 1) := by
    rw [integral_muP ha hab Xc]
    have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x => x * exp (a - x) * (log x - log a))
        (exp (a - x) * (log x - log a + 1) - x * exp (a - x) * (log x - log a)) x := by
      intro x hx
      rw [uIcc_of_le hab.le] at hx
      have hx0 : x ≠ 0 := (ha.trans_le hx.1).ne'
      have h2 : HasDerivAt (fun x => exp (a - x)) (exp (a - x) * (-1)) x :=
        ((hasDerivAt_id x).const_sub a).exp
      refine (((hasDerivAt_id x).mul h2).mul ((hasDerivAt_log hx0).sub_const (log a))).congr_deriv
          ?_
      simp; field_simp; ring
    have i1 : IntervalIntegrable (fun x => exp (a - x) * (log x - log a + 1)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab.le]
      exact (by fun_prop : Continuous fun x => exp (a - x)).continuousOn.mul (Xc.add
          continuousOn_const)
    have i2 : IntervalIntegrable (fun x => x * exp (a - x) * (log x - log a)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab.le]
      exact (by fun_prop : Continuous fun x => x * exp (a - x)).continuousOn.mul Xc
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.sub i2)
    rw [intervalIntegral.integral_sub i1 i2] at this
    simp only [sub_self, mul_zero, sub_zero] at this
    simp only [hX]
    linarith
  have hPb := pos_part ha hab
  rw [← hP] at hPb
  obtain ⟨n1, n2⟩ := neg_part ha
  have hN1 : ∫ x, X x ∂(muN a) = -∫ x in (0 : ℝ)..a, 2 * exp a * (x * sinh x) * (log a - log x)
      := by
    rw [integral_muN ha, ← intervalIntegral.integral_neg]
    congr 1; ext x; simp only [hX]; ring
  have hN2 : ∫ x, X x ^ 2 ∂(muN a) = ∫ x in (0 : ℝ)..a, 2 * exp a * (x * sinh x) * (log a
      - log x) ^ 2
      := by
    rw [integral_muN ha]
    congr 1; ext x; simp only [hX]; ring
  have hN0 : 0 ≤ ∫ x in (0 : ℝ)..a, 2 * exp a * (x * sinh x) * (log a - log x) := by
    have : ∫ x, X x ∂(muN a) ≤ 0 := integral_nonpos_of_ae hν
    linarith
  have hM : (muP a b).real univ = a + (1 - exp (a - b)) := by
    have := integral_muP ha hab (g := fun _ => 1) continuousOn_const
    simp only [integral_const, smul_eq_mul, mul_one] at this
    rw [this, int_xexp]; ring
  have hMN : (muN a).real univ = 1 + a - (1 - a) * exp (2 * a) := by
    have := integral_muN ha (fun _ => 1)
    simp only [integral_const, smul_eq_mul, mul_one] at this
    rw [this, int_sinh]
  have hM0 : 0 < a + (1 - exp (a - b)) := by
    have : exp (a - b) < 1 := exp_lt_one_iff.2 (by linarith)
    linarith
  have hG : 0 < (1 - exp (a - b)) + (1 - (1 + (b - a)) * exp (a - b)) / (a + (1 - exp (a - b)))
      := by
    have h1 : exp (a - b) < 1 := exp_lt_one_iff.2 (by linarith)
    have h2 : (1 + (b - a)) * exp (a - b) ≤ 1 := by
      have h3 := add_one_le_exp (b - a)
      have h4 : exp (b - a) * exp (a - b) = 1 := by rw [← exp_add]; simp
      rw [← h4]; exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    have := div_nonneg (sub_nonneg.2 h2) hM0.le
    linarith
  have hCS : (∫ x, X x ∂(muP a b)) ^ 2 ≤ (a + (1 - exp (a - b))) * ∫ x, X x ^ 2 ∂(muP a b) := by
    set P := ∫ x, X x ∂(muP a b) with hPd
    set c := P / (a + (1 - exp (a - b))) with hc
    have h0 : 0 ≤ ∫ x, (X x - c) ^ 2 ∂(muP a b) := integral_nonneg fun x => sq_nonneg _
    have iX := integrable_muP ha Xc
    have iX2 := integrable_muP ha (Xc.pow 2)
    have e : ∫ x, (X x - c) ^ 2 ∂(muP a b) =
        ∫ x, X x ^ 2 ∂(muP a b) - 2 * c * P + c ^ 2 * (a + (1 - exp (a - b))) := by
      have : (fun x => (X x - c) ^ 2) = fun x => X x ^ 2 - 2 * c * X x + c ^ 2 := by ext; ring
      rw [this, integral_add (by exact iX2.sub (iX.const_mul _)) (integrable_const _),
        integral_sub (by exact iX2) (iX.const_mul _), integral_const_mul, integral_const, hM,
            smul_eq_mul]
      ring
    rw [e] at h0
    have h2 := mul_nonneg hM0.le h0
    have h3 : (a + (1 - exp (a - b))) * c = P := by rw [hc]; field_simp
    nlinarith
  have hend := endpoint ha hb hm' hPb hN0 n1 n2 hCS
  have main := convexOn_log_signed Xm hμ hν (a * exp (2 * a))
    (fun s _ => integrable_muP ha ((Xc.const_mul s).rexp))
    (fun s hs => integrable_exp_muN ha hs) hF (hG.trans_le hPb)
    (by rw [hN1, hN2, hM, hMN, sub_neg_eq_add]; exact hend)
  -- remove the affine factor
  have haff : ConvexOn ℝ (Ici (0 : ℝ)) fun s => s * log a - a := by
    refine ⟨convex_Ici _, fun x _ y _ p q _ _ hpq => le_of_eq ?_⟩
    simp only [smul_eq_mul]; linear_combination a * hpq
  refine (main.add haff).congr fun s hs => ?_
  have hs : (0 : ℝ) ≤ s := hs
  have hpos := hF s hs
  have hf := formula ha hab hs
  simp only [Pi.add_apply]
  rw [hf] at hpos ⊢
  have h5 : 0 < exp a * exp (-(s * log a)) := by positivity
  have h6 := (mul_pos_iff_of_pos_left h5).1 hpos
  rw [log_mul h5.ne' h6.ne', log_mul (exp_pos _).ne' (exp_pos _).ne', log_exp, log_exp]
  ring

end
end LogConcaveMoments
