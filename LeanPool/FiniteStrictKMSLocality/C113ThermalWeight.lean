/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ThermalScalar
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Genuine scalar weighted thermal estimate for DRE13 §2, equations (10)–(11).
The exact moment is derived by differentiating the proved thermal sine transform,
with an independently integrable majorant. The tail is evaluated by FTC on Ioi.
This scalar thermal analysis is prior art credited by the scientific source. -/

@[expose] public section

open Real Set MeasureTheory Filter
open scoped Topology ENNReal
namespace C113.ThermalScalar
noncomputable section

/-- The first-moment weight of the hyperbolic-sine kernel. -/
def moment (y : ℝ) : ℝ := y / Real.sinh y

/-- The clipped linear weight divided by the hyperbolic-sine factor. -/
def weight (z y : ℝ) : ℝ := min 1 (z * y / (2 * Real.pi)) / Real.sinh y

/-- The integral of the thermal weight over positive times. -/
def weightedIntegral (z : ℝ) : ℝ := ∫ y : ℝ in Ioi 0, weight z y

lemma moment_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ moment y := by
  unfold moment
  positivity

lemma moment_le_one {y : ℝ} (hy : 0 < y) : moment y ≤ 1 := by
  unfold moment
  exact (div_le_one (Real.sinh_pos_iff.mpr hy)).mpr (Real.self_le_sinh_iff.mpr hy.le)

lemma moment_tail_bound {y : ℝ} (hy : 1 ≤ y) :
    moment y ≤ (4 / (1 - Real.exp (-2))) * Real.exp (-(1 / 2 : ℝ) * y) := by
  have hpos : 0 < y := by linarith
  have hd : 0 < 1 - Real.exp (-2) := by
    have := Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)
    linarith
  have hs := sinh_exp_lower (by norm_num : (0 : ℝ) < 1) hy
  simp only [one_mul, mul_one] at hs
  have he : y ≤ 2 * Real.exp (y / 2) := by
    have := Real.add_one_le_exp (y / 2)
    linarith
  calc
    moment y ≤ y / (Real.exp y * (1 - Real.exp (-2)) / 2) :=
      div_le_div_of_nonneg_left hpos.le (by positivity) hs
    _ ≤ (2 * Real.exp (y / 2)) / (Real.exp y * (1 - Real.exp (-2)) / 2) :=
      div_le_div_of_nonneg_right he (by positivity)
    _ = _ := by
      have hx : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [show -(1 / 2 : ℝ) * y = -(y / 2) by ring, Real.exp_neg (y / 2), hx]
      field_simp [hd.ne', Real.exp_ne_zero]
      ring

/-- Absolute integrability of the actual moment, proved independently of the transform. -/
theorem integrableOn_moment : IntegrableOn moment (Ioi 0) := by
  have hm : Measurable moment := by unfold moment; fun_prop
  have hn : IntegrableOn moment (Ioc 0 1) := by
    apply (integrableOn_const (C := (1 : ℝ)) (by simp : volume (Ioc (0 : ℝ) 1) ≠ ∞)).mono'
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (moment_nonneg hy.1)]
    exact moment_le_one hy.1
  have ht : IntegrableOn moment (Ioi 1) := by
    apply ((exp_neg_integrableOn_Ioi 1 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (4 / (1 - Real.exp (-2)))).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (moment_nonneg (lt_trans zero_lt_one hy))]
    exact moment_tail_bound hy.le
  have hu : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by ext y; simp
  rw [← hu]
  exact hn.union ht

/-- Exact first thermal moment, proved by dominated differentiation. -/
theorem integral_moment : (∫ y : ℝ in Ioi 0, moment y) = Real.pi ^ 2 / 4 := by
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun ω y : ℝ ↦ kernel 1 ω y)
    (F' := fun ω y : ℝ ↦ Real.cos (ω * y) * y / Real.sinh y)
    (bound := moment) (s := univ) (x₀ := (0 : ℝ)) (by simp)
    (Filter.Eventually.of_forall (fun ω ↦ (measurable_kernel 1 ω).aestronglyMeasurable))
    (integrableOn_kernel (by norm_num : (0 : ℝ) < 1) 0)
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_ integrableOn_moment ?_
  · have hdi : HasDerivAt (fun ω : ℝ ↦ ∫ y : ℝ in Ioi 0, kernel 1 ω y)
        (∫ y : ℝ in Ioi 0, moment y) 0 := by simpa [moment] using hd.2
    have he : (fun ω : ℝ ↦ ∫ y : ℝ in Ioi 0, kernel 1 ω y) =
        fun ω ↦ Real.pi / 2 * Real.tanh (Real.pi * ω / 2) := by
      funext ω
      simpa [kernel] using integral_kernel (by norm_num : (0 : ℝ) < 1) ω
    rw [he] at hdi
    have hp := (hasDerivAt_id (0 : ℝ)).const_mul Real.pi |>.div_const 2
    have hh := (hp.sinh.div hp.cosh (Real.cosh_pos _).ne').const_mul (Real.pi / 2)
    have hh' : HasDerivAt (fun ω : ℝ ↦ Real.pi / 2 * Real.tanh (Real.pi * ω / 2))
        (Real.pi ^ 2 / 4) 0 := by
      convert hh using 1 <;> simp [Real.tanh_eq_sinh_div_cosh]
      ring
    exact hdi.unique hh'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro ω _
    change 0 < y at hy
    dsimp [moment]
    simp only [abs_div, abs_mul, abs_of_pos hy,
      abs_of_pos (Real.sinh_pos_iff.mpr hy)]
    exact div_le_div_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (ω * y)) hy.le)
      (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro ω _
    simpa [kernel] using (((hasDerivAt_id ω).mul_const y).sin.div_const (Real.sinh y))

lemma weight_nonneg {z y : ℝ} (hz : 0 ≤ z) (hy : 0 < y) : 0 ≤ weight z y := by
  unfold weight
  positivity

lemma weight_le_scaled_moment {z y : ℝ} (_hz : 0 ≤ z) (hy : 0 < y) :
    weight z y ≤ (z / (2 * Real.pi)) * moment y := by
  unfold weight moment
  calc
    min 1 (z * y / (2 * Real.pi)) / Real.sinh y ≤
        (z * y / (2 * Real.pi)) / Real.sinh y :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = _ := by ring

theorem integrableOn_weight {z : ℝ} (hz : 0 ≤ z) : IntegrableOn (weight z) (Ioi 0) := by
  apply (integrableOn_moment.const_mul (z / (2 * Real.pi))).mono'
    (by apply Measurable.aestronglyMeasurable; unfold weight; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg hz hy)]
  exact weight_le_scaled_moment hz hy

theorem weightedIntegral_linear {z : ℝ} (hz : 0 ≤ z) :
    weightedIntegral z / Real.pi ≤ z / 8 := by
  have hle : weightedIntegral z ≤ (z / (2 * Real.pi)) * (Real.pi ^ 2 / 4) := by
    rw [← integral_moment, ← integral_const_mul]
    apply integral_mono_ae (integrableOn_weight hz) (integrableOn_moment.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact weight_le_scaled_moment hz hy
  apply (div_le_iff₀ Real.pi_pos).mpr
  calc
    weightedIntegral z ≤ (z / (2 * Real.pi)) * (Real.pi ^ 2 / 4) := hle
    _ = z / 8 * Real.pi := by field_simp; ring

/-- A logarithmic antiderivative of csch on the positive half-line. -/
def tailPrimitive (y : ℝ) : ℝ :=
  Real.log (1 - Real.exp (-y)) - Real.log (1 + Real.exp (-y))

lemma hasDerivAt_tailPrimitive {y : ℝ} (hy : 0 < y) :
    HasDerivAt tailPrimitive (1 / Real.sinh y) y := by
  have hm : 0 < 1 - Real.exp (-y) := by
    have := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy)
    linarith
  have hp : 0 < 1 + Real.exp (-y) := by positivity
  have he := (hasDerivAt_id y).neg.exp
  have h := (((hasDerivAt_const y (1 : ℝ)).sub he).log hm.ne').sub
    (((hasDerivAt_const y (1 : ℝ)).add he).log hp.ne')
  convert h using 1
  · rfl
  · have hx : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    dsimp
    have hne : Real.exp y - Real.exp (-y) ≠ 0 := by
      have := Real.sinh_pos_iff.mpr hy
      rw [Real.sinh_eq] at this
      linarith
    rw [Real.sinh_eq]
    field_simp [hm.ne', hp.ne', hne]
    nlinarith [Real.exp_pos y, Real.exp_pos (-y)]

lemma tendsto_tailPrimitive : Tendsto tailPrimitive atTop (𝓝 0) := by
  change Tendsto (fun y : ℝ ↦ Real.log (1 - Real.exp (-y)) - Real.log (1 + Real.exp (-y)))
    atTop (𝓝 0)
  have hm := (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
  have hp := (tendsto_const_nhds (x := (1 : ℝ))).add Real.tendsto_exp_neg_atTop_nhds_zero
  simpa only [sub_zero, add_zero, Real.log_one] using
    (hm.log (by norm_num)).sub (hp.log (by norm_num))

/-- The true positive csch tail is absolutely integrable at every positive cutoff. -/
theorem integrableOn_csch {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y : ℝ ↦ 1 / Real.sinh y) (Ioi r) := by
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun y hy ↦ hasDerivAt_tailPrimitive (lt_of_lt_of_le hr hy))
    (fun y hy ↦ by have : 0 < y := lt_trans hr hy; positivity) tendsto_tailPrimitive

/-- Exact evaluation of the actual improper tail, in the exponential form of log coth(r/2). -/
theorem integral_csch {r : ℝ} (hr : 0 < r) :
    (∫ y : ℝ in Ioi r, 1 / Real.sinh y) =
      Real.log (1 + 2 / (Real.exp r - 1)) := by
  have hm : 0 < 1 - Real.exp (-r) := by
    have := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr)
    linarith
  have hp : 0 < 1 + Real.exp (-r) := by positivity
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun y hy ↦ hasDerivAt_tailPrimitive (lt_of_lt_of_le hr hy))
    (integrableOn_csch hr) tendsto_tailPrimitive
  rw [h, tailPrimitive, zero_sub, neg_sub, ← Real.log_div hp.ne' hm.ne']
  congr 1
  have hx : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add]; simp
  have he : Real.exp r - 1 ≠ 0 := by
    have := Real.one_lt_exp_iff.mpr hr
    linarith
  field_simp [hm.ne', he]
  nlinarith

/-- Source logarithmic tail inequality follows from exp(r) ≥ 1+r, with exact constants. -/
theorem integral_csch_le {r : ℝ} (hr : 0 < r) :
    (∫ y : ℝ in Ioi r, 1 / Real.sinh y) ≤ Real.log (1 + 2 / r) := by
  rw [integral_csch hr]
  have he : 0 < Real.exp r - 1 := by
    have := Real.one_lt_exp_iff.mpr hr
    linarith
  apply Real.log_le_log (by positivity)
  gcongr
  have := Real.add_one_le_exp r
  linarith

lemma weight_near_bound {z y : ℝ} (hz : 0 ≤ z) (hy : 0 < y) :
    weight z y ≤ z / (2 * Real.pi) := by
  calc
    weight z y ≤ (z / (2 * Real.pi)) * moment y := weight_le_scaled_moment hz hy
    _ ≤ (z / (2 * Real.pi)) * 1 :=
      mul_le_mul_of_nonneg_left (moment_le_one hy) (by positivity)
    _ = _ := mul_one _

lemma weight_tail_bound {z y : ℝ} (hy : 0 < y) :
    weight z y ≤ 1 / Real.sinh y := by
  unfold weight
  exact div_le_div_of_nonneg_right (min_le_left _ _) (Real.sinh_pos_iff.mpr hy).le

/-- Source logarithmic branch, including z=0 without a singular split point. -/
theorem weightedIntegral_log {z : ℝ} (hz : 0 ≤ z) :
    weightedIntegral z / Real.pi ≤ (1 + Real.log (1 + z / Real.pi)) / Real.pi := by
  rcases eq_or_lt_of_le hz with rfl | hz
  · have hp : 0 ≤ Real.pi := Real.pi_pos.le
    simp [weightedIntegral, weight, hp]
  · let r : ℝ := 2 * Real.pi / z
    have hr : 0 < r := by dsimp [r]; positivity
    have hi := integrableOn_weight hz.le
    have hn : IntegrableOn (weight z) (Ioc 0 r) := hi.mono_set Ioc_subset_Ioi_self
    have ht : IntegrableOn (weight z) (Ioi r) := hi.mono_set (Ioi_subset_Ioi hr.le)
    have hun : Ioc (0 : ℝ) r ∪ Ioi r = Ioi 0 := by
      ext y
      simp only [mem_union, mem_Ioc, mem_Ioi]
      constructor
      · rintro (⟨hy, _⟩ | hy)
        · exact hy
        · exact lt_trans hr hy
      · intro hy
        by_cases hyr : y ≤ r
        · exact Or.inl ⟨hy, hyr⟩
        · exact Or.inr (lt_of_not_ge hyr)
    have hd : Disjoint (Ioc (0 : ℝ) r) (Ioi r) := by
      rw [disjoint_left]
      intro y hy ht
      exact not_lt_of_ge hy.2 ht
    have hsplit : weightedIntegral z =
        (∫ y : ℝ in Ioc 0 r, weight z y) + (∫ y : ℝ in Ioi r, weight z y) := by
      unfold weightedIntegral
      rw [← hun]
      exact setIntegral_union hd measurableSet_Ioi hn ht
    have hnear : (∫ y : ℝ in Ioc 0 r, weight z y) ≤ 1 := by
      have hc : IntegrableOn (fun _ : ℝ ↦ z / (2 * Real.pi)) (Ioc 0 r) :=
        integrableOn_const (by simp)
      have hh : (∫ y : ℝ in Ioc 0 r, weight z y) ≤
          ∫ y : ℝ in Ioc 0 r, z / (2 * Real.pi) := by
        apply integral_mono_ae hn hc
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact weight_near_bound hz.le hy.1
      calc
        (∫ y : ℝ in Ioc 0 r, weight z y) ≤
            ∫ y : ℝ in Ioc 0 r, z / (2 * Real.pi) := hh
        _ = 1 := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hr.le]
          simp only [sub_zero, smul_eq_mul]
          dsimp [r]
          field_simp
    have htail : (∫ y : ℝ in Ioi r, weight z y) ≤ Real.log (1 + z / Real.pi) := by
      calc
        (∫ y : ℝ in Ioi r, weight z y) ≤ ∫ y : ℝ in Ioi r, 1 / Real.sinh y := by
          apply integral_mono_ae ht (integrableOn_csch hr)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          exact weight_tail_bound (lt_trans hr hy)
        _ ≤ Real.log (1 + 2 / r) := integral_csch_le hr
        _ = _ := by
          congr 2
          dsimp [r]
          field_simp
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    rw [hsplit]
    exact add_le_add hnear htail

/-- Exact scalar estimate used in source equation (10), with both source constants. -/
theorem weightedIntegral_bound {z : ℝ} (hz : 0 ≤ z) :
    weightedIntegral z / Real.pi ≤
      min (z / 8) ((1 + Real.log (1 + z / Real.pi)) / Real.pi) := by
  exact le_min (weightedIntegral_linear hz) (weightedIntegral_log hz)

/-- Expanded formulation exposing the genuine infinite-domain integral. -/
theorem weighted_thermal_integral_bound {z : ℝ} (hz : 0 ≤ z) :
    (∫ y : ℝ in Ioi 0, min 1 (z * y / (2 * Real.pi)) / Real.sinh y) / Real.pi ≤
      min (z / 8) ((1 + Real.log (1 + z / Real.pi)) / Real.pi) :=
  weightedIntegral_bound hz

/-- Absolute integrability in the expanded source normalization. -/
theorem integrableOn_weighted_thermal {z : ℝ} (hz : 0 ≤ z) :
    IntegrableOn (fun y : ℝ ↦ min 1 (z * y / (2 * Real.pi)) / Real.sinh y) (Ioi 0) :=
  integrableOn_weight hz

@[simp] theorem weightedIntegral_zero : weightedIntegral 0 = 0 := by
  simp [weightedIntegral, weight]

theorem weightedIntegral_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ weightedIntegral z := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact weight_nonneg hz hy

end
end C113.ThermalScalar
