/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment
public import LeanPool.KPZDirectedLandscape.Brownian.Tail.WindowMax

import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Symmetry
import LeanPool.KPZDirectedLandscape.Brownian.Reflect.Terminal
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Moments.Basic

/-! Reflection gives a Gaussian comparison for the attained maximum. The
quadratic tail follows by Chernoff's inequality, while the exponential moment
bound uses the Gaussian comparison directly. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZDirectedLandscape.Brownian

private theorem absHit_eq_maxTail (s m : ℝ) (T : ℝ≥0) (u : ℝ) :
    {f : C(ℝ, ℝ) | ∃ t ∈ Icc (0 : ℝ) (T : ℝ), u ≤ |f (s + t) - f s - m * t|} =
      {f | u ≤ windowAbsMax s m T f} := by
  ext f
  change (∃ t ∈ Icc (0 : ℝ) (T : ℝ), u ≤ |f (s + t) - f s - m * t|) ↔ _
  have h := isGreatest_windowAbsMax s m T f
  refine ⟨fun ⟨t, ht, hu⟩ => hu.trans (h.2 ⟨t, ht, rfl⟩), fun hu => ?_⟩
  obtain ⟨t, ht, hval⟩ := h.1
  change |f (s + t) - f s - m * t| = windowAbsMax s m T f at hval
  exact ⟨t, ht, hval.symm ▸ hu⟩

private theorem windowMax_nonneg (s m : ℝ) (T : ℝ≥0) (f : C(ℝ, ℝ)) :
    0 ≤ windowAbsMax s m T f := by
  obtain ⟨t, _, hval⟩ := (isGreatest_windowAbsMax s m T f).1
  exact hval ▸ abs_nonneg _

private theorem windowMax_zero (s m : ℝ) (f : C(ℝ, ℝ)) :
    windowAbsMax s m 0 f = 0 := by
  obtain ⟨t, ht, h⟩ := (isGreatest_windowAbsMax s m 0 f).1
  have ht0 : t = 0 := le_antisymm ht.2 ht.1
  simpa only [ht0, add_zero, sub_self, mul_zero, sub_zero, abs_zero] using h.symm

private theorem centered_terminal_law {V : PathLaw} (hV : is_two_sided_wiener₂ V)
    (s : ℝ) (T : ℝ≥0) :
    HasLaw (fun f : C(ℝ, ℝ) => f (s + T) - f s) (gaussianReal 0 (2 * T))
      (V : Measure C(ℝ, ℝ)) := by
  simpa only [add_sub_cancel_left, zero_mul, abs_of_nonneg T.coe_nonneg,
    Real.toNNReal_coe] using hasLaw_increment hV s (s + T)

private theorem centered_maxTail_le {V : PathLaw} (hV : is_two_sided_wiener₂ V)
    (s : ℝ) {T : ℝ≥0} (hT : 0 < T) {u : ℝ} (hu : 0 < u) :
    (V : Measure C(ℝ, ℝ)) {f | u ≤ windowAbsMax s 0 T f} ≤
      4 * gaussianReal 0 (2 * T) (Ici u) := by
  have hneg : HasLaw (fun f : C(ℝ, ℝ) => -f) (V : Measure C(ℝ, ℝ))
      (V : Measure C(ℝ, ℝ)) :=
    hasLaw_neg hV (by simpa only [neg_zero] using (show is_two_sided_brownian 2 0 V from hV))
  have heq : {f : C(ℝ, ℝ) | u ≤ windowAbsMax s 0 T f} =
      upperHit s T u ∪ (fun f : C(ℝ, ℝ) => -f) ⁻¹' upperHit s T u := by
    rw [← absHit_eq_maxTail]
    ext f
    simp only [mem_ofPred_eq, mem_union, mem_preimage, upperHit, ContinuousMap.neg_apply,
      zero_mul, sub_zero, neg_sub_neg, le_abs, neg_sub, exists_or, and_or_left]
  rw [heq]
  refine (measure_union_le _ _).trans ?_
  have hsym := hneg.measure_eq (p := fun f => f ∈ upperHit s T u)
    (measurableSet_upperHit s T u)
  change (V : Measure C(ℝ, ℝ)) ((fun f : C(ℝ, ℝ) => -f) ⁻¹' upperHit s T u) =
    (V : Measure C(ℝ, ℝ)) (upperHit s T u) at hsym
  rw [hsym, measure_upperHit_eq_two_mul hV s hT hu,
    (centered_terminal_law hV s T).measure_eq (p := fun x => u ≤ x) measurableSet_Ici,
    ← add_mul]
  change (2 + 2) * gaussianReal 0 (2 * T) (Ici u) ≤ _
  norm_num

private theorem windowMax_tail_le_gaussian {W : PathLaw} {m : ℝ}
    (hW : is_two_sided_brownian 2 m W) (s : ℝ)
    {T : ℝ≥0} (hT : 0 < T) {u : ℝ} (hu : 0 < u) :
    (W : Measure C(ℝ, ℝ)) {f | u ≤ windowAbsMax s m T f} ≤
      4 * gaussianReal 0 (2 * T) (Ici u) := by
  let V := W.map (addDrift (-m))
  have hV : is_two_sided_wiener₂ V := by
    change is_two_sided_brownian 2 0 V
    simpa only [add_neg_cancel] using is_two_sided_brownian_map_addDrift hW (-m)
  have hmap : HasLaw (addDrift (-m)) (V : Measure C(ℝ, ℝ)) (W : Measure C(ℝ, ℝ)) :=
    ⟨(measurable_addDrift _).aemeasurable,
      (ProbabilityMeasure.toMeasure_map W).symm⟩
  have hval (f : C(ℝ, ℝ)) : windowAbsMax s 0 T (addDrift (-m) f) =
      windowAbsMax s m T f := by
    unfold windowAbsMax
    congr 2
    funext t
    change |f (s + t) + -m * (s + t) - (f s + -m * s) - 0 * t| = _
    congr 1
    ring
  have heq := hmap.measure_eq (p := fun f => u ≤ windowAbsMax s 0 T f)
    (measurableSet_le measurable_const (measurable_windowAbsMax s 0 T))
  simpa only [hval] using heq.trans_le (centered_maxTail_le hV s hT hu)

private theorem gaussian_chernoff {T : ℝ≥0} (hT : 0 < T) {u : ℝ} (hu : 0 < u) :
    gaussianReal 0 (2 * T) (Ici u) ≤ ENNReal.ofReal (Real.exp (-(u ^ 2) / (4 * (T : ℝ)))) := by
  let t := u / (2 * (T : ℝ))
  have hpos : (0 : ℝ) < (T : ℝ) := hT
  have ht : 0 ≤ t := div_nonneg hu.le (by positivity)
  have h := measure_ge_le_exp_mul_mgf (X := fun x : ℝ => x) u ht
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 2 * T) t)
  rw [mgf_fun_id_gaussianReal, ← Real.exp_add] at h
  have he : -t * u + (0 * t + (↑(2 * T) : ℝ) * t ^ 2 / 2) =
      -(u ^ 2) / (4 * (T : ℝ)) := by
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, zero_mul, zero_add]
    dsimp [t]
    field_simp
    ring
  rw [he] at h
  rw [← ofReal_measureReal (μ := gaussianReal 0 (2 * T)) (s := Ici u)]
  exact ENNReal.ofReal_le_ofReal h

theorem measure_abs_max_le {W : PathLaw} {m : ℝ}
    (hW : is_two_sided_brownian 2 m W) (s : ℝ)
    {T : ℝ≥0} (hT : 0 < T) {u : ℝ} (hu : 0 < u) :
    (W : Measure C(ℝ, ℝ))
        {f | ∃ t ∈ Icc (0 : ℝ) (T : ℝ), u ≤ |f (s + t) - f s - m * t|} ≤
      ENNReal.ofReal (4 * Real.exp (-(u ^ 2) / (4 * (T : ℝ)))) := by
  rw [absHit_eq_maxTail, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  simpa only [ENNReal.ofReal_ofNat] using
    (windowMax_tail_le_gaussian hW s hT hu).trans (mul_le_mul_right (gaussian_chernoff hT hu) 4)

private theorem gaussian_nonnegative_mass (v : ℝ≥0) (hv : v ≠ 0) :
    1 ≤ 4 * gaussianReal 0 v (Ici 0) := by
  let ν := gaussianReal 0 v
  have hn : HasLaw (fun x : ℝ => -x) ν ν :=
    ⟨measurable_neg.aemeasurable, by simpa only [neg_zero] using
      (gaussianReal_map_neg (μ := 0) (v := v))⟩
  have hs : ν (Iic 0) = ν (Ici 0) := by
    have h := hn.measure_eq (p := fun x => 0 ≤ x) measurableSet_Ici
    simp only [neg_nonneg] at h
    exact h
  let : NullSingletonClass ν := nullSingletonClass_gaussianReal hv
  have hzero : ν (Iio (0 : ℝ)) = ν (Iic 0) := measure_congr Iio_ae_eq_Iic
  have h := measure_union (μ := ν) (Iio_disjoint_Ici le_rfl) (measurableSet_Ici (a := (0 : ℝ)))
  rw [Iio_union_Ici, measure_univ, hzero, hs, ← two_mul] at h
  exact h.le.trans (mul_le_mul_left (by norm_num : (2 : ℝ≥0∞) ≤ 4) _)

private theorem lintegral_exp_layer {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {F : α → ℝ} (hF : Measurable F) (hnonneg : ∀ x, 0 ≤ F x)
    {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (c * F x)) ∂μ) =
      μ univ + ∫⁻ t in Ioi (0 : ℝ), μ {x | t ≤ F x} *
        ENNReal.ofReal (c * Real.exp (c * t)) := by
  have hcont : Continuous (fun t : ℝ => c * Real.exp (c * t)) := by fun_prop
  have hInt (x : ℝ) : ∫ t in 0..x, c * Real.exp (c * t) = Real.exp (c * x) - 1 := by
    have hd (t : ℝ) : HasDerivAt (fun y => Real.exp (c * y))
        (c * Real.exp (c * t)) t := by
      simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id t).const_mul c).exp
    simpa only [mul_zero, Real.exp_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hcont.intervalIntegrable 0 x)
  have hl := lintegral_comp_eq_lintegral_meas_le_mul μ
    (Eventually.of_forall hnonneg) hF.aemeasurable
    (fun t _ => hcont.intervalIntegrable 0 t)
    (Eventually.of_forall (fun t => mul_nonneg hc (Real.exp_pos (c * t)).le))
  simp_rw [hInt] at hl
  have he x : ENNReal.ofReal (Real.exp (c * F x)) =
      1 + ENNReal.ofReal (Real.exp (c * F x) - 1) := by
    have h : 0 ≤ Real.exp (c * F x) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hc (hnonneg x)))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h]
    congr 1
    ring
  simp_rw [he]
  rw [lintegral_add_left measurable_const, lintegral_const, one_mul, hl]

private theorem windowMax_lintegral_le {W : PathLaw} {m : ℝ}
    (hW : is_two_sided_brownian 2 m W) (s : ℝ) {c : ℝ} (hc : 0 ≤ c)
    {T : ℝ≥0} (hT : 0 < T) :
    (∫⁻ f, ENNReal.ofReal (Real.exp (c * windowAbsMax s m T f)) ∂(W : Measure C(ℝ, ℝ))) ≤
      ENNReal.ofReal (4 * Real.exp (c ^ 2 * T)) := by
  let ν := gaussianReal 0 (2 * T)
  let νpos := ν.restrict (Ici 0)
  let G (x : ℝ) := max x 0
  let D (t : ℝ) := ENNReal.ofReal (c * Real.exp (c * t))
  have hG : Measurable G := measurable_id.max measurable_const
  have htail {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) : νpos {x | t ≤ G x} = ν (Ici t) := by
    have heq : {x | t ≤ G x} = Ici t := by
      ext x
      simp only [G, mem_ofPred_eq, mem_Ici, le_max_iff]
      exact or_iff_left (not_le.mpr ht)
    rw [heq, Measure.restrict_apply measurableSet_Ici,
      inter_eq_left.mpr (Ici_subset_Ici.mpr ht.le)]
  have hcomp :
      (∫⁻ t in Ioi (0 : ℝ), (W : Measure C(ℝ, ℝ)) {f | t ≤ windowAbsMax s m T f} * D t) ≤
      ∫⁻ t in Ioi (0 : ℝ), 4 * (νpos {x | t ≤ G x} * D t) := by
    apply setLIntegral_mono' measurableSet_Ioi
    intro t ht
    rw [htail ht, ← mul_assoc]
    exact mul_le_mul_left (windowMax_tail_le_gaussian hW s hT ht) _
  have hsplit := lintegral_exp_layer νpos hG (fun x => le_max_right x 0) hc
  change (∫⁻ x, ENNReal.ofReal (Real.exp (c * G x)) ∂νpos) =
    νpos univ + ∫⁻ t in Ioi (0 : ℝ), νpos {x | t ≤ G x} * D t at hsplit
  have hm : 1 ≤ 4 * νpos univ := by
    rw [Measure.restrict_apply_univ]
    exact gaussian_nonnegative_mass _ (mul_ne_zero (by norm_num) hT.ne')
  rw [lintegral_exp_layer _ (measurable_windowAbsMax s m T) (windowMax_nonneg s m T) hc,
    measure_univ]
  change 1 + _ ≤ _
  refine (add_le_add hm hcomp).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num), ← mul_add, ← hsplit]
  have hlin : (∫⁻ x, ENNReal.ofReal (Real.exp (c * G x)) ∂νpos) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (c * x)) ∂ν := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal (Real.exp (c * x)) ∂νpos := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ici] with x hx
        rw [show G x = x from max_eq_left hx]
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  have hmgf : (∫ x, Real.exp (c * x) ∂ν) = Real.exp (c ^ 2 * T) := by
    change mgf (fun x : ℝ => x) ν c = _
    rw [mgf_fun_id_gaussianReal]
    push_cast
    ring_nf
  refine (mul_le_mul_right hlin 4).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal c)
    (Eventually.of_forall fun x => (Real.exp_pos (c * x)).le), hmgf,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]

theorem integrable_exp_mul_windowAbsMax {W : PathLaw} {m : ℝ}
    (hW : is_two_sided_brownian 2 m W) (s c : ℝ) (T : ℝ≥0) :
    Integrable (fun f => Real.exp (c * windowAbsMax s m T f)) (W : Measure C(ℝ, ℝ)) := by
  have hmeas : Measurable (fun f => Real.exp (c * windowAbsMax s m T f)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_windowAbsMax s m T))
  rcases eq_or_ne T 0 with rfl | hT
  · simpa only [windowMax_zero, mul_zero, Real.exp_zero] using
      (integrable_const (μ := (W : Measure C(ℝ, ℝ))) (1 : ℝ))
  rcases le_or_gt c 0 with hc | hc
  · refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun f => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc (windowMax_nonneg s m T f))
  · refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact lt_of_le_of_lt (windowMax_lintegral_le hW s hc.le (pos_iff_ne_zero.mpr hT))
      ENNReal.ofReal_lt_top

theorem integral_exp_mul_windowAbsMax_le {W : PathLaw} {m : ℝ}
    (hW : is_two_sided_brownian 2 m W) (s : ℝ) {c : ℝ} (hc : 0 ≤ c) (T : ℝ≥0) :
    (∫ f, Real.exp (c * windowAbsMax s m T f) ∂(W : Measure C(ℝ, ℝ))) ≤
      4 * Real.exp (c ^ 2 * T) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp [windowMax_zero]
  rcases eq_or_lt_of_le hc with rfl | hc
  · simp
  have hint := integrable_exp_mul_windowAbsMax hW s c T
  have h := windowMax_lintegral_le hW s hc.le (pos_iff_ne_zero.mpr hT)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end KPZDirectedLandscape.Brownian
