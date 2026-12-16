/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Cone.Sector
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Flat.Geometry
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
## Slope integration and sectorial widths

Companion to `OAI.NumberTheory.Beal.Cone.Sector`. Link Gaussian width and slope integration;
deduce an elementary formula for the slope mass of an interval via a test
two-point width (integral of an absolute value) and its derivative.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone

open MeasureTheory ProbabilityTheory
open Filter Topology
open OAI.NumberTheory.Transcendence.Tensor.Flat
open scoped RealInnerProductSpace

variable {S T : Finset Plane} {a : Plane}

open Classical in
@[fun_prop] theorem continuous_temp (a : Plane) : Continuous (fun s => temp s a) := by
  unfold temp; fun_prop

open Classical in
@[fun_prop] theorem continuous_topTemp (S : Finset Plane) : Continuous (topTemp S) := by
  by_cases h : S.Nonempty
  · unfold topTemp; simp only [dite_eq_left h]
    exact Continuous.finset_sup'_apply (f := fun a s => temp s a) h fun _ _ => continuous_temp _
  · unfold topTemp; simp only [dite_eq_right h]; exact continuous_const

open Classical in
@[simp] theorem topTemp_empty (s) : topTemp ∅ s = 0 := by simp [topTemp]

open Classical in
@[simp] theorem topTemp_singleton (a s) : topTemp {a} s = temp s a := by simp [topTemp]

open Classical in
theorem topTemp_insert (h : S.Nonempty) (a s) :
    topTemp (insert a S) s = max (temp s a) (topTemp S s) := by
  rw [topTemp, topTemp, dite_eq_left (Finset.insert_nonempty ..), dite_eq_left h,
    Finset.sup'_insert h]

open Classical in
@[simp] theorem topTemp_pair (a b s) : topTemp {a,b} s = max (temp s a) (temp s b) :=
  by rw [topTemp_insert (Finset.singleton_nonempty _), topTemp_singleton]

open Classical in
theorem le_topTemp (ha : a ∈ S) (s) : temp s a ≤ topTemp S s := by
  rw [topTemp, dite_eq_left ⟨_, ha⟩]
  exact Finset.le_sup' _ ha

open Classical in
theorem topTemp_le (h : S.Nonempty) {s c} (hc : ∀ a ∈ S, temp s a ≤ c) :
    topTemp S s ≤ c := by
  rw [topTemp, dite_eq_left h]
  exact Finset.sup'_le _ _ hc

open Classical in
theorem topTemp_mono (h : S.Nonempty) (ht : S ⊆ T) (s) : topTemp S s ≤ topTemp T s :=
  topTemp_le h fun _ ha => le_topTemp (ht ha) s

open Classical in
private def half (S : Finset Plane) : Plane → ℝ :=
  ({g : Plane | 0 < g 1} : Set Plane).indicator (Cap.support S)

open Classical in
private lemma wt_top (S : Finset Plane) (g : Plane) :
    (ENNReal.ofReal (√(2 * Real.pi) * g 1)).toReal * topTemp S (g 0 / g 1) =
      √(2 * Real.pi) * half S g := by
  simp only [half, Set.indicator, Set.mem_ofPred_eq]
  split
  · rename_i hg
    rw [ENNReal.toReal_ofReal (by positivity), mul_assoc, Cap.support, topTemp]
    congr 1
    split
    · rw [Finset.mul₀_sup' hg.le]
      congr 1
      ext a
      rw [temp, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
      field_simp
    · simp
  · rename_i hg
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hg))]
    simp

open Classical in
private lemma half_integrable (S) : Integrable (half S) Cap.μ :=
  (Cap.integrable S).indicator (measurableSet_lt measurable_const (by fun_prop))

open Classical in
theorem integrable_topTemp (S : Finset Plane) : Integrable (topTemp S) slopeVol := by
  rw [slopeVol, integrable_map_measure (by fun_prop) (by fun_prop),
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [Function.comp_apply, smul_eq_mul, wt_top]
  exact (half_integrable S).const_mul _

open Classical in
private lemma integral_half (S) :
    (∫ s, topTemp S s ∂slopeVol) = √(2 * Real.pi) * ∫ g, half S g ∂Cap.μ := by
  rw [slopeVol, integral_map (by fun_prop) (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [smul_eq_mul, wt_top, integral_const_mul]

open Classical in
private lemma half_add (S) : ∀ᵐ g ∂Cap.μ,
    half S g + half (S.image (-·)) (-g) = Cap.support S g := by
  have hu : up 1 ≠ 0 := by
    intro h
    have := congrArg (fun x : Plane => x 1) h
    simp [up] at this
  filter_upwards [Cap.projection_ae hu] with g hg
  have h : Cap.support (S.image (-·)) (-g) = Cap.support S g := by
    simp [Cap.support, Finset.sup'_image]
  simp only [up, Fin.isValue, PiLp.inner_apply, PiLp.single_apply, RCLike.inner_apply,
    MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ne_eq] at hg
  rcases lt_or_gt_of_ne hg with hg|hg
  · simp [half, Set.indicator, hg, hg.not_gt, h]
  · simp [half, Set.indicator, hg, hg.not_gt]

open Classical in
theorem width_eq_integral_add (S) :
    OAI.NumberTheory.Transcendence.Tensor.Flat.width S =
      (∫ s, topTemp S s ∂slopeVol) + ∫ s, topTemp (S.image (-·)) s ∂slopeVol := by
  rw [Cap.width_eq, integral_half, integral_half, ← mul_add]
  have m : MeasurePreserving (fun g => -g) Cap.μ Cap.μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  let T := S.image (-·)
  have e : (∫ g, half T (-g) ∂Cap.μ) = ∫ g, half T g ∂Cap.μ := by
    rw [← integral_map (f := half T) m.measurable.aemeasurable
      (by rw [m.map_eq]; exact (half_integrable T).aestronglyMeasurable), m.map_eq]
  have i : Integrable (fun g => half T (-g)) Cap.μ :=
    (m.integrable_comp (half_integrable T).aestronglyMeasurable).mpr (half_integrable T)
  rw [← e, ← integral_add (half_integrable S) i]
  exact congrArg _ (integral_congr_ae (half_add S)).symm

open Classical in
lemma integrable_temp (a : Plane) : Integrable (fun s => temp s a) slopeVol :=
  (integrable_topTemp {a}).congr (.of_forall (topTemp_singleton a))

open Classical in
lemma integral_abs_temp (a : Plane) : ∫ s, |temp s a| ∂slopeVol = ‖a‖ := by
  rw [← dist_zero_right, ← Cap.width_pair, width_eq_integral_add,
    ← integral_add (integrable_topTemp _) (integrable_topTemp _)]
  refine integral_congr_ae (.of_forall (fun s => ?_))
  simp

open Classical in
instance : IsProbabilityMeasure slopeVol := by
  have h := integral_abs_temp (up 1)
  simp only [temp_up] at h
  simp only [abs_one, integral_const, Measure.real, smul_eq_mul, mul_one, up, Fin.isValue,
    PiLp.norm_single, norm_one] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

open Classical in
lemma integrable_slope_sub (u : ℝ) : Integrable (fun s => u-s) slopeVol := by
  simpa [temp, sub_eq_add_neg, add_comm] using integrable_temp !₂[-1,u]

open Classical in
lemma integral_abs_sub (u : ℝ) :
    ∫ s, |u-s| ∂slopeVol = √(1+u^2) := by
  have e := integral_abs_temp !₂[-1,u]
  rw [EuclideanSpace.norm_eq] at e
  simpa [temp, sub_eq_add_neg, add_comm, Fin.sum_univ_two] using e

open Classical in
private lemma normDeriv (u : ℝ) : HasDerivAt (fun x => √(1+x^2)) (u / √(1+u^2)) u := by
    convert (((hasDerivAt_id' u).fun_pow 2).const_add 1).sqrt (by positivity) using 1
    norm_num
    field_simp

open Classical in
private lemma cdf_aux (u : ℝ) {B : Set ℝ} (m : MeasurableSet B) (lo : Set.Iio u ⊆ B)
    (hi : B ⊆ Set.Iic u) :
    slopeVol.real B = (1 + u / √(1+u^2)) / 2 := by
  let k := 2 * slopeVol.real B - 1
  have bound (x : ℝ) :
      √(1+u^2) + k*(x-u) ≤ √(1+x^2) := by
    let f := B.indicator (fun _ => 2*(x-u))
    have i : Integrable f slopeVol := (integrable_const _).indicator m
    have e : k*(x-u) = ∫ s, f s - (x-u) ∂slopeVol := by
      rw [integral_sub i (integrable_const _), integral_indicator m]
      simp [k]; ring
    have j : Integrable (fun s => f s - (x-u)) slopeVol := i.sub (integrable_const _)
    rw [e, ← integral_abs_sub, ← integral_abs_sub,
      ← integral_add (integrable_slope_sub u).abs j]
    refine integral_mono ((integrable_slope_sub u).abs.add j) (integrable_slope_sub x).abs ?_
    intro s
    change |u-s| + (f s - (x-u)) ≤ |x-s|
    unfold f
    by_cases hs : s ∈ B
    · rw [abs_of_nonneg (sub_nonneg.mpr (hi hs)), Set.indicator_of_mem hs]
      linarith [le_abs_self (x-s)]
    · have us : u ≤ s := le_of_not_gt (fun h => hs (lo h))
      rw [abs_of_nonpos (sub_nonpos.mpr us), Set.indicator_of_notMem hs]
      linarith [neg_le_abs (x-s)]
  have h : IsLocalMin (fun x => √(1+x^2) - k*x) u := by
    exact .of_forall (fun x => by dsimp; linarith [bound x])
  have := h.hasDerivAt_eq_zero ((normDeriv u).sub ((hasDerivAt_id' u).const_mul k))
  unfold k at this
  linarith

open Classical in
theorem slopeVol_Iic (u : ℝ) :
    slopeVol.real (Set.Iic u) = (1 + u / √(1+u^2)) / 2 :=
  cdf_aux u measurableSet_Iic Set.Iio_subset_Iic_self (le_refl _)

open Classical in
theorem slopeVol_Iio (u : ℝ) :
    slopeVol.real (Set.Iio u) = (1 + u / √(1+u^2)) / 2 :=
  cdf_aux u measurableSet_Iio (le_refl _) Set.Iio_subset_Iic_self

open Classical in
theorem slopeVol_Icc {l h : ℝ} (le : l ≤ h) :
    slopeVol.real (Set.Icc l h) = (h / √(1+h^2) - l / √(1+l^2)) / 2 := by
  rw [← Set.Iic_sdiff_Iio, measureReal_sdiff, slopeVol_Iic, slopeVol_Iio]
  · ring
  · exact Set.Iio_subset_Iic_iff.mpr le
  · exact measurableSet_Iio

open Classical in
instance : NullSingletonClass slopeVol where
  measure_singleton x := by
    simpa [measureReal_eq_zero_iff] using slopeVol_Icc (le_refl x)

namespace Sector

open Classical in
theorem mass_eq (I : Sector) : I.mass =
    (I.hi / √(1+I.hi^2) - I.lo / √(1+I.lo^2)) / 2 :=
  slopeVol_Icc I.lt.le

open Classical in
theorem mass_mvt (I : Sector) :
    ∃ s ∈ I, I.mass = (I.hi-I.lo)/(2*√(1+s^2)^3) := by
  have d (x : ℝ) : HasDerivAt (fun y => y / √(1+y^2)) (1 / √(1+x^2)^3) x := by
    have sq : √(1+x^2)^2 = 1+x^2 := Real.sq_sqrt (by positivity)
    convert! (hasDerivAt_id' x).fun_div (normDeriv x) (by positivity) using 1
    field_simp
    linarith
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope _ _ I.lt
    (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => d x)
  refine ⟨s, ⟨hs.1.le, hs.2.le⟩, ?_⟩
  rw [mass_eq, ← (eq_div_iff (sub_ne_zero.mpr I.lt.ne')).mp he]
  ring

open Classical in
lemma mass_pos (I : Sector) : 0 < I.mass := by
  obtain ⟨s, _, he⟩ := I.mass_mvt
  rw [he]
  have := sub_pos.mpr I.lt
  positivity

open Classical in
lemma mass_le_sub (I : Sector) : I.mass ≤ I.hi-I.lo := by
  obtain ⟨s, _, he⟩ := I.mass_mvt
  rw [he]
  exact div_le_self (sub_nonneg.mpr I.lt.le) (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (Real.one_le_sqrt.mpr (by nlinarith))))

open Classical in
lemma mass_le_one (I : Sector) : I.mass ≤ 1 := measureReal_le_one

end Sector

open Classical in
instance : Measure.IsOpenPosMeasure slopeVol := by
  constructor
  rintro s hs ⟨x,hx⟩
  obtain ⟨b,hb,h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hx))
  have pos := (Sector.mk x b hb).mass_pos
  exact (lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp pos).1 (measure_mono h)).ne'

/-! ### Working directly with sector widths -/

namespace Sector

variable {I J : Sector}

open Classical in
lemma isCompact (I : Sector) : IsCompact (I : Set ℝ) := isCompact_Icc
open Classical in
lemma isClosed (I : Sector) : IsClosed (I : Set ℝ) := isClosed_Icc
open Classical in
lemma measurableSet (I : Sector) : MeasurableSet (I : Set ℝ) := measurableSet_Icc

open Classical in
lemma mass_mono (h : I ≤ J) : I.mass ≤ J.mass := measureReal_mono h

open Classical in
lemma mass_add (h : I.hi = J.lo) : (I ⊔ J).mass = I.mass + J.mass := by
  rw [mass_eq, mass_eq, mass_eq, lo_sup, hi_sup, min_eq_left (h ▸ I.lt.le),
    max_eq_right (h ▸ J.lt.le), h]
  ring

variable {f g : ℝ → ℝ}

open Classical in
lemma width_congr (h : ∀ s ∈ I, f s = g s) : I.width f = I.width g :=
  setIntegral_congr_fun I.measurableSet h

open Classical in
lemma width_nonneg (h : ∀ s ∈ I, 0 ≤ f s) : 0 ≤ I.width f :=
  setIntegral_nonneg I.measurableSet h

open Classical in
lemma width_mono (h : ∀ s ∈ I, f s ≤ g s) (hf : Continuous f := by fun_prop)
    (hg : Continuous g := by fun_prop) : I.width f ≤ I.width g :=
  setIntegral_mono_on (hf.continuousOn.integrableOn_compact I.isCompact)
    (hg.continuousOn.integrableOn_compact I.isCompact) I.measurableSet h

open Classical in
lemma width_mono_set (h : I ≤ J) (p : ∀ s ∈ J, 0 ≤ f s) (hf : Continuous f := by fun_prop) :
    I.width f ≤ J.width f :=
  setIntegral_mono_set (hf.continuousOn.integrableOn_compact J.isCompact)
    ((ae_restrict_mem J.measurableSet).mono p) (.of_forall h)

variable (I)

open Classical in
@[simp] lemma width_const (c : ℝ) : I.width (fun _ => c) = I.mass * c := by
  simp [width, mass]

open Classical in
lemma width_add (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop) :
    I.width (fun s => f s + g s) = I.width f + I.width g :=
  integral_add (hf.continuousOn.integrableOn_compact I.isCompact)
    (hg.continuousOn.integrableOn_compact I.isCompact)

open Classical in
lemma width_sub (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop) :
    I.width (fun s => f s - g s) = I.width f - I.width g :=
  integral_sub (hf.continuousOn.integrableOn_compact I.isCompact)
    (hg.continuousOn.integrableOn_compact I.isCompact)

open Classical in
lemma width_neg : I.width (fun s => -f s) = -I.width f := integral_neg _

open Classical in
lemma width_const_mul (c : ℝ) : I.width (fun s => c * f s) = c * I.width f :=
  integral_const_mul ..

open Classical in
lemma width_eq_interval :
    I.width f = ∫ s in I.lo..I.hi, f s ∂slopeVol := by
  rw [intervalIntegral.integral_of_le I.lt.le]
  exact integral_Icc_eq_integral_Ioc

open Classical in
lemma width_split (h : I.hi = J.lo) (hf : Continuous f := by fun_prop) :
    (I ⊔ J).width f = I.width f + J.width f := by
  rw [width_eq_interval, width_eq_interval, width_eq_interval, lo_sup, hi_sup,
    min_eq_left (h ▸ I.lt.le), max_eq_right (h ▸ J.lt.le), h,
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

open Classical in
lemma width_max_add_min (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop) :
    I.width (fun s => max (f s) (g s)) + I.width (fun s => min (f s) (g s)) =
      I.width f + I.width g := by
  rw [← width_add, ← width_add]
  simp [max_add_min]

open Classical in
lemma dot_add (a b : Plane) : I.dot (a + b) = I.dot a + I.dot b := by
  simp only [dot, temp_add]
  exact width_add I

open Classical in
@[simp] lemma dot_zero : I.dot 0 = 0 := by simp [dot]

open Classical in
lemma dot_neg (a : Plane) : I.dot (-a) = -I.dot a := by simp [dot, width_neg]

open Classical in
lemma dot_sub (a b : Plane) : I.dot (a - b) = I.dot a - I.dot b := by
  simp [sub_eq_add_neg, dot_add, dot_neg]

open Classical in
lemma dot_smul (c : ℝ) (a : Plane) : I.dot (c • a) = c * I.dot a := by
  simp [dot, width_const_mul]

open Classical in
@[simp] lemma dot_up (c : ℝ) : I.dot (up c) = I.mass * c := by simp [dot]

open Classical in
@[simp] lemma w_empty : I.w ∅ = 0 := by
  unfold w
  rw [funext topTemp_empty, width_const, mul_zero]

open Classical in
@[simp] lemma w_singleton (a : Plane) : I.w {a} = I.dot a :=
  I.width_congr fun s _ => topTemp_singleton a s

open Classical in
lemma w_insert (h : S.Nonempty) (a) :
    I.w (insert a S) = I.width (fun s => max (temp s a) (topTemp S s)) :=
  I.width_congr fun s _ => topTemp_insert h a s

open Classical in
lemma w_pair (a b : Plane) :
    I.w {a,b} = I.width (fun s => max (temp s a) (temp s b)) :=
  I.width_congr fun s _ => topTemp_pair a b s

open Classical in
lemma w_le_of_forall (h : ∀ s ∈ I, topTemp S s ≤ topTemp T s) : I.w S ≤ I.w T :=
  width_mono h

open Classical in
lemma w_mono (h : S.Nonempty) (ht : S ⊆ T) : I.w S ≤ I.w T :=
  w_le_of_forall I fun s _ => topTemp_mono h ht s

open Classical in
lemma dot_le_w (h : a ∈ S) : I.dot a ≤ I.w S :=
  width_mono fun s _ => le_topTemp h s

open Classical in
lemma w_nonneg (h : 0 ∈ S) : 0 ≤ I.w S := by simpa using I.dot_le_w h

open Classical in
lemma w_pair_sub (a b : Plane) :
    I.w {a,b} - I.dot b = I.w {a-b, 0} := by
  rw [w_pair, dot, ← width_sub, w_pair]
  simp [← max_sub_sub_right]

open Classical in
lemma w_pair_sub_le_dist (a b : Plane) :
    I.w {a,b} - I.dot b ≤ dist a b := by
  rw [dist_eq_norm, ← integral_abs_temp, w_pair_sub, w_pair]
  simp only [temp_zero]
  exact le_trans
    (width_mono (g := fun s => |temp s (a-b)|) (fun _ _ => max_le (le_abs_self _) (abs_nonneg _)))
    (setIntegral_le_integral (integrable_temp _).abs (.of_forall fun _ => abs_nonneg _))

open Classical in
lemma w_split (h : I.hi = J.lo) : (I ⊔ J).w S = I.w S + J.w S := width_split I h

open Classical in
lemma dot_split (h : I.hi = J.lo) : (I ⊔ J).dot a = I.dot a + J.dot a := width_split I h

end Sector
end OAI.NumberTheory.Beal.Cone
