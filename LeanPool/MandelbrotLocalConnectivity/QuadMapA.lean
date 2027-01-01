/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import LeanPool.MandelbrotLocalConnectivity.QuadMap
public import Aesop
public import LeanPool.MandelbrotLocalConnectivity.Funnel

/-! # The elliptic integral `F` on the closed strip (see `MLC/QuadMap.lean`) -/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real

noncomputable section
namespace MLC.QuadMap
open MLC.Funnel

variable {c : ℝ} {z : ℂ}

/-! ## 2. The integral -/

/-- `∫₀^z G`, along the segment -/
def F (c : ℝ) (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, z * G c (t * z)

lemma Dd_open : IsOpen Dd :=
  (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_im continuous_const)
lemma Dd_convex : Convex ℝ Dd := (convex_Ioo (-π) π).linear_preimage imLm
lemma Cl_closed : IsClosed Cl :=
  (isClosed_le continuous_const continuous_im).inter
    (isClosed_le continuous_im continuous_const)
lemma S_sub_Dd : S π ⊆ Dd := fun _ hz => ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩
lemma S_sub_Cl : S π ⊆ Cl := fun _ hz => ⟨hz.1.le, hz.2.le⟩

lemma seg_Dd (hz : -π ≤ z.im ∧ z.im ≤ π) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : (t * z : ℂ) ∈ Dd := by
  have h : ((t : ℂ) * z).im = t * z.im := by simp
  have hp := Real.pi_pos
  constructor <;> rw [h] <;> nlinarith [ht.1, ht.2, hz.1, hz.2]

/-- `F` is a primitive of `G` in the open symmetric strip -/
lemma F_deriv (hz : z ∈ Dd) : HasDerivAt (F c) (G c z) z :=
  by
  obtain ⟨Φ, hΦ'⟩ := Dd_convex.exists_forall_hasDerivWithinAt (G_diff (c := c))
  have hΦ : ∀ w ∈ Dd, HasDerivAt Φ (G c w) w := fun w hw =>
    (hΦ' w hw).hasDerivAt (Dd_open.mem_nhds hw)
  have h1 : ∀ w ∈ Dd, F c w = Φ w - Φ 0 := fun w hw =>
    by
    have hm : ∀ t ∈ uIcc (0 : ℝ) 1, (t * w : ℂ) ∈ Dd := fun t ht =>
      by
      rw [uIcc_of_le zero_le_one] at ht
      rcases ht.2.eq_or_lt with h | h
      · rw [h]; simpa using hw
      · exact seg_Dd ⟨hw.1.le, hw.2.le⟩ ⟨ht.1, h⟩
    have h2 :
      ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => Φ (t * w)) (w * G c (t * w)) t :=
      fun t ht =>
      by
      have h3 :=
        (hΦ _ (hm t ht)).comp (t : ℂ)
          (by simpa using (hasDerivAt_id (t : ℂ)).mul_const w :
            HasDerivAt (fun s : ℂ => s * w) w (t : ℂ))
      simpa [mul_comm] using h3.comp_ofReal
    have h4 : ContinuousOn (fun t : ℝ => w * G c (t * w)) (uIcc 0 1) :=
      continuousOn_const.mul (G_diff.continuousOn.comp (by fun_prop) hm)
    rw [F, intervalIntegral.integral_eq_sub_of_hasDerivAt h2 h4.intervalIntegrable]
    simp
  exact
    ((hΦ z hz).sub_const (Φ 0)).congr_of_eventuallyEq
      (by filter_upwards [Dd_open.mem_nhds hz] with w hw using h1 w hw)

/-- `F` is continuous on the closed strip -/
lemma F_cont (hc : 0 < c) : ContinuousOn (F c) Cl :=
  by
  intro z₀ hz₀
  set s := Real.sinh (c / 2) with hs
  have hs0 : 0 < s := Real.sinh_pos_iff.2 (by linarith)
  let b : ℝ → ℝ := fun t =>
    (‖z₀‖ + 1) * (1 / 2 * (s ^ (-(1 / 2) : ℝ) * (1 - t) ^ (-(1 / 2) : ℝ)))
  have hb : IntervalIntegrable b volume 0 1 :=
    by
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 := (h1.comp_sub_left 1).symm
    simp only [sub_zero, sub_self] at h2
    exact ((h2.const_mul _).const_mul _).const_mul _
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 :=
    by
    have : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with t ht h
    rw [uIoc_of_le zero_le_one] at h
    exact ⟨h.1.le, lt_of_le_of_ne h.2 ht⟩
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := b) ?_ ?_ hb ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine
      ContinuousOn.aestronglyMeasurable
        (continuousOn_const.mul (G_diff.continuousOn.comp (by fun_prop) fun t ht => ?_))
        measurableSet_Ioo
    exact seg_Dd ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩ ⟨ht.1.le, ht.2⟩
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z₀ one_pos)] with z hz hz1
    filter_upwards [hae] with t ht htt
    have h1 := G_seg hc hz (ht htt)
    have h2 : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := norm_sub_norm_le z z₀; rw [mem_ball_iff_norm] at hz1; linarith
    rw [Real.mul_rpow hs0.le (by linarith [(ht htt).2])] at h1
    rw [norm_mul]
    exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
  · filter_upwards [hae] with t ht htt
    have h1 : (t * z₀ : ℂ) ∈ Dd := seg_Dd ⟨by linarith [hz₀.1, Real.pi_pos], hz₀.2⟩ (ht htt)
    have h2 : ContinuousAt (fun z : ℂ => G c (t * z)) z₀ :=
      ContinuousAt.comp (f := fun z : ℂ => (t : ℂ) * z)
        ((G_diff.differentiableAt (Dd_open.mem_nhds h1)).continuousAt) (by fun_prop)
    exact (continuousAt_id.mul h2).continuousWithinAt

/-- the symmetry `F(-zBar) = -conj F(z)` -/
lemma F_rf (hz : -π ≤ z.im ∧ z.im ≤ π) : F c (rf z) = rf (F c z) :=
  by
  have h1 :
    ∀ t ∈ uIcc (0 : ℝ) 1, rf z * G c (t * rf z) = -(starRingEnd ℂ) (z * G c (t * z)) :=
    fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    have h2 : (t : ℂ) * rf z = rf (t * z) := by simp [rf]
    have h3 : ((t : ℂ) * z).im = t * z.im := by simp
    have hp := Real.pi_pos
    rw [h2,
      G_rf ⟨by rw [h3]; nlinarith [ht.1, ht.2, hz.1, hz.2], by
        rw [h3]
        nlinarith [ht.1, ht.2, hz.1, hz.2]⟩,
      map_mul, rf];
    ring
  rw [F, F, intervalIntegral.integral_congr h1, intervalIntegral.integral_neg, rf]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_conj]

/-! ## 3. Monotonicity inside -/

lemma hline (c : ℝ) {x y : ℝ} (h : (x + y * I : ℂ) ∈ Dd) :
    HasDerivAt (fun x : ℝ => F c (x + y * I)) (G c (x + y * I)) x :=
  by
  have h1 :=
    (F_deriv (c := c) h).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const (y * I : ℂ))
  simpa using h1.comp_ofReal

lemma vline (c : ℝ) {x y : ℝ} (h : (x + y * I : ℂ) ∈ Dd) :
    HasDerivAt (fun y : ℝ => F c (x + y * I)) (I * G c (x + y * I)) y :=
  by
  have h1 :=
    (F_deriv (c := c) h).comp (y : ℂ)
      (((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ))
  simpa [mul_comm] using h1.comp_ofReal

lemma hasDeriv_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).re) f'.re x := by exact reCLM.hasFDerivAt.comp_hasDerivAt x h
lemma hasDeriv_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).im) f'.im x := by exact imCLM.hasFDerivAt.comp_hasDerivAt x h

lemma pt (x y : ℝ) : (x + y * I : ℂ).re = x ∧ (x + y * I : ℂ).im = y := by simp

lemma pt_Dd {x y : ℝ} (h : -π < y ∧ y < π) : (x + y * I : ℂ) ∈ Dd := by
  unfold Dd; rw [mem_ofPred_eq, (pt x y).2]; exact h
lemma pt_Cl {x y : ℝ} (h : 0 ≤ y ∧ y ≤ π) : (x + y * I : ℂ) ∈ Cl := by
  unfold Cl; rw [mem_ofPred_eq, (pt x y).2]; exact h

/-- `Re F` grows on horizontal lines -/
lemma re_mono (c : ℝ) {y : ℝ} (h : -π < y ∧ y < π) :
    StrictMono fun x : ℝ => (F c (x + y * I)).re :=
  strictMono_of_hasDerivAt_pos (fun _ => hasDeriv_re (hline c (pt_Dd h))) fun _ =>
    G_re_pos (pt_Dd h)

/-- `Im F` grows on vertical lines, up to the boundary -/
lemma im_mono (hc : 0 < c) (x : ℝ) :
    StrictMonoOn (fun y : ℝ => (F c (x + y * I)).im) (Icc 0 π) :=
  by
  refine
    strictMonoOn_of_deriv_pos (convex_Icc 0 π)
      (continuous_im.comp_continuousOn
        ((F_cont hc).comp (by fun_prop) fun y hy => pt_Cl hy))
      fun y hy => ?_
  rw [interior_Icc] at hy
  have h : (x + y * I : ℂ) ∈ Dd := pt_Dd ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
  rw [(hasDeriv_im (vline c h)).deriv]
  simpa using G_re_pos (c := c) h

/-- `F` is injective in the strip -/
lemma F_inj (c : ℝ) : InjOn (F c) Dd :=
  by
  intro a ha b hb hab
  by_contra hne
  have hd : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Dd := fun t ht => by
    have := Dd_convex.add_smul_sub_mem ha hb ht; simpa using this
  have h1 :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => ((starRingEnd ℂ) (b - a) * F c (a + t * (b - a))).re)
        (Complex.normSq (b - a) * (G c (a + t * (b - a))).re) t :=
    fun t ht =>
    by
    have h2 :=
      (F_deriv (c := c) (hm t ht)).comp (t : ℂ)
        (((hasDerivAt_id (t : ℂ)).mul_const (b - a)).const_add a)
    have h3 :
      HasDerivAt (fun t : ℝ => ((starRingEnd ℂ) (b - a) * F c (a + t * (b - a))).re)
        ((starRingEnd ℂ) (b - a) * (G c (a + t * (b - a)) * (1 * (b - a)))).re t :=
      hasDeriv_re ((h2.comp_ofReal).const_mul ((starRingEnd ℂ) (b - a)))
    refine h3.congr_deriv ?_
    rw [one_mul, mul_comm (G c _), ← mul_assoc, mul_comm ((starRingEnd ℂ) (b - a)),
      mul_conj, re_ofReal_mul]
  have h4 :=
    strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
      (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(h1 t (Ioo_subset_Icc_self ht)).deriv]
        exact mul_pos (normSq_pos.2 hd) (G_re_pos (hm t (Ioo_subset_Icc_self ht))))
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  simp only [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul, add_sub_cancel,
    hab] at h4
  exact lt_irrefl _ h4

end MLC.QuadMap
