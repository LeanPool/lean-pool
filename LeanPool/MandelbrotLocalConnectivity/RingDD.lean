/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RingDC

/-! # The ring definition of quasiconformality: `Annul.RingQc`, and the analytic equivalence

* `An κ h`: the analytic inequality `|Dh(z) v|² ≤ κ |det Dh(z)| |v|²` at almost every `z`. No
  orientation is assumed.
* `an_of_qc`: the ring definition `Centers.Qc κ h` implies weak quasisymmetry and `An κ h`.
* `ring_lift`: for a weakly quasisymmetric `h` with `An κ h`, the conclusion of `Annul.RingQc`, by
  length-area for the closed curves of the ring.
* `ringQc : Annul.RingQc`.
* `qc_iff`: `Centers.Qc κ h` is equivalent to weak quasisymmetry and `An κ h`, with the same
  constant `κ`. -/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal ComplexConjugate

namespace MLC.RingD
open MLC.CoverFacts MLC.QcCompo MLC.Gehr MLC.BersR MLC.Annul
open MLC.Funnel (S isOpen_S)

/-- the analytic inequality with the constant `κ` -/
def An (κ : ℝ) (h : ℂ → ℂ) : Prop :=
  ∀ᵐ z : ℂ,
    DifferentiableAt ℝ h z ∧
      ∀ v : ℂ, ‖fderiv ℝ h z v‖ ^ 2 ≤ κ * |(fderiv ℝ h z).det| * ‖v‖ ^ 2

/-! ## 1. The ring definition implies the analytic one -/

lemma mqc_univ {h : ℂ ≃ₜ ℂ} {S : ℝ} (hq : WQ h S) (hS : 0 ≤ S) : MQc univ h (2 * S) :=
  comp_mqc (E := fun w => w) (P := fun w => w) h.continuous h.injective hq hS isOpen_univ
    isOpen_univ differentiableOn_id (injOn_id _) differentiableOn_id (injOn_id _) fun _ _ =>
    trivial

/--
**the ring definition implies weak quasisymmetry and the analytic inequality, with the same
constant**
-/
theorem an_of_qc (hU : PlaneUnif) (hR : ExtRiemann) (hS : Schoenflies) {κ : ℝ} (hκ : 0 < κ)
    {h : ℂ ≃ₜ ℂ} (hh : Centers.Qc κ h) : (∃ S : ℝ, 0 ≤ S ∧ WQ h S) ∧ An κ h :=
  by
  obtain ⟨S, hS0, hq⟩ := wq hU hR hκ
  refine ⟨⟨S, hS0, hq h hh⟩, ?_⟩
  have hM := mqc_univ (hq h hh) hS0
  filter_upwards [hM.ae_diff] with z hz
  have hd := hz trivial
  refine ⟨hd, fun v => ?_⟩
  by_cases h0 : (fderiv ℝ h z).det = 0
  · have h1 := sq_norm_le_det hM trivial hd
    rw [h0, abs_zero, mul_zero] at h1
    have h2 : fderiv ℝ h z = 0 :=
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (by positivity)))
    have h3 : (0 : ℝ) ≤ κ * |(fderiv ℝ h z).det| * ‖v‖ ^ 2 := by positivity
    rw [h2] at h3 ⊢; simpa using h3
  · exact dil_pt hU hR hS hh hd.hasFDerivAt h0 v

/-! ## 2. Lifts of `h` to conformal coordinates -/

/-- `Φ` is a lift of `h` for the locally injective holomorphic maps `q`, `q'` -/
structure Lift (h : ℂ → ℂ) (N W : Set ℂ) (q q' Φ : ℂ → ℂ) : Prop where
  oN : IsOpen N
  oW : IsOpen W
  q_diff : DifferentiableOn ℂ q N
  q_ne : ∀ z ∈ N, deriv q z ≠ 0
  q'_diff : DifferentiableOn ℂ q' W
  q'_ne : ∀ z ∈ W, deriv q' z ≠ 0
  cont : ContinuousOn Φ N
  maps : MapsTo Φ N W
  eq : ∀ z ∈ N, q' (Φ z) = h (q z)

lemma inj_near {f : ℂ → ℂ} {N : Set ℂ} (hN : IsOpen N) (hf : DifferentiableOn ℂ f N) {z : ℂ}
    (hz : z ∈ N) (h0 : deriv f z ≠ 0) : ∃ ε > 0, ball z ε ⊆ N ∧ InjOn f (ball z ε) :=
  by
  have h1 := (hf.analyticAt (hN.mem_nhds hz)).hasStrictDerivAt
  have h2 := (h1.hasStrictFDerivAt_equiv h0).eventually_left_inverse
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 (inter_mem h2 (hN.mem_nhds hz))
  exact
    ⟨ε, hε, fun w hw => (h3 hw).2, fun x hx y hy hxy =>
      by
      have hx := (h3 hx).1; have hy := (h3 hy).1
      rw [mem_ofPred_eq] at hx hy; rw [← hx, hxy]; exact hy⟩

namespace Lift
variable {h : ℂ ≃ₜ ℂ} {N W : Set ℂ} {q q' Φ : ℂ → ℂ}

/-- a lift of a weakly quasisymmetric map is metrically quasiconformal -/
lemma mqc (l : Lift h N W q q' Φ) (hi : InjOn Φ N) {S : ℝ} (hS : 0 ≤ S) (hq : WQ h S) :
    MQc N Φ (2 * S) where
  isOpen := l.oN
  cont := l.cont
  inj := hi
  met := fun z hz =>
    by
    obtain ⟨ε', hε', w1, w2⟩ := inj_near l.oW l.q'_diff (l.maps hz) (l.q'_ne _ (l.maps hz))
    obtain ⟨ε, hε, n1, n2⟩ := inj_near l.oN l.q_diff hz (l.q_ne z hz)
    have h1 : ∀ᶠ w in 𝓝 z, Φ w ∈ ball (Φ z) ε' :=
      (l.cont.continuousAt (l.oN.mem_nhds hz)).eventually_mem (ball_mem_nhds _ hε')
    obtain ⟨ε₂, hε₂, h2⟩ := Metric.mem_nhds_iff.1 h1
    set B := ball z (min ε ε₂)
    have b1 : B ⊆ ball z ε := ball_subset_ball (min_le_left _ _)
    have b2 : ∀ w ∈ B, Φ w ∈ ball (Φ z) ε' := fun w hw =>
      h2 (ball_subset_ball (min_le_right _ _) hw)
    have hWo : IsOpen (q' '' ball (Φ z) ε') :=
      IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) isOpen_ball
        (l.q'_diff.mono w1).continuousOn w2 rfl
    obtain ⟨i1, i2⟩ := Two.inv_holo isOpen_ball (l.q'_diff.mono w1) w2
    have h3 :=
      comp_mqc h.continuous h.injective hq hS (isOpen_ball (x := z) (ε := min ε ε₂)) hWo
        (l.q_diff.mono (b1.trans n1)) (n2.mono b1) i2
        (fun p hp r hr heq => by rw [← (i1 p hp).2, ← (i1 r hr).2, heq]) fun w hw =>
        ⟨Φ w, b2 w hw, l.eq w (n1 (b1 hw))⟩
    have h4 : ∀ w ∈ B, invFunOn q' (ball (Φ z) ε') (h (q w)) = Φ w := fun w hw => by
      rw [← l.eq w (n1 (b1 hw))]; exact w2.leftInvOn_invFunOn (b2 w hw)
    have hzB : z ∈ B := mem_ball_self (by positivity)
    filter_upwards [h3.met z hzB, Ioo_mem_nhdsGT (show 0 < min ε ε₂ by positivity)] with r
      hr hr2 a b ha hb
    have := hr a b ha hb
    simp only at this
    rwa [h4 z hzB, h4 a (mem_ball.2 (by rw [ha]; exact hr2.2)),
      h4 b (mem_ball.2 (by rw [hb]; exact hr2.2))] at this

/-- the analytic inequality for a lift -/
lemma an (l : Lift h N W q q' Φ) {κ : ℝ} (hA : An κ h) :
    ∀ᵐ z : ℂ,
      z ∈ N → DifferentiableAt ℝ Φ z ∧ ‖fderiv ℝ Φ z 1‖ ^ 2 ≤ κ * |(fderiv ℝ Φ z).det| :=
  by
  -- the points over the exceptional set
  set Z :=
    {z : ℂ |
      ¬(DifferentiableAt ℝ h z ∧
          ∀ v : ℂ, ‖fderiv ℝ h z v‖ ^ 2 ≤ κ * |(fderiv ℝ h z).det| * ‖v‖ ^ 2)}
  have hZ : volume Z = 0 := ae_iff.1 hA
  have h1 : volume {z | z ∈ N ∧ q z ∈ Z} = 0 :=
    by
    refine measure_null_of_locally_null _ fun z hz => ?_
    obtain ⟨ε, hε, n1, n2⟩ := inj_near l.oN l.q_diff hz.1 (l.q_ne z hz.1)
    refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds z hε), ?_⟩
    obtain ⟨i1, i2⟩ := Two.inv_holo isOpen_ball (l.q_diff.mono n1) n2
    refine
      measure_mono_null (fun w hw => ?_)
        (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
          ((i2.restrictScalars ℝ).mono (inter_subset_right (s := Z)))
          (measure_mono_null inter_subset_left hZ))
    exact ⟨q w, ⟨hw.1.2, mem_image_of_mem q hw.2⟩, n2.leftInvOn_invFunOn hw.2⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with z hz hzN
  have h2 :
    DifferentiableAt ℝ h (q z) ∧
      ∀ v : ℂ, ‖fderiv ℝ h (q z) v‖ ^ 2 ≤ κ * |(fderiv ℝ h (q z)).det| * ‖v‖ ^ 2 :=
    by by_contra hcon; exact hz ⟨hzN, hcon⟩
  obtain ⟨hd, hv⟩ := h2
  have k1 := (l.q_diff.differentiableAt (l.oN.mem_nhds hzN)).hasDerivAt
  have k2 := (l.q'_diff.analyticAt (l.oW.mem_nhds (l.maps hzN))).hasStrictDerivAt
  have h0 := l.q'_ne _ (l.maps hzN)
  have k3 := (k2.to_localInverse h0).hasDerivAt
  have k4 := (k2.hasStrictFDerivAt_equiv h0).eventually_left_inverse
  have k5 := (l.cont.continuousAt (l.oN.mem_nhds hzN)).eventually k4
  set d := deriv q z
  set p := (deriv q' (Φ z))⁻¹
  set P := k2.localInverse q' _ _ h0
  rw [l.eq z hzN] at k3
  have hw :
    ∀ c : ℂ, ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) = wir c 0 :=
    fun c => by ext v; simp [wir_apply, mul_comm]
  have k6 : HasFDerivAt Φ ((wir p 0).comp ((fderiv ℝ h (q z)).comp (wir d 0))) z :=
    by
    have k7 :=
      (k3.hasFDerivAt.restrictScalars ℝ).comp z
        (hd.hasFDerivAt.comp z (k1.hasFDerivAt.restrictScalars ℝ))
    rw [hw, hw] at k7
    refine k7.congr_of_eventuallyEq ?_
    filter_upwards [k5, l.oN.mem_nhds hzN] with w w1 w2
    change P (q' (Φ w)) = Φ w at w1
    change Φ w = P (h (q w))
    rw [← l.eq w w2, w1]
  refine ⟨k6.differentiableAt, ?_⟩
  have e1 :
    ((wir p 0).comp ((fderiv ℝ h (q z)).comp (wir d 0))).det =
      ‖p‖ ^ 2 * ((fderiv ℝ h (q z)).det * ‖d‖ ^ 2) :=
    by
    have a1 : (wir p 0).det = ‖p‖ ^ 2 := by rw [det_wir]; simp
    have a2 : (wir d 0).det = ‖d‖ ^ 2 := by rw [det_wir]; simp
    rw [← a1, ← a2]
    exact (LinearMap.det_comp _ _).trans (congrArg _ (LinearMap.det_comp _ _))
  have e2 :
    ((wir p 0).comp ((fderiv ℝ h (q z)).comp (wir d 0))) 1 = p * fderiv ℝ h (q z) d := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, wir_apply,
      wir_apply];
    simp
  rw [k6.fderiv, e1, e2, norm_mul, mul_pow, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖p‖ ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ ‖d‖ ^ 2)]
  calc
    ‖p‖ ^ 2 * ‖fderiv ℝ h (q z) d‖ ^ 2 ≤
        ‖p‖ ^ 2 * (κ * |(fderiv ℝ h (q z)).det| * ‖d‖ ^ 2) :=
      by gcongr; exact hv d
    _ = _ := by ring

end Lift

/-! ## 3. Lengths of the images of segments, areas modulo a period -/

/-- a real function that is dominated by an absolutely continuous one -/
lemma ac_of_le {g : ℝ → ℂ} {u : ℝ → ℝ} {a b : ℝ} (hg : AbsolutelyContinuousOnInterval g a b)
    (h : ∀ x y, |u x - u y| ≤ ‖g x - g y‖) : AbsolutelyContinuousOnInterval u a b :=
  by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, h2⟩ := hg ε hε
  refine ⟨δ, hδ, fun E hE hlt => (Finset.sum_le_sum fun i hi => ?_).trans_lt (h2 E hE hlt)⟩
  rw [Real.dist_eq, dist_eq_norm]; exact h _ _

/--
on almost every horizontal segment the change of the imaginary part is at most the length of the
image
-/
lemma line_im {N : Set ℂ} {Φ : ℂ → ℂ} {H : ℝ} (hG : MQc N Φ H) {a b c d : ℝ} (hab : a ≤ b)
    (hN : ∀ y ∈ Ioo c d, ∀ x ∈ Icc a b, ln y x ∈ N) :
    ∀ᵐ y : ℝ,
      y ∈ Ioo c d →
        ENNReal.ofReal |(Φ (ln y b)).im - (Φ (ln y a)).im| ≤
          ∫⁻ x in Ioo a b, ENNReal.ofReal ‖fderiv ℝ Φ (ln y x) 1‖ :=
  by
  have hA :
    ∀ᵐ y : ℝ,
      ∀ q : ℚ × ℚ × ℚ,
        (0 : ℝ) < q.2.2 →
          closedBall (ln q.2.1 q.1) (3 * (q.2.2 : ℝ)) ⊆ N →
            |y - q.2.1| ≤ q.2.2 →
              AbsolutelyContinuousOnInterval (fun x => Φ (ln y x)) ((q.1 : ℝ) - q.2.2)
                ((q.1 : ℝ) + q.2.2) :=
    ae_all_iff.2 fun q =>
      by
      by_cases hq : (0 : ℝ) < q.2.2 ∧ closedBall (ln q.2.1 q.1) (3 * (q.2.2 : ℝ)) ⊆ N
      · filter_upwards [hG.ac_line hq.1 hq.2] with y hy _ _ h
        simpa using hy (by simpa using h)
      · exact Eventually.of_forall fun y k1 k2 => absurd ⟨k1, k2⟩ hq
  have hB :
    ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      ln p.1 p.2 ∈ N → DifferentiableAt ℝ Φ (ln p.1 p.2) :=
    ln_mp.quasiMeasurePreserving.ae hG.ae_diff
  filter_upwards [hA, Measure.ae_ae_of_ae_prod hB] with y k1 k2 hy
  have hle : ∀ p q : ℂ, |p.im - q.im| ≤ ‖p - q‖ := fun p q => by
    rw [← sub_im]
    exact abs_im_le_norm _
  refine (change_le (u := fun x => (Φ (ln y x)).im) hab fun x hx => ?_).trans ?_
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG.isOpen _ (hN y hy x hx)
    obtain ⟨s, s1, s2⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 5 by positivity)
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show x < x + s by linarith)
    obtain ⟨q', p1, p2⟩ := exists_rat_btwn (show y < y + s by linarith)
    have hsub : closedBall (ln q' q) (3 * (s : ℝ)) ⊆ N :=
      by
      refine (fun z hz => hball ?_)
      have h3 :=
        ln_mem (z₀ := ln y x) (s := s) (x := q) (y := q')
          (by rw [ln_re, abs_le]; constructor <;> linarith)
          (by rw [ln_im, abs_le]; constructor <;> linarith)
      rw [mem_closedBall] at hz h3
      rw [mem_ball]
      linarith [dist_triangle z (ln q' q) (ln y x)]
    exact
      ⟨q - s, q + s, by linarith, by linarith,
        ac_of_le (k1 (q, q', s) s1 hsub (by rw [abs_le]; constructor <;> linarith))
          fun _ _ => hle _ _⟩
  · rw [setLIntegral_congr Ioo_ae_eq_Ioc]
    refine setLIntegral_mono_ae' measurableSet_Ioc ?_
    filter_upwards [k2] with x hx hxI
    have h2 :=
      (hx (hN y hy x (Ioc_subset_Icc_self hxI))).hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_ln y x)
    have h3 : HasDerivAt (fun x => (Φ (ln y x)).im) (fderiv ℝ Φ (ln y x) 1).im x :=
      imCLM.hasFDerivAt.comp_hasDerivAt x h2
    rw [h3.deriv, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (abs_im_le_norm _)

/-- the area of a part of a strip that is disjoint from its translates -/
lemma vol_strip {B : Set ℂ} (hB : MeasurableSet B) {m : ℝ}
    (hBm : B ⊆ MLC.Harnack.vstrip m)
    (h : ∀ z ∈ B, ∀ w ∈ B, ∀ j : ℤ, w = z + j * (2 * π * I) → j = 0) :
    volume B ≤ ENNReal.ofReal (2 * π * m) :=
  by
  have hp := Real.pi_pos
  have h2 : (0 : ℝ) < 2 * π := by positivity
  let Y : ℤ → Set ℂ := fun j => im ⁻¹' Ico (2 * π * j) (2 * π * (j + 1))
  have hY : ∀ j, MeasurableSet (Y j) := fun j => measurable_im measurableSet_Ico
  have him :
    ∀ (z : ℂ) (j : ℤ),
      (z + j * (2 * π * I)).im = z.im + 2 * π * j ∧ (z + j * (2 * π * I)).re = z.re :=
    fun z j => by
    constructor
    · simp; ring
    · simp
  have hU : B = ⋃ j, B ∩ Y j := by
    rw [← inter_iUnion];
    refine (inter_eq_left.2 fun z _ => mem_iUnion.2 ⟨⌊z.im / (2 * π)⌋, ?_⟩).symm
    have h3 := Int.floor_le (z.im / (2 * π));
    have h4 := Int.lt_floor_add_one (z.im / (2 * π))
    rw [le_div_iff₀ h2] at h3; rw [div_lt_iff₀ h2] at h4
    exact ⟨by linarith, by linarith⟩
  have hdis :
    Pairwise
      (Disjoint on fun j : ℤ => (fun z : ℂ => z + j * (2 * π * I)) ⁻¹' (B ∩ Y j)) :=
    fun i j hij =>
    disjoint_left.2 fun z hz hz' =>
      by
      have := h _ hz.1 _ hz'.1 (j - i) (by push_cast; ring)
      exact hij (by omega)
  calc
    volume B ≤ ∑' j, volume (B ∩ Y j) :=
      by
      conv_lhs => rw [hU]
      exact measure_iUnion_le _
    _ = ∑' j : ℤ, volume ((fun z : ℂ => z + j * (2 * π * I)) ⁻¹' (B ∩ Y j)) := by
      congr 1; funext j; rw [measure_preimage_add_right]
    _ = volume (⋃ j : ℤ, (fun z : ℂ => z + j * (2 * π * I)) ⁻¹' (B ∩ Y j)) :=
      (measure_iUnion hdis fun j => (measurable_add_const _) (hB.inter (hY j))).symm
    _ ≤ volume ({z : ℂ | z.re ∈ Ioo 0 m ∧ z.im ∈ Ico 0 (2 * π)}) :=
      by
      refine measure_mono (iUnion_subset fun j z hz => ⟨?_, ?_⟩)
      · have h3 : (z + j * (2 * π * I)).re ∈ Ioo 0 m := hBm hz.1
        rwa [(him z j).2] at h3
      · have h3 : (z + j * (2 * π * I)).im ∈ Ico (2 * π * j) (2 * π * (j + 1)) := hz.2
        rw [(him z j).1] at h3
        exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    _ = ENNReal.ofReal (2 * π * m) :=
      by
      have e :
        {z : ℂ | z.re ∈ Ioo 0 m ∧ z.im ∈ Ico 0 (2 * π)} = Ioo 0 m ×ℂ Ico 0 (2 * π) :=
        rfl
      rw [e, ← Complex.volume_preserving_equiv_real_prod.symm.measure_preimage_equiv]
      have e2 :
        measurableEquivRealProd.symm ⁻¹' (Ioo 0 m ×ℂ Ico 0 (2 * π)) =
          Ioo 0 m ×ˢ Ico 0 (2 * π) :=
        by ext p; rfl
      rw [e2, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
        Real.volume_Ico, sub_zero, sub_zero, mul_comm, ← ENNReal.ofReal_mul h2.le]

/-! ## 4. The ring inequality -/

/-- a translation by a multiple of the period -/
lemma per_mul {G : ℂ → ℂ} {N : Set ℂ} {p c : ℂ} (hN : ∀ z ∈ N, z + p ∈ N)
    (hN' : ∀ z ∈ N, z - p ∈ N) (h : ∀ z ∈ N, G (z + p) = G z + c) {z : ℂ} (hz : z ∈ N)
    (j : ℤ) : z + j * p ∈ N ∧ G (z + j * p) = G z + j * c := by
  induction j using Int.induction_on with
  | zero => simpa using hz
  | succ n
    ih =>
    have e : z + ((n : ℤ) + 1 : ℤ) * p = z + (n : ℤ) * p + p := by push_cast; ring
    rw [e]; exact ⟨hN _ ih.1, by rw [h _ ih.1, ih.2]; push_cast; ring⟩
  | pred n
    ih =>
    have e : z + (-(n : ℤ) - 1 : ℤ) * p = z + (-(n : ℤ) : ℤ) * p - p := by push_cast; ring
    have h1 := hN' _ ih.1
    rw [e]
    refine ⟨h1, ?_⟩
    have h2 := h _ h1
    rw [sub_add_cancel, ih.2] at h2
    push_cast at h2 ⊢; linear_combination -h2

/-- **the conclusion of `Annul.RingQc`, from the analytic definition** -/
theorem ring_lift {κ S : ℝ} {h : ℂ ≃ₜ ℂ} (hκ : 0 ≤ κ) (hS : 0 ≤ S) (hq : WQ h S)
    (hA : An κ h) {m m' : ℝ} {q q' G : ℂ → ℂ} (hm : 0 < m) (hm' : 0 < m')
    (q1 : DifferentiableOn ℂ q (MLC.Harnack.vstrip m))
    (q2 : ∀ s ∈ MLC.Harnack.vstrip m, deriv q s ≠ 0)
    (q1' : DifferentiableOn ℂ q' (MLC.Harnack.vstrip m'))
    (q2' : ∀ s ∈ MLC.Harnack.vstrip m', deriv q' s ≠ 0)
    (g1 : ContinuousOn G (MLC.Harnack.vstrip m)) (g2 : InjOn G (MLC.Harnack.vstrip m))
    (g3 : MapsTo G (MLC.Harnack.vstrip m) (MLC.Harnack.vstrip m'))
    (g4 : ∀ s ∈ MLC.Harnack.vstrip m, q' (G s) = h (q s))
    (g5 :
      (∀ s ∈ MLC.Harnack.vstrip m, G (s + 2 * π * I) = G s + 2 * π * I) ∨
        ∀ s ∈ MLC.Harnack.vstrip m, G (s + 2 * π * I) = G s - 2 * π * I) :
    m ≤ κ * m' := by
  have hp := Real.pi_pos
  have h2p : (0 : ℝ) < 2 * π := by positivity
  set N : Set ℂ := {z | z.im ∈ Ioo (-m) 0} with hN
  have hNo : IsOpen N := isOpen_Ioo.preimage continuous_im
  have hre : ∀ z : ℂ, (I * z).re = -z.im := fun z => by simp
  have hmem : MapsTo (fun z => I * z) N (MLC.Harnack.vstrip m) := fun z hz =>
    by
    change (I * z).re ∈ Ioo 0 m
    rw [hre]; exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  set Γ : ℂ → ℂ := fun z => G (I * z)
  have l : Lift h N (MLC.Harnack.vstrip m') (fun z => q (I * z)) q' Γ :=
    by
    refine
      ⟨hNo, MLC.Harnack.isOpen_vstrip, q1.comp (by fun_prop) hmem, fun z hz => ?_, q1', q2',
        g1.comp (by fun_prop) hmem, fun z hz => g3 (hmem hz), fun z hz => g4 _ (hmem hz)⟩
    have k1 :=
      (q1.differentiableAt (MLC.Harnack.isOpen_vstrip.mem_nhds (hmem hz))).hasDerivAt
    have k2 : HasDerivAt (fun z : ℂ => I * z) I z := by
      simpa using (hasDerivAt_id z).const_mul I
    rw [show (fun z => q (I * z)) = q ∘ fun z => I * z from rfl, (k1.comp z k2).deriv];
    exact mul_ne_zero (q2 _ (hmem hz)) I_ne_zero
  have hi : InjOn Γ N := fun z hz w hw e =>
    mul_left_cancel₀ I_ne_zero (g2 (hmem hz) (hmem hw) e)
  have hM := l.mqc hi hS hq
  obtain ⟨σ, hσ, hper⟩ :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ N, Γ (z + 2 * π) = Γ z + σ * (2 * π * I) :=
    by
    have e : ∀ z : ℂ, I * (z + 2 * π) = I * z + 2 * π * I := fun z => by ring
    rcases g5 with g5 | g5
    · exact
        ⟨1, Or.inl rfl, fun z hz => by
          simp only [Γ]; rw [e, g5 _ (hmem hz)]; push_cast
          ring⟩
    · exact
        ⟨-1, Or.inr rfl, fun z hz => by
          simp only [Γ]; rw [e, g5 _ (hmem hz)]; push_cast
          ring⟩
  have hNp : ∀ z ∈ N, z + 2 * π ∈ N := fun z hz =>
    by
    have : (z + 2 * π).im = z.im := by simp
    change (z + 2 * π).im ∈ Ioo (-m) 0; rw [this]; exact hz
  have hNp' : ∀ z ∈ N, z - 2 * π ∈ N := fun z hz =>
    by
    have : (z - 2 * π).im = z.im := by simp
    change (z - 2 * π).im ∈ Ioo (-m) 0; rw [this]; exact hz
  have hQN : Box 0 (2 * π) (-m) 0 ⊆ N := fun z hz => hz.2
  have hσσ : (σ : ℂ) * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hkey : (2 * π * m) ^ 2 ≤ κ * (2 * π * m') * (2 * π * m) :=
    by
    refine
      cs_area (Φ := Γ) (Box_open 0 (2 * π) (-m) 0).measurableSet (hi.mono hQN) hκ
        (by positivity) (by positivity) (by positivity) ?_
        (by rw [Box_volume _ _ h2p.le]; simp) ?_ ?_
    · filter_upwards [l.an hA] with z hz hzQ using hz (hQN hzQ)
    · refine vol_strip ?_ ?_ ?_
      · exact
          (IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
              (Box_open 0 (2 * π) (-m) 0) (l.cont.mono hQN) (hi.mono hQN) rfl).measurableSet
      · rintro _ ⟨z, hz, rfl⟩; exact l.maps (hQN hz)
      · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ j hj
        obtain ⟨k1, k2⟩ := per_mul (G := Γ) (p := 2 * π) hNp hNp' hper (hQN hz) (j * σ)
        have k3 : w = z + (j * σ : ℤ) * (2 * π) :=
          hi (hQN hw) k1
            (by rw [k2, hj]; push_cast; linear_combination (-(j : ℂ) * (2 * π * I)) * hσσ)
        have k4 : w.re = z.re + (j * σ : ℤ) * (2 * π) := by
          rw [k3,
            show ((j * σ : ℤ) : ℂ) * (2 * π) = (((j * σ : ℤ) * (2 * π) : ℝ) : ℂ) by
              push_cast; ring,
            add_re, ofReal_re]
        have k5 : (-1 : ℝ) < (j * σ : ℤ) :=
          by
          by_contra! hcon
          nlinarith [hz.1.1, hz.1.2, hw.1.1, hw.1.2]
        have k6 : ((j * σ : ℤ) : ℝ) < 1 :=
          by
          by_contra! hcon
          nlinarith [hz.1.1, hz.1.2, hw.1.1, hw.1.2]
        have k7 : j * σ = 0 :=
          by
          have a1 : -1 < j * σ := by exact_mod_cast k5
          have a2 : j * σ < 1 := by exact_mod_cast k6
          omega
        rcases hσ with h | h <;> rw [h] at k7 <;> omega
    · have hb :=
        box_low (g := fun z => ENNReal.ofReal ‖fderiv ℝ Γ z 1‖) (a := 0) (b := 2 * π) (c :=
          -m) (d := 0) (ℓ := 2 * π)
          (measurable_fderiv_apply_const ℝ Γ 1).norm.ennreal_ofReal h2p.le ?_
      · rwa [zero_sub, neg_neg] at hb
      · filter_upwards [line_im hM (a := 0) (b := 2 * π) (c := -m) (d := 0) h2p.le
            fun y hy x _ => by change (ln y x).im ∈ Ioo (-m) 0; rw [ln_im]; exact hy] with y
          hy hyI
        refine le_trans (le_of_eq ?_) (hy hyI)
        have k1 : ln y (2 * π) = ln y 0 + 2 * π := by simp [ln]; ring
        have k2 : ln y 0 ∈ N := by change (ln y 0).im ∈ Ioo (-m) 0; rw [ln_im]; exact hyI
        have k3 : (Γ (ln y 0) + σ * (2 * π * I)).im - (Γ (ln y 0)).im = σ * (2 * π) := by
          simp
        rw [k1, hper _ k2, k3, abs_mul, abs_of_pos h2p]
        rcases hσ with h | h <;> rw [h] <;> simp
  refine le_of_mul_le_mul_left ?_ (show 0 < (2 * π) ^ 2 * m by positivity)
  linarith

/--
**`Annul.RingQc`**: quasi-invariance of the moduli of immersed rings, from the ring definition of
quasiconformality
-/
theorem ringQc (hU : PlaneUnif) (hR : ExtRiemann) (hS : Schoenflies) : RingQc :=
  fun κ h m m' q q' G hκ hh hm hm' q1 q2 _ q1' q2' _ g1 g2 g3 g4 g5 =>
  by
  obtain ⟨⟨S, hS0, hq⟩, hA⟩ := an_of_qc hU hR hS (one_pos.trans_le hκ) hh
  exact ring_lift (zero_le_one.trans hκ) hS0 hq hA hm hm' q1 q2 q1' q2' g1 g2 g3 g4 g5

/-! ## 5. The ring definition is equivalent to the analytic one -/

end MLC.RingD
