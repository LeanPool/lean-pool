/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import LeanPool.MandelbrotLocalConnectivity.RingDB
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.Beurling.Kernel

/-! # Metrically quasiconformal maps on open sets: large ratios

The metric condition `Gehr.Cond` compares points at equal distance from the center. `large`: it
implies the same for points whose distances have a bounded ratio, with a constant that depends
only on the constant
of the condition and on the ratio. The proof is by length and area: a rectangle from the disk
`B(z, r)` to the outside of `B(z, 2r)` cannot cross many disjoint rings of modulus `log 2`.
Paper proof: `notes-review/Straightening-proof.md`, Section 1. -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal ComplexConjugate

namespace MLC.Str
open MLC.Gehr MLC.BersR MLC.RingD

/-! ## 1. Crossing a ring -/

/-- a curve that crosses the ring `s < |u| < 2 s` has length at least `s` in it -/
lemma cross {u : ℝ → ℂ} {a b s : ℝ} (hab : a ≤ b) (_hs : 0 < s) (hu : AbsolutelyContinuousOnInterval
  u a b) (h1 : ‖u a‖ ≤ s) (h2 : 2 * s ≤ ‖u b‖) :
    ENNReal.ofReal s ≤ ∫⁻ x in Ioo a b ∩ {x | s < ‖u x‖ ∧ ‖u x‖ < 2 * s}, ‖deriv u x‖ₑ := by
  have hc : ContinuousOn u (Icc a b) := by have := hu.continuousOn; rwa [uIcc_of_le hab] at this
  -- the first time at which `|u| ≥ 2 s`
  have k1 : IsCompact (Icc a b ∩ (fun x => ‖u x‖) ⁻¹' Ici (2 * s)) :=
    isCompact_Icc.of_isClosed_subset (hc.norm.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Ici) inter_subset_left
  obtain ⟨q, ⟨hq, hq2⟩, hqm⟩ := k1.exists_isLeast ⟨b, right_mem_Icc.2 hab, h2⟩
  have hcq : ContinuousOn u (Icc a q) := hc.mono (Icc_subset_Icc_right hq.2)
  -- the last time before with `|u| ≤ s`
  have k2 : IsCompact (Icc a q ∩ (fun x => ‖u x‖) ⁻¹' Iic s) := isCompact_Icc.of_isClosed_subset
    (hcq.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨p, ⟨hp, hp2⟩, hpm⟩ := k2.exists_isGreatest ⟨a, left_mem_Icc.2 hq.1, h1⟩
  have hq2' : 2 * s ≤ ‖u q‖ := hq2
  have hp2' : ‖u p‖ ≤ s := hp2
  have hsub : Ioo p q ⊆ Ioo a b ∩ {x | s < ‖u x‖ ∧ ‖u x‖ < 2 * s} := fun x hx => by
    refine ⟨⟨hp.1.trans_lt hx.1, hx.2.trans_le hq.2⟩, ?_, ?_⟩
    · by_contra! hcon
      exact absurd (hpm ⟨⟨hp.1.trans hx.1.le, hx.2.le⟩, hcon⟩) (not_le.2 hx.1)
    · by_contra! hcon
      exact absurd (hqm ⟨⟨hp.1.trans hx.1.le, hx.2.le.trans hq.2⟩, hcon⟩) (not_le.2 hx.2)
  have h3 : AbsolutelyContinuousOnInterval u p q :=
    hu.mono (by rw [uIcc_of_le hp.2, uIcc_of_le hab]; exact Icc_subset_Icc hp.1 hq.2)
  have h4 : s ≤ ‖u q - u p‖ := by linarith [norm_sub_norm_le (u q) (u p)]
  obtain ⟨L, hL1, hL2⟩ := exists_dual_vector'' ℝ (u q - u p)
  have h5 : AbsolutelyContinuousOnInterval (fun x => L (u x)) p q := by
    refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (fun E => ?_)
      (by simpa using Tendsto.const_mul ‖L‖ h3)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => L.lipschitzWith.dist_le_mul _ _
  have h6 : ∫ x in p..q, deriv (fun x => L (u x)) x = ‖u q - u p‖ := by
    rw [h5.integral_deriv_eq_sub, ← map_sub, hL2]; rfl
  calc ENNReal.ofReal s ≤ ENNReal.ofReal ‖u q - u p‖ := ENNReal.ofReal_le_ofReal h4
    _ = ‖∫ x in Ioc p q, deriv (fun x => L (u x)) x‖ₑ := by rw [← intervalIntegral.integral_of_le
      hp.2, h6, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ ∫⁻ x in Ioc p q, ‖deriv (fun x => L (u x)) x‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ x in Ioo p q, ‖deriv (fun x => L (u x)) x‖ₑ := by rw [restrict_Ioo_eq_restrict_Ioc]
    _ ≤ ∫⁻ x in Ioo p q, ‖deriv u x‖ₑ := by
        refine setLIntegral_mono_ae' measurableSet_Ioo ?_
        filter_upwards [h3.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with x hx hxI
        have hd := hx (by rw [uIcc_of_le hp.2]; exact Ioo_subset_Icc_self hxI)
        have hdL : deriv (fun x => L (u x)) x = L (deriv u x) := (L.hasFDerivAt.comp_hasDerivAt x
          hd.hasDerivAt).deriv
        rw [hdL, ← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
          hL1))
    _ ≤ _ := lintegral_mono_set hsub

/-! ## 2. Comparison of circles -/

variable {N : Set ℂ} {ψ : ℂ → ℂ} {H : ℝ}

/-- the metric condition at all small radii bounds the image of the whole disk -/
lemma inside (hc : ContinuousOn ψ N) (hi : InjOn ψ N) {z : ℂ} {δ : ℝ} (hδN : ball z δ ⊆ N)
    (hC : ∀ r ∈ Ioo 0 δ, Cond ψ H z r) (hH : 0 < H) {p b : ℂ} (hb : dist b z < δ)
    (hpb : dist p z ≤ dist b z) : dist (ψ p) (ψ z) ≤ H * dist (ψ b) (ψ z) :=
  by
  rcases eq_or_ne p z with rfl | hpz
  · rw [dist_self]; positivity
  have hp0 := dist_pos.2 hpz
  rcases hpb.lt_or_eq with h1 | h1
  swap
  · exact hC _ ⟨hp0.trans_le hpb, hb⟩ p b h1 rfl
  by_contra! hcon
  have hzN : z ∈ N := hδN (mem_ball_self (hp0.trans (h1.trans hb)))
  have hpN : p ∈ N := hδN (h1.trans hb)
  have h2 : 0 < dist (ψ p) (ψ z) := dist_pos.2 fun e => hpz (hi hpN hzN e)
  have h3 :=
    ball_sub hc hi hp0 (fun x hx => hδN ((mem_closedBall.1 hx).trans_lt (h1.trans hb)))
      (div_pos h2 hH)
      (fun x hx => by rw [div_le_iff₀' hH]; exact hC _ ⟨hp0, h1.trans hb⟩ p x rfl hx)
  have hb' : ψ b ∈ ball (ψ z) (dist (ψ p) (ψ z) / H) := by
    rw [mem_ball, lt_div_iff₀' hH]
    exact hcon
  obtain ⟨x, hx, hxb⟩ := h3 hb'
  have h4 : x = b := hi (hδN ((mem_closedBall.1 hx).trans_lt (h1.trans hb))) (hδN hb) hxb
  rw [h4] at hx
  exact absurd (mem_closedBall.1 hx) (not_le.2 h1)

/--
the part of the rectangle that is mapped into a ring that all its horizontal segments cross is not
small
-/
lemma ring_part (h : MQc N ψ H) (hH : 0 < H) {z : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hB : closedBall z (3 * (2 * r)) ⊆ N) (hin : ∀ p, dist p z ≤ r → dist (ψ p) (ψ z) ≤ s)
    (hout : ∀ p ∈ closedBall z (3 * (2 * r)), 2 * r ≤ dist p z → 2 * s ≤ dist (ψ p) (ψ z)) :
    ENNReal.ofReal (r ^ 2 / (8 * π * H)) ≤
      volume
        (Box z.re (z.re + 2 * r) (z.im - r / 2) (z.im + r / 2) ∩
          {w | s < ‖ψ w - ψ z‖ ∧ ‖ψ w - ψ z‖ < 2 * s}) :=
  by
  set B := Box z.re (z.re + 2 * r) (z.im - r / 2) (z.im + r / 2) with hBd
  set Q := B ∩ {w | s < ‖ψ w - ψ z‖ ∧ ‖ψ w - ψ z‖ < 2 * s} with hQd
  have hBN : B ⊆ closedBall z (3 * (2 * r)) := fun w hw =>
    by
    rw [mem_closedBall, dist_eq_norm]
    have h1 := norm_le_abs_re_add_abs_im (w - z)
    have h2 : |(w - z).re| ≤ 2 * r := by
      rw [sub_re, abs_le]
      constructor <;> linarith [hw.1.1, hw.1.2]
    have h3 : |(w - z).im| ≤ r := by rw [sub_im, abs_le]; constructor <;> linarith [hw.2.1, hw.2.2]
    linarith
  have hQo : IsOpen Q :=
    by
    have h1 : ContinuousOn (fun w => ‖ψ w - ψ z‖) B :=
      ((h.cont.mono (hBN.trans hB)).sub continuousOn_const).norm
    exact h1.isOpen_inter_preimage (Box_open _ _ _ _) (isOpen_Ioo (a := s) (b := 2 * s))
  have hQN : Q ⊆ N := inter_subset_left.trans (hBN.trans hB)
  by_contra! hcon
  have hq : 0 < r ^ 2 / (8 * π * H) := by
    positivity
      -- the lines
  have hac := h.ac_line (z₀ := z) (s := 2 * r) (by positivity) hB
  have hd2 :
    ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      ln p.1 p.2 ∈ N → DifferentiableAt ℝ ψ (ln p.1 p.2) :=
    ln_mp.quasiMeasurePreserving.ae h.ae_diff
  set g : ℂ → ℝ≥0∞ := Q.indicator fun w => ENNReal.ofReal ‖fderiv ℝ ψ w 1‖ with hg
  have hgm : Measurable g :=
    ((measurable_fderiv_apply_const ℝ ψ 1).norm.ennreal_ofReal).indicator hQo.measurableSet
  have hlow : ENNReal.ofReal (s * ((z.im + r / 2) - (z.im - r / 2))) ≤ ∫⁻ w in B, g w :=
    by
    refine box_low hgm hs.le ?_
    filter_upwards [hac, Measure.ae_ae_of_ae_prod hd2] with y k1 k2 hy
    have hyr : |y - z.im| ≤ r := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have hdist : ∀ x : ℝ, dist (ln y x) z ≤ |x - z.re| + |y - z.im| := fun x => by
      rw [dist_eq_norm]; simpa using norm_le_abs_re_add_abs_im (ln y x - z)
    have k3 :=
      cross (u := fun x => ψ (ln y x) - ψ z) (a := z.re) (b := z.re + 2 * r) (s := s)
        (by linarith) hs ?_ ?_ ?_
    · refine k3.trans ?_
      have hms :
        MeasurableSet
          (Ioo z.re (z.re + 2 * r) ∩
            {x | s < ‖ψ (ln y x) - ψ z‖ ∧ ‖ψ (ln y x) - ψ z‖ < 2 * s}) :=
        by
        have :
          Ioo z.re (z.re + 2 * r) ∩
              {x | s < ‖ψ (ln y x) - ψ z‖ ∧ ‖ψ (ln y x) - ψ z‖ < 2 * s} =
            ln y ⁻¹' Q :=
          by
            ext x
            rw [mem_preimage, hQd, Set.mem_inter_iff, Set.mem_inter_iff, hBd, ln_mem_Box]
            simp [hy.1, hy.2]
        rw [this]; exact (hQo.preimage (ln_cont y)).measurableSet
      rw [← lintegral_indicator hms, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono_ae ?_
      filter_upwards [k2] with x hx
      by_cases hxm :
        x ∈
          Ioo z.re (z.re + 2 * r) ∩
            {x | s < ‖ψ (ln y x) - ψ z‖ ∧ ‖ψ (ln y x) - ψ z‖ < 2 * s}
      · have hxQ : ln y x ∈ Q := ⟨ln_mem_Box.2 ⟨hxm.1, hy⟩, hxm.2⟩
        rw [indicator_of_mem hxm, indicator_of_mem hxm.1, hg, indicator_of_mem hxQ,
          ofReal_norm]
        have h2 :=
          ((hx (hQN hxQ)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_ln y x)).sub_const (ψ z)
        exact le_of_eq (congrArg _ h2.deriv)
      · rw [indicator_of_notMem hxm]; exact zero_le
    · have h1 : AbsolutelyContinuousOnInterval (fun x => ψ (ln y x)) z.re (z.re + 2 * r) :=
        (k1 (by linarith)).mono
          (by
            rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
            exact Icc_subset_Icc (by linarith) le_rfl)
      rw [absolutelyContinuousOnInterval_iff] at h1 ⊢
      intro ε hε
      obtain ⟨δ, hδ, h2⟩ := h1 ε hε
      refine ⟨δ, hδ, fun E hE hlt => ?_⟩
      simpa only [dist_sub_right] using h2 E hE hlt
    · rw [← dist_eq_norm];
      refine hin _ ((hdist _).trans (by rw [sub_self, abs_zero, zero_add]; exact hyr))
    · rw [← dist_eq_norm]
      refine hout _ (mem_closedBall.2 ((hdist _).trans ?_)) ?_
      · rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith
      · rw [dist_eq_norm]; refine le_trans ?_ (abs_re_le_norm _)
        rw [sub_re, ln_re, add_sub_cancel_left]; exact le_abs_self _
  have hlow' : ENNReal.ofReal (s * r) ≤ ∫⁻ w in Q, ENNReal.ofReal ‖fderiv ℝ ψ w 1‖ :=
    by
    rw [show (z.im + r / 2) - (z.im - r / 2) = r by ring, hg,
      lintegral_indicator hQo.measurableSet, Measure.restrict_restrict hQo.measurableSet,
      inter_eq_left.2 inter_subset_left] at hlow
    exact hlow
  have key :=
    cs_area (Φ := ψ) (κ := H) (A := π * (2 * s) ^ 2) hQo.measurableSet (h.inj.mono hQN)
      hH.le (by positivity) hq (by positivity) ?_ hcon.le ?_ hlow'
  · have e : H * (π * (2 * s) ^ 2) * (r ^ 2 / (8 * π * H)) = (s * r) ^ 2 / 2 := by
      field_simp; ring
    rw [e] at key
    have : 0 < (s * r) ^ 2 := by positivity
    linarith
  · filter_upwards [h.ae_diff] with w hw hwQ
    refine ⟨hw (hQN hwQ), le_trans ?_ (sq_norm_le_det h (hQN hwQ) (hw (hQN hwQ)))⟩
    gcongr; simpa using (fderiv ℝ ψ w).le_opNorm 1
  · refine (measure_mono (t := ball (ψ z) (2 * s)) ?_).trans (le_of_eq ?_)
    · rintro _ ⟨w, hw, rfl⟩
      rw [mem_ball, dist_eq_norm]; exact hw.2.2
    · rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le,
        ENNReal.ofReal_pow (by positivity), mul_comm,
        ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le];
      rfl

/-- **the ratio `2`** -/
theorem large_two (H : ℝ) : ∃ S : ℝ, 0 ≤ S ∧ ∀ (N : Set ℂ) (ψ : ℂ → ℂ), MQc N ψ H → ∀ z ∈ N, ∀ᶠ r
    in 𝓝[>] (0 : ℝ), ∀ a b, dist a z ≤ 2 * r → dist b z = r → dist (ψ a) (ψ z) ≤ S * dist (ψ b) (ψ
    z) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (16 * π * H)
  refine ⟨|H| * (2 ^ k * |H|), by positivity, fun N ψ h z hz => ?_⟩
  obtain ⟨δ₁, hδ₁, hb⟩ := Metric.isOpen_iff.1 h.isOpen z hz
  obtain ⟨δ₂, hδ₂, hC⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h.met z hz)
  set δ := min δ₁ δ₂ with hδd
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδN : ball z δ ⊆ N := (ball_subset_ball (min_le_left _ _)).trans hb
  have hC' : ∀ r ∈ Ioo 0 δ, Cond ψ H z r := fun r hr => hC ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ / 7 by positivity)] with r hr a b ha hb
  have hr0 := hr.1
  have hr7 : 7 * r < δ := by linarith [hr.2]
  have hbz : b ≠ z := dist_pos.1 (by rw [hb]; exact hr0)
  have hbN : b ∈ N := hδN (by rw [mem_ball, hb]; linarith)
  have hl0 : 0 < dist (ψ b) (ψ z) := dist_pos.2 fun e => hbz (h.inj hbN hz e)
  have hH : 0 < H := by
    have := hC' r ⟨hr0, by linarith⟩ b b hb hb
    by_contra! hcon; nlinarith
  rw [abs_of_pos hH]
  by_contra! hcon
  set l := H * dist (ψ b) (ψ z) with hl
  have hlp : 0 < l := by positivity
  have hB : closedBall z (3 * (2 * r)) ⊆ ball z δ := closedBall_subset_ball (by linarith)
  have hin : ∀ p, dist p z ≤ r → dist (ψ p) (ψ z) ≤ l := fun p hp => inside h.cont h.inj hδN hC'
      hH (by rw [hb]; linarith) (by rw [hb]; exact hp)
  have hout : ∀ p ∈ closedBall z (3 * (2 * r)), 2 * r ≤ dist p z → 2 ^ k * l ≤ dist (ψ p) (ψ z) :=
      fun p hp hp2 => by
    have h1 := inside h.cont h.inj hδN hC' hH (p := a) (b := p) (hB hp) (ha.trans hp2)
    refine le_of_mul_le_mul_left ?_ hH
    calc H * (2 ^ k * l) = H * (2 ^ k * H) * dist (ψ b) (ψ z) := by rw [hl]; ring
      _ ≤ _ := hcon.le.trans h1
  set B := Box z.re (z.re + 2 * r) (z.im - r / 2) (z.im + r / 2) with hBd
  set Q : ℕ → Set ℂ := fun j => B ∩ {w | 2 ^ j * l < ‖ψ w - ψ z‖ ∧ ‖ψ w - ψ z‖ < 2 * (2 ^ j * l)}
      with hQ
  have h1 : ∀ j < k, ENNReal.ofReal (r ^ 2 / (8 * π * H)) ≤ volume (Q j) := fun j hj => by
    refine ring_part h hH hr0 (by positivity) (hB.trans hδN) (fun p hp => (hin p hp).trans
        (le_mul_of_one_le_left hlp.le (one_le_pow₀ one_le_two))) fun p hp hp2 => le_trans ?_ (hout
        p hp hp2)
    rw [← mul_assoc, ← pow_succ']; gcongr
    · exact one_le_two
    · exact hj
  have hBN : B ⊆ N := fun w hw => hδN (hB (by
    rw [mem_closedBall, dist_eq_norm]
    have h1 := norm_le_abs_re_add_abs_im (w - z)
    have h2 : |(w - z).re| ≤ 2 * r := by
      rw [sub_re, abs_le]
      constructor <;> linarith [hw.1.1, hw.1.2]
    have h3 : |(w - z).im| ≤ r := by rw [sub_im, abs_le]; constructor <;> linarith [hw.2.1, hw.2.2]
    linarith))
  have hQm : ∀ j, MeasurableSet (Q j) := fun j => by
    have h1 : ContinuousOn (fun w => ‖ψ w - ψ z‖) B := ((h.cont.mono hBN).sub
        continuousOn_const).norm
    exact (h1.isOpen_inter_preimage (Box_open _ _ _ _) (isOpen_Ioo (a := 2 ^ j * l) (b := 2 * (2 ^
        j * l)))).measurableSet
  have hdis : ∀ i j, i < j → Disjoint (Q i) (Q j) := fun i j hij => disjoint_left.2 fun w hw hw'
      => by
    have h2 : (2 : ℝ) * (2 ^ i * l) ≤ 2 ^ j * l := by
      rw [← mul_assoc, ← pow_succ']
      gcongr
      exacts [one_le_two, hij]
    linarith [hw.2.2, hw'.2.1]
  have h2 : ∑ j ∈ Finset.range k, volume (Q j) ≤ volume B := by
    rw [← measure_biUnion_finset (fun i _ j _ hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hdis i j h
      · exact (hdis j i h).symm) fun j _ => hQm j]
    exact measure_mono (iUnion₂_subset fun j _ => inter_subset_left)
  have h3 : ENNReal.ofReal (k * (r ^ 2 / (8 * π * H))) ≤ ENNReal.ofReal (2 * r ^ 2) := by
    calc _ = ∑ j ∈ Finset.range k, ENNReal.ofReal (r ^ 2 / (8 * π * H)) := by rw
        [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast]
      _ ≤ _ := Finset.sum_le_sum fun j hj => h1 j (Finset.mem_range.1 hj)
      _ ≤ _ := h2
      _ = _ := by rw [hBd, Box_volume _ _ (by linarith)]; congr 1; ring
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
      at h3
  have h4 : (k : ℝ) ≤ 16 * π * H := by
    refine le_of_mul_le_mul_right ?_ (show 0 < r ^ 2 by positivity)
    linarith
  linarith

/-- **bounded ratios**: the metric condition with the ratio `2 ^ n` -/
theorem large (H : ℝ) (n : ℕ) : ∃ S : ℝ, 0 ≤ S ∧ ∀ (N : Set ℂ) (ψ : ℂ → ℂ), MQc N ψ H → ∀ z ∈ N,
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, dist a z ≤ 2 ^ n * r → dist b z = r → dist (ψ a) (ψ z)
    ≤ S * dist (ψ b) (ψ z) := by
  obtain ⟨S, hS, key⟩ := large_two H
  refine ⟨S ^ (n + 1), by positivity, fun N ψ h z hz => ?_⟩
  obtain ⟨δ, hδ, hC⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (key N ψ h z hz)
  have h1 : ∀ m : ℕ, ∀ r, 0 < r → 2 ^ m * r < δ → ∀ a b, dist a z ≤ 2 ^ m * r → dist b z =
      r → dist (ψ a) (ψ z) ≤ S ^ (m + 1) * dist (ψ b) (ψ z) := fun m => by
    induction m with
    | zero =>
      intro r hr hrδ a b ha hb
      rw [zero_add, pow_one]
      refine hC ⟨hr, by simpa using hrδ⟩ a b ?_ hb
      rw [pow_zero, one_mul] at ha
      linarith
    | succ m ih =>
      intro r hr hrδ a b ha hb
      have e : (2 : ℝ) ^ (m + 1) * r = 2 * (2 ^ m * r) := by ring
      have hm : 0 < 2 ^ m * r := by positivity
      rw [e] at ha hrδ
      -- a point at the distance `2 ^ m * r`
      have hc : dist (z + ((2 ^ m * r : ℝ) : ℂ)) z = 2 ^ m * r := by rw [dist_eq_norm,
          add_sub_cancel_left, norm_real, Real.norm_of_nonneg hm.le]
      have h2 := hC ⟨hm, by linarith⟩ a _ ha hc
      have h3 := ih r hr (by linarith) _ b hc.le hb
      calc _ ≤ _ := h2
        _ ≤ S * (S ^ (m + 1) * dist (ψ b) (ψ z)) := by gcongr
        _ = _ := by ring
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ / 2 ^ n by have : 0 < δ := hδ; positivity)]
      with r hr a b ha hb
  exact h1 n r hr.1 (by rw [← lt_div_iff₀' (by positivity)]; exact hr.2) a b ha hb

end MLC.Str
