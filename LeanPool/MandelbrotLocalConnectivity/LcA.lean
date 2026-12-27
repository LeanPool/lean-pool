/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SdC

/-!
# Light classes, I: curves that end near a given set

`notes-review/AL-blueprint-A.md`, package B3.

* `near_len`: a curve that crosses a strip of height `H`, and lands at one of its two ends over a
  set `C`, has length at least `H` in the part of the strip over the `H`-neighbourhood of `C`.
* `rect_bad`: the curves of a rectangle of height 1 that start or end at distance at most 1 from a
  vertical side have width at most 4.
* `rect_land`: curves of finite length of a rectangle land. `corner`: the end point in the
  rectangle determines the end point of the image under a conformal map into a strip.
-/

public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Lc
open MLC.CanonProof MLC.Funnel MLC.Pw MLC.Surf MLC.Sd

/-- the change of a linear functional along a part of the curve that lies in `N` -/
lemma seg (c : Cv) {N : Set ℂ} {κ : ℂ} (hκ : ‖κ‖ = 1) {s t : ℝ} (hst : s < t)
    (hs : s ∈ Ioo c.a c.b) (ht : t ∈ Ioo c.a c.b) (hN : ∀ r ∈ Ioo s t, c.γ r ∈ N) :
    ENNReal.ofReal ((κ * c.γ t).im - (κ * c.γ s).im) ≤ c.len (N.indicator fun _ => 1) :=
  by
  have h1 : ContinuousOn (fun t => (κ * c.γ t).im) (Ioo c.a c.b) :=
    continuous_im.comp_continuousOn (continuousOn_const.mul c.cont)
  have h2 :
    ENNReal.ofReal ((κ * c.γ t).im - (κ * c.γ s).im) ≤
      (cut c hst hs ht).len fun z => ENNReal.ofReal ‖deriv (fun z => κ * z) z‖ :=
    (cut c hst hs ht).im_le_len isOpen_univ (F := fun z => κ * z) (by fun_prop)
      (fun _ _ => mem_univ _)
      ((h1.continuousAt (Ioo_mem_nhds hs.1 hs.2)).tendsto.mono_left nhdsWithin_le_nhds)
      ((h1.continuousAt (Ioo_mem_nhds ht.1 ht.2)).tendsto.mono_left nhdsWithin_le_nhds)
  have h5 :
    (cut c hst hs ht).len (fun z => ENNReal.ofReal ‖deriv (fun z => κ * z) z‖) ≤
      (cut c hst hs ht).len (N.indicator fun _ => 1) :=
    Cv.len_mono _ fun r hr =>
      by
      have h4 : deriv (fun z => κ * z) ((cut c hst hs ht).γ r) = κ := by simp
      rw [h4, hκ, ENNReal.ofReal_one]
      exact (indicator_of_mem (hN r hr) (fun _ => (1 : ℝ≥0∞))).ge
  have h7 : Part (cut c hst hs ht) c := ⟨Ioo_subset_Ioo hs.1.le ht.2.le, fun _ _ => rfl⟩
  exact h2.trans (h5.trans (h7.len_le _))

/-- the same for the real part, in both directions -/
lemma seg_re (c : Cv) {N : Set ℂ} {s t : ℝ} (hst : s < t) (hs : s ∈ Ioo c.a c.b)
    (ht : t ∈ Ioo c.a c.b) (hN : ∀ r ∈ Ioo s t, c.γ r ∈ N) :
    ENNReal.ofReal |(c.γ t).re - (c.γ s).re| ≤ c.len (N.indicator fun _ => 1) :=
  by
  rcases abs_cases ((c.γ t).re - (c.γ s).re) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · simpa using seg c (κ := I) (by simp) hst hs ht hN
  · have := seg c (κ := -I) (by simp) hst hs ht hN
    simp only [neg_mul, neg_im, I_mul_im] at this
    rwa [show -((c.γ t).re - (c.γ s).re) = -(c.γ t).re - -(c.γ s).re by ring]

theorem near_len (c : Cv) {C : Set ℝ} {H : ℝ} (hH : 0 < H)
    (h0 : Tendsto (fun t => (c.γ t).im) (𝓝[>] c.a) (𝓝 0))
    (h1 : Tendsto (fun t => (c.γ t).im) (𝓝[<] c.b) (𝓝 H))
    (h2 :
      Tendsto (fun t => infDist (c.γ t).re C) (𝓝[>] c.a) (𝓝 0) ∨
        Tendsto (fun t => infDist (c.γ t).re C) (𝓝[<] c.b) (𝓝 0)) :
    ENNReal.ofReal H ≤ c.len ({z : ℂ | infDist z.re C ≤ H}.indicator fun _ => 1) :=
  by
  set N : Set ℂ := {z : ℂ | infDist z.re C ≤ H} with hNd
  have hm : (c.a + c.b) / 2 ∈ Ioo c.a c.b := ⟨by linarith [c.lt], by linarith [c.lt]⟩
  have key :
    ∀ ε ∈ Ioo 0 (H / 2), ENNReal.ofReal (H - 2 * ε) ≤ c.len (N.indicator fun _ => 1) :=
    fun ε hε =>
    by
    obtain ⟨s, s1, s2, s3⟩ :
      ∃ s ∈ Ioo c.a ((c.a + c.b) / 2),
        (c.γ s).im < ε ∧
          (Tendsto (fun t => infDist (c.γ t).re C) (𝓝[>] c.a) (𝓝 0) →
            infDist (c.γ s).re C < ε) :=
      by
      by_cases h : Tendsto (fun t => infDist (c.γ t).re C) (𝓝[>] c.a) (𝓝 0)
      · obtain ⟨s, k1, k2, k3⟩ :=
          ((show ∀ᶠ s in 𝓝[>] c.a, s ∈ Ioo c.a ((c.a + c.b) / 2) from
                  Ioo_mem_nhdsGT hm.1).and
              ((h0.eventually_lt_const hε.1).and (h.eventually_lt_const hε.1))).exists
        exact ⟨s, k1, k2, fun _ => k3⟩
      · obtain ⟨s, k1, k2⟩ :=
          ((show ∀ᶠ s in 𝓝[>] c.a, s ∈ Ioo c.a ((c.a + c.b) / 2) from
                  Ioo_mem_nhdsGT hm.1).and
              (h0.eventually_lt_const hε.1)).exists
        exact ⟨s, k1, k2, fun h' => absurd h' h⟩
    obtain ⟨t, t1, t2, t3⟩ :
      ∃ t ∈ Ioo ((c.a + c.b) / 2) c.b,
        H - ε < (c.γ t).im ∧
          (Tendsto (fun t => infDist (c.γ t).re C) (𝓝[<] c.b) (𝓝 0) →
            infDist (c.γ t).re C < ε) :=
      by
      by_cases h : Tendsto (fun t => infDist (c.γ t).re C) (𝓝[<] c.b) (𝓝 0)
      · obtain ⟨s, k1, k2, k3⟩ :=
          ((show ∀ᶠ s in 𝓝[<] c.b, s ∈ Ioo ((c.a + c.b) / 2) c.b from
                  Ioo_mem_nhdsLT hm.2).and
              ((h1.eventually_const_lt (show H - ε < H by linarith [hε.1])).and
                (h.eventually_lt_const hε.1))).exists
        exact ⟨s, k1, k2, fun _ => k3⟩
      · obtain ⟨s, k1, k2⟩ :=
          ((show ∀ᶠ s in 𝓝[<] c.b, s ∈ Ioo ((c.a + c.b) / 2) c.b from
                  Ioo_mem_nhdsLT hm.2).and
              (h1.eventually_const_lt (show H - ε < H by linarith [hε.1]))).exists
        exact ⟨s, k1, k2, fun h' => absurd h' h⟩
    have hst : s < t := s1.2.trans t1.1
    have hs : s ∈ Ioo c.a c.b := ⟨s1.1, s1.2.trans hm.2⟩
    have ht : t ∈ Ioo c.a c.b := ⟨hm.1.trans t1.1, t1.2⟩
    have hsub : Icc s t ⊆ Ioo c.a c.b := fun r hr =>
      ⟨hs.1.trans_le hr.1, hr.2.trans_lt ht.2⟩
    have hdc : ContinuousOn (fun r => infDist (c.γ r).re C) (Icc s t) :=
      (continuous_infDist_pt C).comp_continuousOn
        (continuous_re.comp_continuousOn (c.cont.mono hsub))
    by_cases hall : ∀ r ∈ Icc s t, infDist (c.γ r).re C ≤ H
    · have :=
        seg c (N := N) (κ := 1) (by simp) hst hs ht fun r hr =>
          hall r (Ioo_subset_Icc_self hr)
      simp only [one_mul] at this
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans this
    · push Not at hall
      obtain ⟨u₀, hu₀, hu₀1⟩ := hall
      set E := {r ∈ Icc s t | H ≤ infDist (c.γ r).re C} with hE
      have hEc : IsCompact E :=
        by
        have : E = Icc s t ∩ (fun r => infDist (c.γ r).re C) ⁻¹' Ici H := rfl
        rw [this]
        exact
          isCompact_Icc.of_isClosed_subset
            (hdc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
      have far :
        ∀ {u y : ℝ},
          H ≤ infDist (c.γ u).re C →
            infDist (c.γ y).re C < ε → H - 2 * ε ≤ |(c.γ y).re - (c.γ u).re| :=
        fun {u y} k1 k2 =>
        by
        have := infDist_le_infDist_add_dist (s := C) (x := (c.γ u).re) (y := (c.γ y).re)
        rw [dist_comm, Real.dist_eq] at this
        linarith [hε.1]
      rcases h2 with h2 | h2
      · obtain ⟨u, huE, hmin⟩ := hEc.exists_isLeast ⟨u₀, hu₀, hu₀1.le⟩
        have hus : s < u :=
          huE.1.1.lt_of_ne fun h => by
            have hs3 := s3 h2
            have hu2 := huE.2
            rw [← h] at hu2
            linarith only [hs3, hu2, hε.2, hH]
        have :=
          seg_re c (N := N) hus hs (hsub huE.1) fun r hr =>
            by
            by_contra hcon
            exact
              absurd (hmin ⟨⟨hr.1.le, hr.2.le.trans huE.1.2⟩, (not_le.1 hcon).le⟩)
                (not_le.2 hr.2)
        refine (ENNReal.ofReal_le_ofReal ?_).trans this
        rw [abs_sub_comm]; exact far huE.2 (s3 h2)
      · obtain ⟨u, huE, hmax⟩ := hEc.exists_isGreatest ⟨u₀, hu₀, hu₀1.le⟩
        have hut : u < t :=
          huE.1.2.lt_of_ne fun h => by
            have ht3 := t3 h2
            have hu2 := huE.2
            rw [h] at hu2
            linarith only [ht3, hu2, hε.2, hH]
        have :=
          seg_re c (N := N) hut (hsub huE.1) ht fun r hr =>
            by
            by_contra hcon
            exact
              absurd (hmax ⟨⟨huE.1.1.trans hr.1.le, hr.2.le⟩, (not_le.1 hcon).le⟩)
                (not_le.2 hr.1)
        exact (ENNReal.ofReal_le_ofReal (far huE.2 (t3 h2))).trans this
  refine
    le_of_tendsto (f := fun ε : ℝ => ENNReal.ofReal (H - 2 * ε)) (x := 𝓝[>] 0) ?_
      (by filter_upwards [Ioo_mem_nhdsGT (half_pos hH)] with ε hε using key ε hε)
  have h3 : Continuous fun ε : ℝ => ENNReal.ofReal (H - 2 * ε) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  simpa using (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-- the length for a metric that is seen by the curve -/
lemma len_inter (c : Cv) {N D : Set ℂ} (h : In c D) (a : ℝ≥0∞) :
    c.len (N.indicator fun _ => a) ≤ c.len ((N ∩ D).indicator fun _ => a) :=
  Cv.len_mono _ fun t ht => by
    by_cases hN : c.γ t ∈ N
    · rw [indicator_of_mem hN, indicator_of_mem (show c.γ t ∈ N ∩ D from ⟨hN, h t ht⟩)]
    · rw [indicator_of_notMem hN]; exact zero_le

lemma isOpen_Bx {W : ℝ} : IsOpen (Bx W) :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

/-- **The curves at the two vertical sides of a rectangle.** -/
theorem rect_bad {W : ℝ} {Γ : Set Cv}
    (h :
      ∀ c ∈ Γ,
        In c (Bx W) ∧
          Tendsto (fun t => (c.γ t).im) (𝓝[>] c.a) (𝓝 0) ∧
            Tendsto (fun t => (c.γ t).im) (𝓝[<] c.b) (𝓝 1) ∧
              ∃ r ∈ Icc 0 1 ∪ Icc (W - 1) W,
                Tendsto (fun t => (c.γ t).re) (𝓝[>] c.a) (𝓝 r) ∨
                  Tendsto (fun t => (c.γ t).re) (𝓝[<] c.b) (𝓝 r)) :
    pw Γ ≤ 4 := by
  set C : Set ℝ := Icc 0 1 ∪ Icc (W - 1) W with hC
  have hCc : IsCompact C := isCompact_Icc.union isCompact_Icc
  have hCn : C.Nonempty := ⟨0, .inl ⟨le_rfl, zero_le_one⟩⟩
  set N : Set ℂ := {z : ℂ | infDist z.re C ≤ 1} with hN
  have hNm : MeasurableSet N :=
    (isClosed_le ((continuous_infDist_pt _).comp continuous_re)
        continuous_const).measurableSet
  have hsub : N ∩ Bx W ⊆ (Icc 0 2 ∪ Icc (W - 2) W) ×ℂ Ioo 0 1 := fun z hz =>
    by
    refine ⟨?_, hz.2.2⟩
    obtain ⟨y, hy, h1⟩ := hCc.exists_infDist_eq_dist hCn z.re
    have h2 : dist z.re y ≤ 1 := by rw [← h1]; exact hz.1
    rw [Real.dist_eq, abs_le] at h2
    have h3 := hz.2.1
    rcases hy with hy | hy
    · exact .inl ⟨h3.1.le, by linarith [hy.2]⟩
    · exact .inr ⟨by linarith [hy.1], h3.2.le⟩
  refine
    (pw_le (ρ := (N ∩ Bx W).indicator fun _ => 1)
          ⟨measurable_const.indicator (hNm.inter isOpen_Bx.measurableSet), fun c hc =>
            ?_⟩).trans
      ?_
  · obtain ⟨h1, h2, h3, r, hr, h4⟩ := h c hc
    have h5 : infDist r C = 0 := infDist_zero_of_mem hr
    have h6 :=
      near_len c (C := C) one_pos h2 h3
        (h4.imp
          (fun h => by
            simpa [h5, Function.comp_def] using
              ((continuous_infDist_pt C).tendsto r).comp h)
          fun h => by
          simpa [h5, Function.comp_def] using ((continuous_infDist_pt C).tendsto r).comp h)
    rw [ENNReal.ofReal_one] at h6
    exact h6.trans (len_inter c h1 1)
  · have h1 :
      ∀ z,
        (N ∩ Bx W).indicator (fun _ => (1 : ℝ≥0∞)) z ^ 2 =
          (N ∩ Bx W).indicator (fun _ => 1) z :=
      fun z => by by_cases h : z ∈ N ∩ Bx W <;> simp [h]
    simp only [h1]
    rw [lintegral_indicator (hNm.inter isOpen_Bx.measurableSet), setLIntegral_const,
      one_mul]
    refine (measure_mono hsub).trans ?_
    rw [vol_rect (measurableSet_Icc.union measurableSet_Icc) measurableSet_Ioo]
    calc
      _ ≤ (volume (Icc (0 : ℝ) 2) + volume (Icc (W - 2) W)) * volume (Ioo (0 : ℝ) 1) := by
        gcongr; exact measure_union_le _ _
      _ = 4 := by rw [Real.volume_Icc, Real.volume_Icc, Real.volume_Ioo]; norm_num

/-- curves of finite length land -/
lemma rect_land {W : ℝ} {c : Cv} (h : In c (Bx W)) (hl : c.len (fun _ => 1) ≠ ⊤)
    (h0 : Tendsto (fun t => (c.γ t).im) (𝓝[>] c.a) (𝓝 0))
    (h1 : Tendsto (fun t => (c.γ t).im) (𝓝[<] c.b) (𝓝 1)) :
    (∃ r ∈ Icc 0 W, Tendsto c.γ (𝓝[>] c.a) (𝓝 (r : ℂ))) ∧
      ∃ r ∈ Icc 0 W, Tendsto c.γ (𝓝[<] c.b) (𝓝 ((r : ℂ) + I)) :=
  by
  obtain ⟨⟨z, hz⟩, w, hw⟩ := c.lands hl
  have e1 : ∀ᶠ t in 𝓝[>] c.a, t ∈ Ioo c.a c.b := Ioo_mem_nhdsGT c.lt
  have e2 : ∀ᶠ t in 𝓝[<] c.b, t ∈ Ioo c.a c.b := Ioo_mem_nhdsLT c.lt
  have r1 := (continuous_re.tendsto z).comp hz
  have r2 := (continuous_re.tendsto w).comp hw
  have i1 := tendsto_nhds_unique ((continuous_im.tendsto z).comp hz) h0
  have i2 := tendsto_nhds_unique ((continuous_im.tendsto w).comp hw) h1
  refine
    ⟨⟨z.re,
        ⟨ge_of_tendsto r1 (e1.mono fun t ht => (h t ht).1.1.le),
          le_of_tendsto r1 (e1.mono fun t ht => (h t ht).1.2.le)⟩,
        ?_⟩,
      w.re,
      ⟨ge_of_tendsto r2 (e2.mono fun t ht => (h t ht).1.1.le),
        le_of_tendsto r2 (e2.mono fun t ht => (h t ht).1.2.le)⟩,
      ?_⟩
  · rwa [show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl i1.symm]
  · rwa [show ((w.re : ℝ) : ℂ) + I = w from Complex.ext (by simp) (by simp [i2])]

/-- **The end point in the rectangle determines the end point of the image** -/
theorem corner {W h : ℝ} {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ (Bx W))
    (hm : MapsTo Φ (Bx W) (S h)) (hi : InjOn Φ (Bx W)) {β₁ β₂ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ)
    (h1 : ContinuousOn β₁ (Ioo 0 τ)) (h2 : ContinuousOn β₂ (Ioo 0 τ))
    (m1 : MapsTo β₁ (Ioo 0 τ) (Bx W)) (m2 : MapsTo β₂ (Ioo 0 τ) (Bx W)) {r : ℝ}
    (hr : r ∈ Ioo 1 (W - 1)) (l1 : Tendsto β₁ (𝓝[>] 0) (𝓝 (r : ℂ)))
    (l2 : Tendsto β₂ (𝓝[>] 0) (𝓝 (r : ℂ))) {s₁ s₂ : ℝ}
    (p1 : Tendsto (fun t => Φ (β₁ t)) (𝓝[>] 0) (𝓝 (s₁ : ℂ)))
    (p2 : Tendsto (fun t => Φ (β₂ t)) (𝓝[>] 0) (𝓝 (s₂ : ℂ))) : s₁ = s₂ :=
  by
  have ne : ∀ z ∈ Bx W, Φ z + I ≠ 0 := fun z hz e => by
    have hpos := (hm hz).1
    have heq := congrArg Complex.im e
    simp at heq
    linarith only [hpos, heq]
  have ne' : ∀ s : ℝ, (s : ℂ) + I ≠ 0 := fun s e => by
    have := congrArg Complex.im e
    simp at this
  have hsub : {z ∈ S 1 | |z.re - r| < 1 / 2} ⊆ Bx W := fun z hz =>
    by
    have := abs_lt.1 hz.2
    exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hz.1⟩
  have hSB : ∀ {β : ℝ → ℂ}, MapsTo β (Ioo 0 τ) (Bx W) → MapsTo β (Ioo 0 τ) (S 1) :=
    fun hb t ht => (hb ht).2
  have h3 : ((s₁ : ℂ) + I)⁻¹ = ((s₂ : ℂ) + I)⁻¹ :=
    koebe' (P := fun z => (Φ z + I)⁻¹) (h := 1) (Y := ball 0 1) one_pos isOpen_ball
      isBounded_ball (m := r) (((hd.mono hsub).add_const I).inv fun z hz => ne z (hsub hz))
      (fun z hz => by
        have h4 := (hm (hsub hz)).1
        rw [mem_ball_zero_iff, norm_inv]
        refine
          inv_lt_one_of_one_lt₀
            (lt_of_lt_of_le ?_ ((le_abs_self _).trans (abs_im_le_norm _)))
        simp only [add_im, I_im]; linarith)
      ⟨1, one_pos, fun z hz w hw _ _ a3 a4 e =>
        hi (hsub ⟨hz, a3⟩) (hsub ⟨hw, a4⟩) (add_right_cancel (inv_injective e))⟩
      hτ h1 h2 (hSB m1) (hSB m2) l1 l2 ((p1.add_const I).inv₀ (ne' _))
      ((p2.add_const I).inv₀ (ne' _))
  exact_mod_cast add_right_cancel (inv_injective h3)

end MLC.Lc
