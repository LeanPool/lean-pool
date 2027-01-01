/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PwB

/-!
# The width of a family of curves in the plane, part F: leaves land in the plane

`notes-review/AL-blueprint-A.md`, section 4, (R2): almost every leaf of a rectangle in a bounded
domain converges at both ends, to points outside a given countable set (cusps, and their
preimages), and does not pass through that set. The metric at a point `a` is `|dz| / (|z - a| |log
|z - a||)`; it has finite area, and every curve that ends at `a` has infinite length.
-/

@[expose] public section

open Set Filter Topology Complex Metric MeasureTheory
open scoped ENNReal Real

namespace MLC.Pw
open MLC.Surf MLC.CanonProof

/-- The metric at the cusp `a`. -/
noncomputable def cuspM (a z : ℂ) : ℝ≥0∞ :=
  (ball (0 : ℂ) (Real.exp (-1))).indicator (fun w => ENNReal.ofReal (‖w‖ * -Real.log ‖w‖)⁻¹)
    (z - a)

lemma cuspM_meas (a : ℂ) : Measurable (cuspM a) :=
  by
  have :
    Measurable
      ((ball (0 : ℂ) (Real.exp (-1))).indicator fun w =>
        ENNReal.ofReal (‖w‖ * -Real.log ‖w‖)⁻¹) :=
    Measurable.indicator (by fun_prop) measurableSet_ball
  exact this.comp (measurable_id.sub_const a)

lemma cusp_int :
    IntegrableOn (fun r : ℝ => (r * Real.log r ^ 2)⁻¹) (Ioc 0 (Real.exp (-1))) :=
  by
  have hlog : ∀ r ∈ Ioc 0 (Real.exp (-1)), Real.log r ≤ -1 := fun r hr => by
    simpa using Real.log_le_log hr.1 hr.2
  refine
    intervalIntegral.integrableOn_deriv_of_nonneg (g := fun r => -(Real.log r)⁻¹)
      (fun r hr => ?_) (fun r hr => ?_) fun r hr => by have := hr.1; positivity
  · rcases hr.1.eq_or_lt with rfl | h0
    · have h1 : Tendsto (fun r : ℝ => -(Real.log r)⁻¹) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero).neg
      have h2 : ContinuousWithinAt (fun r : ℝ => -(Real.log r)⁻¹) (Ioi 0) 0 := by
        simpa [ContinuousWithinAt] using h1
      exact (continuousWithinAt_Ioi_iff_Ici.1 h2).mono fun x hx => hx.1
    · have := hlog r ⟨h0, hr.2⟩
      exact ((Real.continuousAt_log h0.ne').inv₀ (by linarith)).neg.continuousWithinAt
  · have h1 := hlog r ⟨hr.1, hr.2.le⟩
    have h2 := ((Real.hasDerivAt_log hr.1.ne').inv (by linarith : Real.log r ≠ 0)).neg
    convert h2 using 1
    have := hr.1.ne'
    have : Real.log r ≠ 0 := by linarith
    field_simp

lemma cusp_area (a : ℂ) : ∫⁻ z, cuspM a z ^ 2 ≠ ⊤ :=
  by
  have e : ∫⁻ z, cuspM a z ^ 2 = ∫⁻ z, cuspM 0 z ^ 2 := by
    rw [← lintegral_sub_right_eq_self (fun z => cuspM 0 z ^ 2) a]; simp [cuspM]
  rw [e, ← Complex.lintegral_comp_polarCoord_symm]
  have h1 :
    ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • cuspM 0 (Complex.polarCoord.symm p) ^ 2 ≤
        (Ioc 0 (Real.exp (-1))).indicator (fun r => ENNReal.ofReal (r * Real.log r ^ 2)⁻¹)
            p.1 *
          (Ioo (-π) π).indicator 1 p.2 :=
    fun p hp => by
    rw [polarCoord_target] at hp
    have h0 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos h0]
    rw [indicator_of_mem hp.2, Pi.one_apply, mul_one, cuspM, sub_zero]
    by_cases h : p.1 < Real.exp (-1)
    · rw [indicator_of_mem (mem_ball_zero_iff.2 (hn.trans_lt h)),
        indicator_of_mem (show p.1 ∈ Ioc 0 (Real.exp (-1)) from ⟨h0, h.le⟩), hn, ←
        ENNReal.ofReal_pow, smul_eq_mul, ← ENNReal.ofReal_mul h0.le]
      · refine le_of_eq (congrArg _ ?_)
        have hl : Real.log p.1 < -1 := by simpa using Real.log_lt_log h0 h
        have : Real.log p.1 ≠ 0 := by linarith
        field_simp
      · have hl : Real.log p.1 < -1 := by simpa using Real.log_lt_log h0 h
        have : 0 < -Real.log p.1 := by linarith
        positivity
    · rw [indicator_of_notMem (fun h' => h (hn ▸ mem_ball_zero_iff.1 h'))]; simp
  have hT : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  refine
    ne_top_of_le_ne_top ?_
      ((setLIntegral_mono' hT h1).trans (setLIntegral_le_lintegral _ _))
  rw [Measure.volume_eq_prod,
    lintegral_prod_mul ((Measurable.indicator (by fun_prop) measurableSet_Ioc).aemeasurable)
      ((measurable_one.indicator measurableSet_Ioo).aemeasurable),
    lintegral_indicator measurableSet_Ioc, lintegral_indicator_one measurableSet_Ioo]
  exact ENNReal.mul_ne_top cusp_int.lintegral_lt_top.ne (by simp)

/-- A curve that ends at `a` is infinitely long for `cuspM a`. -/
lemma cusp_len (c : Cv) {a : ℂ} (hne : ∀ t ∈ Ioo c.a c.b, c.γ t ≠ a)
    (h : Tendsto c.γ (𝓝[>] c.a) (𝓝 a) ∨ Tendsto c.γ (𝓝[<] c.b) (𝓝 a)) :
    c.len (cuspM a) = ⊤ :=
  by
  have hb : ball a (Real.exp (-1)) ∈ 𝓝 a :=
    ball_mem_nhds _
      (Real.exp_pos _)
        -- a part of the curve near `a`
  obtain ⟨u, v, huv, hs, hB, hl⟩ :
    ∃ u v,
      u < v ∧
        Ioo u v ⊆ Ioo c.a c.b ∧
          (∀ t ∈ Ioo u v, c.γ t ∈ ball a (Real.exp (-1))) ∧
            (Tendsto c.γ (𝓝[>] u) (𝓝 a) ∨ Tendsto c.γ (𝓝[<] v) (𝓝 a)) :=
    by
    rcases h with h | h
    · obtain ⟨v, hv, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' c.lt).1 (h hb)
      exact
        ⟨c.a, min v c.b, lt_min hv c.lt, Ioo_subset_Ioo_right (min_le_right _ _),
          fun t ht => h1 ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, .inl h⟩
    · obtain ⟨u, hu, h1⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' c.lt).1 (h hb)
      exact
        ⟨max u c.a, c.b, max_lt hu c.lt, Ioo_subset_Ioo_left (le_max_right _ _), fun t ht =>
          h1 ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩, .inr h⟩
  have hpos : ∀ t ∈ Ioo u v, 0 < ‖c.γ t - a‖ := fun t ht =>
    norm_pos_iff.2 (sub_ne_zero.2 (hne t (hs ht)))
  have hlog : ∀ t ∈ Ioo u v, Real.log ‖c.γ t - a‖ < -1 := fun t ht =>
    by
    have :=
      Real.log_lt_log (hpos t ht)
        (by simpa [dist_eq_norm] using hB t ht : ‖c.γ t - a‖ < Real.exp (-1))
    rwa [Real.log_exp] at this
  let L : ℝ → ℝ := fun t => Real.log (-Real.log ‖c.γ t - a‖)
  let D : ℝ → ℝ := fun t =>
    ‖c.γ t - a‖⁻¹ * (inner ℝ (c.γ t - a) (c.γ' t) / ‖c.γ t - a‖) / Real.log ‖c.γ t - a‖
  have hd : ∀ t ∈ Ioo u v \ c.X, HasDerivAt L (D t) t := fun t ht =>
    by
    have h0 := hpos t ht.1
    have h1 := (c.der t ⟨hs ht.1, ht.2⟩).sub_const a
    have h2 :
      HasDerivAt (fun t => ‖c.γ t - a‖) (inner ℝ (c.γ t - a) (c.γ' t) / ‖c.γ t - a‖) t :=
      by
      have h3 := (h1.norm_sq).sqrt (by positivity)
      simp only [Real.sqrt_sq (norm_nonneg _)] at h3
      convert h3 using 1; field_simp
    have h4 :
      HasDerivAt L
        (-(inner ℝ (c.γ t - a) (c.γ' t) / ‖c.γ t - a‖ / ‖c.γ t - a‖) /
          -Real.log ‖c.γ t - a‖)
        t :=
      HasDerivAt.log (h2.log h0.ne').neg (by linarith [hlog t ht.1])
    convert h4 using 1
    have : Real.log ‖c.γ t - a‖ ≠ 0 := by linarith [hlog t ht.1]
    simp only [D]; field_simp
  let c' : Cv :=
    { a := u, b := v, γ := fun t => (L t : ℂ), γ' := fun t => (D t : ℂ), X := c.X,
      lt := huv, cnt := c.cnt
      cont :=
        by
        refine
          continuous_ofReal.comp_continuousOn
            (ContinuousOn.log
              (ContinuousOn.neg
                (ContinuousOn.log ((c.cont.mono hs).sub continuousOn_const).norm fun t ht =>
                  (hpos t ht).ne'))
              fun t ht => ?_)
        linarith [hlog t ht]
      der := fun t ht => (hd t ht).ofReal_comp }
  have hlen : c'.len (fun _ => 1) ≤ c.len (cuspM a) :=
    by
    refine
      (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_).trans (lintegral_mono_set hs)
    have h0 := hpos t ht
    have h1 : 0 < -Real.log ‖c.γ t - a‖ := by linarith [hlog t ht]
    rw [one_mul, cuspM, indicator_of_mem (by simpa [dist_eq_norm] using hB t ht), ←
      ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := abs_real_inner_le_norm (c.γ t - a) (c.γ' t)
    change ‖((D t : ℝ) : ℂ)‖ ≤ _
    rw [norm_real, Real.norm_eq_abs]
    simp only [D]
    rw [abs_div, abs_mul, abs_div, abs_inv, abs_norm,
      abs_of_neg (by linarith : Real.log ‖c.γ t - a‖ < 0), mul_inv, div_eq_mul_inv,
      div_eq_mul_inv]
    have h3 : |inner ℝ (c.γ t - a) (c.γ' t)| * ‖c.γ t - a‖⁻¹ ≤ ‖c.γ' t‖ := by
      rw [← div_eq_mul_inv, div_le_iff₀ h0]; linarith
    calc
      _ =
          (‖c.γ t - a‖⁻¹ * (-Real.log ‖c.γ t - a‖)⁻¹) *
            (|inner ℝ (c.γ t - a) (c.γ' t)| * ‖c.γ t - a‖⁻¹) :=
        by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  by_contra hT
  obtain ⟨⟨z, hz⟩, w, hw⟩ := c'.lands (ne_top_of_le_ne_top hT hlen)
  have key :
    ∀ l : Filter ℝ,
      l.NeBot →
        (∀ᶠ t in l, t ∈ Ioo u v) →
          Tendsto c.γ l (𝓝 a) → ∀ z, ¬Tendsto (fun t => (L t : ℂ)) l (𝓝 z) :=
    fun l _ hl h z hz =>
    by
    have h1 : Tendsto (fun t => ‖c.γ t - a‖) l (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2
        ⟨by simpa using (h.sub_const a).norm, by
          filter_upwards [hl] with t ht using hpos t ht⟩
    have h2 : Tendsto L l atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1))
    exact not_tendsto_nhds_of_tendsto_atTop h2 z.re ((continuous_re.tendsto z).comp hz)
  rcases hl with hl | hl
  · exact key _ inferInstance (Ioo_mem_nhdsGT huv) hl z hz
  · exact key _ inferInstance (Ioo_mem_nhdsLT huv) hl w hw

/--
**(R2). Almost every leaf lands in the plane, at both ends, outside a given countable set, and
does not meet this set.**
-/
theorem leaves_land {W : ℝ} {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (Bx W))
    (hi : InjOn q (Bx W)) (hb : Bornology.IsBounded (q '' Bx W)) {A : Set ℂ}
    (hA : A.Countable) :
    ∀ᵐ x : ℝ,
      x ∈ Ioo 0 W →
        (∃ z ∉ A, Tendsto (fun y : ℝ => q (x + y * I)) (𝓝[>] 0) (𝓝 z)) ∧
          (∃ z ∉ A, Tendsto (fun y : ℝ => q (x + y * I)) (𝓝[<] 1) (𝓝 z)) ∧
            ∀ y ∈ Ioo (0 : ℝ) 1, q (x + y * I) ∉ A :=
  by
  let C : ∀ x ∈ Ioo 0 W, Cv := fun x hx => (vline x).map (isOpen_Bx W) hq (vline_in hx)
  have hC : ∀ x hx, Leaf q x (C x hx) := fun x hx =>
    ⟨rfl, rfl, fun y _ => rfl⟩
      -- a set of leaves that are infinitely long for one metric
  have null :
    ∀ (ρ : ℂ → ℝ≥0∞),
      Measurable ρ →
        ∫⁻ z, ρ z ^ 2 ≠ ⊤ → volume {x | ∃ hx : x ∈ Ioo 0 W, (C x hx).len ρ = ⊤} = 0 :=
    fun ρ h1 h2 =>
    by
    refine le_antisymm ((leaf_lower hq hi (by rintro x ⟨hx, -⟩; exact hx)).trans ?_) zero_le
    refine (pw_eq_zero h1 h2 ?_).le
    rintro c ⟨x, ⟨hx, h3⟩, k1, k2, k3⟩
    have h4 : Part (C x hx) c :=
      ⟨by rw [k1, k2]; exact Subset.rfl, fun y hy => (k3 y hy).symm⟩
    exact top_unique (h3 ▸ h4.len_le ρ)
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  have n1 :=
    null ((ball 0 R).indicator 1) (measurable_one.indicator measurableSet_ball)
      (by
        have :
          (fun z : ℂ => (ball (0 : ℂ) R).indicator (1 : ℂ → ℝ≥0∞) z ^ 2) =
            (ball (0 : ℂ) R).indicator 1 :=
          by ext z; by_cases hz : z ∈ ball (0 : ℂ) R <;> simp [hz]
        rw [this, lintegral_indicator_one measurableSet_ball]; exact measure_ball_lt_top.ne)
  have n2 : volume (⋃ a ∈ A, {x | ∃ hx : x ∈ Ioo 0 W, (C x hx).len (cuspM a) = ⊤}) = 0 :=
    (measure_biUnion_null_iff hA).2 fun a _ => null _ (cuspM_meas a) (cusp_area a)
  have n3 : volume (re '' (Bx W ∩ q ⁻¹' A)) = 0 :=
    by
    refine Countable.measure_zero (Countable.image ?_ _) _
    exact
      (mapsTo_preimage q A |>.mono_left inter_subset_right).countable_of_injOn
        (hi.mono inter_subset_left) hA
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 n1, measure_eq_zero_iff_ae_notMem.1 n2,
    measure_eq_zero_iff_ae_notMem.1 n3] with x h1 h2 h3 hx
  have h4 : ∀ y ∈ Ioo (0 : ℝ) 1, q (x + y * I) ∉ A := fun y hy h =>
    h3 ⟨x + y * I, ⟨bx_pt hx hy, h⟩, by simp⟩
  have h5 : (C x hx).len (fun _ => 1) ≠ ⊤ :=
    by
    refine ne_top_of_le_ne_top (fun h => h1 ⟨hx, h⟩) ((C x hx).len_mono fun t ht => ?_)
    exact
      le_of_eq
        (indicator_of_mem (hR (mem_image_of_mem q (bx_pt hx ht))) (1 : ℂ → ℝ≥0∞)).symm
  obtain ⟨⟨z, hz⟩, w, hw⟩ := (C x hx).lands h5
  have h6 :
    ∀ a ∈ A, ¬(Tendsto (C x hx).γ (𝓝[>] 0) (𝓝 a) ∨ Tendsto (C x hx).γ (𝓝[<] 1) (𝓝 a)) :=
    fun a ha h =>
    h2
      (mem_iUnion₂.2
        ⟨a, ha, hx,
          cusp_len (C x hx)
            (fun t ht e => h4 t ht (by rw [show q (x + t * I) = a from e]; exact ha)) h⟩)
  exact ⟨⟨z, fun h => h6 z h (.inl hz), hz⟩, ⟨w, fun h => h6 w h (.inr hw), hw⟩, h4⟩

end MLC.Pw
