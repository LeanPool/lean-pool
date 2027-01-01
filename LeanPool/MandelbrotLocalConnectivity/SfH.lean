/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Schoen
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The Schoenflies theorem for closed lines in the plane

**`line_std`**: for every closed embedding `ℓ : ℝ → ℂ` there is a homeomorphism `k` of `ℂ` with `k
(ℓ x) = x` for all `x`. It follows from the theorem for Jordan curves by an inversion.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace MLC.Sf

/-- an inversion followed by a map with a limit at infinity -/
lemma cont_upd {G : ℂ → ℂ} {a b : ℂ} (hG : Tendsto G (cocompact ℂ) (𝓝 b))
    (hc : ∀ w, w ≠ a → ContinuousAt G (w - a)⁻¹) :
    Continuous (update (fun w => G (w - a)⁻¹) a b) :=
  by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = a
  · subst hw
    rw [continuousAt_update_same]
    refine hG.comp ?_
    rw [← Metric.cobounded_eq_cocompact]
    refine tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun x => x - w) (𝓝 w) (𝓝 (w - w)) :=
        (continuous_id.sub continuous_const).tendsto w
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using sub_ne_zero.2 hx
  · rw [continuousAt_update_of_ne hw]
    exact
      ContinuousAt.comp (f := fun w => (w - a)⁻¹) (hc w hw)
        ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 hw))

/-- a closed line in the plane is not the plane -/
lemma exists_not_mem {ℓ : ℝ → ℂ} (hℓ : IsClosedEmbedding ℓ) : ∃ a, a ∉ range ℓ :=
  by
  by_contra! h
  have hs : Surjective ℓ := h
  let e : ℝ ≃ₜ ℂ := hℓ.isEmbedding.toHomeomorphOfSurjective hs
  have h1 : IsPreconnected ({ℓ 0}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [rank_real_complex]; norm_num)
        _).isPreconnected
  have h2 : IsPreconnected ({0}ᶜ : Set ℝ) :=
    by
    have : ({0}ᶜ : Set ℝ) = e.symm '' {ℓ 0}ᶜ :=
      by
      rw [e.symm.image_eq_preimage_symm, preimage_compl]; congr 1; ext x
      exact ⟨fun h => by rw [mem_singleton_iff.1 h]; rfl, fun h => hℓ.injective h⟩
    rw [this]; exact h1.image _ e.symm.continuous.continuousOn
  have h3 :=
    h2.Icc_subset (a := -1) (b := 1) (by simp) (by simp)
      (show (0 : ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num)
  exact h3 rfl

/-- the logistic homeomorphism `(0,1) → ℝ` -/
noncomputable def lg : Ioo (0 : ℝ) 1 ≃ₜ ℝ
    where
  toFun t := Real.log (t / (1 - t))
  invFun x := ⟨Real.sigmoid x, Real.sigmoid_pos x, Real.sigmoid_lt_one x⟩
  left_inv
    t := by
    have h1 := t.property.1
    have h2 : 0 < 1 - (t : ℝ) := by linarith [t.property.2]
    refine Subtype.ext ?_
    change Real.sigmoid _ = _
    rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp; ring
  right_inv
    x := by
    change Real.log (Real.sigmoid x / (1 - Real.sigmoid x)) = x
    have h1 := Real.exp_pos (-x)
    have h2 : Real.sigmoid x / (1 - Real.sigmoid x) = Real.exp x :=
      by
      rw [Real.sigmoid_def, ← neg_neg x, Real.exp_neg (-x), neg_neg]
      field_simp; ring
    rw [h2, Real.log_exp]
  continuous_toFun :=
    by
    refine
      Continuous.log
        (continuous_subtypeVal.div (continuous_const.sub continuous_subtypeVal) fun t =>
          ?_)
        fun t => ?_
    · have := t.property.2; exact (sub_pos.2 this).ne'
    · have h1 := t.property.1
      have h2 : 0 < 1 - (t : ℝ) := by linarith [t.property.2]
      positivity
  continuous_invFun := by fun_prop

theorem line_std {ℓ : ℝ → ℂ} (hℓ : IsClosedEmbedding ℓ) : ∃ k : ℂ ≃ₜ ℂ, ∀ x : ℝ, k (ℓ x) = x := by
  obtain ⟨a, ha⟩ := exists_not_mem hℓ
  have ha' : ∀ x, ℓ x - a ≠ 0 := fun x h => ha ⟨x, sub_eq_zero.1 h⟩
  -- the Jordan curve
  classical
  let J : ℝ → ℂ := fun t => if h : t ∈ Ioo (0 : ℝ) 1 then (ℓ (lg ⟨t, h⟩) - a)⁻¹ else 0
  have hJ : ∀ t : Ioo (0 : ℝ) 1, J t = (ℓ (lg t) - a)⁻¹ := fun t => dite_eq_left t.property
  have hJ0 : ∀ t, t ∉ Ioo (0 : ℝ) 1 → J t = 0 := fun t ht => dite_eq_right ht
  have hlim : Tendsto (fun x => (ℓ x - a)⁻¹) (cocompact ℝ) (𝓝 0) := by
    refine tendsto_inv₀_cobounded.comp ?_
    rw [Metric.cobounded_eq_cocompact]
    exact (Homeomorph.subRight a).isClosedEmbedding.tendsto_cocompact.comp hℓ.tendsto_cocompact
  have hJc : Continuous J := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · refine ContinuousOn.continuousAt ?_ (isOpen_Ioo.mem_nhds ht)
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((hℓ.continuous.comp lg.continuous).sub continuous_const).inv₀ (fun _ => ha' _)
          |>.congr fun t => (hJ t).symm
    · rw [ContinuousAt, hJ0 t ht, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨K, hK, hKε⟩ := mem_cocompact.1 (hlim.eventually (ball_mem_nhds 0 hε))
      have h1 : IsCompact (Subtype.val '' (lg ⁻¹' K)) := ((lg.isCompact_preimage).2 hK).image
          continuous_subtypeVal
      have h2 : t ∈ (Subtype.val '' (lg ⁻¹' K))ᶜ := by rintro ⟨s, -, rfl⟩; exact ht s.property
      filter_upwards [h1.isClosed.isOpen_compl.mem_nhds h2] with s hs
      by_cases hs' : s ∈ Ioo (0 : ℝ) 1
      · rw [show J s = _ from hJ ⟨s, hs'⟩]
        exact hKε fun hK' => hs ⟨⟨s, hs'⟩, hK', rfl⟩
      · rw [hJ0 s hs', dist_self]; exact hε
  have hJi : InjOn J (Ico 0 1) := by
    have h1 : ∀ s ∈ Ico (0 : ℝ) 1, s ≠ 0 → s ∈ Ioo (0 : ℝ) 1 := fun s hs h => ⟨lt_of_le_of_ne hs.1
        (Ne.symm h), hs.2⟩
    have h2 : ∀ s ∈ Ico (0 : ℝ) 1, s ≠ 0 → J s ≠ 0 :=
      fun s hs h => by rw [show J s = _ from hJ ⟨s, h1 s hs h⟩]; exact inv_ne_zero (ha' _)
    have h3 : J 0 = 0 := hJ0 0 (by simp)
    intro s hs t ht e
    by_cases h4 : s = 0
    · by_contra h5
      rw [h4, h3] at e
      exact h2 t ht (fun h => h5 (h4.trans h.symm)) e.symm
    by_cases h5 : t = 0
    · rw [h5, h3] at e; exact absurd e (h2 s hs h4)
    rw [show J s = _ from hJ ⟨s, h1 s hs h4⟩, show J t = _ from hJ ⟨t, h1 t ht h5⟩] at e
    exact congrArg Subtype.val (lg.injective (hℓ.injective (sub_left_injective (inv_injective e))))
  obtain ⟨h, hh⟩ := schoenflies J hJc.continuousOn (by rw [hJ0 0 (by simp), hJ0 1 (by simp)]) hJi
  -- the point `ω` of the circle over `0`
  obtain ⟨ω, hω, hω0⟩ : ∃ ω ∈ sphere (0 : ℂ) 1, h ω = 0 := by
    have : (0 : ℂ) ∈ h '' sphere 0 1 := by rw [hh]; exact ⟨0, by simp, hJ0 0 (by simp)⟩
    exact this
  have hω1 : ω ≠ 0 := by rintro rfl; simp at hω
  have hωn : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.1 hω
  have hsym : h.symm 0 = ω := by rw [← hω0, h.symm_apply_apply]
  let G : ℂ → ℂ := fun v => -I - 2 * I * ω * (h.symm v - ω)⁻¹
  let G' : ℂ → ℂ := fun v => a + (h (ω * (1 - 2 * I * v)))⁻¹
  have hinf : Tendsto (fun v : ℂ => v⁻¹) (cocompact ℂ) (𝓝 0) :=
      by rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
  have hG : Tendsto G (cocompact ℂ) (𝓝 (-I)) := by
    have h1 : Tendsto (fun v => (h.symm v - ω)⁻¹) (cocompact ℂ) (𝓝 0) := hinf.comp
        ((Homeomorph.subRight ω).isClosedEmbedding.tendsto_cocompact.comp
        h.symm.isClosedEmbedding.tendsto_cocompact)
    have h2 := (tendsto_const_nhds (x := -I)).sub ((tendsto_const_nhds (x := 2 * I * ω)).mul h1)
    rwa [mul_zero, sub_zero] at h2
  have hG' : Tendsto G' (cocompact ℂ) (𝓝 a) := by
    have e1 : IsClosedEmbedding fun v : ℂ => h (ω * (1 - 2 * I * v)) := by
      have : (fun v : ℂ => h (ω * (1 - 2 * I * v))) = h ∘ (Homeomorph.mulLeft₀ ω hω1)
          ∘ (Homeomorph.subLeft (1 : ℂ)) ∘ (Homeomorph.mulLeft₀ (2 * I) (by simp)) := by ext v; simp
      rw [this]
      exact h.isClosedEmbedding.comp ((Homeomorph.isClosedEmbedding _).comp
          ((Homeomorph.isClosedEmbedding _).comp (Homeomorph.isClosedEmbedding _)))
    have h2 := (tendsto_const_nhds (x := a)).add (hinf.comp e1.tendsto_cocompact)
    rwa [add_zero] at h2
  have hne : ∀ v, v ≠ 0 → h.symm v - ω ≠ 0 := fun v hv e => hv (h.symm.injective ((sub_eq_zero.1
      e).trans hsym.symm))
  have hne' : ∀ v, v ≠ 0 → h (ω * (1 - 2 * I * v)) ≠ 0 := fun v hv e => by
    have h1 := h.injective (e.trans hω0.symm)
    have h2 : ω * (2 * I * v) = 0 := by linear_combination -h1
    simp [hω1, hv] at h2
  let k₀ : ℂ ≃ₜ ℂ :=
    { toFun := update (fun w => G (w - a)⁻¹) a (-I)
      invFun := update (fun u => G' (u - (-I))⁻¹) (-I) a
      left_inv := fun w => by
        by_cases hw : w = a
        · rw [hw, update_self, update_self]
        · have h1 := hne _ (inv_ne_zero (sub_ne_zero.2 hw))
          have h2 : G (w - a)⁻¹ - (-I) = -(2 * I * ω * (h.symm (w - a)⁻¹ - ω)⁻¹) :=
              by simp only [G]; ring
          have h3 : G (w - a)⁻¹ ≠ -I := by rw [← sub_ne_zero, h2]; simp [hω1, h1]
          rw [update_of_ne hw, update_of_ne h3, h2]
          simp only [G']
          have h4 : ω * (1 - 2 * I * (-(2 * I * ω * (h.symm (w - a)⁻¹ - ω)⁻¹))⁻¹) =
              h.symm (w - a)⁻¹ := by field_simp; ring
          rw [h4, h.apply_symm_apply, inv_inv]; ring
      right_inv := fun u => by
        by_cases hu : u = -I
        · rw [hu, update_self, update_self]
        · have h0 := inv_ne_zero (sub_ne_zero.2 hu)
          have h1 := hne' _ h0
          have h2 : G' (u - (-I))⁻¹ - a = (h (ω * (1 - 2 * I * (u - (-I))⁻¹)))⁻¹ :=
              by simp only [G']; ring
          have h3 : G' (u - (-I))⁻¹ ≠ a := by rw [← sub_ne_zero, h2]; exact inv_ne_zero h1
          rw [update_of_ne hu, update_of_ne h3, h2, inv_inv]
          simp only [G, h.symm_apply_apply]
          have h4 := sub_ne_zero.2 hu
          have h5 : ω * (1 - 2 * I * (u - (-I))⁻¹) - ω = -(ω * (2 * I * (u - (-I))⁻¹)) := by ring
          rw [h5]; field_simp; ring
      continuous_toFun := cont_upd hG fun w hw => by
        have h1 := hne _ (inv_ne_zero (sub_ne_zero.2 hw))
        exact continuousAt_const.sub (continuousAt_const.mul ((h.symm.continuous.continuousAt.sub
            continuousAt_const).inv₀ h1))
      continuous_invFun := cont_upd hG' fun u hu => by
        have h1 := hne' _ (inv_ne_zero (sub_ne_zero.2 hu))
        exact continuousAt_const.add ((h.continuous.comp (by fun_prop)).continuousAt.inv₀ h1) }
  -- the circle goes to the real line
  have hk : ∀ w, w ≠ a → k₀ w = -I - 2 * I * ω * (h.symm (w - a)⁻¹ - ω)⁻¹ := fun w hw => by
    change update (fun w => G (w - a)⁻¹) a (-I) w = _
    rw [update_of_ne hw]
  have hcirc : ∀ w, w ≠ a → (‖h.symm (w - a)⁻¹‖ = 1 ↔ (k₀ w).im = 0) := fun w hw => by
    have h1 := hne _ (inv_ne_zero (sub_ne_zero.2 hw))
    set ζ := h.symm (w - a)⁻¹
    have h2 : (k₀ w + I) * (ζ - ω) = -(2 * I * ω) := by
      have e1 : k₀ w = -I - 2 * I * ω * (ζ - ω)⁻¹ := hk w hw
      have e2 := inv_mul_cancel₀ h1
      rw [e1]; linear_combination (-2 * I * ω) * e2
    have h3 : k₀ w + I ≠ 0 := fun e => by rw [e, zero_mul] at h2; simp [hω1] at h2
    have h4 : (k₀ w + I) * ζ = ω * (k₀ w - I) := by linear_combination h2
    have h5 : ‖k₀ w + I‖ * ‖ζ‖ = ‖k₀ w - I‖ := by rw [← norm_mul, h4, norm_mul, hωn, one_mul]
    have h6 : ‖k₀ w + I‖ ^ 2 - ‖k₀ w - I‖ ^ 2 = 4 * (k₀ w).im := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]; simp; ring
    constructor
    · intro e; rw [e, mul_one] at h5; rw [h5] at h6; linarith
    · intro e
      rw [e, mul_zero, sub_eq_zero] at h6
      have h7 := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h6
      rw [← h7] at h5
      exact mul_left_cancel₀ (norm_ne_zero_iff.2 h3) (h5.trans (mul_one _).symm)
  have hre : ∀ x, k₀ (ℓ x) = ((k₀ (ℓ x)).re : ℂ) := fun x => by
    refine Complex.ext rfl ?_
    rw [ofReal_im, ← hcirc _ (sub_ne_zero.1 (ha' x))]
    have h1 : (ℓ x - a)⁻¹ ∈ h '' sphere 0 1 := by
      rw [hh]; refine ⟨lg.symm x, ⟨(lg.symm x).property.1.le, (lg.symm x).property.2.le⟩, ?_⟩
      rw [hJ, lg.apply_symm_apply]
    obtain ⟨ζ, hζ, e⟩ := h1
    rw [← e, h.symm_apply_apply]; exact mem_sphere_zero_iff_norm.1 hζ
  let φ : ℝ → ℝ := fun x => (k₀ (ℓ x)).re
  have hφ : IsClosedEmbedding φ := by
    have h1 : IsClosedEmbedding (((↑) : ℝ → ℂ) ∘ φ) := by
      have : ((↑) : ℝ → ℂ) ∘ φ = k₀ ∘ ℓ := funext fun x => (hre x).symm
      rw [this]; exact k₀.isClosedEmbedding.comp hℓ
    refine ⟨h1.isEmbedding.of_comp (continuous_re.comp (k₀.continuous.comp hℓ.continuous))
        continuous_ofReal, ?_⟩
    have h2 : range φ = ((↑) : ℝ → ℂ) ⁻¹' range (((↑) : ℝ → ℂ) ∘ φ) := by rw [range_comp,
        preimage_image_eq _ ofReal_injective]
    rw [h2]; exact h1.isClosed_range.preimage continuous_ofReal
  have hφs : Surjective φ := fun u => by
    have hu : k₀.symm u ≠ a := fun e => by
      have h1 : k₀ a = u := by rw [← e, k₀.apply_symm_apply]
      have h2 : k₀ a = -I := by
        change update (fun w => G (w - a)⁻¹) a (-I) a = _
        rw [update_self]
      have h3 := congrArg Complex.im (h1.symm.trans h2)
      simp at h3
    have h1 := (hcirc _ hu).2 (by rw [k₀.apply_symm_apply, ofReal_im])
    have h2 : (k₀.symm u - a)⁻¹ ∈ J '' Icc 0 1 := by rw [← hh]; exact ⟨_,
        mem_sphere_zero_iff_norm.2 h1, h.apply_symm_apply _⟩
    obtain ⟨t, -, ht⟩ := h2
    have h3 : t ∈ Ioo (0 : ℝ) 1 := by
      by_contra h3; rw [hJ0 t h3] at ht
      exact inv_ne_zero (sub_ne_zero.2 hu) ht.symm
    rw [show J t = _ from hJ ⟨t, h3⟩] at ht
    refine ⟨lg ⟨t, h3⟩, ?_⟩
    change (k₀ (ℓ _)).re = u
    rw [sub_left_injective (inv_injective ht), k₀.apply_symm_apply, ofReal_re]
  let φh : ℝ ≃ₜ ℝ := hφ.isEmbedding.toHomeomorphOfSurjective hφs
  let k₁ : ℂ ≃ₜ ℂ := equivRealProdCLM.toHomeomorph.trans ((φh.symm.prodCongr (Homeomorph.refl
      ℝ)).trans equivRealProdCLM.toHomeomorph.symm)
  refine ⟨k₀.trans k₁, fun x => ?_⟩
  have h1 : φh.symm (φ x) = x := φh.symm_apply_apply x
  change k₁ (k₀ (ℓ x)) = x
  rw [hre x]
  refine Complex.ext ?_ ?_
  · change φh.symm ((φ x : ℂ)).re = _
    rw [ofReal_re, h1, ofReal_re]
  · change ((φ x : ℂ)).im = _
    rw [ofReal_im, ofReal_im]
end MLC.Sf
