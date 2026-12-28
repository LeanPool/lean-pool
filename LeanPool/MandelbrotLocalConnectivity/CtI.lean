/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Reflection
public import LeanPool.MandelbrotLocalConnectivity.Passage

/-!
# Boundary values along the vertical lines are uniform

`refl_unit`: let `Q` be holomorphic on the half `Re s > 0` of a rectangle around `0`, with `m ≤
|Q| ≤ 1`, and let `|Q(r + it)| → 1` as `r → 0+`, for each `t` separately. Then `|Q(s)| → 1` as `s
→ 0`.
Proof: `Q⋆(s) = 1 / conj Q(-conj s)` is holomorphic on the other half. The primitives of `Q` and
of `Q⋆` are Lipschitz, so they extend to the axis, and there they agree up to a constant, by
dominated
convergence. So together they are one holomorphic function near `0`
(`Harnack.differentiableOn_of_off_axis`), whose derivative extends `Q`.

`im_low`: the same for a map `Φ` of a rectangle into a strip: if the vertical lines start on the
lower boundary line, then `Im Φ → 0` at each interior point of the lower side. No injectivity.
-/

public section

open Set Filter Topology Complex Metric
open scoped Real ComplexConjugate NNReal

namespace MLC.Ct

/--
a bounded function on a convex open set has a primitive that extends continuously to the plane
-/
lemma exists_prim_ext {f : ℂ → ℂ} {G : Set ℂ} (hG : Convex ℝ G) (hGo : IsOpen G)
    (hd : DifferentiableOn ℂ f G) {C : ℝ} (hC : ∀ z ∈ G, ‖f z‖ ≤ C) :
    ∃ h : ℂ → ℂ, Continuous h ∧ ∀ z ∈ G, HasDerivAt h (f z) z :=
  by
  obtain ⟨F, hF⟩ := Passage.exists_primitive hG hGo hd
  have h1 :=
    hG.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℂ) (f := F) (C := C.toNNReal)
      (fun z hz => (hF z hz).differentiableAt) fun z hz => by
      rw [(hF z hz).deriv, ← NNReal.coe_le_coe, coe_nnNorm];
      exact (hC z hz).trans (Real.le_coe_toNNReal C)
  obtain ⟨h, h2, h3⟩ := h1.extend_finite_dimension
  refine ⟨h, h2.continuous, fun z hz => (hF z hz).congr_of_eventuallyEq ?_⟩
  filter_upwards [hGo.mem_nhds hz] with w hw using (h3 hw).symm

theorem refl_unit {Q : ℂ → ℂ} {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hd : DifferentiableOn ℂ Q (Ioo 0
  ρ ×ℂ Ioo (-ρ) ρ)) (hb : ∀ s ∈ Ioo 0 ρ ×ℂ Ioo (-ρ) ρ, m ≤ ‖Q s‖ ∧ ‖Q s‖ ≤ 1)
    (hl : ∀ t ∈ Ioo (-ρ) ρ, Tendsto (fun r : ℝ => ‖Q (r + t * I)‖) (𝓝[>] 0) (𝓝 1)) : Tendsto (fun s
      => ‖Q s‖) (𝓝[{s | 0 < s.re}] 0) (𝓝 1) := by
  set A : Set ℂ := Ioo 0 ρ ×ℂ Ioo (-ρ) ρ with hA
  set B : Set ℂ := Ioo (-ρ) 0 ×ℂ Ioo (-ρ) ρ with hB
  have Ao : IsOpen A := isOpen_Ioo.reProdIm isOpen_Ioo
  have Bo : IsOpen B := isOpen_Ioo.reProdIm isOpen_Ioo
  have Ac : Convex ℝ A := ((convex_Ioo _ _).linear_preimage Complex.reLm).inter ((convex_Ioo _
    _).linear_preimage Complex.imLm)
  have Bc : Convex ℝ B := ((convex_Ioo _ _).linear_preimage Complex.reLm).inter ((convex_Ioo _
    _).linear_preimage Complex.imLm)
  let Q' : ℂ → ℂ := fun s => (conj (Q (-conj s)))⁻¹
  have hr : ∀ s ∈ B, -conj s ∈ A := fun s hs => ⟨⟨by simpa using hs.1.2,
    by simpa using neg_lt.1 hs.1.1⟩, by simpa using hs.2⟩
  have Qne : ∀ s ∈ A, Q s ≠ 0 := fun s hs => norm_pos_iff.1 (hm.trans_le (hb s hs).1)
  have hd' : DifferentiableOn ℂ Q' B := fun s hs => by
    have h1 : DifferentiableAt ℂ (fun z => (Q (-z))⁻¹) (conj s) := by
      have h2 : DifferentiableAt ℂ Q (-conj s) := hd.differentiableAt (Ao.mem_nhds (hr s hs))
      exact (h2.comp (conj s) differentiableAt_id.neg).inv (Qne _ (hr s hs))
    have h2 := h1.conj_conj
    rw [conj_conj] at h2
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).differentiableWithinAt
    simp [Q']
  have hb' : ∀ s ∈ B, ‖Q' s‖ ≤ m⁻¹ := fun s hs => by
    simp only [Q', norm_inv, RCLike.norm_conj]
    exact inv_anti₀ hm (hb _ (hr s hs)).1
  obtain ⟨F, Fc, Fd⟩ := exists_prim_ext Ac Ao hd fun s hs => (hb s hs).2
  obtain ⟨G, Gc, Gd⟩ := exists_prim_ext Bc Bo hd' hb'
  -- integrals along vertical lines
  have line : ∀ (E : Set ℂ) (g H : ℂ → ℂ), DifferentiableOn ℂ g E → (∀ z ∈ E, HasDerivAt H (g z) z)
    → ∀ c t : ℝ, (∀ τ ∈ uIcc 0 t, (c + τ * I : ℂ) ∈ E) →
      IntervalIntegrable (fun τ : ℝ => g (c + τ * I)) MeasureTheory.volume 0 t ∧ (∫ τ in (0 : ℝ)..t,
        g (c + τ * I)) * I = H (c + t * I) - H c := by
    intro E g H h1 h2 c t h3
    have h4 : ContinuousOn (fun τ : ℝ => g (c + τ * I)) (uIcc 0 t) := h1.continuousOn.comp (by
      fun_prop) h3
    refine ⟨h4.intervalIntegrable, ?_⟩
    have h5 : ∀ τ ∈ uIcc 0 t, HasDerivAt (fun τ : ℝ => H (c + τ * I)) (g (c + τ * I) * I) τ :=
      fun τ hτ => by
      have h6 : HasDerivAt (fun t : ℝ => (c : ℂ) + t * I) (1 * I) τ := ((hasDerivAt_id
        τ).ofReal_comp.mul_const I).const_add _
      rw [one_mul] at h6
      exact HasDerivAt.comp τ (h2 _ (h3 τ hτ)) h6
    rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt h5
      (h4.mul continuousOn_const).intervalIntegrable]
    simp
  have key : ∀ t ∈ Ioo (-ρ) ρ, F (t * I) - F 0 = G (t * I) - G 0 := by
    intro t ht
    have hsub : ∀ τ ∈ uIcc 0 t, τ ∈ Ioo (-ρ) ρ := fun τ hτ => (ordConnected_Ioo.uIcc_subset (⟨by
      linarith, hρ⟩ : (0 : ℝ) ∈ Ioo (-ρ) ρ) ht) hτ
    have mA : ∀ r ∈ Ioo 0 ρ, ∀ τ ∈ uIcc 0 t, ((r : ℝ) + τ * I : ℂ) ∈ A := fun r hr τ hτ => ⟨by simpa
      using hr, by simpa using hsub τ hτ⟩
    have mB : ∀ r ∈ Ioo 0 ρ, ∀ τ ∈ uIcc 0 t, (((-r : ℝ) : ℂ) + τ * I : ℂ) ∈ B := fun r hr τ hτ =>
      ⟨⟨by simpa using hr.2, by simpa using hr.1⟩, by simpa using hsub τ hτ⟩
    have e1 : ∀ r ∈ Ioo 0 ρ, (∫ τ in (0 : ℝ)..t, (Q (r + τ * I) - Q' (((-r : ℝ) : ℂ) + τ * I)))
      * I = (F (r + t * I) - F r) - (G (((-r : ℝ) : ℂ) + t * I) - G ((-r : ℝ) : ℂ)) :=
      fun r hr => by
      obtain ⟨i1, i2⟩ := line A Q F hd Fd r t (mA r hr)
      obtain ⟨i3, i4⟩ := line B Q' G hd' Gd (-r) t (mB r hr)
      rw [intervalIntegral.integral_sub i1 i3, sub_mul, i2, i4]
    have e2 : ∀ r τ : ℝ, Q' (((-r : ℝ) : ℂ) + τ * I) = (conj (Q (r + τ * I)))⁻¹ := fun r τ => by
      simp only [Q']; congr 3; simp [add_comm]
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 ρ := Ioo_mem_nhdsGT hρ
    have l1 : Tendsto (fun r : ℝ => ∫ τ in (0 : ℝ)..t, (Q (r + τ * I) - Q' (((-r : ℝ) : ℂ)
      + τ * I))) (𝓝[>] 0) (𝓝 (∫ _ in (0 : ℝ)..t, (0 : ℂ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1 + m⁻¹)
        ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [hev] with r hr
        obtain ⟨i1, -⟩ := line A Q F hd Fd r t (mA r hr)
        obtain ⟨i3, -⟩ := line B Q' G hd' Gd (-r) t (mB r hr)
        exact (i1.sub i3).def'.aestronglyMeasurable
      · filter_upwards [hev] with r hr
        refine Eventually.of_forall fun τ hτ => (norm_sub_le _ _).trans (add_le_add (hb _ (mA r hr τ
          (uIoc_subset_uIcc hτ))).2 (hb' _ (mB r hr τ (uIoc_subset_uIcc hτ))))
      · refine Eventually.of_forall fun τ hτ => ?_
        have h1 := hl τ (hsub τ (uIoc_subset_uIcc hτ))
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h2 : Tendsto (fun r : ℝ => ‖Q (r + τ * I)‖⁻¹ - ‖Q (r + τ * I)‖) (𝓝[>] 0) (𝓝 (1⁻¹ - 1))
          := (h1.inv₀ one_ne_zero).sub h1
        rw [inv_one, sub_self] at h2
        refine h2.congr' ?_
        filter_upwards [hev] with r hr
        have h3 := mA r hr τ (uIoc_subset_uIcc hτ)
        obtain ⟨h4, h5⟩ := hb _ h3
        have h6 := Qne _ h3
        rw [e2]
        set q := Q (r + τ * I)
        have hq : 0 < ‖q‖ := norm_pos_iff.2 h6
        have h7 : q - (conj q)⁻¹ = -((‖q‖⁻¹ - ‖q‖ : ℝ) : ℂ) * (q / ‖q‖) := by
          have h8 : conj q * q = (‖q‖ : ℂ) ^ 2 :=
            by rw [mul_comm, mul_conj, normSq_eq_norm_sq]; push_cast; ring
          have h9 : conj q ≠ 0 := by simpa using h6
          have h10 : (‖q‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
          have h11 : (conj q)⁻¹ = q / (‖q‖ : ℂ) ^ 2 := by rw [← h8]; field_simp
          rw [h11]; push_cast; field_simp; ring
        rw [h7, norm_mul, norm_neg, norm_real, norm_div, norm_real, norm_norm, div_self hq.ne',
          mul_one, Real.norm_of_nonneg]
        linarith [(one_le_inv₀ hq).2 h5]
    rw [intervalIntegral.integral_zero] at l1
    have l2 : Tendsto (fun r : ℝ => (F (r + t * I) - F r) - (G (((-r : ℝ) : ℂ) + t * I)
      - G ((-r : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 ((F (t * I) - F 0) - (G (t * I) - G 0))) := by
      have : Continuous fun r : ℝ => (F (r + t * I) - F r) - (G (((-r : ℝ) : ℂ) + t * I)
        - G ((-r : ℝ) : ℂ)) := by fun_prop
      exact (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    have l3 := (l1.mul_const I).congr' (by filter_upwards [hev] with r hr using e1 r hr)
    rw [zero_mul] at l3
    exact sub_eq_zero.1 (tendsto_nhds_unique l2 l3)
  -- one function on the rectangle
  have Po : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  let E : ℂ → ℂ := fun s => if 0 < s.re then F s else G s + (F 0 - G 0)
  let R : Set ℂ := Ioo (-ρ) ρ ×ℂ Ioo (-ρ) ρ
  have Ro : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  have m0 : (0 : ℂ) ∈ R := ⟨by simpa using hρ, by simpa using hρ⟩
  have Ep : ∀ s : ℂ, 0 < s.re → E s = F s := fun s hs => ite_eq_left hs
  have En : ∀ s : ℂ, ¬ 0 < s.re → E s = G s + (F 0 - G 0) := fun s hs => ite_eq_right hs
  have Eax : ∀ s ∈ R, s.re = 0 → F s = G s + (F 0 - G 0) := fun s hs h => by
    have h1 : s = (s.im : ℂ) * I := by apply Complex.ext <;> simp [h]
    have := key s.im hs.2
    rw [← h1] at this; linear_combination this
  have Ec : ContinuousOn E R := fun s hs => by
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_trichotomy s.re 0 with h | h | h
    · refine (by fun_prop : Continuous fun s => G s + (F 0 - G 0)).continuousAt.congr ?_
      filter_upwards [(isOpen_Iio.preimage continuous_re).mem_nhds h] with z hz using (En z
        (not_lt.2 (le_of_lt hz))).symm
    · have h1 : E s = F s := by rw [En s (by rw [h]; exact lt_irrefl _), Eax s hs h]
      rw [ContinuousAt, h1, ← nhdsWithin_univ, ← compl_union_self {z : ℂ | 0 < z.re},
        nhdsWithin_union]
      refine Tendsto.sup ?_ ?_
      · rw [Eax s hs h]
        refine ((by fun_prop : Continuous fun s => G s + (F 0 - G 0)).tendsto s |>.mono_left
          nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz using (En z hz).symm
      · refine (Fc.tendsto s |>.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz using (Ep z hz).symm
    · refine Fc.continuousAt.congr ?_
      filter_upwards [Po.mem_nhds h] with z hz using (Ep z hz).symm
  have Ed : ∀ s ∈ A, HasDerivAt E (Q s) s := fun s hs => (Fd s hs).congr_of_eventuallyEq (by
    filter_upwards [Po.mem_nhds hs.1.1] with z hz using Ep z hz)
  have Edi : DifferentiableOn ℂ E R := Harnack.differentiableOn_of_off_axis Ro Ec fun s hs h => by
    rcases lt_or_gt_of_ne h with h | h
    · refine (((Gd s ⟨⟨hs.1.1, h⟩, hs.2⟩).add_const (F 0 - G 0)).congr_of_eventuallyEq
      ?_).differentiableAt
      filter_upwards [(isOpen_Iio.preimage continuous_re).mem_nhds h] with z hz using En z (not_lt.2
        (le_of_lt hz))
    · exact (Ed s ⟨⟨h, hs.1.2⟩, hs.2⟩).differentiableAt
  have Dc : ContinuousAt (deriv E) 0 := (Edi.deriv Ro).continuousOn.continuousAt (Ro.mem_nhds m0)
  have e3 : ∀ᶠ s in 𝓝[{s : ℂ | 0 < s.re}] 0, ‖deriv E s‖ = ‖Q s‖ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ro.mem_nhds m0)] with s h1 h2
    rw [(Ed s ⟨⟨h1, h2.1.2⟩, h2.2⟩).deriv]
  have l4 : Tendsto (fun s => ‖Q s‖) (𝓝[{s : ℂ | 0 < s.re}] 0) (𝓝 ‖deriv E 0‖) :=
    (Dc.norm.tendsto.mono_left nhdsWithin_le_nhds).congr' e3
  have l5 : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝[{s : ℂ | 0 < s.re}] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left
      nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with r hr; simpa using hr⟩
  have l6 := hl 0 ⟨by linarith, hρ⟩
  simp only [ofReal_zero, zero_mul, add_zero] at l6
  rwa [tendsto_nhds_unique (l4.comp l5) l6] at l4

/-- **The vertical lines start uniformly.** -/
theorem im_low {Φ : ℂ → ℂ} {a b h x₀ : ℝ} (hd : DifferentiableOn ℂ Φ (Ioo a b ×ℂ Ioo 0 1))
    (hb : ∀ w ∈ Ioo a b ×ℂ Ioo 0 1, (Φ w).im ∈ Ioo 0 h)
    (hl : ∀ x ∈ Ioo a b, Tendsto (fun y : ℝ => (Φ (x + y * I)).im) (𝓝[>] 0) (𝓝 0))
    (hx : x₀ ∈ Ioo a b) : Tendsto (fun w => (Φ w).im) (𝓝[{w | 0 < w.im}] (x₀ : ℂ)) (𝓝 0) :=
  by
  obtain ⟨ρ, h0, h1⟩ : ∃ ρ > 0, ρ ≤ 1 ∧ a ≤ x₀ - ρ ∧ x₀ + ρ ≤ b :=
    ⟨min 1 (min (x₀ - a) (b - x₀)),
      lt_min one_pos (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)), min_le_left _ _, by
      linarith [(min_le_right 1 (min (x₀ - a) (b - x₀))).trans (min_le_left _ _)], by
      linarith [(min_le_right 1 (min (x₀ - a) (b - x₀))).trans (min_le_right _ _)]⟩
  obtain ⟨h2, h3, h4⟩ := h1
  have m1 : ∀ s ∈ Ioo 0 ρ ×ℂ Ioo (-ρ) ρ, (x₀ + I * s : ℂ) ∈ Ioo a b ×ℂ Ioo 0 1 :=
    fun s hs => by
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hs
    refine ⟨?_, ?_⟩
    · have : (x₀ + I * s : ℂ).re = x₀ - s.im := by simp [sub_eq_add_neg]
      rw [mem_preimage, this]; constructor <;> linarith
    · have : (x₀ + I * s : ℂ).im = s.re := by simp
      rw [mem_preimage, this]; exact ⟨k1, by linarith⟩
  have e1 : ∀ w, ‖exp (I * Φ w)‖ = Real.exp (-(Φ w).im) := fun w => by rw [norm_exp]; simp
  have key :=
    refl_unit (Q := fun s => exp (I * Φ (x₀ + I * s))) h0 (Real.exp_pos (-h))
      (((hd.comp (by fun_prop) m1).const_mul I).cexp)
      (fun s hs => by
        have := hb _ (m1 s hs)
        rw [e1];
        exact
          ⟨Real.exp_le_exp.2 (by linarith [this.2]),
            Real.exp_le_one_iff.2 (by linarith [this.1])⟩)
      fun t ht =>
      by
      have k1 := hl (x₀ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have k2 := (Real.continuous_exp.tendsto _).comp k1.neg
      rw [neg_zero, Real.exp_zero] at k2
      refine k2.congr fun r => ?_
      rw [e1, Function.comp_apply]; congr 4; push_cast;
      linear_combination (-t : ℂ) * I_mul_I
  have k3 :
    Tendsto (fun w : ℂ => -I * (w - x₀)) (𝓝[{w | 0 < w.im}] (x₀ : ℂ))
      (𝓝[{s | 0 < s.re}] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨((by fun_prop : Continuous fun w : ℂ => -I * (w - x₀)).tendsto' _ _
              (by simp)).mono_left
          nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with w hw; simpa using hw⟩
  have k4 := ((Real.continuousAt_log one_ne_zero).tendsto.comp (key.comp k3)).neg
  rw [Real.log_one, neg_zero] at k4
  refine k4.congr fun w => ?_
  simp only [Function.comp_apply]
  rw [e1, Real.log_exp, neg_neg]
  congr 3; linear_combination (-(w - x₀)) * I_mul_I

end MLC.Ct
