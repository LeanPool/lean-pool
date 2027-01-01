/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.HasPrimitives
public import LeanPool.MandelbrotLocalConnectivity.StripHarnack

/-! # Reflection across the axis, for Lemma 3.4 of [Jas26b]

`Half g x₀ T`: `g` is holomorphic with positive real part on `0 < Re s < 2x₀`, its real part tends
to
`0` at `Re s = 0`, and `g(s + iT) = g(s) + 2πi`. Then `g` extends holomorphically across the axis
(`Half.exists_lift`). No continuity of `g` at the axis is assumed: it follows from the bound
`Re g ≤ m Re s` and the Schwarz lemma, which make `g` Lipschitz. -/

@[expose] public section

open Set Filter Topology Complex Metric
open scoped Real ComplexConjugate Interval NNReal

namespace MLC.Harnack

/-- Painlevé: a continuous function on an open set, holomorphic off the imaginary axis, is
holomorphic. -/
lemma differentiableOn_of_off_axis {H : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn H U)
    (hd : ∀ s ∈ U, s.re ≠ 0 → DifferentiableAt ℂ H s) : DifferentiableOn ℂ H U := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).1 ⟨fun z w hzw => ?_, hc⟩
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  have hzw' : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U := hzw
  -- rectangles whose interior misses the axis
  have key : ∀ a b : ℝ, [[a, b]] ⊆ [[z.re, w.re]] → (0 : ℝ) ∉ Ioo (min a b) (max a b) →
      (∫ x : ℝ in a..b, H (x + z.im * I)) - (∫ x : ℝ in a..b, H (x + w.im * I)) +
      I • (∫ y : ℝ in z.im..w.im, H (b + y * I)) -
      I • (∫ y : ℝ in z.im..w.im, H (a + y * I)) = 0 := by
    intro a b hab h0
    have hsub : [[a, b]] ×ℂ [[z.im, w.im]] ⊆ U := fun s hs => hzw' ⟨hab hs.1, hs.2⟩
    have := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn H
      (a + z.im * I) (b + w.im * I) (by simpa using hc.mono hsub) (by
        intro s hs
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, add_im, mul_im, zero_add] at hs
        refine (hd s (hsub ⟨Ioo_subset_Icc_self hs.1, Ioo_subset_Icc_self hs.2⟩)
          fun h => h0 ?_).differentiableWithinAt
        have := hs.1
        rwa [mem_preimage, h] at this)
    simpa using this
  by_cases h0 : (0 : ℝ) ∈ Ioo (min z.re w.re) (max z.re w.re)
  · have h0' : (0 : ℝ) ∈ [[z.re, w.re]] := Ioo_subset_Icc_self h0
    have h1 := key z.re 0 (uIcc_subset_uIcc_left h0') (by
      rintro ⟨h1, h2⟩
      rcases lt_max_iff.1 h2 with h | h
      · rcases min_lt_iff.1 h1 with h' | h' <;> linarith
      · exact lt_irrefl _ h)
    have h2 := key 0 w.re (uIcc_subset_uIcc_right h0') (by
      rintro ⟨h1, h2⟩
      rcases lt_max_iff.1 h2 with h | h
      · exact lt_irrefl _ h
      · rcases min_lt_iff.1 h1 with h' | h' <;> linarith)
    have hi : ∀ y ∈ [[z.im, w.im]], ∀ a b : ℝ, [[a, b]] ⊆ [[z.re, w.re]] →
        IntervalIntegrable (fun x : ℝ => H (x + y * I)) MeasureTheory.volume a b := by
      intro y hy a b hab
      refine ContinuousOn.intervalIntegrable (hc.comp (by fun_prop) fun x hx => hzw' ⟨?_, ?_⟩)
      · simpa using hab hx
      · simpa using hy
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi z.im left_mem_uIcc _ _ (uIcc_subset_uIcc_left h0'))
        (hi z.im left_mem_uIcc _ _ (uIcc_subset_uIcc_right h0')),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi w.im right_mem_uIcc _ _ (uIcc_subset_uIcc_left h0'))
        (hi w.im right_mem_uIcc _ _ (uIcc_subset_uIcc_right h0'))]
    linear_combination h1 + h2
  · exact key z.re w.re subset_rfl h0

/-- The hypotheses on the open half of the strip. -/
structure Half (g : ℂ → ℂ) (x₀ T : ℝ) : Prop where
  x₀_pos : 0 < x₀
  T_pos : 0 < T
  diff : DifferentiableOn ℂ g {s | 0 < s.re ∧ s.re < 2 * x₀}
  re_pos : ∀ s : ℂ, 0 < s.re → s.re < 2 * x₀ → 0 < (g s).re
  vanish : ∀ η > 0, ∃ δ > 0, ∀ s : ℂ, 0 < s.re → s.re < δ → s.re < 2 * x₀ → (g s).re ≤ η
  period : ∀ s : ℂ, 0 < s.re → s.re < 2 * x₀ → g (s + T * I) = g s + 2 * π * I

namespace Half
variable {g : ℂ → ℂ} {x₀ T : ℝ} (H : Half g x₀ T)
include H

lemma diffAt {s : ℂ} (h1 : 0 < s.re) (h2 : s.re < 2 * x₀) : DifferentiableAt ℂ g s :=
  H.diff.differentiableAt ((isOpen_Ioo.preimage continuous_re).mem_nhds ⟨h1, h2⟩)

/-- `Re g` is bounded away from the axis. -/
lemma bounded {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, δ ≤ s.re → s.re ≤ x₀ → (g s).re ≤ B := by
  have hx := H.x₀_pos
  have hT := H.T_pos
  have hK : IsCompact (Icc δ x₀ ×ℂ Icc 0 T) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := g)
    (H.diff.continuousOn.mono fun s hs => ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩)
  refine ⟨|B| + 1, by positivity, fun s h0 h1 => ?_⟩
  have hz : ∀ n : ℤ, (g (s + n * (T * I))).re = (g s).re := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have := H.period (s + n * (T * I)) (by simp; linarith) (by simp; linarith)
      rw [← ih]; push_cast at this ⊢
      rw [show s + (n + 1) * (T * I) = s + n * (T * I) + T * I by ring, this]; simp
    | pred n ih =>
      have := H.period (s + (-n - 1 : ℤ) * (T * I)) (by simp; linarith) (by simp; linarith)
      rw [← ih]; push_cast at this ⊢
      rw [show s + (-n - 1) * (T * I) + T * I = s + -n * (T * I) by ring] at this
      rw [this]; simp
  rw [← hz (-⌊s.im / T⌋)]
  have h2 := Int.floor_le (s.im / T)
  have h3 := Int.lt_floor_add_one (s.im / T)
  rw [le_div_iff₀ hT] at h2
  rw [div_lt_iff₀ hT] at h3
  refine (re_le_norm _).trans ((hB _ ⟨by simpa using ⟨h0, h1⟩, ?_⟩).trans
    (by linarith [le_abs_self B]))
  simp
  constructor <;> linarith

/-- `Re g` is at most linear in the distance to the axis. -/
lemma re_le_linear : ∃ m : ℝ, 0 < m ∧ ∀ s : ℂ, 0 < s.re → s.re ≤ x₀ → (g s).re ≤ m * s.re := by
  have hx := H.x₀_pos
  obtain ⟨B, hB0, hB⟩ := H.bounded hx
  refine ⟨B / x₀, by positivity, fun s h0 h1 => le_of_forall_pos_le_add fun η hη => ?_⟩
  set m := B / x₀
  have hm : 0 < m := by positivity
  obtain ⟨d, hd0, hd⟩ := H.vanish η hη
  set δ := min (d / 2) s.re
  have hδ : 0 < δ := lt_min (by linarith) h0
  have hδs : δ ≤ s.re := min_le_right _ _
  have hδd : δ < d := (min_le_left _ _).trans_lt (by linarith)
  rcases h1.eq_or_lt with h1' | h1'
  · have := hB s h1'.ge h1
    have e : m * s.re = B := by rw [h1']; exact div_mul_cancel₀ _ hx.ne'
    linarith
  have hδx : δ < x₀ := hδs.trans_lt h1'
  obtain ⟨B', -, hB'⟩ := H.bounded hδ
  let F : ℂ → ℂ := fun s => exp (g s - m * s)
  have hFn : ∀ s, ‖F s‖ = Real.exp ((g s).re - m * s.re) := fun s => by simp [F, Complex.norm_exp]
  have hFd : DiffContOnCl ℂ F (re ⁻¹' Ioo δ x₀) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [Complex.closure_preimage_re, closure_Ioo hδx.ne]
    intro z hz
    have := H.diffAt (s := z) (by linarith [hz.1]) (by linarith [hz.2])
    exact ((this.sub (differentiableAt_id.const_mul _)).cexp).differentiableWithinAt
  have key : ‖F s‖ ≤ Real.exp η := by
    refine PhragmenLindelof.vertical_strip hFd ?_ (fun z hz => ?_) (fun z hz => ?_) hδs h1
    · refine ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩
      refine Asymptotics.IsBigO.of_bound (Real.exp B') ?_
      refine eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_)
      rw [hFn]
      simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
      refine Real.exp_le_exp.2 ?_
      have h3 := hB' z hz.1.le hz.2.le
      have h4 : 0 < m * z.re := mul_pos hm (hδ.trans hz.1)
      linarith
    · rw [hFn, Real.exp_le_exp]
      have h3 := hd z (by rw [hz]; exact hδ) (by rw [hz]; exact hδd) (by rw [hz]; linarith)
      have h4 : 0 < m * z.re := mul_pos hm (by rw [hz]; exact hδ)
      linarith
    · rw [hFn, Real.exp_le_exp]
      have h3 := hB z hz.ge hz.le
      have e : m * z.re = B := by rw [hz]; exact div_mul_cancel₀ _ hx.ne'
      linarith
  rw [hFn, Real.exp_le_exp] at key
  linarith

/-- A continuous function agreeing with `g` near the axis. -/
lemma exists_continuous :
    ∃ h : ℂ → ℂ, Continuous h ∧ ∀ s : ℂ, 0 < s.re → s.re < x₀ → g s = h s :=
  by
  have hx := H.x₀_pos
  obtain ⟨m, hm, hlin⟩ := H.re_le_linear
  have hconv : Convex ℝ {s : ℂ | 0 < s.re ∧ s.re < x₀} :=
    (convex_Ioo 0 x₀).linear_preimage Complex.reLm
  have hbd : ∀ s ∈ {s : ℂ | 0 < s.re ∧ s.re < x₀}, ‖deriv g s‖₊ ≤ Real.toNNReal (2 * m) :=
    by
    rintro s ⟨h0, h1⟩
    have hball : ball s s.re ⊆ {s | 0 < s.re ∧ s.re < 2 * x₀} :=
      by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw
      have := abs_le.1 (abs_re_le_norm (w - s))
      simp at this
      constructor <;> linarith
    have h2 :=
      norm_deriv_le h0 (H.diff.mono hball) fun w hw => H.re_pos w (hball hw).1 (hball hw).2
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
    refine h2.trans ?_
    rw [div_le_iff₀ h0]
    linarith [hlin s h0 h1.le]
  have hlip :=
    hconv.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℂ)
      (fun s (hs : 0 < s.re ∧ s.re < x₀) => H.diffAt hs.1 (by linarith [hs.2])) hbd
  obtain ⟨h, hh, heq⟩ := hlip.extend_finite_dimension
  exact ⟨h, hh.continuous, fun s h0 h1 => heq ⟨h0, h1⟩⟩

/-- **Reflection.** `g` extends holomorphically across the axis, with all the properties used in
Lemma 3.4. -/
theorem exists_lift : ∃ G : ℂ → ℂ, Lift G x₀ x₀ T ∧ ∀ s : ℂ, 0 < s.re → G s = g s := by
  have hx := H.x₀_pos
  obtain ⟨h, hc, heq⟩ := H.exists_continuous
  -- the axis is in the closure of the region where `g = h`
  have hcl : ∀ s : ℂ, s.re = 0 → s ∈ closure (re ⁻¹' Ioo 0 x₀) := fun s hs => by
    rw [Complex.closure_preimage_re, closure_Ioo hx.ne]; exact ⟨hs.ge, hs.le.trans hx.le⟩
  have hre0 : ∀ s : ℂ, s.re = 0 → (h s).re = 0 := by
    intro s hs
    have hne : (𝓝[re ⁻¹' Ioo 0 x₀] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl s hs)
    have ht : Tendsto (fun z => (h z).re) (𝓝[re ⁻¹' Ioo 0 x₀] s) (𝓝 (h s).re) :=
      ((continuous_re.comp hc).tendsto s).mono_left nhdsWithin_le_nhds
    have hre : Tendsto (fun z : ℂ => z.re) (𝓝[re ⁻¹' Ioo 0 x₀] s) (𝓝 0) :=
      hs ▸ (continuous_re.tendsto s).mono_left nhdsWithin_le_nhds
    refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) ?_
    · obtain ⟨d, hd0, hd⟩ := H.vanish η hη
      rw [zero_add]
      refine le_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin, hre.eventually (gt_mem_nhds hd0)] with z hz hzd
      rw [← heq z hz.1 hz.2]
      exact hd z hz.1 hzd (by linarith [hz.2])
    · refine ge_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [← heq z hz.1 hz.2]
      exact (H.re_pos z hz.1 (by linarith [hz.2])).le
  have hper0 : ∀ s : ℂ, s.re = 0 → h (s + T * I) = h s + 2 * π * I := by
    intro s hs
    have he : EqOn (fun s => h (s + T * I)) (fun s => h s + 2 * π * I) (re ⁻¹' Ioo 0 x₀) := by
      intro z hz
      change h (z + T * I) = h z + 2 * π * I
      rw [← heq z hz.1 hz.2, ← heq _ (by simpa using hz.1) (by simpa using hz.2)]
      exact H.period z hz.1 (by linarith [hz.2])
    exact he.closure (hc.comp (by fun_prop)) (hc.add continuous_const) (hcl s hs)
  let r : ℂ → ℂ := fun s => -conj s
  have hrre : ∀ s, (r s).re = -s.re := fun s => by simp [r]
  let G : ℂ → ℂ := fun s => if 0 < s.re then g s else r (h (r s))
  have hGpos : ∀ s : ℂ, 0 < s.re → G s = g s := fun s hs => ite_eq_left hs
  have hGneg : ∀ s : ℂ, s.re < 0 → -x₀ < s.re → G s = r (g (r s)) := fun s hs hs' => by
    change (if _ then _ else _) = _
    rw [ite_eq_right (not_lt.2 hs.le), heq (r s) (by rw [hrre]; linarith) (by rw [hrre]; linarith)]
  have hG0 : ∀ s : ℂ, s.re = 0 → G s = h s := fun s hs => by
    have h1 : r s = s := by apply Complex.ext <;> simp [r, hs]
    change (if _ then _ else _) = _
    rw [ite_eq_right (by rw [hs]; exact lt_irrefl _), h1]
    apply Complex.ext <;> simp [r, hre0 s hs]
  -- continuity
  have hrc : Continuous r := continuous_conj.neg
  have hGc : ContinuousOn G {s | -x₀ < s.re ∧ s.re < 2 * x₀} := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_or_ge 0 s.re with hpos | hnp
    · refine (H.diffAt hpos hs.2).continuousAt.congr ?_
      filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hpos)] with z hz
      exact (hGpos z hz).symm
    · have hGlue : Continuous fun s : ℂ => if s.re ≤ 0 then r (h (r s)) else h s :=
        Continuous.if_le (hrc.comp (hc.comp hrc)) hc continuous_re continuous_const fun s hs => by
          have h1 : r s = s := by apply Complex.ext <;> simp [r, hs]
          rw [h1]; apply Complex.ext <;> simp [r, hre0 s hs]
      refine hGlue.continuousAt.congr ?_
      filter_upwards [(isOpen_Iio.preimage continuous_re).mem_nhds
        (show s.re < x₀ by linarith)] with z hz
      rcases lt_or_ge 0 z.re with h1 | h1
      · rw [ite_eq_right (not_le.2 h1), hGpos z h1, heq z h1 hz]
      · rw [ite_eq_left h1]; exact (ite_eq_right (not_lt.2 h1)).symm
  have hdiff : DifferentiableOn ℂ G {s | -x₀ < s.re ∧ s.re < 2 * x₀} := by
    refine differentiableOn_of_off_axis (isOpen_Ioo.preimage continuous_re) hGc fun s hs hs0 => ?_
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · have h1 : DifferentiableAt ℂ (fun z => -g (-z)) (conj s) := by
        have : DifferentiableAt ℂ g (-conj s) :=
          H.diffAt (by simpa using hneg) (by simp; linarith [hs.1])
        exact (this.comp (conj s) differentiableAt_id.neg).neg
      have h2 := h1.conj_conj
      rw [conj_conj] at h2
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioo.preimage continuous_re).mem_nhds
        (show s.re ∈ Ioo (-x₀) 0 from ⟨hs.1, hneg⟩)] with z hz
      rw [hGneg z hz.2 hz.1]
      simp [r]
    · refine (H.diffAt hpos hs.2).congr_of_eventuallyEq ?_
      filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hpos)] with z hz
      exact hGpos z hz
  refine ⟨G, ⟨hx, hx, H.T_pos, hdiff, fun s h0 h1 => by rw [hGpos s h0]; exact H.re_pos s h0 h1,
    fun s hs => by rw [hG0 s hs, hre0 s hs], fun s h0 h1 => ?_⟩, hGpos⟩
  rcases lt_trichotomy s.re 0 with hs | hs | hs
  · rw [hGneg s hs h0, hGneg _ (by simpa using hs) (by simpa using h0)]
    have e : r (s + T * I) = r s + T * I := by simp [r]; ring
    rw [e, H.period _ (by rw [hrre]; linarith) (by rw [hrre]; linarith)]
    have e2 : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2
    simp [r, e2]; ring
  · rw [hG0 s hs, hG0 _ (by simpa using hs), hper0 s hs]
  · rw [hGpos s hs, hGpos _ (by simpa using hs), H.period s hs h1]

end Half

/-- **Lemma 3.4 without boundary regularity.** `g`, `g₁` live on the open strip only. The circle map
is `a`, related to the boundary values of `g₁` and `g` (which exist by the first part). -/
theorem circle_map_deriv_le_of_half {g g₁ : ℂ → ℂ} {x₀ : ℝ} (H : Half g x₀ (2 * π))
    (H₁ : Half g₁ x₀ (4 * π)) :
    ∃ G G₁ : ℂ → ℂ, (∀ s : ℂ, 0 < s.re → G s = g s) ∧ (∀ s : ℂ, 0 < s.re → G₁ s = g₁ s) ∧
      ContinuousOn G {s | -x₀ < s.re ∧ s.re < 2 * x₀} ∧
      ContinuousOn G₁ {s | -x₀ < s.re ∧ s.re < 2 * x₀} ∧
      ∀ a : ℝ → ℝ, (∀ y : ℝ, a (G₁ (y * I)).im = (G (y * I)).im) →
        ∀ y a' : ℝ, HasDerivAt a a' (G₁ (y * I)).im →
          0 < a' ∧ a' ≤ 2 * Real.exp (12 * π / x₀) := by
  obtain ⟨G, hG, hGe⟩ := H.exists_lift
  obtain ⟨G₁, hG₁, hGe₁⟩ := H₁.exists_lift
  exact ⟨G, G₁, hGe, hGe₁, hG.diff.continuousOn, hG₁.diff.continuousOn,
    fun a ha y a' hd => circle_map_deriv_le hG hG₁ ha hd⟩

end MLC.Harnack
