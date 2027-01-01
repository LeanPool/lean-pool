/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Slices
public import LeanPool.LiYau.Form.Strong

/-! # A common space-time subsequence on expanding interior windows -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure X} [SFinite μ] {D : FormData μ F}
  {a b : ℝ} {O : Set X} {u : ℝ → X → ℝ} {f : ℝ → F}

theorem Lift.subsequence (hd : D.IsDirichlet) (ho : IsOpen O)
    (hu : D.Weak (Ioo a b) O u) (hf : D.Lift u (Icc a b) O f)
    {v : ℕ → ℝ → X → ℝ} (hv : ∀ n, D.Weak (trimmed a b n) O (v n))
    (he : ∀ n t, t ∈ trimmed a b n →
      ⇑(D.j (smoothTime f (kernel n) t)) =ᵐ[μ.restrict O] v n t) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ᵐ q ∂(volume : Measure ℝ).prod μ,
      q ∈ Ioo a b ×ˢ O → Tendsto (fun i => v (p i) q.1 q.2) atTop (𝓝 (u q.1 q.2)) := by
  let m := (volume : Measure ℝ).prod μ
  let e (n : ℕ) := (trimmed a b n ×ˢ O).indicator
    (fun q : ℝ × X => (v n q.1 q.2 - u q.1 q.2)^2)
  have hm (n : ℕ) : Measurable (e n) := by
    have hr := (bump n).rOut_pos
    have hw := hu.restrict (show IsOpen (trimmed a b n) from isOpen_Ioo) ho
      (Ioo_subset_Ioo (by linarith) (by linarith)) Subset.rfl
    convert ((hv n).1.sub hw.1).pow_const 2 using 1
    ext q
    by_cases h : q ∈ trimmed a b n ×ˢ O <;> simp [e,h]
  have bound (n : ℕ) : (∫⁻ q, ‖e n q‖ₑ ∂m) ≤
      ENNReal.ofReal (∫ t, ‖smoothTime f (kernel n) t - f t‖^2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (smoothTime_error hf.1 n).1
      (Eventually.of_forall fun _ => sq_nonneg _),lintegral_prod _ (hm n).eNorm.aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [hf.2] with t ht
    by_cases h : t ∈ trimmed a b n
    · have hr := (bump n).rOut_pos
      have ht' := ht (show t ∈ Icc a b from ⟨by linarith [h.1],by linarith [h.2]⟩)
      let d := smoothTime f (kernel n) t - f t
      obtain ⟨hi,hi'⟩ := sq_L2 (D.j d) EventuallyEq.rfl
      have hle : ‖D.j d‖^2 ≤ ‖d‖^2 := by rw [hd.graph]; exact le_add_of_nonneg_right (hd.nonneg d)
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hi'.trans_le hle))
      rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
      apply lintegral_mono_ae
      filter_upwards [ht',(ae_restrict_iff' ho.measurableSet).mp (he n t h),
        Lp.coeFn_sub (D.j (smoothTime f (kernel n) t)) (D.j (f t))] with x hu' hv' hx
      by_cases hx' : x ∈ O
      · simp only [e,indicator_of_mem (show (t,x) ∈ trimmed a b n ×ˢ O from ⟨h,hx'⟩),
          d,map_sub,hx,Pi.sub_apply,hu' hx',hv' hx',Real.eNorm_of_nonneg (sq_nonneg _),le_refl]
      simp [e,hx']
    simp [e,h]
  have ht : Tendsto (fun n => eLpNorm (e n - (0 : ℝ × X → ℝ)) 1 m) atTop (𝓝 0) := by
    simp only [sub_zero]
    have lim := ENNReal.tendsto_ofReal (smoothTime_L2 hf.1)
    rw [ENNReal.ofReal_zero] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => bot_le) fun n => ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (hm n).aestronglyMeasurable]
    exact bound n
  obtain ⟨p,hp,hlim⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ht).exists_seq_tendsto_ae
  refine ⟨p,hp,?_⟩
  filter_upwards [hlim] with q hq h
  have hr := radius_limit.comp hp.tendsto_atTop
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hr.eventually (gt_mem_nhds (sub_pos.mpr h.1.1)),
    hr.eventually (gt_mem_nhds (sub_pos.mpr h.1.2)),
    hq.eventually (gt_mem_nhds (show (0 : ℝ × X → ℝ) q
      < ε^2 from sq_pos_of_pos hε))] with i hi hi' hsmall
  change (bump (p i)).rOut < _ at hi hi'
  have hmem : q ∈ trimmed a b (p i) ×ˢ O := ⟨⟨by linarith,by linarith⟩,h.2⟩
  simp only [e,indicator_of_mem hmem] at hsmall
  rw [Real.dist_eq,abs_lt]
  constructor <;> nlinarith

end LiYau.FormData
