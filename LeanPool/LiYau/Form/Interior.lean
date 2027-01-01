/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Regularize

/-! # Continuous time derivatives of local weak approximants -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace LiYau.FormData

variable {X : Type*} [MetricSpace X] {J K : Set ℝ} {O : Set X}
  {v : ℝ → X → ℝ} {η : ℝ → ℝ}

omit [MetricSpace X] in
private lemma localize (t : ℝ) (x : X) (ht : ∀ s, t - s ∈ tsupport η → s ∈ J) :
    moll η v t x = ∫ s in J, η (t-s) * v s x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => by
    have hz : η (t-s) = 0 := by
      by_contra hn
      exact hs (ht s (subset_closure hn))
    simp [hz])]
  rfl

lemma moll_cont (hc : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (J ×ˢ closure O))
    (hj : IsCompact J) (ho : IsCompact (closure O)) (hk : HasCompactSupport η)
    (hη : Continuous η) (hs : ∀ t ∈ K, ∀ s, t-s ∈ tsupport η → s ∈ J) :
    ContinuousOn (fun q : ℝ × X => moll η v q.1 q.2) (K ×ˢ O) := by
  obtain ⟨B,hB⟩ := (hj.prod ho).exists_bound_of_continuousOn hc
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hη
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict J) := ⟨by simpa using hj.measure_lt_top⟩
  let g := fun q : ℝ × X => fun s => η (q.1-s)*v s q.2
  have h : ContinuousOn (fun q => ∫ s in J, g q s) (K ×ˢ O) := by
    refine continuousOn_of_dominated (F := g) ?_ ?_ (integrable_const (C*B)) ?_
    · intro q hq
      have hh : ContinuousOn (g q) J :=
        (hη.comp (show Continuous (fun s => q.1-s) by fun_prop)).continuousOn.mul
          (hc.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun _ h => ⟨h,subset_closure hq.2⟩))
      exact hh.aestronglyMeasurable hj.measurableSet
    · intro q hq
      filter_upwards [ae_restrict_mem hj.measurableSet] with s h
      unfold g
      rw [norm_mul]
      exact mul_le_mul (hC _) (hB (s,q.2) ⟨h,subset_closure hq.2⟩) (norm_nonneg _)
        ((norm_nonneg _).trans (hC 0))
    · filter_upwards [ae_restrict_mem hj.measurableSet] with s h
      exact (hη.comp (show Continuous (fun q : ℝ × X => q.1-s) by fun_prop)).continuousOn.mul
        (hc.comp (continuous_const.prodMk continuous_snd).continuousOn
          (fun _ hq => ⟨h,subset_closure hq.2⟩))
  exact h.congr fun q hq => localize _ _ (hs _ hq.1)

lemma moll_deriv (hc : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (J ×ˢ closure O))
    (hj : IsCompact J) (hk : HasCompactSupport η) (hη : ContDiff ℝ ∞ η)
    (hK : IsOpen K) (hs : ∀ t ∈ K, ∀ s, t-s ∈ tsupport η → s ∈ J)
    {t : ℝ} (ht : t ∈ K) {x : X} (hx : x ∈ O) :
    HasDerivAt (fun r => moll η v r x) (moll (deriv η) v t x) t := by
  let w := J.indicator (fun s => v s x)
  have hc' : ContinuousOn (fun s => v s x) J :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ h => ⟨h,subset_closure hx⟩)
  have hi : Integrable w volume :=
    (hc'.integrableOn_compact hj).integrable_indicator hj.measurableSet
  have eq (ψ : ℝ → ℝ) (hp : tsupport ψ ⊆ tsupport η) (r : ℝ) (hr : r ∈ K) :
      moll ψ v r x = smoothTime w ψ r := by
    rw [localize r x (fun s h => hs r hr s (hp h)),← integral_indicator hj.measurableSet,
      smoothTime_eq]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases h : s ∈ J <;> simp [h,w,smul_eq_mul]
  rw [eq _ tsupport_deriv_subset t ht]
  have hd := hk.hasDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
    hi.locallyIntegrable (hη.of_le (by simp)) t
  have eventuallyIn : ∀ᶠ r in 𝓝 t, r ∈ K := hK.mem_nhds ht
  exact hd.congr_of_eventuallyEq (eventuallyIn.mono fun r h => eq η Subset.rfl r h)

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {D : FormData μ F}
  {I : Set ℝ} {U : Set X} {u : ℝ → X → ℝ}

theorem Weak.moll_interior (hw : D.Weak I U u)
    (hm : Measurable (fun q : ℝ × X => u q.1 q.2))
    (hz : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (I ×ˢ U)) :
    let w := fun n k => moll (iteratedDeriv k (kernel n)) u
      ∀ a b c d : ℝ, Icc a b ⊆ I → a < c → d < b →
      ∀ V : Set X, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
      ∀ᶠ n in atTop, ∀ k : ℕ, D.Weak (Ioo c d) V (w n k) ∧
        D.SmoothLift (Ioo c d) V (w n k) ∧
        ContinuousOn (fun q : ℝ × X => w n k q.1 q.2) (Ioo c d ×ˢ V) ∧
        ∀ t ∈ Ioo c d, ∀ x ∈ V, HasDerivAt (fun s => w n k s x) (w n (k+1) t x) t := by
  dsimp only
  intro a b c d hI ha hb V ho hO hU
  filter_upwards [hw.regularize hm hz ho hO hU hI ha hb,
    radius_limit.eventually (gt_mem_nhds (sub_pos.mpr ha)),
    radius_limit.eventually (gt_mem_nhds (sub_pos.mpr hb))] with n hn hn' hn''
  intro k
  have hh := kernel_derivatives n k
  have hs (t : ℝ) (ht : t ∈ Ioo c d) (s : ℝ) (h : t-s ∈ tsupport (iteratedDeriv k (kernel n))) :
      s ∈ Icc a b := by
    have h' := hh.2.2 h
    rw [kernel, ContDiffBump.tsupport_normed_eq, Metric.mem_closedBall,
      Real.dist_eq, sub_zero, abs_le] at h'
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hbox := hz.mono (prod_mono hI hU)
  refine ⟨(hn k).1,(hn k).2,moll_cont hbox isCompact_Icc hO hh.1 hh.2.1.continuous hs,?_⟩
  intro t ht x hx
  rw [iteratedDeriv_succ]
  exact moll_deriv hbox isCompact_Icc hh.1 hh.2.1 isOpen_Ioo hs ht hx

/-- Starting with the integrated equation and a continuous version, construct
one sequence for every interior box. Each time derivative is jointly continuous
and weakly caloric there once the kernel fits inside the time margin. -/
theorem Weak.approximants (hw : D.Weak I U u) (hi : IsOpen I) (hu : IsOpen U)
    (hc : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (I ×ˢ U))
    (he : ∀ᵐ q ∂((volume : Measure ℝ).prod μ).restrict (I ×ˢ U), u q.1 q.2 = v q.1 q.2) :
    ∃ w : ℕ → ℕ → ℝ → X → ℝ,
      TendstoLocallyUniformlyOn (fun n (q : ℝ × X) => w n 0 q.1 q.2)
        (fun q => v q.1 q.2) atTop (I ×ˢ U) ∧
      ∀ a b c d : ℝ, Icc a b ⊆ I → a < c → d < b →
      ∀ V : Set X, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
      ∀ᶠ n in atTop, ∀ k : ℕ, D.Weak (Ioo c d) V (w n k) ∧
        D.SmoothLift (Ioo c d) V (w n k) ∧
        ContinuousOn (fun q : ℝ × X => w n k q.1 q.2) (Ioo c d ×ˢ V) ∧
        ∀ t ∈ Ioo c d, ∀ x ∈ V, HasDerivAt (fun s => w n k s x) (w n (k+1) t x) t := by
  classical
  let z := fun t x => (I ×ˢ U).indicator (fun q : ℝ × X => v q.1 q.2) (t,x)
  have hm : Measurable (fun q : ℝ × X => z q.1 q.2) := by
    convert hc.measurable_piecewise (continuousOn_const (c :=
      (0:ℝ))) (hi.prod hu).measurableSet using 1
    ext q
    by_cases h : q ∈ I ×ˢ U <;> simp [z,Set.piecewise,h]
  have ez : EqOn (fun q : ℝ × X => z q.1 q.2) (fun q => v q.1 q.2) (I ×ˢ U) :=
    fun q h => indicator_of_mem h _
  have hz := hc.congr ez
  have hw' : D.Weak I U z := hw.congr (hm.indicator (hi.prod hu).measurableSet) (by
    filter_upwards [(ae_restrict_iff' (hi.prod hu).measurableSet).mp he] with q h
    exact fun hq => (h hq).trans (ez hq).symm)
  refine ⟨fun n k => moll (iteratedDeriv k (kernel n)) z,?_,?_⟩
  · simp only [iteratedDeriv_zero]
    have h := smoothTime_uniform (hi.prod hu) (v := z)
      (fun x => (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) hz
    rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
    intro ε hε q hq
    obtain ⟨A,hA,hN⟩ := h ε hε q hq
    refine ⟨A ∩ (I ×ˢ U),inter_mem hA self_mem_nhdsWithin,?_⟩
    filter_upwards [hN] with n hn
    intro y hy
    rw [← show z y.1 y.2 = v y.1 y.2 from ez hy.2]
    exact hn y hy.1
  exact hw'.moll_interior hm hz

end LiYau.FormData
