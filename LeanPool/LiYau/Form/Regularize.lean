/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Realize
public import LeanPool.LiYau.Form.Linear

/-! # Local approximation by weak solutions smooth in the form norm -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  {I J : Set ℝ} {O U : Set X} {v : ℝ → X → ℝ} {f : ℝ → F}

omit [BorelSpace X] [SecondCountableTopology X] [IsLocallyFiniteMeasure μ] in
lemma Equation.indicator_window (he : D.Equation J O f) {K : Set ℝ} {V : Set X}
    (hs : interior K ⊆ interior J) (hv : V ⊆ O) :
    D.Equation K V (K.indicator f) := by
  intro ζ hζ hz φ hφ
  obtain ⟨L,hL,hLV,heq⟩ := hφ
  have hh := he ζ hζ (hz.trans hs) φ ⟨L,hL,hLV.trans hv,heq⟩
  refine Eq.trans (integral_congr_ae ?_) (hh.trans (integral_congr_ae ?_))
  · refine Eventually.of_forall fun s => ?_
    by_cases h : s ∈ K
    · simp only [indicator_of_mem h]
    have hd : deriv ζ s = 0 := by
      by_contra hn
      exact h (interior_subset (hz (tsupport_deriv_subset (subset_closure hn))))
    simp [hd]
  · refine Eventually.of_forall fun s => ?_
    by_cases h : s ∈ K
    · simp only [indicator_of_mem h]
    have hd : ζ s = 0 := by
      by_contra hn
      exact h (interior_subset (hz (subset_closure hn)))
    simp [hd]

omit [SecondCountableTopology X] [IsLocallyFiniteMeasure μ] in
/-- A smooth local lift satisfying the integrated tests gives a weak
solution on the interior. Truncate the lift separately on each window. -/
lemma Equation.toWeakOn (he : D.Equation J O f) (hc : Continuous f)
    (ho : IsOpen O) (hm : Measurable ((interior J ×ˢ O).indicator (fun q : ℝ × X => v q.1 q.2)))
    (ha : ∀ t ∈ interior J, ⇑(D.j (f t)) =ᵐ[μ.restrict O] v t) :
    D.Weak (interior J) O v := by
  refine ⟨hm,?_⟩
  intro K hk _ hs V _ _ hV
  have hv := subset_closure.trans hV
  refine ⟨K.indicator f,⟨?_,?_⟩,?_⟩
  · rw [memLp_indicator_iff_restrict hk.measurableSet.nullMeasurableSet]
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict K) := ⟨by simpa using hk.measure_lt_top⟩
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable B
      ((ae_restrict_mem hk.measurableSet).mono hB)
  · refine Eventually.of_forall fun s h => ?_
    rw [indicator_of_mem h]
    filter_upwards [(ae_restrict_iff' ho.measurableSet).mp (ha s (hs h))] with x hx
    exact fun hV' => hx (hv hV')
  exact he.indicator_window (interior_mono (hs.trans interior_subset)) hv

omit [IsLocallyFiniteMeasure μ] in
/-- A smooth local lift satisfying the integrated tests gives a weak
solution on the interior. Truncate the lift separately on each window. -/
lemma Equation.toWeak (he : D.Equation J O f) (hc : Continuous f)
    (ho : IsOpen O) (hm : Measurable (fun q : ℝ × X => v q.1 q.2))
    (ha : ∀ t ∈ interior J, ⇑(D.j (f t)) =ᵐ[μ.restrict O] v t) :
    D.Weak (interior J) O v :=
  he.toWeakOn hc ho (hm.indicator (isOpen_interior.prod ho).measurableSet) ha

/-- Apply time convolution separately at each spatial point. -/
noncomputable def moll (η : ℝ → ℝ) (u : ℝ → X → ℝ) (t : ℝ) (x : X) :=
  smoothTime (fun s => u s x) η t

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma moll_measurable {η : ℝ → ℝ} (hη : Continuous η)
    (hm : Measurable (fun q : ℝ × X => v q.1 q.2)) :
    Measurable (fun q : ℝ × X => moll η v q.1 q.2) := by
  have h : Measurable (Function.uncurry (fun q : ℝ × X => fun s => η (q.1-s)*v s q.2)) :=
    (hη.measurable.comp (show Measurable (fun q : (ℝ × X) × ℝ => q.1.1-q.2) by fun_prop)).mul
      (hm.comp (show Measurable (fun q : (ℝ × X) × ℝ => (q.2,q.1.2)) by fun_prop))
  exact (StronglyMeasurable.integral_prod_right (ν := volume) h.stronglyMeasurable).measurable

lemma kernel_derivatives (n k : ℕ) : HasCompactSupport (iteratedDeriv k (kernel n)) ∧
      ContDiff ℝ ∞ (iteratedDeriv k (kernel n)) ∧
      tsupport (iteratedDeriv k (kernel n)) ⊆ tsupport (kernel n) := by
    induction k with
    | zero =>
      rw [iteratedDeriv_zero]
      exact ⟨(bump n).hasCompactSupport_normed,(bump n).contDiff_normed,Subset.rfl⟩
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ⟨ih.1.deriv,(contDiff_infty_iff_deriv.mp ih.2.1).2,tsupport_deriv_subset.trans ih.2.2⟩

/-- Smooth form-domain representatives, with equality at every time. -/
def SmoothLift (D : FormData μ F) (K : Set ℝ) (V : Set X) (u : ℝ → X → ℝ) : Prop :=
  ∃ g : ℝ → F, ContDiff ℝ ∞ g ∧ ∀ t ∈ K, ⇑(D.j (g t)) =ᵐ[μ.restrict V] u t

omit [SecondCountableTopology X] [IsLocallyFiniteMeasure μ] in
/-- Clause (b) of regularity for any cutoff acting boundedly on F. -/
lemma SmoothLift.cutoff (h : D.SmoothLift I O v) (ho : IsOpen O)
    {χ : X → ℝ} (hs : Function.support χ ⊆ O) (M : F →L[ℝ] F)
    (hm : ∀ a, ∀ᵐ x ∂μ, D.j (M a) x = χ x * D.j a x) :
    ∃ g : ℝ → F, ContDiff ℝ ∞ g ∧ ∀ t ∈ I, ∀ᵐ x ∂μ, D.j (g t) x = χ x * v t x := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨M ∘ g,M.contDiff.comp hg,?_⟩
  intro t ht
  filter_upwards [hm (g t),(ae_restrict_iff' ho.measurableSet).mp (he t ht)] with x hx hx'
  rw [Function.comp_apply,hx]
  by_cases hn : χ x = 0
  · simp [hn]
  rw [hx' (hs hn)]

variable [CompleteSpace F]

theorem Weak.regularize (hw : D.Weak I U v) (hm : Measurable (fun q : ℝ × X => v q.1 q.2))
    (hc : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (I ×ˢ U))
    (ho : IsOpen O) (hO : IsCompact (closure O)) (hU : closure O ⊆ U)
    {a b c d : ℝ} (hi : Icc a b ⊆ I) (ha : a < c) (hb : d < b) :
    ∀ᶠ n in atTop, ∀ k : ℕ, D.Weak (Ioo c d) O (moll (iteratedDeriv k (kernel n)) v) ∧
      D.SmoothLift (Ioo c d) O (moll (iteratedDeriv k (kernel n)) v) := by
  obtain ⟨w,hw',he⟩ := hw.2 _ isCompact_Icc ordConnected_Icc hi O ho hO hU
  filter_upwards [radius_limit.eventually (gt_mem_nhds (sub_pos.mpr ha)),
    radius_limit.eventually (gt_mem_nhds (sub_pos.mpr hb))] with n hn hn'
  have aux (η : ℝ → ℝ) (hk : HasCompactSupport η) (hη : ContDiff ℝ ∞ η)
      (hs : tsupport η ⊆ tsupport (kernel n)) : D.Weak (Ioo c d) O (moll η v) ∧
        D.SmoothLift (Ioo c d) O (moll η v) := by
    have ht (t : ℝ) (h : t ∈ interior (Icc c d)) (s : ℝ) (h' : t-s ∈ tsupport η) :
        s ∈ interior (Icc a b) := by
      have hh := hs h'
      rw [kernel, ContDiffBump.tsupport_normed_eq, Metric.mem_closedBall,
        Real.dist_eq, sub_zero, abs_le] at hh
      rw [interior_Icc] at h ⊢
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    have eq := he.regularize hw'.1 hk hη isCompact_Icc ht 0
    rw [iteratedDeriv_zero] at eq
    rw [← interior_Icc]
    have hh (t : ℝ) (h : t ∈ interior (Icc c d)) :
        ⇑(D.j (smoothTime w η t)) =ᵐ[μ.restrict O] moll η v t :=
      hw'.smooth_ae isCompact_Icc ho hO (hc.mono (prod_mono hi hU))
        hk hη.continuous (fun s hs' => interior_subset (ht t h s hs'))
    have hsmooth := smoothTime_smooth hw'.1 hk hη
    exact ⟨eq.toWeak hsmooth.continuous ho (moll_measurable hη.continuous hm) hh,
      _,hsmooth,hh⟩
  intro k
  have hh := kernel_derivatives n k
  exact aux _ hh.1 hh.2.1 hh.2.2

end LiYau.FormData
