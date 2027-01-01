/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Slices

/-! # Positivity of form-valued mollifications by testing spatial averages -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [ProperSpace X] {μ : Measure X}
  [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {a b R : ℝ} {z : X} {u v vt : ℝ → X → ℝ} {f : ℝ → F}

omit [μ.IsOpenPosMeasure] in
theorem Lift.nonneg_smoothTime (hf : D.Lift u (Icc a b) (ball z R) f)
    (hp : ∀ᵐ q ∂(volume : Measure ℝ).prod μ, q ∈ Icc a b ×ˢ ball z R → 0 ≤ u q.1 q.2)
    {n : ℕ} {t : ℝ} (ht : t ∈ trimmed a b n) :
    ∀ᵐ x ∂μ, x ∈ ball z R → 0 ≤ D.j (smoothTime f (kernel n) t) x := by
  let w := D.j (smoothTime f (kernel n) t)
  have hfin := (isCompact_closedBall z R).measure_lt_top (μ := μ)
  have hb : μ (ball z R) < ⊤ := (measure_mono ball_subset_closedBall).trans_lt hfin
  have : IsFiniteMeasure (μ.restrict (ball z R)) := ⟨by simpa using hb⟩
  have hn : 0 ≤ᵐ[μ.restrict (ball z R)] ⇑w := by
    refine ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
      (fun A _ _ => ((Lp.memLp w).restrict _ |>.integrable (by norm_num)).integrableOn) ?_
    intro A ha _
    rw [Measure.restrict_restrict ha]
    have hm := ha.inter (measurableSet_ball (x := z) (ε := R))
    have hne := ((measure_mono inter_subset_right).trans_lt hb : μ (A ∩ ball z R) < ⊤).ne
    unfold w
    have smoothKernel : ContDiff ℝ 1 (kernel n) := (bump n).contDiff_normed
    rw [← D.avgTest_eq hm hne, smoothTime_pair (η := kernel n) hf.1
      (bump n).hasCompactSupport_normed smoothKernel.continuous]
    apply integral_nonneg_of_ae
    filter_upwards [hf.2,Measure.ae_ae_of_ae_prod hp] with s h h'
    change 0 ≤ kernel n (t-s) * _
    by_cases hz : kernel n (t-s) = 0
    · simp [hz]
    have hs := interior_subset (trimmed_sub a b n ht s (subset_closure hz))
    rw [avgTest_eq]
    refine mul_nonneg ((bump n).nonneg_normed _) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_of_ae (h hs),ae_restrict_of_ae h',ae_restrict_mem hm]
      with y hy hy' hyA
    rw [hy hyA.2]
    exact hy' ⟨hs,hyA.2⟩
  exact (ae_restrict_iff' measurableSet_ball).mp hn

theorem Lift.nonneg_moll (hf : D.Lift u (Icc a b) (ball z R) f)
    (hp : ∀ᵐ q ∂(volume : Measure ℝ).prod μ, q ∈ Icc a b ×ˢ ball z R → 0 ≤ u q.1 q.2)
    {n : ℕ} (hv : D.RegularOn (trimmed a b n) (ball z R) v vt)
    (he : ∀ t ∈ trimmed a b n, ⇑(D.j (smoothTime f (kernel n) t)) =ᵐ[μ.restrict (ball z R)] v t)
    {t : ℝ} (ht : t ∈ trimmed a b n) {x : X} (hx : x ∈ ball z R) : 0 ≤ v t x := by
  have hn := (ae_restrict_iff' measurableSet_ball).mpr (hf.nonneg_smoothTime hp ht)
  obtain ⟨w',hw,_,hc⟩ := hv.2.1
  have hcv := (hc 0).1
  rw [hw] at hcv
  have hct : ContinuousOn (v t) (ball z R) :=
    hcv.comp ((continuous_const (y :=
      t)).prodMk (continuous_id (X := X))).continuousOn (fun _ hy => ⟨ht,hy⟩)
  have heq : (fun y => max (v t y) 0) =ᵐ[μ.restrict (ball z R)] v t := by
    filter_upwards [hn,he t ht] with y hy hy'
    exact max_eq_left (hy.trans_eq hy')
  exact max_eq_left_iff.mp (Measure.eqOn_of_ae_eq heq (hct.sup continuousOn_const) hct
    (by rw [isOpen_ball.interior_eq]; exact subset_closure) hx)

end LiYau.FormData
