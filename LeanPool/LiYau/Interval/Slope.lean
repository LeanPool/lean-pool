/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Energy

/-! # Local Lipschitz control from the interval energy density -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal

namespace LiYau.Interval

lemma ac_lip {p : ℝ → ℝ} (hp : AbsolutelyContinuousOnInterval p 0 1)
    {x : X} {r : ℝ} {k : ℝ≥0}
    (hb : ∀ᵐ (z : X) ∂volume.restrict (ball x r), ‖deriv p z‖ ≤ (k : ℝ)) :
    LipschitzOnWith k (fun y : X => p y) (ball x r) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro b hB a hA
  have hs : uIcc (a:ℝ) (b:ℝ) ⊆ Icc (0:ℝ) 1 :=
    ordConnected_Icc.uIcc_subset a.property b.property
  have ht : uIcc (a:ℝ) (b:ℝ) ⊆ ball (x:ℝ) r :=
    (convex_ball (x:ℝ) r).ordConnected.uIcc_subset hA hB
  have he : ∀ᵐ z ∂volume, z ∈ uIoc (a:ℝ) (b:ℝ) → ‖deriv p z‖ ≤ (k:ℝ) := by
    suffices h : ∀ᵐ z ∂volume.restrict (Icc (0:ℝ) 1),
        z ∈ uIoc (a:ℝ) (b:ℝ) → ‖deriv p z‖ ≤ (k:ℝ) by
      rw [ae_restrict_iff' measurableSet_Icc] at h
      exact h.mono fun _ hz hmem => hz (hs (uIoc_subset_uIcc hmem)) hmem
    have measurableBound :
        MeasurableSet {z : ℝ | z ∈ uIoc (a : ℝ) (b : ℝ) → ‖deriv p z‖ ≤ (k : ℝ)} := by
      have measurableInterval : MeasurableSet (uIoc (a : ℝ) (b : ℝ)) := measurableSet_uIoc
      have measurableDerivativeBound : MeasurableSet {z : ℝ | ‖deriv p z‖ ≤ (k : ℝ)} :=
        measurableSet_le (measurable_deriv p).norm measurable_const
      exact (measurableInterval.compl.union measurableDerivativeBound).congr
        (by ext; simp [imp_iff_not_or])
    rw [← unitInterval.measurePreserving_subtypeVal.map_eq,
      ae_map_iff measurable_subtypeVal.aemeasurable measurableBound]
    rw [ae_restrict_iff' isOpen_ball.measurableSet] at hb
    exact hb.mono fun _ hz hm => hz (ht (uIoc_subset_uIcc hm))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae he
  rw [(hp.mono (by rw [uIcc_of_le zero_le_one]; exact hs)).integral_deriv_eq_sub] at h
  change dist (p b) (p a) ≤ (k:ℝ) * dist (b:ℝ) (a:ℝ)
  rwa [dist_eq_norm,Real.dist_eq]

/-- Lemma Lipschitz-calculus (c), including relative neighbourhoods at the endpoints. -/
theorem local_slope {U : Set X} {f q : X → ℝ} {x : X} {k : ℝ≥0}
    (ho : IsOpen U) (hc : ContinuousOn f U) (hf : localForm U f) (hq : ContinuousOn q U)
    (hb : ∀ᵐ y ∂volume.restrict U, gamma f y ≤ q y) (hx : x ∈ U)
    (hk : Real.sqrt (q x) < k) : ∃ V ∈ 𝓝 x, LipschitzOnWith k f V := by
  obtain ⟨W,hw,hxw,u,hu⟩ := hf hx
  obtain ⟨p,hp,he,_⟩ := representative u
  have hq' := (hq.continuousAt (ho.mem_nhds hx)).sqrt.eventually (gt_mem_nhds hk)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem (ho.mem_nhds hx)
    (hw.mem_nhds hxw)) hq')
  have hU : ball x r ⊆ U := fun _ h => (hs h).1.1
  have hW : ball x r ⊆ W := fun _ h => (hs h).1.2
  have huf : ⇑(form.j u) =ᵐ[volume.restrict (ball x r)] f :=
    ae_restrict_of_ae_restrict_of_subset hW hu
  have ep : (fun y : X => p y) =ᵐ[volume.restrict (ball x r)] f :=
    EventuallyEq.trans (EventuallyEq.symm (ae_restrict_of_ae he)) huf
  have eq := Measure.eqOn_of_ae_eq ep (acContinuous hp).continuousOn (hc.mono hU)
    (by rw [isOpen_ball.interior_eq]; exact subset_closure)
  refine ⟨_,ball_mem_nhds x hr,?_⟩
  suffices h : LipschitzOnWith k (fun y : X => p y) (ball x r) by
    intro a ha b hb
    rw [← eq ha,← eq hb]
    exact h ha hb
  apply ac_lip hp
  filter_upwards [slopeD_patch (p := p) isOpen_ball ⟨u,huf⟩ (acContinuous hp) ep,
    ae_restrict_of_ae_restrict_of_subset hU hb,ae_restrict_mem isOpen_ball.measurableSet]
    with y hy hby hm
  have h := (Real.sqrt_le_sqrt hby).trans (le_of_lt (show Real.sqrt (q y) < k from (hs hm).2))
  rwa [gamma,hy,Real.sqrt_sq_eq_abs,← Real.norm_eq_abs] at h

end LiYau.Interval
