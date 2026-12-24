/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Operator
public import LeanPool.LiYau.BoundedFlow

/-! # Construction of the heat flow by bounded approximations -/

@[expose] public section

open MeasureTheory DirichletForms Filter Topology
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)

/-- The bounded approximation to the generator obtained from the resolvent. -/
def approxGen (r : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  if hr : 0 < r then
    letI : Fact (0 < r) := ⟨hr⟩
    r • (h.transported.scaledResolventMap r h.transported_closed - 1)
  else 0

theorem approxGen_apply {r : ℝ} (hr : 0 < r) (f : Lp ℝ 2 μ) :
    h.approxGen r f = - h.yosida r f := by
  let : Fact (0 < r) := ⟨hr⟩
  rw [approxGen, dite_eq_left hr, yosida, h.j_smooth, ← smul_neg, neg_sub]
  rfl

theorem approxGen_nonpos {r : ℝ} (hr : 0 < r) (f : Lp ℝ 2 μ) :
    inner ℝ f (h.approxGen r f) ≤ 0 := by
  let : Fact (0 < r) := ⟨hr⟩
  rw [h.approxGen_apply hr, inner_neg_right, real_inner_comm, h.yosida_inner_eq hr]
  exact neg_nonpos.mpr (h.transported.approxEnergy_nonneg r h.transported_closed f)

theorem approxGen_commute {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Commute (h.approxGen r) (h.approxGen s) := by
  let : Fact (0 < r) := ⟨hr⟩
  let : Fact (0 < s) := ⟨hs⟩
  have e : Commute (h.transported.resolventMap r h.transported_closed)
      (h.transported.resolventMap s h.transported_closed) :=
    h.transported.resolventMap_commute r h.transported_closed s
  rw [approxGen, approxGen, dite_eq_left hr, dite_eq_left hs]
  exact ((((e.smul_left r).smul_right s).sub_right (Commute.one_right _)).sub_left
    (Commute.one_left _)).smul_left r |>.smul_right s

theorem approxGen_tendsto {f g : Lp ℝ 2 μ} (hg : D.HasOperator f g) :
    Tendsto (fun r => h.approxGen r f) atTop (𝓝 (-g)) := by
  apply ((h.tendsto_yosida_iff f g).mpr hg).neg.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (h.approxGen_apply hr f).symm

theorem flow_dist {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (f g : Lp ℝ 2 μ) :
    dist (flow (h.approxGen r) t f) (flow (h.approxGen r) t g) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact flow_contract (h.approxGen_nonpos hr) ht _

theorem flow_cauchy {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 μ) :
    CauchySeq (fun r => flow (h.approxGen r) t f) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨x, hx, g, hg⟩ := Metric.dense_iff.mp h.operator_dense f (ε/3) (by positivity)
  change dist x f < ε/3 at hx
  have c := (h.approxGen_tendsto hg).cauchySeq
  obtain ⟨N, hn⟩ := Metric.cauchySeq_iff.mp c (ε / 3 / (t+1)) (by positivity)
  refine ⟨max N 1, fun r hr s hs => ?_⟩
  have ar : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _ |>.trans hr)
  have as' : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right _ _ |>.trans hs)
  have m := (lt_div_iff₀ (by positivity : 0 < t+1)).mp
    (hn r ((le_max_left _ _).trans hr) s ((le_max_left _ _).trans hs))
  rw [dist_eq_norm] at m
  have b := flow_compare (h.approxGen_nonpos ar) (h.approxGen_nonpos as')
    (h.approxGen_commute ar as') ht x
  rw [← dist_eq_norm] at b
  calc
    _ ≤ _ := dist_triangle _ (flow (h.approxGen r) t x) _
    _ ≤ _ := add_le_add (h.flow_dist ar ht f x) (dist_triangle _ (flow (h.approxGen s) t x) _)
    _ ≤ _ := add_le_add (le_refl _) (add_le_add b (h.flow_dist as' ht x f))
    _ < ε := by rw [dist_comm f x]; linarith [norm_nonneg (h.approxGen r x - h.approxGen s x)]


/-- Heat evolution, extended constantly to negative times. -/
def heat (t : ℝ) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  limUnder atTop (fun r => flow (h.approxGen r) (max t 0) f)

theorem flow_tendsto {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 μ) :
    Tendsto (fun r => flow (h.approxGen r) t f) atTop (𝓝 (h.heat t f)) := by
  rw [heat, max_eq_left ht]
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h.flow_cauchy ht f))

theorem flow_tendsto_apply {t : ℝ} (ht : 0 ≤ t) {f : ℝ → Lp ℝ 2 μ} {g : Lp ℝ 2 μ}
    (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun r => flow (h.approxGen r) t (f r)) atTop (𝓝 (h.heat t g)) := by
  apply (h.flow_tendsto ht g).congr_dist
  have b := (tendsto_const_nhds (x := g)).dist hf
  rw [dist_self] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact h.flow_dist hr ht _ _

@[simp] theorem heat_zero (f : Lp ℝ 2 μ) : h.heat 0 f = f := by
  have a := h.flow_tendsto le_rfl (t := 0) f
  simp only [flow_zero] at a
  exact tendsto_nhds_unique a tendsto_const_nhds

theorem heat_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : Lp ℝ 2 μ) :
    h.heat (s+t) f = h.heat s (h.heat t f) := by
  have a := h.flow_tendsto (add_nonneg hs ht) f
  simp only [flow_add] at a
  exact tendsto_nhds_unique a (h.flow_tendsto_apply hs (h.flow_tendsto ht f))

theorem heat_dist (t : ℝ) (f g : Lp ℝ 2 μ) :
    dist (h.heat t f) (h.heat t g) ≤ dist f g := by
  have ht := le_max_right t 0
  have e := (h.flow_tendsto ht f).dist (h.flow_tendsto ht g)
  simp only [heat, max_self, max_assoc] at e
  apply le_of_tendsto e
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact h.flow_dist hr ht _ _

/-- The heat operator at a fixed time as a continuous linear map on the ambient L² space. -/
def heatMap (t : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ where
  toFun := h.heat t
  map_add' f g := by
    have ht := le_max_right t 0
    have e := h.flow_tendsto ht (f+g)
    simp only [map_add] at e
    simpa only [heat, max_assoc, max_self] using
      tendsto_nhds_unique e ((h.flow_tendsto ht f).add (h.flow_tendsto ht g))
  map_smul' c f := by
    have ht := le_max_right t 0
    have e := h.flow_tendsto ht (c • f)
    simp only [map_smul] at e
    simpa only [heat, max_assoc, max_self, RingHom.id_apply] using
      tendsto_nhds_unique e ((h.flow_tendsto ht f).const_smul c)
  cont := (LipschitzWith.of_dist_le_mul (K := 1) (fun f g => by
    simpa using h.heat_dist t f g)).continuous

theorem heat_contract (t : ℝ) (f : Lp ℝ 2 μ) : ‖h.heat t f‖ ≤ ‖f‖ := by
  have e := h.heat_dist t f 0
  rw [show h.heat t 0 = 0 from map_zero (h.heatMap t), dist_zero_right, dist_zero_right] at e
  exact e

end
end LiYau.FormData.IsDirichlet
