/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import LeanPool.LiYau.Form.Flow

/-! # Strong continuity and differentiation of the constructed semigroup -/

@[expose] public section

open MeasureTheory DirichletForms Filter Topology
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)

theorem heat_time_bound {f g : Lp ℝ 2 μ} (hg : D.HasOperator f g) (s t : ℝ) :
    dist (h.heat t f) (h.heat s f) ≤ ‖g‖ * ‖max t 0 - max s 0‖ := by
  have a := (h.flow_tendsto (le_max_right t 0) f).dist (h.flow_tendsto (le_max_right s 0) f)
  simp only [heat, max_assoc, max_self] at a
  have b := (h.approxGen_tendsto hg).norm.mul
    (tendsto_const_nhds (x := ‖max t 0 - max s 0‖))
  rw [norm_neg] at b
  apply le_of_tendsto_of_tendsto a b
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [dist_eq_norm]
  exact (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (flow_deriv (h.approxGen r) f u).hasDerivWithinAt)
    (fun _ hu => flow_contract (h.approxGen_nonpos hr) hu _) (le_max_right s 0) (le_max_right t 0)

theorem heat_continuous (f : Lp ℝ 2 μ) : Continuous (fun t => h.heat t f) := by
  refine continuous_iff_continuousAt.mpr fun s => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨x, hx, g, hg⟩ := Metric.dense_iff.mp h.operator_dense f (ε/3) (by positivity)
  change dist x f < ε/3 at hx
  have b : Continuous (fun t : ℝ => ‖g‖ * ‖max t 0 - max s 0‖) := by fun_prop
  have e : ‖g‖ * ‖max s 0 - max s 0‖ < ε/3 := by simpa using (by positivity : 0 < ε/3)
  filter_upwards [(b.tendsto s).eventually (gt_mem_nhds e)] with t ht
  change ‖g‖ * ‖max t 0 - max s 0‖ < ε/3 at ht
  calc
    _ ≤ _ := dist_triangle _ (h.heat t x) _
    _ ≤ _ := add_le_add (h.heat_dist t f x) (dist_triangle _ (h.heat s x) _)
    _ ≤ _ := add_le_add (le_refl _) (add_le_add (h.heat_time_bound hg s t) (h.heat_dist s x f))
    _ < ε := by rw [dist_comm f x]; linarith

theorem heat_integral {f g : Lp ℝ 2 μ} (hg : D.HasOperator f g) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, h.heat s (-g)) = h.heat t f - f := by
  let F' (r s : ℝ) := flow (h.approxGen r) s (h.approxGen r f)
  have c (r : ℝ) : Continuous (F' r) :=
    continuous_iff_continuousAt.mpr fun s => (flow_deriv _ _ s).continuousAt
  have b : Tendsto (fun r => ∫ s in (0 : ℝ)..t, F' r s) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, h.heat s (-g))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖+1)
      (Eventually.of_forall fun r => (c r).aestronglyMeasurable) _ intervalIntegrable_const
    · filter_upwards with s hs
      rw [Set.uIoc_of_le ht] at hs
      exact h.flow_tendsto_apply hs.1.le (h.approxGen_tendsto hg)
    have e := (h.approxGen_tendsto hg).norm
    rw [norm_neg] at e
    filter_upwards [eventually_gt_atTop (0 : ℝ), e.eventually
      (gt_mem_nhds (show ‖g‖ < ‖g‖+1 by linarith))] with r hr he
    filter_upwards with s hs
    rw [Set.uIoc_of_le ht] at hs
    exact (flow_contract (h.approxGen_nonpos hr) hs.1.le _).trans (le_of_lt he)
  apply tendsto_nhds_unique b
  apply ((h.flow_tendsto ht f).sub tendsto_const_nhds).congr'
  filter_upwards with r
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => flow_deriv (h.approxGen r) f s) ((c r).intervalIntegrable 0 t)
  rw [flow_zero] at e
  exact e.symm


theorem heat_derivWithin {f g : Lp ℝ 2 μ} (hg : D.HasOperator f g) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => h.heat s f) (-h.heat t g) (Set.Ici 0) t := by
  have c := h.heat_continuous (-g)
  have e := (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    (c.stronglyMeasurableAtFilter _ _) (c.continuousAt (x := t))).add_const f
  rw [show h.heat t (-g) = -h.heat t g from map_neg (h.heatMap t) g] at e
  have eq (s : ℝ) (hs : 0 ≤ s) : h.heat s f = (∫ u in (0 : ℝ)..s, h.heat u (-g)) + f :=
    by rw [h.heat_integral hg hs, sub_add_cancel]
  exact e.hasDerivWithinAt.congr (fun s hs => eq s hs) (eq t ht)

theorem heat_deriv {f g : Lp ℝ 2 μ} (hg : D.HasOperator f g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => h.heat s f) (-h.heat t g) t :=
  (h.heat_derivWithin hg ht.le).hasDerivAt (Ici_mem_nhds ht)


theorem heat_symm {t : ℝ} (ht : 0 ≤ t) (f g : Lp ℝ 2 μ) :
    inner ℝ (h.heat t f) g = inner ℝ f (h.heat t g) := by
  apply tendsto_nhds_unique_of_eventuallyEq
    ((h.flow_tendsto ht f).inner tendsto_const_nhds)
    (tendsto_const_nhds.inner (h.flow_tendsto ht g))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  let : Fact (0 < r) := ⟨hr⟩
  have a : IsSelfAdjoint (h.transported.scaledResolventMap r h.transported_closed) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (h.transported.scaledResolventMap_inner_symm r h.transported_closed)
  have b : IsSelfAdjoint (h.approxGen r) := by
    rw [approxGen, dite_eq_left hr]
    exact (show IsSelfAdjoint r from star_trivial r).smul (a.sub (by exact star_one _))
  exact ((show IsSelfAdjoint t from star_trivial t).smul b).exp.isSymmetric f g

theorem generator_iff (f g : Lp ℝ 2 μ) :
    HasDerivWithinAt (fun s => h.heat s f) (-g) (Set.Ici 0) 0 ↔ D.HasOperator f g := by
  constructor
  · intro d
    rw [h.operator_selfadjoint]
    intro x y hy
    have e := (d.inner ℝ (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) x))
    have k := (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) f).inner ℝ
      (h.heat_derivWithin hy le_rfl)
    have l := e.congr (f₁ := fun s => inner ℝ f (h.heat s x))
      (fun s hs => (h.heat_symm hs f x).symm) (by simp)
    have eq := (l.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
      (k.derivWithin (uniqueDiffWithinAt_Ici _))
    simpa using eq
  intro hg
  simpa using h.heat_derivWithin hg (le_refl 0)

theorem heat_hasOperator {f g : Lp ℝ 2 μ} (hg : D.HasOperator f g) {t : ℝ} (ht : 0 ≤ t) :
    D.HasOperator (h.heat t f) (h.heat t g) := by
  apply (h.generator_iff _ _).mp
  have d := (h.generator_iff f g).mpr hg
  have e := (h.heatMap t).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) d
  rw [map_neg] at e
  apply e.congr
  · intro s hs
    exact (h.heat_add hs ht f).symm.trans
      ((congrArg (fun u => h.heat u f) (add_comm s t)).trans (h.heat_add ht hs f))
  simp
  rfl

end
end LiYau.FormData.IsDirichlet
