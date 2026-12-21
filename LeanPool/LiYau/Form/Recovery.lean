/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Resolvent

/-! # Resolvent recovery in the original form norm -/

@[expose] public section

open MeasureTheory DirichletForms Filter Topology
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)

/-- The scaled resolvent with values in F. Only positive shifts are used. -/
def smooth (r : ℝ) (f : Lp ℝ 2 μ) : F :=
  if hr : 0 < r then
    letI : Fact (0 < r) := ⟨hr⟩
    h.rangeEquiv.symm (h.transported.scaledResolvent r h.transported_closed f)
  else 0

theorem range_smooth (r : ℝ) [hr : Fact (0 < r)] (f : Lp ℝ 2 μ) :
    h.rangeEquiv (h.smooth r f) =
      h.transported.scaledResolvent r h.transported_closed f := by
  simp only [smooth, dite_eq_left hr.out]
  exact h.rangeEquiv.apply_symm_apply _

theorem j_smooth (r : ℝ) [Fact (0 < r)] (f : Lp ℝ 2 μ) :
    D.j (h.smooth r f) = h.transported.scaledResolventMap r h.transported_closed f := by
  rw [SymmetricForm.scaledResolventMap_apply, ← h.range_smooth]
  rfl

theorem smooth_gap (r : ℝ) (hr : 1 ≤ r) (u : F) :
    ‖u - h.smooth r (D.j u)‖ ^ 2 ≤
      D.energy u u - h.transported.approxEnergy r (D.j u) := by
  let : Fact (0 < r) := ⟨by linarith⟩
  have g := h.transported.proximalObjective_gap r h.transported_closed (D.j u) (h.rangeEquiv u)
  rw [← h.transported.approxEnergy_eq_min r h.transported_closed,
      ← h.range_smooth] at g
  erw [← map_sub h.rangeEquiv] at g
  unfold SymmetricForm.proximalObjective SymmetricForm.energyAlpha SymmetricForm.energy at g
  rw [h.transported_energy, h.transported_energy] at g
  let w := u - h.smooth r (D.j u)
  change D.energy u u + r * ‖D.j u - D.j u‖ ^ 2 =
    _ + (D.energy w w + r * ‖D.j w‖ ^ 2) at g
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at g
  rw [h.graph]
  change ‖D.j w‖ ^ 2 + D.energy w w ≤ _
  linarith [mul_le_mul_of_nonneg_right hr (sq_nonneg ‖D.j w‖)]

theorem tendsto_smooth (u : F) :
    Tendsto (fun r => h.smooth r (D.j u)) atTop (𝓝 u) := by
  have e := h.transported.tendsto_approxEnergy h.transported_closed (h.rangeEquiv u)
  unfold SymmetricForm.energy at e
  rw [h.transported_energy] at e
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    e.eventually (lt_mem_nhds (show D.energy u u - ε^2 < D.energy u u by nlinarith))] with r hr he
  change D.energy u u - ε^2 < h.transported.approxEnergy r (D.j u) at he
  rw [dist_comm, dist_eq_norm]
  nlinarith [h.smooth_gap r hr u]


/-- Bounded approximants to the nonnegative operator associated with the form. -/
def yosida (r : ℝ) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  r • (f - D.j (h.smooth r f))

theorem smooth_energy {r : ℝ} (hr : 0 < r) (f : Lp ℝ 2 μ) (v : F) :
    D.energy (h.smooth r f) v = inner ℝ (h.yosida r f) (D.j v) := by
  let : Fact (0 < r) := ⟨hr⟩
  have g := h.transported.scaledResolvent_isSolution r h.transported_closed f (h.rangeEquiv v)
  unfold SymmetricForm.shifted at g
  rw [← h.range_smooth, h.transported_energy] at g
  change D.energy (h.smooth r f) v + r * inner ℝ (D.j (h.smooth r f)) (D.j v) =
    inner ℝ (r • f) (D.j v) at g
  rw [real_inner_smul_left] at g
  rw [yosida, real_inner_smul_left, inner_sub_left]
  linarith

theorem tendsto_yosida_inner (u v : F) :
    Tendsto (fun r => inner ℝ (h.yosida r (D.j u)) (D.j v)) atTop (𝓝 (D.energy u v)) := by
  apply ((D.energy.flip v).continuous.continuousAt.tendsto.comp (h.tendsto_smooth u)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact h.smooth_energy hr _ _

theorem yosida_inner_eq {r : ℝ} (hr : 0 < r) (f : Lp ℝ 2 μ) :
    inner ℝ (h.yosida r f) f = h.transported.approxEnergy r f := by
  let : Fact (0 < r) := ⟨hr⟩
  rw [yosida, real_inner_smul_left, h.j_smooth, h.transported.approxEnergy_eq_inner r
    h.transported_closed]
  rfl

theorem yosida_bounded_iff (f : Lp ℝ 2 μ) :
    (∃ C : ℝ, ∀ r : ℝ, 0 < r → inner ℝ (h.yosida r f) f ≤ C) ↔ f ∈ Set.range D.j := by
  refine Iff.trans ?_ (h.transported.approxEnergy_bounded_iff_mem_domain h.transported_closed f)
  exact exists_congr fun C => forall_congr' fun r => forall_congr' fun hr => by
    rw [h.yosida_inner_eq hr]

theorem tendsto_yosida_off_domain (f : Lp ℝ 2 μ) (hf : f ∉ Set.range D.j) :
    Tendsto (fun r => inner ℝ (h.yosida r f) f) atTop atTop := by
  apply (h.transported.tendsto_approxEnergy_atTop_of_not_mem h.transported_closed f hf).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (h.yosida_inner_eq hr f).symm


theorem tendsto_j_smooth (f : Lp ℝ 2 μ) :
    Tendsto (fun r => D.j (h.smooth r f)) atTop (𝓝 f) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨u, hu⟩ := h.dense.exists_dist_lt f (show 0 < ε / 3 by positivity)
  have e := (D.j.continuous.tendsto u).comp (h.tendsto_smooth u)
  filter_upwards [eventually_gt_atTop (0 : ℝ), Metric.tendsto_nhds.mp e (ε/3)
    (by positivity)] with r hr he
  let : Fact (0 < r) := ⟨hr⟩
  have hh : dist (D.j (h.smooth r f)) (D.j (h.smooth r (D.j u))) ≤ dist f (D.j u) := by
    rw [dist_eq_norm, dist_eq_norm, h.j_smooth, h.j_smooth, ← map_sub]
    exact h.transported.scaledResolventMap_norm_apply_le r h.transported_closed _
  change dist (D.j (h.smooth r (D.j u))) (D.j u) < ε / 3 at he
  calc
    _ ≤ _ := dist_triangle (D.j (h.smooth r f)) (D.j (h.smooth r (D.j u))) f
    _ ≤ _ := add_le_add (le_refl _) (dist_triangle _ (D.j u) _)
    _ < ε := by linarith [dist_comm f (D.j u)]

end
end LiYau.FormData.IsDirichlet
