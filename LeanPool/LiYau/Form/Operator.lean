/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Recovery

/-! # The nonnegative operator associated with a closed Dirichlet form -/

@[expose] public section

open MeasureTheory DirichletForms Filter Topology
namespace LiYau.FormData
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)

/-- Graph of the nonnegative operator A, with heat equation ∂ₜu = -Au. -/
def HasOperator (D : FormData μ F) (f g : Lp ℝ 2 μ) : Prop :=
  ∃ u : F, D.j u = f ∧ ∀ v : F, D.energy u v = inner ℝ g (D.j v)

namespace IsDirichlet

theorem smooth_hasOperator {r : ℝ} (hr : 0 < r) (f : Lp ℝ 2 μ) :
    D.HasOperator (D.j (h.smooth r f)) (h.yosida r f) :=
  ⟨_, rfl, h.smooth_energy hr f⟩

theorem yosida_apply {r : ℝ} (hr : 0 < r) {f g : Lp ℝ 2 μ} (hg : D.HasOperator f g) :
    h.yosida r f = D.j (h.smooth r g) := by
  obtain ⟨u, rfl, hu⟩ := hg
  let : Fact (0 < r) := ⟨hr⟩
  apply ext_inner_right ℝ
  intro v
  have eq (a b : Lp ℝ 2 μ) :
      inner ℝ (D.j (h.smooth r a)) b = inner ℝ a (D.j (h.smooth r b)) := by
    rw [h.j_smooth, h.j_smooth]
    exact h.transported.scaledResolventMap_inner_symm r h.transported_closed a b
  rw [eq g, ← hu, h.symm, h.smooth_energy hr, real_inner_comm (D.j u) (h.yosida r v)]
  simp only [yosida, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, eq (D.j u) v]

theorem tendsto_yosida_iff (f g : Lp ℝ 2 μ) :
    Tendsto (fun r => h.yosida r f) atTop (𝓝 g) ↔ D.HasOperator f g := by
  constructor
  · intro e
    have mem : f ∈ Set.range D.j := by
      by_contra hf
      have l := e.inner (𝕜 := ℝ) (tendsto_const_nhds (x := f))
      exact l.not_tendsto (disjoint_nhds_atTop _) (h.tendsto_yosida_off_domain f hf)
    obtain ⟨u, rfl⟩ := mem
    exact ⟨u, rfl, fun v => tendsto_nhds_unique (h.tendsto_yosida_inner u v)
      (e.inner tendsto_const_nhds)⟩
  intro hg
  apply (h.tendsto_j_smooth g).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (h.yosida_apply hr hg).symm

include h in
theorem operator_unique {f g k : Lp ℝ 2 μ} (hg : D.HasOperator f g)
    (hk : D.HasOperator f k) : g = k :=
  tendsto_nhds_unique ((h.tendsto_yosida_iff f g).mpr hg) ((h.tendsto_yosida_iff f k).mpr hk)

include h in
theorem operator_dense : Dense {f : Lp ℝ 2 μ | ∃ g, D.HasOperator f g} := by
  intro f
  apply mem_closure_of_tendsto (h.tendsto_j_smooth f)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact ⟨_, h.smooth_hasOperator hr f⟩


theorem operator_iff_resolvent (f g : Lp ℝ 2 μ) :
    D.HasOperator f g ↔ D.j (h.smooth 1 (f + g)) = f := by
  constructor
  · rintro ⟨u, rfl, hu⟩
    congr 1
    apply (h.variational_resolvent 1 zero_lt_one (D.j u + g)).unique
    · intro v
      rw [h.smooth_energy zero_lt_one, yosida, one_smul, inner_sub_left]
      ring
    intro v
    rw [hu, inner_add_left]
    ring
  intro e
  have a := h.smooth_hasOperator zero_lt_one (f + g)
  rw [yosida, e, one_smul, add_sub_cancel_left] at a
  exact a

include h in
theorem operator_closed :
    IsClosed {p : Lp ℝ 2 μ × Lp ℝ 2 μ | D.HasOperator p.1 p.2} := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  simp_rw [h.operator_iff_resolvent, h.j_smooth]
  exact isClosed_eq ((h.transported.scaledResolventMap 1 h.transported_closed).continuous.comp
    (continuous_fst.add continuous_snd)) continuous_fst

include h in
omit [CompleteSpace F] in
theorem operator_symm {f g x y : Lp ℝ 2 μ} (hg : D.HasOperator f g)
    (hy : D.HasOperator x y) : inner ℝ g x = inner ℝ f y := by
  obtain ⟨u, rfl, hu⟩ := hg
  obtain ⟨v, rfl, hv⟩ := hy
  rw [← hu, h.symm, hv, real_inner_comm]

include h in
theorem operator_selfadjoint (f g : Lp ℝ 2 μ) :
    D.HasOperator f g ↔
      ∀ x y, D.HasOperator x y → inner ℝ g x = inner ℝ f y := by
  refine ⟨fun hg _ _ hy => h.operator_symm hg hy, fun e => ?_⟩
  rw [h.operator_iff_resolvent]
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  apply ext_inner_right ℝ
  intro x
  have k := e _ _ (h.smooth_hasOperator zero_lt_one x)
  rw [yosida, one_smul, inner_sub_right] at k
  rw [h.j_smooth, h.transported.scaledResolventMap_inner_symm,
    ← h.j_smooth, inner_add_left, k]
  ring

end IsDirichlet
end
end LiYau.FormData
