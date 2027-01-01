/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.L2Version
public import LeanPool.LiYau.Form.HeatSmooth

/-! # The form heat flow solves the local weak equation -/

@[expose] public section

open Set
open scoped ContDiff
open MeasureTheory DirichletForms Filter Topology
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)

private theorem time_extension {J : Set ℝ} (hj : IsCompact J) (hi : J ⊆ Ioi 0) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ t, 0 < b t) ∧ EqOn b id J := by
  obtain ⟨a,ha,hl⟩ : ∃ a : ℝ, 0 < a ∧ ∀ t ∈ J, a ≤ t := by
    rcases J.eq_empty_or_nonempty with rfl|hn
    · exact ⟨1,one_pos,by simp⟩
    obtain ⟨a,ha⟩ := hj.exists_isLeast hn
    exact ⟨a,hi ha.1,fun _ ht => ha.2 ht⟩
  let c (t : ℝ) := Real.smoothTransition (t/a)
  have hc : ContDiff ℝ ∞ c :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const a)
  refine ⟨fun t => c t * t + (1 - c t), by fun_prop, fun t => ?_, fun t ht => ?_⟩
  · rcases le_or_gt t 0 with ht|ht
    · simp [c, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht ha.le)]
    change 0 < Real.smoothTransition (t/a) * t + (1 - Real.smoothTransition (t/a))
    rcases (Real.smoothTransition.nonneg (t/a)).eq_or_lt with he|he
    · rw [← he]; simp
    exact add_pos_of_pos_of_nonneg (mul_pos he ht) (sub_nonneg.mpr (Real.smoothTransition.le_one _))
  simp [c, Real.smoothTransition.one_of_one_le ((one_le_div ha).mpr (hl t ht))]

theorem heat_weak_of_version (f : Lp ℝ 2 μ) (u : ℝ → X → ℝ)
    (hm : Measurable (fun p : ℝ × X => u p.1 p.2))
    (hu : ∀ t, 0 < t → ⇑(h.heat t f) =ᵐ[μ] u t) :
    D.Weak (Ioi 0) univ u := by
  refine ⟨hm.indicator (measurableSet_Ioi.prod MeasurableSet.univ), ?_⟩
  intro J hj _ hi O _ _ _
  obtain ⟨b,hb,hp,he⟩ := time_extension hj hi
  let w := h.heatLift f ∘ b
  have hw : ContDiff ℝ ∞ w := (h.heatLift_smooth f).comp_contDiff hb hp
  have eq : EqOn w (h.heatLift f) J := fun t ht => congrArg (h.heatLift f) (he ht)
  refine ⟨J.indicator w, ⟨?_,?_⟩, ?_⟩
  · rw [memLp_indicator_iff_restrict hj.measurableSet.nullMeasurableSet]
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict J) := ⟨by simpa using hj.measure_lt_top⟩
    obtain ⟨C,hC⟩ := hj.exists_bound_of_continuousOn hw.continuous.continuousOn
    exact MemLp.of_bound hw.continuous.aestronglyMeasurable C
      ((ae_restrict_mem hj.measurableSet).mono hC)
  · refine Eventually.of_forall fun t ht => ?_
    rw [indicator_of_mem ht, eq ht, h.j_heatLift f (hi ht)]
    exact (hu t (hi ht)).mono fun _ e _ => e
  have e : D.Equation J O w := by
    apply equation_of_slice hw hj
    intro t ht v _
    have a : w =ᶠ[𝓝 t] h.heatLift f := by
      filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs
      exact eq hs
    rw [a.deriv_eq, eq (interior_subset ht)]
    exact h.heatLift_slice f (hi (interior_subset ht)) v
  exact e.indicator_window Subset.rfl Subset.rfl

/-- No kernel or joint measurability assumptions on the heat operators are needed. -/
theorem heat_weak (f : Lp ℝ 2 μ) :
    ∃ u : ℝ → X → ℝ, D.Weak (Ioi 0) univ u ∧
      (∀ t, ⇑(h.heat t f) =ᵐ[μ] u t) ∧ Tendsto (fun t => h.heat t f) (𝓝[>] 0) (𝓝 f) := by
  obtain ⟨u,hm,hu⟩ := continuous_L2_version (h.heat_continuous f)
  refine ⟨u, h.heat_weak_of_version f u hm (fun t _ => hu t), hu, ?_⟩
  simpa using ((h.heat_continuous f).continuousWithinAt
    (x := 0) (s := Ioi 0)).tendsto

end
end LiYau.FormData.IsDirichlet
