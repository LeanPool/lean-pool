/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.InitialData
public import LeanPool.LiYau.Form.HeatWeak

/-! # The finite-energy weak equation is equivalent to semigroup evolution -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {I : Set ℝ} {u : ℝ → X → ℝ}
  {v : ℝ → Lp ℝ 2 μ} {a : Lp ℝ 2 μ} {s t : ℝ}

namespace Orbit

theorem earlier (hi : IsOpen I) (hn : I.Nonempty) {J : Set ℝ} (hj : IsCompact J)
    (j : J ⊆ I) : ∃ a ∈ I, ∀ t ∈ J, a < t := by
  rcases J.eq_empty_or_nonempty with rfl|e
  · obtain ⟨a,ha⟩ := hn
    exact ⟨a,ha,by simp⟩
  obtain ⟨b,i⟩ := hj.exists_isLeast e
  have g : ∀ᶠ r in 𝓝[<] b, r ∈ I := mem_nhdsWithin_of_mem_nhds (hi.mem_nhds (j i.1))
  obtain ⟨a,ha,k⟩ := (g.and self_mem_nhdsWithin).exists
  exact ⟨a,ha,fun t ht => (show a < b from k).trans_le (i.2 ht)⟩

theorem globalEnergy (p : h.Orbit I u v) (hi : IsOpen I) (hn : I.Nonempty) :
    D.GlobalEnergy I u := by
  intro c d j
  obtain ⟨a,ha,k⟩ := earlier hi hn isCompact_Icc j
  let f := fun t => h.heatLift (v a) (t-a)
  have e : ContinuousOn f (Icc c d) := (h.heatLift_smooth _).continuousOn.comp
    (continuous_id.sub continuous_const).continuousOn (fun t ht => sub_pos.mpr (k t ht))
  refine ⟨(Icc c d).indicator f,?_,?_⟩
  · rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
    obtain ⟨C,j⟩ := isCompact_Icc.exists_bound_of_continuousOn e
    exact MemLp.of_bound (e.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_mem measurableSet_Icc).mono j)
  filter_upwards [p.agrees] with t he ht
  rw [indicator_of_mem ht,show f t = h.heatLift (v a) (t-a) from rfl,h.j_heatLift _ (sub_pos.mpr
    (k t ht)),
    ← p.orbit a ha t (j ht) (k t ht).le]
  exact (he (j ht)).mono fun _ e _ => e

theorem weak (p : h.Orbit I u v) (hi : IsOpen I) (hn : I.Nonempty)
    (hm : Measurable ((I ×ˢ univ).indicator (fun q : ℝ × X => u q.1 q.2))) :
    D.Weak I univ u := by
  refine ⟨hm,?_⟩
  intro J hj ho j V hv hk hV
  obtain ⟨a,ha,k⟩ := earlier hi hn hj j
  obtain ⟨w,hw,e,_⟩ := h.heat_weak (v a)
  have i : J ⊆ (fun t => -a+t) ⁻¹' Ioi 0 := fun t ht =>
    show 0 < -a+t by linarith [k t ht]
  obtain ⟨f,l,q⟩ := (hw.translate (-a)).2 J hj ho i V hv hk hV
  refine ⟨f,⟨l.1,?_⟩,q⟩
  filter_upwards [l.2,p.agrees] with t he ht hJ
  have g := p.orbit a ha t (j hJ) (k t hJ).le
  rw [sub_eq_neg_add] at g
  have b := ht (j hJ)
  rw [g] at b
  filter_upwards [he hJ,(e _).symm.trans b] with x hx hq hmem
  exact (hx hmem).trans hq

end Orbit

theorem global_weak_iff [LocallyCompactSpace X] (h : D.IsDirichlet) (hi : IsOpen I)
    (hc : OrdConnected I) (hn : I.Nonempty) :
    D.Weak I univ u ∧ D.GlobalEnergy I u ↔
      Measurable ((I ×ˢ univ).indicator (fun q : ℝ × X => u q.1 q.2)) ∧ ∃ v, h.Orbit I u v := by
  constructor
  · rintro ⟨hw,z⟩
    exact ⟨hw.1,h.global_orbit hi hc hw z⟩
  rintro ⟨m,v,p⟩
  exact ⟨p.weak hi hn m,p.globalEnergy hi hn⟩

end
end LiYau.FormData.IsDirichlet
