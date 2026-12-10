/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MarkedDendriteArcs
public import LeanPool.TopologyByExample.Theorems.SinglePointBoundaries

/-!
# Arbitrarily short arcs in unused branches

Every component of a punctured locally connected continuum has the removed
point in its closure. A finite union of embedded arcs meets only finitely many
such components. At an infinitely branching point one may therefore choose a
new arc, as short as desired, disjoint from the old finite tree except at its
initial point. Its other endpoint can be chosen in any set meeting every
nondegenerate subcontinuum.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace unitInterval Metric

namespace TopologyByExample.DendriteTheory

variable {X : Type*} [TopologicalSpace X] [T1Space X] [LocallyConnectedSpace X]

/-- A component of a puncture is open and has at most the punctured point in its boundary. -/
theorem pointBoundary_puncture_component (c : X) (x : ({c}ᶜ : Set X)) :
    PointBoundary (connectedComponentIn ({c}ᶜ : Set X) x.val) c := by
  let C := connectedComponentIn ({c}ᶜ : Set X) x.val
  refine ⟨isClosed_singleton.isOpen_compl.connectedComponentIn, ?_, ?_⟩
  · intro hc
    exact connectedComponentIn_subset ({c}ᶜ : Set X) x.val hc rfl
  · intro z hz
    by_cases he : z = c
    · exact Or.inl he
    · apply Or.inr
      let V := connectedComponentIn ({c}ᶜ : Set X) z
      have hVo : IsOpen V := isClosed_singleton.isOpen_compl.connectedComponentIn
      have hzV : z ∈ V := mem_connectedComponentIn he
      obtain ⟨w, hwV, hwC⟩ := mem_closure_iff.mp hz V hVo hzV
      have heq : C = V := (connectedComponentIn_eq hwC).trans
        (connectedComponentIn_eq hwV).symm
      change z ∈ C
      rw [heq]
      exact hzV

/-- Every component of a punctured continuum accumulates at the punctured point. -/
theorem puncture_mem_closure_component [PreconnectedSpace X]
    (c : X) (x : ({c}ᶜ : Set X)) :
    c ∈ closure (connectedComponentIn ({c}ᶜ : Set X) x.val) := by
  let C := connectedComponentIn ({c}ᶜ : Set X) x.val
  have hb := pointBoundary_puncture_component c x
  by_contra hc
  have hclosed : IsClosed C := isClosed_of_closure_subset fun z hz ↦ by
    rcases hb.closure_subset hz with he | hzC
    · subst z
      exact False.elim (hc hz)
    · exact hzC
  have he : C = univ := (show IsClopen C from ⟨hclosed, hb.isOpen⟩).eq_univ
    ⟨x.val, mem_connectedComponentIn x.property⟩
  apply hb.not_mem
  change c ∈ C
  rw [he]
  trivial

omit [T1Space X] [LocallyConnectedSpace X] in
/-- A component outside the trace of a set is disjoint from that set. -/
theorem puncture_component_disjoint {c : X} {K : Set X} (x : ({c}ᶜ : Set X))
    (hx : ConnectedComponents.mk x ∉ componentTrace c K) :
    Disjoint (connectedComponentIn ({c}ᶜ : Set X) x.val) K := by
  apply disjoint_left.mpr
  intro y hy hyK
  rw [connectedComponentIn_eq_image x.property] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  apply hx
  refine ⟨z, hyK, ?_⟩
  exact ConnectedComponents.coe_eq_coe'.mpr hz

end DendriteTheory

namespace DendriteTheory

variable {X : Type*} [MetricSpace X] [LocallyPathConnectedSpace X]
variable [ArcConnectedSpace X] (hX : NoSimpleClosedCurve X)

include hX in
/-- An unused branch contains an arbitrarily short new arc ending at a prescribed port set. -/
theorem exists_short_arc_avoiding {P K : Set X} (hP : MeetsSubcontinua P) (c : X)
    (hK : (componentTrace c K).Finite)
    [Infinite (ConnectedComponents ({c}ᶜ : Set X))] {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ P, q ≠ c ∧ ∃ g : Path c q, Function.Injective g ∧
      range g ∩ K ⊆ {c} ∧ ∀ t, dist (g t) c < ε := by
  obtain ⟨a, ha⟩ := hK.exists_notMem
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  let C := connectedComponentIn ({c}ᶜ : Set X) x.val
  have hdis : Disjoint C K := puncture_component_disjoint x ha
  obtain ⟨U, ⟨hUo, hcU, hUc⟩, hUε⟩ :=
    (LocallyConnectedSpace.open_connected_basis c).mem_iff.mp (ball_mem_nhds c hε)
  obtain ⟨y, hyU, hyC⟩ := mem_closure_iff.mp (puncture_mem_closure_component c x) U hUo hcU
  have hyc : y ≠ c := connectedComponentIn_subset ({c}ᶜ : Set X) x.val hyC
  obtain ⟨f, hf⟩ := ArcConnectedSpace.exists_injective_path c y hyc.symm
  have hfr : range f = arcHull c y := range_eq_arcHull hX f hf
  have hfU : range f ⊆ U := hfr ▸ arcHull_subset hUc.isPreconnected hcU hyU
  have hfC : f '' Ioi (0 : I) ⊆ C := by
    have havoid : f '' Ioi (0 : I) ⊆ ({c}ᶜ : Set X) := by
      rintro z ⟨t, ht, rfl⟩ he
      have ht0 : t = 0 := hf ((mem_singleton_iff.mp he).trans f.source.symm)
      exact (ne_of_gt ht) (congrArg Subtype.val ht0)
    have hconn := (isPreconnected_Ioi (a := (0 : I))).image f f.continuous.continuousOn
    have hs := hconn.subset_connectedComponentIn
      (show y ∈ f '' Ioi (0 : I) from ⟨1, zero_lt_one, f.target⟩) havoid
    exact hs.trans (connectedComponentIn_eq hyC).symm.subset
  obtain ⟨t, htP, ht0, ht1⟩ :=
    (hP.dense_arc_preimage f.toContinuousMap hf).exists_between (show (0 : I) < 1 from zero_lt_one)
  have hqc : f t ≠ c := by
    intro he
    have ht : t = 0 := hf (he.trans f.source.symm)
    exact (ne_of_gt ht0) ht
  obtain ⟨g, hg⟩ := ArcConnectedSpace.exists_injective_path c (f t) hqc.symm
  have hgr : range g = arcHull c (f t) := range_eq_arcHull hX g hg
  have hgsub : range g ⊆ range f := hgr ▸ arcHull_subset
    (isPreconnected_range f.continuous) f.source_mem_range (mem_range_self t)
  refine ⟨f t, htP.1, hqc, g, hg, ?_, ?_⟩
  · rintro z ⟨hz, hzK⟩
    by_cases hzc : z = c
    · exact hzc
    · obtain ⟨u, rfl⟩ := hgsub hz
      have hu0 : (0 : I) < u := lt_of_le_of_ne bot_le (by
        intro hu
        apply hzc
        have he : u = 0 := hu.symm
        exact he ▸ f.source)
      exact False.elim (disjoint_left.mp hdis (hfC ⟨u, hu0, rfl⟩) hzK)
  · intro u
    exact hUε (hfU (hgsub (mem_range_self u)))

end DendriteTheory
end TopologyByExample
