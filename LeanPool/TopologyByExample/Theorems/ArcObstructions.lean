/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
public import LeanPool.TopologyByExample.Theorems.PathToArc
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import Mathlib.Topology.Separation.Regular

/-!
# Arc connectedness from regularity or ultraconnectedness and local arc connectedness

This file proves two ZFC obstructions to the failure of arc connectedness:

* `TopologyByExample.arcConnectedSpace_of_regular_pathPreconnected_locallyArcConnected`:
  a regular, path-connected, locally arc-connected space is arc connected.
* `TopologyByExample.arcConnectedSpace_of_ultraconnected_locallyArcConnected`:
  an ultraconnected, locally arc-connected space is arc connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- A regular, path-connected, locally arc-connected space is arc connected. -/
theorem arcConnectedSpace_of_regular_pathPreconnected_locallyArcConnected
    [RegularSpace X] [PathPreconnectedSpace X] [LocallyArcConnectedSpace X] :
    ArcConnectedSpace X := by
  classical
  refine ⟨fun x y hxy ↦ ?_⟩
  by_cases hmk : SeparationQuotient.mk x = SeparationQuotient.mk y
  · obtain ⟨V, hV, hxV, -, hArc⟩ :=
      LocallyArcConnectedSpace.exists_open x univ isOpen_univ trivial
    have hinsep : Inseparable x y := SeparationQuotient.mk_eq_mk.mp hmk
    have hyV : y ∈ V := (hinsep.mem_open_iff hV).mp hxV
    obtain ⟨p, hp⟩ := hArc.exists_injective_path ⟨x, hxV⟩ ⟨y, hyV⟩
      (fun h ↦ hxy (congrArg Subtype.val h))
    exact ⟨p.map continuous_subtype_val, Subtype.val_injective.comp hp⟩
  · have : PathPreconnectedSpace (SeparationQuotient X) := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨xa, rfl⟩ := SeparationQuotient.surjective_mk a
      obtain ⟨xb, rfl⟩ := SeparationQuotient.surjective_mk b
      obtain ⟨p⟩ := PathPreconnectedSpace.joined xa xb
      exact ⟨p.map SeparationQuotient.continuous_mk⟩
    have : T2Space (SeparationQuotient X) := inferInstance
    have : ArcConnectedSpace (SeparationQuotient X) :=
      arcConnectedSpace_of_t2_pathPreconnected
    obtain ⟨q, hq⟩ := ArcConnectedSpace.exists_injective_path
      (SeparationQuotient.mk x) (SeparationQuotient.mk y) hmk
    let lift : unitInterval → X := fun t ↦
      if t = 0 then x
      else if t = 1 then y
      else Classical.choose (SeparationQuotient.surjective_mk (q t))
    have hcomp : SeparationQuotient.mk ∘ lift = q := by
      funext t
      change SeparationQuotient.mk (lift t) = q t
      dsimp [lift]
      split_ifs with ht0 ht1
      · subst ht0; exact q.source.symm
      · subst ht1; exact q.target.symm
      · exact Classical.choose_spec (SeparationQuotient.surjective_mk (q t))
    have hcont : Continuous lift :=
      SeparationQuotient.isInducing_mk.continuous_iff.mpr (by simpa only [hcomp] using q.continuous)
    have hinj : Function.Injective lift := by
      intro s t hst
      apply hq
      have := congrArg SeparationQuotient.mk hst
      simpa only [Function.comp_apply] using
        (congrFun hcomp s).symm.trans (this.trans (congrFun hcomp t))
    refine ⟨⟨⟨lift, hcont⟩, ?_, ?_⟩, hinj⟩
    · simp [lift]
    · simp [lift]

/-- An ultraconnected, locally arc-connected space is arc connected. -/
theorem arcConnectedSpace_of_ultraconnected_locallyArcConnected
    [UltraconnectedSpace X] [LocallyArcConnectedSpace X] :
    ArcConnectedSpace X := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨z, hzx, hzy⟩ := UltraconnectedSpace.closure_inter_closure_nonempty x y
  obtain ⟨V, hV, hzV, -, hArc⟩ :=
    LocallyArcConnectedSpace.exists_open z univ isOpen_univ trivial
  have hxV : x ∈ V := by
    have h := mem_closure_iff.mp hzx V hV hzV
    obtain ⟨w, hwV, hwx⟩ := h
    rwa [mem_singleton_iff.mp hwx] at hwV
  have hyV : y ∈ V := by
    have h := mem_closure_iff.mp hzy V hV hzV
    obtain ⟨w, hwV, hwy⟩ := h
    rwa [mem_singleton_iff.mp hwy] at hwV
  obtain ⟨p, hp⟩ := hArc.exists_injective_path ⟨x, hxV⟩ ⟨y, hyV⟩
    (fun h ↦ hxy (congrArg Subtype.val h))
  exact ⟨p.map continuous_subtype_val, Subtype.val_injective.comp hp⟩

end TopologyByExample
