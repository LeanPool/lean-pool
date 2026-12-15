/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Order.Separable
public import LeanPool.TopologyByExample.Theorems.ArcPathTools
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongCircle

/-!
# Arc connectedness in long ordered spaces

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

variable {X : Type*} [LinearOrder X] [TopologicalSpace X]

/-- If each nondegenerate closed interval is homeomorphic to the unit interval, every
order-convex set is arc connected in the subspace topology. -/
theorem arcConnectedSpace_ordConnected_of_intervals
    (h : ∀ a b : X, a < b → Nonempty (Icc a b ≃ₜ unitInterval))
    {s : Set X} (hs : OrdConnected s) : ArcConnectedSpace s := by
  refine ⟨fun x y hxy ↦ ?_⟩
  wlog hlt : x < y generalizing x y
  · obtain ⟨p, hp⟩ := this y x hxy.symm (lt_of_le_of_ne (not_lt.mp hlt) hxy.symm)
    exact ⟨p.symm, hp.comp unitInterval.symm_bijective.injective⟩
  obtain ⟨e⟩ := h x y hlt
  have hI := (Homeomorph.arcConnectedSpace_iff e).mpr arcConnectedSpace_unitInterval
  let x' : Icc x.val y.val := ⟨x, le_rfl, hlt.le⟩
  let y' : Icc x.val y.val := ⟨y, hlt.le, le_rfl⟩
  let f := Set.inclusion (hs.out x.property y.property)
  obtain ⟨p, hp⟩ := hI.exists_injective_path x' y' (fun he ↦ hxy (congrArg f he))
  have hf : Continuous f := continuous_inclusion _
  have hi : Function.Injective f := Set.inclusion_injective _
  exact ⟨p.map hf, hi.comp hp⟩

/-- If every nondegenerate closed order interval is a real interval, the order topology is
locally arc connected. -/
theorem locallyArcConnectedSpace_of_intervals [OrderTopology X]
    (h : ∀ a b : X, a < b → Nonempty (Icc a b ≃ₜ unitInterval)) :
    LocallyArcConnectedSpace X := by
  refine ⟨fun x U hU hx ↦ ?_⟩
  obtain ⟨V, hV, hVc, hxV, hVU⟩ := exists_isOpen_ordConnected_mem_subset hU hx
  exact ⟨V, hV, hxV, hVU, arcConnectedSpace_ordConnected_of_intervals h hVc⟩

/-- The long line is locally arc connected. -/
theorem LongLine.locallyArcConnectedSpace : LocallyArcConnectedSpace LongLine :=
  locallyArcConnectedSpace_of_intervals (fun _ _ h ↦ nonempty_homeomorph_Icc h)

/-- The long ray is locally arc connected. -/
theorem LongRay.locallyArcConnectedSpace : LocallyArcConnectedSpace LongRay :=
  locallyArcConnectedSpace_of_intervals (fun _ _ h ↦ nonempty_homeomorph_Icc h)

/-- The open long ray is locally arc connected. -/
theorem OpenLongRay.locallyArcConnectedSpace : LocallyArcConnectedSpace OpenLongRay := by
  let := LongRay.locallyArcConnectedSpace
  exact locallyArcConnectedSpace_open isOpen_Ioi

/-- The long circle is arc connected, through the continuous bijection from the long ray. -/
theorem LongCircle.arcConnectedSpace : ArcConnectedSpace (OnePoint OpenLongRay) := by
  let := (Homeomorph.arcConnectedSpace_iff (Homeomorph.Set.univ LongRay)).mp
    (arcConnectedSpace_ordConnected_of_intervals
      (fun _ _ h ↦ LongRay.nonempty_homeomorph_Icc h) (s := univ) inferInstance)
  apply arcConnectedSpace_of_continuous_bijective continuous_ofLongRay _ surjective_ofLongRay
  intro x y h
  generalize he : ofLongRay y = z
  rw [he] at h
  induction z using OnePoint.rec with
  | infty => exact (ofLongRay_eq_infty_iff _).mp h |>.trans ((ofLongRay_eq_infty_iff _).mp he).symm
  | coe p => exact (ofLongRay_eq_coe_iff _ _).mp h |>.trans ((ofLongRay_eq_coe_iff _ _).mp he).symm

end TopologyByExample
