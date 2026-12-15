/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ArcPathTools
public import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes

/-!
# Arcs in products with an ultraconnected factor

An ultraconnected coordinate can label the two halves of an excursion along an arc.
The two endpoint labels have a common specialization, which supplies continuity
at the turnaround point.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private noncomputable def specializationStep {x z : X} (h : x ⤳ z) : Path x z where
  toFun := Set.piecewise {1} (fun _ ↦ z) (fun _ ↦ x)
  continuous_toFun := isClosed_singleton.continuous_piecewise_of_specializes
    continuous_const continuous_const fun _ ↦ h
  source' := by simp
  target' := by simp

/-- An ultraconnected space times a nontrivial arc-connected space is arc connected. -/
theorem arcConnectedSpace_ultraconnected_prod [UltraconnectedSpace X]
    [ArcConnectedSpace Y] [Nontrivial Y] : ArcConnectedSpace (X × Y) := by
  refine ⟨fun ⟨x, i⟩ ⟨y, j⟩ hxy ↦ ?_⟩
  by_cases hij : i = j
  · subst j
    have hne : x ≠ y := fun h ↦ hxy (Prod.ext h rfl)
    obtain ⟨z, hx, hy⟩ := UltraconnectedSpace.exists_specializes x y
    obtain ⟨w, hw⟩ := exists_ne i
    obtain ⟨p, hp⟩ := ArcConnectedSpace.exists_injective_path i w hw.symm
    let a := (specializationStep hx).prod p
    let b := (specializationStep hy).symm.prod p.symm
    have ha : Function.Injective a := fun _ _ h ↦ hp (congrArg Prod.snd h)
    have hb : Function.Injective b := fun _ _ h ↦
      (hp.comp unitInterval.symm_bijective.injective) (congrArg Prod.snd h)
    refine ⟨a.trans b, injective_path_trans a b ha hb ?_⟩
    intro s t h
    by_cases hs : s = 1
    · subst s
      exact ⟨rfl, hb (h.symm.trans (a.target.trans b.source.symm))⟩
    by_cases ht : t = 0
    · subst t
      exact ⟨ha (h.trans (b.source.trans a.target.symm)), rfl⟩
    have he := congrArg Prod.fst h
    exact (hne (by simpa [a, b, specializationStep, unitInterval.symm_eq_one, hs, ht]
      using he)).elim
  · obtain ⟨p⟩ := PathPreconnectedSpace.joined x y
    obtain ⟨q, hq⟩ := ArcConnectedSpace.exists_injective_path i j hij
    exact ⟨p.prod q, fun _ _ h ↦ hq (congrArg Prod.snd h)⟩

/-- A nontrivial arc-connected space times an ultraconnected space is arc connected. -/
theorem arcConnectedSpace_prod_ultraconnected [UltraconnectedSpace X]
    [ArcConnectedSpace Y] [Nontrivial Y] : ArcConnectedSpace (Y × X) :=
  (Homeomorph.arcConnectedSpace_iff (Homeomorph.prodComm Y X)).mpr
    arcConnectedSpace_ultraconnected_prod

/-- An ultraconnected space times an arc-connected space that is not totally path
disconnected is arc connected. -/
theorem arcConnectedSpace_ultraconnected_prod_of_not_totallyPathDisconnected
    [UltraconnectedSpace X] [ArcConnectedSpace Y]
    (hY : ¬TotallyPathDisconnectedSpace Y) : ArcConnectedSpace (X × Y) := by
  rcases subsingleton_or_nontrivial Y with h | h
  · let := h
    exact (hY inferInstance).elim
  · let := h
    exact arcConnectedSpace_ultraconnected_prod

/-- An arc-connected space that is not totally path disconnected times an ultraconnected
space is arc connected. -/
theorem arcConnectedSpace_prod_ultraconnected_of_not_totallyPathDisconnected
    [UltraconnectedSpace X] [ArcConnectedSpace Y]
    (hY : ¬TotallyPathDisconnectedSpace Y) : ArcConnectedSpace (Y × X) :=
  (Homeomorph.arcConnectedSpace_iff (Homeomorph.prodComm Y X)).mpr
    (arcConnectedSpace_ultraconnected_prod_of_not_totallyPathDisconnected hY)

end TopologyByExample
