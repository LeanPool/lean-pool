/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.OpenExtension
public import LeanPool.TopologyByExample.Theorems.ArcSubspaceTools
public import LeanPool.TopologyByExample.Theorems.LocalArcBasics

/-!
# Arcs and local arc connectedness of open extensions

The added point has the whole space as its only open neighbourhood. Replacing
one endpoint of an injective path by this point preserves continuity and injectivity.
Local arc connectedness of the extension is equivalent to local arc connectedness
of the original space together with global arc connectedness of the extension.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample.OpenExtension

variable {X : Type*} [TopologicalSpace X]

private noncomputable def replaceSource {x y : X} (p : Path x y) : Path point (some y) where
  toFun := fun t ↦ if t = 0 then point else some (p t)
  continuous_toFun := by
    classical
    apply continuous_def.mpr
    intro U hU
    by_cases hp : point ∈ U
    · rw [eq_univ_of_isOpen_of_point_mem hU hp]
      simp
    · have he : (fun t ↦ if t = 0 then point else some (p t)) ⁻¹' U =
          ({0} : Set unitInterval)ᶜ ∩ (fun t ↦ some (p t)) ⁻¹' U := by
        ext t
        by_cases ht : t = 0 <;> simp [ht, hp]
      rw [he]
      exact isClosed_singleton.isOpen_compl.inter
        (hU.preimage (continuous_some.comp p.continuous))
  source' := by simp
  target' := by simp

private theorem replaceSource_injective {x y : X} (p : Path x y)
    (hp : Function.Injective p) : Function.Injective (replaceSource p) := by
  classical
  intro s t h
  change (if s = 0 then point else some (p s)) =
    (if t = 0 then point else some (p t)) at h
  by_cases hs : s = 0
  · subst s
    by_cases ht : t = 0
    · exact ht.symm
    · simp [ht] at h
  by_cases ht : t = 0
  · subst t
    simp [hs] at h
  exact hp (some_injective (by simpa [hs, ht] using h))

private theorem exists_injective_path_from_point [ArcConnectedSpace X] [Nontrivial X]
    (x : X) : ∃ p : Path point (some x), Function.Injective p := by
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨p, hp⟩ := ArcConnectedSpace.exists_injective_path y x hy
  exact ⟨replaceSource p, replaceSource_injective p hp⟩

/-- The open extension of a nontrivial arc-connected space is arc connected. -/
theorem arcConnectedSpace [ArcConnectedSpace X] [Nontrivial X] :
    ArcConnectedSpace (OpenExtension X) := by
  refine ⟨fun a b hab ↦ ?_⟩
  induction a using OpenExtension.rec with
  | point =>
    induction b using OpenExtension.rec with
    | point => exact (hab rfl).elim
    | coe y => exact exists_injective_path_from_point y
  | coe x =>
    induction b using OpenExtension.rec with
    | point =>
      obtain ⟨p, hp⟩ := exists_injective_path_from_point x
      exact ⟨p.symm, hp.comp unitInterval.symm_bijective.injective⟩
    | coe y =>
      obtain ⟨p, hp⟩ := ArcConnectedSpace.exists_injective_path x y
        (fun he ↦ hab (congrArg some he))
      exact ⟨p.map continuous_some, some_injective.comp hp⟩

/-- An arc-connected space that is not totally path disconnected has an arc-connected
open extension. -/
theorem arcConnectedSpace_of_not_totallyPathDisconnected [ArcConnectedSpace X]
    (hX : ¬TotallyPathDisconnectedSpace X) : ArcConnectedSpace (OpenExtension X) := by
  rcases subsingleton_or_nontrivial X with h | h
  · let := h
    exact (hX inferInstance).elim
  · let := h
    exact arcConnectedSpace

/-- The open extension is locally arc connected exactly when the original space is locally
arc connected and the whole extension is arc connected. -/
theorem locallyArcConnectedSpace_iff :
    LocallyArcConnectedSpace (OpenExtension X) ↔
      LocallyArcConnectedSpace X ∧ ArcConnectedSpace (OpenExtension X) := by
  constructor
  · intro h
    refine ⟨locallyArcConnectedSpace_of_isOpenEmbedding isOpenEmbedding_some, ?_⟩
    obtain ⟨V, hV, hpV, -, hA⟩ := h.exists_open point univ isOpen_univ (mem_univ _)
    have he : V = univ := eq_univ_of_isOpen_of_point_mem hV hpV
    subst V
    exact (Homeomorph.arcConnectedSpace_iff (Homeomorph.Set.univ _)).mp hA
  · rintro ⟨hX, hA⟩
    refine ⟨fun z U hU hz ↦ ?_⟩
    induction z using OpenExtension.rec with
    | point =>
      have he : U = univ := eq_univ_of_isOpen_of_point_mem hU hz
      subst U
      exact ⟨univ, isOpen_univ, mem_univ _, subset_rfl,
        (Homeomorph.arcConnectedSpace_iff (Homeomorph.Set.univ _)).mpr hA⟩
    | coe x =>
      exact LocallyArcConnectedSpace.exists_open_image isOpenEmbedding_some x hU hz

end TopologyByExample.OpenExtension
