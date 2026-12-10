/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SolomonVariantLevels
public import LeanPool.TopologyByExample.Theorems.CountablyMetacompactProducts
import LeanPool.TopologyByExample.Theorems.Disconnectedness

/-!
# A countably metacompact variant of Solomon's space

Replace every isolated point of Solomon's space by countably many isolated copies.
The limit stratum has just one nonisolated point. Countable metacompactness
follows from the closed levels, and an ultrafilter trace retains the obstruction
to a clopen base at the apex.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace OnePoint
open TopologyByExample.SolomonSystem.Space
namespace TopologyByExample.SolomonVariant

/-- The ordinary interval of isolated points in Solomon's space. -/
def reservoir : Set SolomonScattered := range isolated

/-- The space with the isolated interval repeated at each finite level. -/
abbrev Space := IsolatedLevels.Space reservoir

/-- The old apex is in the residual stratum. -/
theorem apex_notMem_reservoir : (apex : SolomonScattered) ∉ reservoir := by simp [reservoir]

/-- The point at which the clopen-base obstruction survives. -/
noncomputable def tip : Space := IsolatedLevels.sample reservoir apex 0

instance : Nonempty Space := ⟨tip⟩

/-- The height of the underlying Solomon point. -/
noncomputable def coord (z : Space) : ℝ := height (IsolatedLevels.proj reservoir z)

theorem continuous_coord : Continuous coord :=
  continuous_height.comp (IsolatedLevels.continuous_proj reservoir)

@[simp] theorem coord_tip : coord tip = 1 := by simp [coord, tip, height]

theorem isOpen_singleton_of_mem {x : SolomonScattered} (hx : x ∈ reservoir) :
    IsOpen ({x} : Set SolomonScattered) := by
  obtain ⟨y, rfl⟩ := hx
  exact isOpen_singleton_isolated _

/-- The regularity and separation properties follow from those of the product. -/
theorem completelyRegularSpace : CompletelyRegularSpace Space := inferInstance

theorem t2Space : T2Space Space := inferInstance

theorem scatteredSpace : ScatteredSpace Space :=
  ScatteredSpace.of_injective Subtype.val_injective continuous_subtype_val

theorem totallySeparatedSpace : TotallySeparatedSpace Space := by
  refine totallySeparatedSpace_iff_exists_isClopen.mpr fun x y hxy ↦ ?_
  obtain ⟨U, hU, hx, hy⟩ := exists_isClopen_of_totally_separated
    (show x.val ≠ y.val from fun e ↦ hxy (Subtype.ext e))
  exact ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hx, hy⟩

/-- The old obstruction excludes every clopen neighbourhood near the new apex. -/
theorem not_clopen_tip_upper_half {C : Set Space} (hC : IsClopen C) (ht : tip ∈ C)
    (hsub : C ⊆ coord ⁻¹' Ioi (1 / 2 : ℝ)) : False := by
  apply Solomon.not_clopen_apex_upper_half
    (IsolatedLevels.isClopen_trace reservoir (fun _ ↦ isOpen_singleton_of_mem) hC)
    ((IsolatedLevels.mem_trace_of_notMem reservoir apex_notMem_reservoir C).mpr ht)
  have h := IsolatedLevels.trace_mono reservoir hsub
  change IsolatedLevels.trace reservoir C ⊆
    IsolatedLevels.trace reservoir (IsolatedLevels.proj reservoir ⁻¹'
      (height ⁻¹' Ioi (1 / 2 : ℝ))) at h
  rwa [IsolatedLevels.trace_preimage] at h

theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace Space := by
  intro h
  have ht : tip ∈ coord ⁻¹' Ioi (1 / 2 : ℝ) := by
    change 1 / 2 < coord tip
    rw [coord_tip]
    norm_num
  obtain ⟨C, hC, htip, hsub⟩ := exists_isClopen_mem_of_isOpen
    (isOpen_Ioi.preimage continuous_coord) ht
  exact not_clopen_tip_upper_half hC htip hsub

/-- A space in which every point away from one given point is isolated is countably metacompact. -/
theorem countablyMetacompact_of_singleton_exception {Y : Type*} [TopologicalSpace Y]
    (p : Y) (h : ∀ x ≠ p, IsOpen ({x} : Set Y)) : CountablyMetacompactSpace Y := by
  classical
  apply countablyMetacompactSpace_of_open_envelopes
  intro F _ _ hF
  let G := fun n ↦ if p ∈ F n then univ else F n
  refine ⟨G, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · by_cases hp : p ∈ F n
    · simp [G, hp]
    · rw [show G n = F n by simp [G, hp], isOpen_iff_forall_mem_open]
      exact fun x hx ↦ ⟨{x}, singleton_subset_iff.mpr hx, h x (fun e ↦ hp (e ▸ hx)), rfl⟩
  · by_cases hp : p ∈ F n <;> simp [G, hp]
  · apply eq_empty_of_forall_notMem
    intro x hx
    have hex (y : Y) : ∃ n, y ∉ F n := by
      by_contra! hall
      exact (eq_empty_iff_forall_notMem.mp hF y) (mem_iInter.mpr hall)
    obtain ⟨a, ha⟩ := hex p
    obtain ⟨b, hb⟩ := hex x
    rename_i hm
    have hp : p ∉ F (max a b) := fun h ↦ ha (hm (le_max_left _ _) h)
    have hz := mem_iInter.mp hx (max a b)
    exact hb (hm (le_max_right _ _) (by simpa [G, hp] using hz))

/-- The two kinds of horizontal levels are countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace Space := by
  let : DiscreteTopology reservoir := discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
    have h := (isOpen_singleton_of_mem x.property).preimage
      (continuous_subtype_val : Continuous (Subtype.val : reservoir → SolomonScattered))
    convert h using 1
    ext y
    exact Subtype.ext_iff
  let : CountablyMetacompactSpace ↥(reservoirᶜ) := by
    apply countablyMetacompact_of_singleton_exception ⟨apex, apex_notMem_reservoir⟩
    rintro ⟨x,hx⟩ hne
    cases x with
    | isolated i => exact (hx ⟨i,rfl⟩).elim
    | apex => exact (hne rfl).elim
    | middle m =>
      have h := (isOpen_basic m ∅).preimage
        (continuous_subtype_val : Continuous (Subtype.val : ↥(reservoirᶜ) → SolomonScattered))
      convert h using 1
      ext ⟨y, hy⟩
      cases y with
      | isolated i => exact (hy ⟨i, rfl⟩).elim
      | apex => simp
      | middle a => simp
  let : CountablyMetacompactSpace reservoir := by
    apply countablyMetacompact_of_singleton_exception ⟨isolated ⟨1 / 2, by norm_num⟩,
      ⟨_, rfl⟩⟩
    exact fun _ _ ↦ isOpen_discrete _
  exact IsolatedLevels.countablyMetacompactSpace reservoir

end TopologyByExample.SolomonVariant
