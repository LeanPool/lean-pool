/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HereditaryUnicoherence
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Connected fibers and monotone inverse limits

Closed maps with connected fibers pull connected subsets of their range back
to connected sets. This supplies the monotonicity of inverse-limit projections
and the local connectedness of onto monotone inverse sequences.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample

/-- A map is monotone in the topological sense when all its fibers are connected. -/
def HasConnectedFibers {X Y : Type*} [TopologicalSpace X] (f : X → Y) : Prop :=
  ∀ y, IsPreconnected (f ⁻¹' {y})

/-- A closed map with connected fibers pulls connected subsets of its range
back to connected sets. -/
theorem isPreconnected_preimage_of_connectedFibers {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsClosedMap f)
    (hconn : HasConnectedFibers f) {S : Set Y} (hS : IsPreconnected S)
    (hSf : S ⊆ range f) : IsPreconnected (f ⁻¹' S) := by
  apply isPreconnected_closed_iff.mpr
  intro U V hU hV hcover hneU hneV
  have himage : f '' (f ⁻¹' S) = S := image_preimage_eq_of_subset hSf
  obtain ⟨y, hyS, ⟨a, haU, hay⟩, b, hbV, hby⟩ :=
    isPreconnected_closed_iff.mp hS (f '' U) (f '' V) (hf U hU) (hf V hV)
      (by simpa only [himage, image_union] using image_mono (f := f) hcover)
      (by simpa only [image_preimage_inter] using hneU.image f)
      (by simpa only [image_preimage_inter] using hneV.image f)
  obtain ⟨z, hz, hzU, hzV⟩ := isPreconnected_closed_iff.mp (hconn y) U V hU hV
    (fun z hz ↦ hcover (show f z ∈ S from (mem_singleton_iff.mp hz) ▸ hyS))
    ⟨a, hay, haU⟩ ⟨b, hby, hbV⟩
  exact ⟨z, (show f z ∈ S from (mem_singleton_iff.mp hz) ▸ hyS), hzU, hzV⟩

namespace SequentialInverseLimit

variable {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
variable (f : ∀ n, C(X (n + 1), X n))

/-- Coordinate restrictions fixing a chosen initial segment and then pulling its last fiber back. -/
def fiberRestrictions (n : ℕ) (x : Limit f) : (m : ℕ) → Set (X m)
  | 0 => {projection f 0 x}
  | m + 1 => if m < n then {projection f (m + 1) x}
      else f m ⁻¹' fiberRestrictions n x m

/-- Each restriction through the selected coordinate is a singleton. -/
theorem fiberRestrictions_eq_singleton (n : ℕ) (x : Limit f) (m : ℕ) (hm : m ≤ n) :
    fiberRestrictions f n x m = {projection f m x} := by
  cases m with
  | zero => rfl
  | succ m => simp [fiberRestrictions, show m < n by omega]

/-- The fiber restrictions are compatible with the bonding maps. -/
theorem mapsTo_fiberRestrictions (n : ℕ) (x : Limit f) (m : ℕ) :
    MapsTo (f m) (fiberRestrictions f n x (m + 1)) (fiberRestrictions f n x m) := by
  by_cases hm : m < n
  · rw [fiberRestrictions, ite_eq_left hm, fiberRestrictions_eq_singleton f n x m (by omega)]
    rintro y rfl
    exact bonding_projection f m x
  · rw [fiberRestrictions, ite_eq_right hm]
    exact fun _ h ↦ h

/-- All coordinate fiber restrictions recover exactly the specified projection fiber. -/
theorem coordinate_conditions_fiberRestrictions (n : ℕ) (x : Limit f) :
    {y : Limit f | ∀ m, projection f m y ∈ fiberRestrictions f n x m} =
      (projection f n) ⁻¹' {projection f n x} := by
  ext y
  constructor
  · intro hy
    simpa only [fiberRestrictions_eq_singleton f n x n le_rfl, mem_preimage] using hy n
  · intro hy m
    change projection f n y = projection f n x at hy
    induction m with
    | zero => exact projection_eq_of_le f (Nat.zero_le n) hy
    | succ m ih =>
      by_cases hm : m < n
      · simp only [fiberRestrictions, ite_eq_left hm, mem_singleton_iff]
        exact projection_eq_of_le f (by omega) hy
      · simpa only [fiberRestrictions, ite_eq_right hm, mem_preimage, bonding_projection] using ih

variable [∀ n, CompactSpace (X n)] [∀ n, T2Space (X n)]

/-- Onto monotone bonding maps have connected inverse-limit projection fibers. -/
theorem hasConnectedFibers_projection (hsurj : ∀ n, Function.Surjective (f n))
    (hconn : ∀ n, HasConnectedFibers (f n)) (n : ℕ) :
    HasConnectedFibers (projection f n) := by
  intro z
  by_cases hne : ((projection f n) ⁻¹' {z}).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hxz : projection f n x = z := hx
    rw [← hxz, ← coordinate_conditions_fiberRestrictions f n x]
    apply isPreconnected_coordinate_conditions f (fiberRestrictions f n x)
      (mapsTo_fiberRestrictions f n x)
    · intro m
      induction m with
      | zero => exact isCompact_singleton
      | succ m ih =>
        by_cases hm : m < n
        · simp only [fiberRestrictions, ite_eq_left hm]
          exact isCompact_singleton
        · simp only [fiberRestrictions, ite_eq_right hm]
          exact (ih.isClosed.preimage (f m).continuous).isCompact
    · intro m
      induction m with
      | zero => exact isPreconnected_singleton
      | succ m ih =>
        by_cases hm : m < n
        · simp only [fiberRestrictions, ite_eq_left hm]
          exact isPreconnected_singleton
        · simp only [fiberRestrictions, ite_eq_right hm]
          exact isPreconnected_preimage_of_connectedFibers (f m).continuous.isClosedMap
            (hconn m) ih (by simp [Set.range_eq_univ.mpr (hsurj m)])
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty

/-- Every neighborhood in a compact inverse limit contains a single open coordinate cylinder. -/
theorem exists_coordinate_neighborhood (x : Limit f) {U : Set (Limit f)} (hU : U ∈ 𝓝 x) :
    ∃ (n : ℕ) (V : Set (X n)), IsOpen V ∧ projection f n x ∈ V ∧ projection f n ⁻¹' V ⊆ U := by
  have hK : IsCompact (interior U)ᶜ := isOpen_interior.isClosed_compl.isCompact
  have hx : x ∉ (interior U)ᶜ := not_not.mpr (mem_interior_iff_mem_nhds.mpr hU)
  rw [mem_compact_iff_projections f hK x] at hx
  push Not at hx
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, (projection f n '' (interior U)ᶜ)ᶜ,
    (hK.image (projection f n).continuous).isClosed.isOpen_compl, hn, ?_⟩
  intro y hy
  apply interior_subset
  by_contra h
  exact hy (mem_image_of_mem _ h)

/-- Onto monotone inverse sequences of locally connected compact Hausdorff spaces
are locally connected. -/
theorem locallyConnectedSpace_of_monotone [∀ n, LocallyConnectedSpace (X n)]
    (hsurj : ∀ n, Function.Surjective (f n)) (hconn : ∀ n, HasConnectedFibers (f n)) :
    LocallyConnectedSpace (Limit f) := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x U hU
  let : ∀ n, Nonempty (X n) := fun n ↦ ⟨projection f n x⟩
  obtain ⟨n, V, hV, hxV, hVU⟩ := exists_coordinate_neighborhood f x hU
  obtain ⟨W, hWV, hW, hxW, hWconn⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace (X n))
      (projection f n x) V (hV.mem_nhds hxV)
  refine ⟨projection f n ⁻¹' W, (preimage_mono hWV).trans hVU,
    hW.preimage (projection f n).continuous, hxW, ⟨⟨x, hxW⟩, ?_⟩⟩
  exact isPreconnected_preimage_of_connectedFibers (projection f n).continuous.isClosedMap
    (hasConnectedFibers_projection f hsurj hconn n) hWconn.isPreconnected
    (by simp [Set.range_eq_univ.mpr (surjective_projection f hsurj n)])

end SequentialInverseLimit
end TopologyByExample
