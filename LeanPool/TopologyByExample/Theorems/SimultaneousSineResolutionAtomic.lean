/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SimultaneousSineResolution
public import LeanPool.TopologyByExample.Theorems.HereditarilyDecomposableInverseLimits

/-!
# Atomic fibres of simultaneous resolutions

Forgetting all but one height reduces the crossing and path arguments to
the single-point resolution. Distinct indexing forces the other coordinates,
so a subcontinuum crossing an exceptional fibre contains its whole interval.
Selecting a continuumwise-dense set therefore makes every path project
constantly to the preceding space.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace TopologyByExample

/-- A set meets every nondegenerate subcontinuum. -/
def IsContinuumwiseDense {X : Type*} [TopologicalSpace X] (D : Set X) : Prop :=
  ∀ S : Set X, IsCompact S → IsPreconnected S → ¬S.Subsingleton → (S ∩ D).Nonempty

namespace SineInsertion

variable {X : Type*} [MetricSpace X] (D : Set X)

/-- Over a selected point its own height is the only free coordinate. -/
theorem eq_of_selected_projection {d : D} {z w : Simultaneous D}
    (hz : simultaneousProjection D z = d.val) (hw : simultaneousProjection D w = d.val)
    (he : (z.val.2 d).val = (w.val.2 d).val) : z = w := by
  apply Subtype.ext
  apply Prod.ext (hz.trans hw.symm)
  funext e
  apply Subtype.ext
  by_cases hed : e = d
  · subst e
    exact he
  · have hze : z.val.1 ≠ e.val := fun h ↦ hed (Subtype.ext (h.symm.trans hz))
    have hwe : w.val.1 ≠ e.val := fun h ↦ hed (Subtype.ext (h.symm.trans hw))
    rw [(z.property e).resolve_left hze, (w.property e).resolve_left hwe]
    exact congrArg (fun x ↦ Real.sin (dist x e.val)⁻¹) (hz.trans hw.symm)

/-- A subcontinuum crossing a selected fibre contains that whole interval. -/
theorem simultaneousFiber_subset_of_crossing {S : Set (Simultaneous D)} (hSc : IsCompact S)
    (hS : IsPreconnected S) {d : D} {a b : Simultaneous D} (ha : a ∈ S) (hb : b ∈ S)
    (hap : simultaneousProjection D a = d.val) (hbp : simultaneousProjection D b ≠ d.val) :
    simultaneousProjection D ⁻¹' {d.val} ⊆ S := by
  let c := singleCoordinate D d
  have hfull := fiber_subset_of_crossing d.val (hSc.image c.continuous)
    (hS.image c c.continuous.continuousOn) (mem_image_of_mem c ha) (mem_image_of_mem c hb)
    hap hbp
  intro z hz
  obtain ⟨w, hw, he⟩ := hfull (show c z ∈ projection d.val ⁻¹' {d.val} from hz)
  have hwp : simultaneousProjection D w = d.val :=
    (congrArg (projection d.val) he).trans hz
  have hheight : (w.val.2 d).val = (z.val.2 d).val :=
    congrArg (fun u : Resolution d.val ↦ u.val.2) he
  exact eq_of_selected_projection D hwp hz hheight ▸ hw

/-- Every subcontinuum meets a simultaneous projection fibre in a connected set. -/
theorem isPreconnected_inter_simultaneousFiber {S : Set (Simultaneous D)} (hSc : IsCompact S)
    (hS : IsPreconnected S) (x : X) :
    IsPreconnected (S ∩ simultaneousProjection D ⁻¹' {x}) := by
  by_cases hx : x ∈ D
  · by_cases hsub : S ⊆ simultaneousProjection D ⁻¹' {x}
    · simpa only [inter_eq_left.mpr hsub] using hS
    · obtain ⟨b, hb, hbp⟩ := not_subset.mp hsub
      by_cases hne : (S ∩ simultaneousProjection D ⁻¹' {x}).Nonempty
      · obtain ⟨a, ha, hap⟩ := hne
        have hfull := simultaneousFiber_subset_of_crossing D hSc hS (d := ⟨x, hx⟩)
          ha hb hap hbp
        rw [inter_eq_right.mpr hfull]
        exact hasConnectedFibers_simultaneousProjection D x
      · rw [not_nonempty_iff_eq_empty.mp hne]
        exact isPreconnected_empty
  · rw [simultaneousFiber_eq_singleton D hx]
    exact (show (S ∩ {simultaneousGraphPoint D x}).Subsingleton from
      fun _ ha _ hb ↦ (mem_singleton_iff.mp ha.2).trans
        (mem_singleton_iff.mp hb.2).symm).isPreconnected

/-- Simultaneous projection remains monotone on every subcontinuum. -/
theorem hasHereditarilyConnectedFibers_simultaneousProjection :
    HasHereditarilyConnectedFibers (simultaneousProjection D) := by
  intro S hSc hS x
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  have he : Subtype.val '' ((fun z : S ↦ simultaneousProjection D z.val) ⁻¹' {x}) =
      S ∩ simultaneousProjection D ⁻¹' {x} := by
    ext z
    simp [and_comm]
  rw [he]
  exact isPreconnected_inter_simultaneousFiber D hSc hS x

/-- Simultaneous resolution preserves hereditary decomposability. -/
theorem hereditarilyDecomposableSpace_simultaneous (hX : HereditarilyDecomposableSpace X) :
    HereditarilyDecomposableSpace (Simultaneous D) := by
  intro S hSc hS hI
  let : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let R := simultaneousProjection D '' S
  let q : S → R := fun z ↦ ⟨simultaneousProjection D z.val, mem_image_of_mem _ z.property⟩
  have hq : Continuous q :=
    ((simultaneousProjection D).continuous.comp continuous_subtype_val).subtype_mk _
  have hqs : Function.Surjective q := by
    rintro ⟨_, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hqc : HasConnectedFibers q := by
    intro y
    convert hasHereditarilyConnectedFibers_simultaneousProjection D S hSc hS y.val using 1
    ext z
    simp [q, Subtype.ext_iff]
  have hR : R.Subsingleton := hX R (hSc.image (simultaneousProjection D).continuous)
    (hS.image _ (simultaneousProjection D).continuous.continuousOn)
    (hI.of_surjective_monotone hq hqs hqc)
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha⟩ := hne
    have hsame (z : S) : simultaneousProjection D z.val = simultaneousProjection D a :=
      hR (mem_image_of_mem _ z.property) (mem_image_of_mem _ ha)
    by_cases hd : simultaneousProjection D a ∈ D
    · let d : D := ⟨simultaneousProjection D a, hd⟩
      have hinj : Function.Injective (fun z : S ↦ (z.val.val.2 d).val) := by
        intro z w he
        exact Subtype.ext (eq_of_selected_projection D (hsame z) (hsame w) he)
      have hsub := hI.subsingleton_of_injective_real
        (continuous_subtype_val.comp ((continuous_apply d).comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))) hinj
      intro z hz w hw
      exact congrArg Subtype.val (@Subsingleton.elim S hsub ⟨z, hz⟩ ⟨w, hw⟩)
    · intro z hz w hw
      have hz' := hsame ⟨z, hz⟩
      have hw' := hsame ⟨w, hw⟩
      have hsingleton := simultaneousFiber_eq_singleton D hd
      change z ∈ simultaneousProjection D ⁻¹' {simultaneousProjection D a} at hz'
      change w ∈ simultaneousProjection D ⁻¹' {simultaneousProjection D a} at hw'
      rw [hsingleton] at hz' hw'
      exact (mem_singleton_iff.mp hz').trans (mem_singleton_iff.mp hw').symm
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact subsingleton_empty

/-- Resolving a continuumwise-dense set makes every path project to one point. -/
theorem simultaneousProjection_eq_of_joined (hD : IsContinuumwiseDense D)
    {a b : Simultaneous D} (h : Joined a b) :
    simultaneousProjection D a = simultaneousProjection D b := by
  let : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
  by_contra hne
  let γ := h.somePath
  let g : unitInterval → X := fun t ↦ simultaneousProjection D (γ t)
  have hg : Continuous g := (simultaneousProjection D).continuous.comp γ.continuous
  have hgn : ¬(range g).Subsingleton := by
    intro hs
    apply hne
    exact hs ⟨0, by simp [g, γ]⟩ ⟨1, by simp [g, γ]⟩
  obtain ⟨x, ⟨t, ht⟩, hx⟩ := hD (range g) (isCompact_range hg)
    (isPreconnected_range hg) hgn
  let d : D := ⟨x, hx⟩
  have hstart : projection d.val (singleCoordinate D d (γ t)) = d.val := ht
  have hleft := projection_eq_of_joined d.val
    (((PathConnectedSpace.joined t 0).map γ.continuous).map (singleCoordinate D d).continuous)
    hstart
  have hright := projection_eq_of_joined d.val
    (((PathConnectedSpace.joined t 1).map γ.continuous).map (singleCoordinate D d).continuous)
    hstart
  apply hne
  simpa [singleCoordinate, projection, simultaneousProjection, γ] using hleft.trans hright.symm

end SineInsertion
end TopologyByExample
