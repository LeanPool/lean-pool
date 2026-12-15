/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.CompleteMetricBiconnected

/-!
# Common ports after finite deletion

In the planar carrier, two nondegenerate connected subsets meet in the core after any finite
set of core points is excluded from consideration. In the complete metric example this supplies
a common port different from a chosen port that will be replaced by a space.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace Cardinal

namespace TopologyByExample.Conj5Carrier

open MillerPlane

/-- Both color classes can be tested using only the surviving dense core. -/
theorem exists_common_core_avoiding (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) (htraces : Function.Surjective traces)
    (F : Set carrier) (hF : F.Finite) {S T : Set carrier}
    (hSM : S ⊆ carrierSet D colors traces) (hTM : T ⊆ carrierSet D colors traces)
    (hS : IsPreconnected S) (hT : IsPreconnected T)
    (hSn : ¬S.Subsingleton) (hTn : ¬T.Subsingleton) :
    (S ∩ T ∩ (D.points \ F)).Nonempty := by
  let K := D.points \ F
  let R := S ∩ K
  have hK : Dense K := D.dense.sdiff_finite hF
  rcases exists_locallyDense_of_dense_partition hK R inter_subset_right with hR | hB
  · obtain ⟨a, ha⟩ := htraces ⟨R, inter_subset_right.trans sdiff_subset, hR⟩
    obtain ⟨p, hpJ, hpT⟩ := (stages D colors traces a).curve.separating_carrier.inter_nonempty
      hT (dense_connected_subset D colors traces hTM hT hTn)
    have hpR := carrier_mem_of_mem_curve D colors traces a (hTM hpT) hpJ
    change p ∈ (traces a).val at hpR
    rw [ha] at hpR
    exact ⟨p, ⟨hpR.1, hpT⟩, hpR.2⟩
  · obtain ⟨a, ha⟩ := htraces ⟨K \ R, sdiff_subset.trans sdiff_subset, hB⟩
    obtain ⟨p, hpJ, hpS⟩ := (stages D colors traces a).curve.separating_carrier.inter_nonempty
      hS (dense_connected_subset D colors traces hSM hS hSn)
    have hpB := carrier_mem_of_mem_curve D colors traces a (hSM hpS) hpJ
    change p ∈ (traces a).val at hpB
    rw [ha] at hpB
    exact False.elim (hpB.2 ⟨hpS, hpB.1⟩)

end TopologyByExample.Conj5Carrier

namespace TopologyByExample.Conj5Complete

open MetricAmalgam

variable (hCH : continuum.{0} = aleph 1)

/-- The closed discrete ports of the complete metric example. -/
def ports : Set (Space hCH) := range (core (port hCH) (isometry_port hCH))

/-- Every subset of the ports is closed in the entire space. -/
theorem isClosed_of_subset_ports {A : Set (Space hCH)} (hA : A ⊆ ports hCH) :
    IsClosed A := by
  let j := core (port hCH) (isometry_port hCH)
  have he : Topology.IsClosedEmbedding j :=
    (isometry_core (port hCH) (isometry_port hCH)).isClosedEmbedding
  rw [← image_preimage_eq_of_subset hA]
  exact he.isClosedMap _ (isClosed_discrete _)

/-- The port family has infinitely many points. -/
theorem infinite_ports : (ports hCH).Infinite :=
  Set.infinite_range_of_injective (isometry_core (port hCH) (isometry_port hCH)).injective

/-- The carrier images of nondegenerate connected sets meet outside any one chosen core point. -/
theorem carrier_core_intersection_avoiding (k : Core) (A B : Set (Carrier hCH))
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAn : ¬A.Subsingleton) (hBn : ¬B.Subsingleton) :
    ∃ l : Core, l ≠ k ∧ coreMap hCH l ∈ A ∧ coreMap hCH l ∈ B := by
  let e : Carrier hCH ≃ₜ Conj5Carrier.constructedSet hCH := BoundedMetric.homeomorph
  let f : Carrier hCH → MillerPlane.carrier := Subtype.val ∘ e
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hfc : Continuous f := continuous_subtype_val.comp e.continuous
  have hsub (S : Set (Carrier hCH)) : f '' S ⊆ Conj5Carrier.constructedSet hCH := by
    rintro _ ⟨x, _, rfl⟩
    exact (e x).property
  have hn (S : Set (Carrier hCH)) (hs : ¬ S.Subsingleton) : ¬ (f '' S).Subsingleton :=
    fun h ↦ hs fun x hx y hy ↦ hf (h (mem_image_of_mem f hx) (mem_image_of_mem f hy))
  obtain ⟨z, ⟨⟨x, hx, hxz⟩, ⟨y, hy, hyz⟩⟩, hz, hzk⟩ :=
    Conj5Carrier.exists_common_core_avoiding Conj5Carrier.core _ _
      (Conj5Carrier.exists_trace_enumeration Conj5Carrier.core hCH).choose_spec
      {f (coreMap hCH k)} (finite_singleton _) (hsub A) (hsub B)
      (hA.image f hfc.continuousOn) (hB.image f hfc.continuousOn) (hn A hAn) (hn B hBn)
  let l : Core := ⟨⟨z, hz⟩⟩
  have hl : f (coreMap hCH l) = z := rfl
  refine ⟨l, fun he ↦ hzk (he ▸ hl.symm), ?_, ?_⟩
  · rwa [hf (hl.trans hxz.symm)]
  · rwa [hf (hl.trans hyz.symm)]

/-- Nondegenerate connected subsets meet at a common port other than the specified one. -/
theorem common_port_avoiding (p : ports hCH) (A B : Set (Space hCH))
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAn : ¬A.Subsingleton) (hBn : ¬B.Subsingleton) :
    ∃ z ∈ ports hCH, z ≠ p.val ∧ z ∈ A ∧ z ∈ B := by
  obtain ⟨k, hk⟩ := p.property
  let hDM := Conj5Carrier.core_subset_constructedSet hCH
  let g := fun i : Copies hCH ↦ Conj5CompletePieces.map i.1 hDM
  let c := coreMap hCH
  let hg := fun i : Copies hCH ↦ Conj5CompletePieces.lipschitz_map i.1 hDM
  let hc := fun (i : Copies hCH) k ↦ Conj5CompletePieces.map_port i.1 hDM k
  let hs := fun (i : Copies hCH) x k ↦ Conj5CompletePieces.eq_port_of_map_eq i.1 hDM x k
  let f := map (port hCH) (isometry_port hCH) g c hg hc
  have hf : Continuous f := (lipschitz_map (port hCH) (isometry_port hCH) g c hg hc).continuous
  have ht := @isTotallyDisconnected_fiber (Copies hCH) Core (Carrier hCH) (Piece hCH)
    inferInstance inferInstance (fun _ ↦ inferInstance) inferInstance (port hCH)
    (isometry_port hCH) g c hg hc inferInstance inferInstance (fun _ ↦ inferInstance)
    (fun i ↦ Conj5CompletePieces.totallyDisconnectedSpace i.1) hs
  obtain ⟨l, hl, ⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩ :=
    carrier_core_intersection_avoiding hCH k (f '' A) (f '' B)
      (hA.image f hf.continuousOn) (hB.image f hf.continuousOn)
      (not_subsingleton_image_of_totallyDisconnected_fibers ht hA hAn)
      (not_subsingleton_image_of_totallyDisconnected_fibers ht hB hBn)
  have hxl' := (map_eq_core_iff (port hCH) (isometry_port hCH) g c hg hc hs x l).mp hxl
  have hyl' := (map_eq_core_iff (port hCH) (isometry_port hCH) g c hg hc hs y l).mp hyl
  refine ⟨_, mem_range_self l, ?_, hxl' ▸ hx, hyl' ▸ hy⟩
  rw [← hk]
  exact fun he ↦ hl ((isometry_core (port hCH) (isometry_port hCH)).injective he)

end TopologyByExample.Conj5Complete
