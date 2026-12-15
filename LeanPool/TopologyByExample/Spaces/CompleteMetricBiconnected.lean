/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart07
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart06
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart04

/-!
# A complete metric biconnected space without a dispersion point under CH

The space is the complete metric amalgam of the explicitly constructed thin
seeds parametrized over the Cantor witnesses in the CH carrier. Each piece
is repeated over the real numbers. The resulting space is nonseparable,
biconnected, and remains connected after every finite deletion.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace Cardinal

namespace TopologyByExample.Conj5Complete

open Conj5ThinSeed MetricAmalgam

variable (hCH : continuum.{0} = aleph 1)

/-- The actual index family, with uncountably many copies of each parametrization. -/
abbrev Copies := Index hCH actualStripData × ℝ

instance : Nonempty (Copies hCH) := by
  have := nonempty_index hCH actualStripData
  infer_instance

local instance : Infinite Conj5Carrier.core.points := Conj5Carrier.infinite_core

/-- The full countable core with its unit-discrete complete metric. -/
abbrev Core := Conj5CompletePieces.Core Conj5Carrier.core.points

instance : Infinite Core := Infinite.of_injective DiscreteCore.equiv.symm
  DiscreteCore.equiv.symm.injective

/-- The complete piece at a repeated index. -/
abbrev Piece (i : Copies hCH) := Conj5CompletePieces.Space i.1

instance (i : Copies hCH) : TotallyDisconnectedSpace (Piece hCH i) :=
  Conj5CompletePieces.totallyDisconnectedSpace i.1

/-- The isometric core inclusion in each piece. -/
def port (i : Copies hCH) : Core → Piece hCH i := Conj5CompletePieces.port i.1

/-- Each piece contains the same core isometrically. -/
theorem isometry_port (i : Copies hCH) : Isometry (port hCH i) :=
  Conj5CompletePieces.isometry_port i.1

/-- The actual complete metric counterexample. -/
abbrev Space := MetricAmalgam.Space (port hCH) (isometry_port hCH)

instance : CompleteSpace (Space hCH) := inferInstance

instance : Infinite (Space hCH) := Infinite.of_injective
  (MetricAmalgam.core (port hCH) (isometry_port hCH))
  (MetricAmalgam.isometry_core (port hCH) (isometry_port hCH)).injective

/-- Every color in a finitely punctured piece is detected on its surviving core. -/
theorem detects_colors : DetectsColors (port hCH) :=
  fun i ↦ Conj5CompletePieces.detects_ports i.1

/-- Every nonconstant finite-puncture coloring has infinitely many actual obstructing pieces. -/
theorem infinitely_many_obstructions (P : Set Core) (hP : P.Finite) (χ : Core → Bool)
    (hχ : ∃ k ∉ P, ∃ l ∉ P, χ k ≠ χ l) :
    ∃ I : Set (Copies hCH), I.Infinite ∧
      ∀ i ∈ I, ObstructsColor (port hCH) (isometry_port hCH) i P χ := by
  obtain ⟨Q, hQ⟩ := exists_obstructing_piece hCH actualStripData P hP χ hχ
  refine ⟨range (fun r : ℝ ↦ (Q, r)), ?_, ?_⟩
  · exact Set.infinite_range_of_injective (fun _ _ he ↦ congrArg Prod.snd he)
  · rintro _ ⟨r, rfl⟩
    exact hQ

/-- Every finite puncture of the constructed complete metric space is connected. -/
theorem preconnectedSpace_compl_finite (F : Set (Space hCH)) (hF : F.Finite) :
    PreconnectedSpace ↥(Fᶜ) :=
  MetricAmalgam.preconnectedSpace_compl_finite (port hCH) (isometry_port hCH)
    (detects_colors hCH) (infinitely_many_obstructions hCH) F hF

/-- Every finite puncture is nonempty and connected. -/
theorem isConnected_compl_finite (F : Set (Space hCH)) (hF : F.Finite) :
    IsConnected Fᶜ :=
  ⟨hF.infinite_compl.nonempty,
    isPreconnected_iff_preconnectedSpace.mpr (preconnectedSpace_compl_finite hCH F hF)⟩

/-- The bounded carrier coordinate. -/
abbrev Carrier := Conj5CompletePieces.Carrier (Conj5Carrier.constructedSet hCH)

/-- The core inclusion in the bounded carrier. -/
def coreMap (k : Core) : Carrier hCH :=
  Conj5CompletePieces.coreMap (Conj5Carrier.core_subset_constructedSet hCH) k.val

/-- The bounded carrier retains the common-core intersection property. -/
theorem carrier_core_intersection (A B : Set (Carrier hCH))
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAn : ¬A.Subsingleton) (hBn : ¬B.Subsingleton) :
    (A ∩ B ∩ range (coreMap hCH)).Nonempty := by
  let e : Carrier hCH ≃ₜ Conj5Carrier.constructedSet hCH := BoundedMetric.homeomorph
  have hnA : ¬(e '' A).Subsingleton := by
    intro hs
    exact hAn fun x hx y hy ↦ e.injective (hs (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
  have hnB : ¬(e '' B).Subsingleton := by
    intro hs
    exact hBn fun x hx y hy ↦ e.injective (hs (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
  obtain ⟨z, ⟨⟨x, hx, hxz⟩, ⟨y, hy, hyz⟩⟩, hzD⟩ :=
    Conj5Carrier.constructed_core_intersection hCH (e '' A) (e '' B)
      (hA.image e e.continuous.continuousOn) (hB.image e e.continuous.continuousOn) hnA hnB
  have hxy : x = y := e.injective (hxz.trans hyz.symm)
  refine ⟨x, ⟨hx, hxy ▸ hy⟩, ⟨⟨z.val, hzD⟩⟩, ?_⟩
  apply e.injective
  rw [hxz]
  exact Subtype.ext rfl

/-- The complete metric counterexample is biconnected and has no dispersion point. -/
theorem biconnected_no_dispersion :
    BiconnectedSpace (Space hCH) ∧ ¬HasDispersionPoint (Space hCH) := by
  let hDM := Conj5Carrier.core_subset_constructedSet hCH
  exact @MetricAmalgam.biconnected_no_dispersion (Copies hCH) Core (Piece hCH)
    inferInstance inferInstance (fun _ ↦ inferInstance) (port hCH) (isometry_port hCH)
    inferInstance inferInstance (fun _ ↦ inferInstance)
    (fun i ↦ Conj5CompletePieces.totallyDisconnectedSpace i.1) inferInstance
    (detects_colors hCH) (infinitely_many_obstructions hCH)
    (Carrier hCH) inferInstance
    (fun i ↦ Conj5CompletePieces.map i.1 hDM) (coreMap hCH)
    (fun i ↦ Conj5CompletePieces.lipschitz_map i.1 hDM)
    (fun i k ↦ Conj5CompletePieces.map_port i.1 hDM k)
    (fun i x k ↦ Conj5CompletePieces.eq_port_of_map_eq i.1 hDM x k)
    (carrier_core_intersection hCH)

/-- The constructed complete metric space is nonseparable. -/
theorem not_separableSpace : ¬SeparableSpace (Space hCH) := by
  apply MetricAmalgam.not_separableSpace (port hCH) (isometry_port hCH)
  · intro hc
    have : Countable (Copies hCH) := hc
    have := nonempty_index hCH actualStripData
    let Q : Index hCH actualStripData := Classical.choice this
    have hR : Countable ℝ :=
      (show Function.Injective (fun r : ℝ ↦ (Q, r)) from
        fun _ _ he ↦ congrArg Prod.snd he).countable
    exact not_countable hR
  · intro i
    obtain ⟨x, hx⟩ := actualStripData.exists_nonport
    exact ⟨Conj5CompletePieces.inclusion i.1 x,
      Conj5CompletePieces.inclusion_notMem_range_port i.1 hx⟩

/-- Under CH, there exists a nonseparable complete metric counterexample. -/
theorem exists_counterexample (hCH : continuum.{0} = aleph 1) :
    ∃ (X : Type) (_m : MetricSpace X), CompleteSpace X ∧ Nontrivial X ∧
      BiconnectedSpace X ∧ ¬HasDispersionPoint X ∧ ¬SeparableSpace X ∧
      ∀ F : Set X, F.Finite → IsConnected Fᶜ := by
  refine ⟨Space hCH, inferInstance, inferInstance, inferInstance,
    (biconnected_no_dispersion hCH).1, (biconnected_no_dispersion hCH).2,
    not_separableSpace hCH, ?_⟩
  exact isConnected_compl_finite hCH

end TopologyByExample.Conj5Complete
