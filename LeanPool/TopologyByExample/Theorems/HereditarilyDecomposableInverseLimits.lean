/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HereditarilyDecomposable

/-!
# Hereditary decomposability in inverse sequences

If every bonding map remains monotone on each subcontinuum, the same is true
of each inverse-limit projection. Restrict to the actual coordinate images
of the subcontinuum and use the compact coordinate-determination theorem.
Indecomposable subcontinua then have singleton images in every hereditarily
decomposable factor, and hence are themselves singletons.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace TopologyByExample

/-- A map remains monotone after restricting its domain to any subcontinuum. -/
def HasHereditarilyConnectedFibers {X Y : Type*} [TopologicalSpace X] (f : X → Y) : Prop :=
  ∀ S : Set X, IsCompact S → IsPreconnected S →
    HasConnectedFibers (fun z : S ↦ f z.val)

namespace SequentialInverseLimit

variable {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)]
variable (f : ∀ n, C(X (n + 1), X n))

/-- Hereditary connectedness of bonding fibres passes to all limit projections. -/
theorem hasHereditarilyConnectedFibers_projection
    (hf : ∀ n, HasHereditarilyConnectedFibers (f n)) (n : ℕ) :
    HasHereditarilyConnectedFibers (projection f n) := by
  intro S hSc hS x
  let Q : ∀ m, Set (X m) := fun m ↦ projection f m '' S
  have hQc (m : ℕ) : IsCompact (Q m) := hSc.image (projection f m).continuous
  have hQconn (m : ℕ) : IsPreconnected (Q m) :=
    hS.image _ (projection f m).continuous.continuousOn
  have hQ (m : ℕ) : MapsTo (f m) (Q (m + 1)) (Q m) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, (bonding_projection f m z).symm⟩
  let g := restrictBonding f Q hQ
  let : ∀ m, CompactSpace (Q m) := fun m ↦ isCompact_iff_compactSpace.mp (hQc m)
  have hgs (m : ℕ) : Function.Surjective (g m) := by
    rintro ⟨_, z, hz, rfl⟩
    exact ⟨⟨projection f (m + 1) z, mem_image_of_mem _ hz⟩,
      Subtype.ext (bonding_projection f m z)⟩
  have hgm (m : ℕ) : HasConnectedFibers (g m) := by
    intro y
    convert hf m _ (hQc (m + 1)) (hQconn (m + 1)) y.val using 1
    ext z
    simp [g, restrictBonding, Subtype.ext_iff]
  let K := restrictInclusion f Q hQ
  have hKr : range K = S := by
    rw [range_restrictInclusion]
    ext z
    exact (mem_compact_iff_projections f hSc z).symm
  have hinter : IsPreconnected (S ∩ projection f n ⁻¹' {x}) := by
    by_cases hx : x ∈ Q n
    · let y : Q n := ⟨x, hx⟩
      have he : K '' (projection (X := fun m ↦ Q m) g n ⁻¹' {y}) =
          S ∩ projection f n ⁻¹' {x} := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨hKr ▸ mem_range_self w, ?_⟩
          exact congrArg Subtype.val (mem_singleton_iff.mp hw)
        · rintro ⟨hz, hzx⟩
          obtain ⟨w, rfl⟩ := hKr.symm ▸ hz
          exact ⟨w, Subtype.ext (mem_singleton_iff.mp hzx), rfl⟩
      rw [← he]
      exact (hasConnectedFibers_projection (X := fun m ↦ Q m) g hgs hgm n y).image
        K K.continuous.continuousOn
    · have he : S ∩ projection f n ⁻¹' {x} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro z ⟨hz, hzx⟩
        exact hx ⟨z, hz, mem_singleton_iff.mp hzx⟩
      rw [he]
      exact isPreconnected_empty
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  have he : Subtype.val '' ((fun z : S ↦ projection f n z.val) ⁻¹' {x}) =
      S ∩ projection f n ⁻¹' {x} := by
    ext z
    simp [and_comm]
  rw [he]
  exact hinter

/-- Hereditarily decomposable factors and hereditary monotone bonds have
a hereditarily decomposable inverse limit. -/
theorem hereditarilyDecomposableSpace
    (hX : ∀ n, HereditarilyDecomposableSpace (X n))
    (hf : ∀ n, HasHereditarilyConnectedFibers (f n)) :
    HereditarilyDecomposableSpace (Limit f) := by
  intro S hSc hS hI
  let : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  have hcoord (n : ℕ) : (projection f n '' S).Subsingleton := by
    let R := projection f n '' S
    let q : S → R := fun z ↦ ⟨projection f n z.val, mem_image_of_mem _ z.property⟩
    have hq : Continuous q :=
      ((projection f n).continuous.comp continuous_subtype_val).subtype_mk _
    have hqs : Function.Surjective q := by
      rintro ⟨_, z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
    have hqc : HasConnectedFibers q := by
      intro y
      convert hasHereditarilyConnectedFibers_projection f hf n S hSc hS y.val using 1
      ext z
      simp [q, Subtype.ext_iff]
    exact hX n R (hSc.image (projection f n).continuous)
      (hS.image _ (projection f n).continuous.continuousOn)
      (hI.of_surjective_monotone hq hqs hqc)
  intro a ha b hb
  apply Subtype.ext
  funext n
  exact hcoord n (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)

end SequentialInverseLimit
end TopologyByExample
