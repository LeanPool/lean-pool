/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DiscreteFamilies
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Topological sums from open partitions

The disjoint union of an open partition is homeomorphic to the original space.
A discrete family of clopen sets can be completed by its open complement to
obtain such a partition. This separates the pieces in the Nyikos extension step.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- An open partition identifies a space with the topological sum of its pieces. -/
def homeomorphOfOpenPartition (P : ι → Set X) (ho : ∀ i, IsOpen (P i))
    (hd : Pairwise (fun i j ↦ Disjoint (P i) (P j))) (hc : ⋃ i, P i = univ) :
    (Σ i, P i) ≃ₜ X := by
  classical
  let f : (Σ i, P i) → X := fun x ↦ x.2.val
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ he
      change x.val = y.val at he
      have hij : i = j := by
        by_contra hij
        exact disjoint_left.1 (hd hij) x.property (he ▸ y.property)
      subst j
      congr 1
      exact Subtype.ext he
    · intro x
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ x)
      exact ⟨⟨i, x, hi⟩, rfl⟩
  exact (Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen
    (continuous_sigma fun _ ↦ continuous_subtype_val)
    (isOpenMap_sigma.2 fun i ↦ (ho i).isOpenMap_subtype_val)

/-- The complement of a discrete union of clopen sets is open. -/
theorem IsDiscreteFamily.isOpen_compl_iUnion {P : ι → Set X}
    (hd : IsDiscreteFamily P) (hcl : ∀ i, IsClopen (P i)) :
    IsOpen (⋃ i, P i)ᶜ :=
  (hd.locallyFinite.isClosed_iUnion (fun i ↦ (hcl i).isClosed)).isOpen_compl

/-- Shrinking the members of a discrete family preserves discreteness. -/
theorem IsDiscreteFamily.mono {F G : ι → Set X} (hF : IsDiscreteFamily F)
    (hGF : ∀ i, G i ⊆ F i) : IsDiscreteFamily G := by
  intro x
  obtain ⟨U, hUo, hxU, hU⟩ := hF x
  exact ⟨U, hUo, hxU, fun i j hi hj ↦ hU i j
    (hi.mono (inter_subset_inter_right U (hGF i)))
    (hj.mono (inter_subset_inter_right U (hGF j)))⟩

/-- An arbitrary topological sum of weakly locally compact spaces is weakly locally compact. -/
theorem weaklyLocallyCompactSpace_sigma (Y : ι → Type*) [∀ i, TopologicalSpace (Y i)]
    [∀ i, WeaklyLocallyCompactSpace (Y i)] : WeaklyLocallyCompactSpace (Σ i, Y i) := by
  constructor
  rintro ⟨i, y⟩
  obtain ⟨K, hKc, hKy⟩ := exists_compact_mem_nhds y
  exact ⟨Sigma.mk i '' K, hKc.image continuous_sigmaMk,
    IsOpenEmbedding.sigmaMk.image_mem_nhds.2 hKy⟩

end TopologyByExample
