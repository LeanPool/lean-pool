/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DiscreteOpenPartition
public import LeanPool.TopologyByExample.Theorems.CompactSequence

/-!
# Adjoining limits to a discrete family of compact open sets

Partition a discrete family of compact open subsets into countable sequences.
Replacing each sequence by its one-point compactification adjoins one limit point
per sequence. The original space embeds as an open subspace. The new points have
compact clopen tail neighbourhoods. The construction leaves the complement of the
original pieces unchanged.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped OnePoint

namespace TopologyByExample.DiscreteCompactExtension

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- A discrete collection of compact clopen pieces, grouped into sequences. -/
structure Data where
  /-- Compact clopen pieces, indexed by sequence and position. -/
  piece : ι × ℕ → Set X
  /-- The pieces form a discrete family throughout the old space. -/
  discrete : IsDiscreteFamily piece
  /-- Every piece is clopen. -/
  clopen : ∀ i, IsClopen (piece i)
  /-- Every piece is compact. -/
  compact : ∀ i, IsCompact (piece i)

namespace Data

variable (D : Data (X := X) (ι := ι))

/-- The untouched part of the old space. -/
def remainder : Set X := (⋃ i, D.piece i)ᶜ

/-- The untouched part is clopen. -/
theorem isClopen_remainder : IsClopen D.remainder :=
  ⟨(isOpen_iUnion fun i ↦ (D.clopen i).isOpen).isClosed_compl,
    D.discrete.isOpen_compl_iUnion D.clopen⟩

/-- The old space expressed as the sum of its open pieces. -/
abbrev Pieces := D.remainder ⊕ Σ j, Σ n, D.piece (j, n)

/-- The projection from the decomposition to the original space. -/
def projection : D.Pieces → X := Sum.elim Subtype.val (fun x ↦ x.2.2.val)

/-- The open-piece projection is bijective. -/
theorem bijective_projection : Function.Bijective D.projection := by
  classical
  constructor
  · rintro (x | ⟨j, n, x⟩) (y | ⟨k, m, y⟩) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change x.val = y.val at h
      exact False.elim (x.property (mem_iUnion.2 ⟨(k, m), h ▸ y.property⟩))
    · change x.val = y.val at h
      exact False.elim (y.property (mem_iUnion.2 ⟨(j, n), h ▸ x.property⟩))
    · change x.val = y.val at h
      have hi : (j, n) = (k, m) := by
        by_contra hi
        exact disjoint_left.1 (D.discrete.pairwiseDisjoint hi) x.property (h ▸ y.property)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
      have hxy : x = y := Subtype.ext h
      subst y
      rfl
  · intro x
    by_cases hx : ∃ i, x ∈ D.piece i
    · obtain ⟨⟨j, n⟩, hx⟩ := hx
      exact ⟨.inr ⟨j, n, x, hx⟩, rfl⟩
    · exact ⟨.inl ⟨x, fun h ↦ hx (mem_iUnion.1 h)⟩, rfl⟩

/-- The old topology is exactly the sum of the indicated pieces. -/
def oldHomeomorph : D.Pieces ≃ₜ X :=
  (Equiv.ofBijective D.projection D.bijective_projection).toHomeomorphOfContinuousOpen
    (continuous_subtype_val.sumElim
      (continuous_sigma fun _ ↦ continuous_sigma fun _ ↦ continuous_subtype_val))
    (D.isClopen_remainder.isOpen.isOpenMap_subtype_val.sumElim
      (isOpenMap_sigma.2 fun j ↦ isOpenMap_sigma.2 fun n ↦
        (D.clopen (j, n)).isOpen.isOpenMap_subtype_val))

/-- The extension in its sum-space representation. -/
abbrev Model := D.remainder ⊕ Σ j, OnePoint (Σ n, D.piece (j, n))

/-- Inclusion of the old pieces in the sum-space extension. -/
def includePieces : D.Pieces → D.Model :=
  Sum.map id (Sigma.map id (fun _ x ↦ OnePoint.some x))

/-- The old pieces form an open subspace of the extension. -/
theorem isOpenEmbedding_includePieces : IsOpenEmbedding D.includePieces := by
  have hσ : IsOpenEmbedding (Sigma.map id (fun _ x ↦ OnePoint.some x) :
      (Σ j, Σ n, D.piece (j, n)) → Σ j, OnePoint (Σ n, D.piece (j, n))) := by
    rw [Topology.isOpenEmbedding_sigmaMap Function.injective_id]
    intro j
    exact OnePoint.isOpenEmbedding_coe
  exact .of_continuous_injective_isOpenMap
    (continuous_id.sumMap hσ.continuous)
    (Function.injective_id.sumMap hσ.injective) (IsOpenMap.id.sumMap hσ.isOpenMap)

/-- The old point corresponding to a point of the original space. -/
def old (x : X) : D.Model := D.includePieces (D.oldHomeomorph.symm x)

/-- The original space is an open subspace of the extension. -/
theorem isOpenEmbedding_old : IsOpenEmbedding D.old :=
  D.isOpenEmbedding_includePieces.comp D.oldHomeomorph.symm.isOpenEmbedding

/-- The old-point map agrees with the inclusion on each piece. -/
@[simp]
theorem old_projection (x : D.Pieces) : D.old (D.projection x) = D.includePieces x := by
  change D.includePieces (D.oldHomeomorph.symm (D.oldHomeomorph x)) = _
  rw [D.oldHomeomorph.symm_apply_apply]

/-- On the untouched complement, the old-point map is the left inclusion. -/
@[simp]
theorem old_of_remainder (x : D.remainder) : D.old x.val = Sum.inl x :=
  D.old_projection (.inl x)

/-- On a compact piece, the old-point map is the corresponding summand inclusion. -/
@[simp]
theorem old_of_piece (j : ι) (n : ℕ) (x : D.piece (j, n)) :
    D.old x.val = Sum.inr ⟨j, OnePoint.some ⟨n, x⟩⟩ :=
  D.old_projection (.inr ⟨j, n, x⟩)

/-- The new point at the end of a sequence of pieces. -/
def added (j : ι) : D.Model := .inr ⟨j, ∞⟩

/-- No old point is one of the added points. -/
theorem old_ne_added (x : X) (j : ι) : D.old x ≠ D.added j := by
  obtain ⟨z, rfl⟩ := D.bijective_projection.surjective x
  rw [D.old_projection]
  rcases z with x | ⟨k, n, x⟩
  · simp [includePieces, added]
  · change Sum.inr ⟨k, OnePoint.some ⟨n, x⟩⟩ ≠
      (Sum.inr ⟨j, ∞⟩ : D.Model)
    intro h
    have hkj := congrArg Sigma.fst (Sum.inr.inj h)
    change k = j at hkj
    subst j
    simp at h

/-- The extension has precisely the original points and one point per sequence. -/
theorem bijective_pointMap : Function.Bijective (Sum.elim D.old D.added) := by
  constructor
  · rintro (x | j) (y | k) h
    · exact congrArg Sum.inl (D.isOpenEmbedding_old.injective h)
    · exact False.elim (D.old_ne_added x k h)
    · exact False.elim (D.old_ne_added y j h.symm)
    · exact congrArg Sum.inr (congrArg Sigma.fst (Sum.inr.inj h))
  · rintro (x | ⟨j, x⟩)
    · exact ⟨Sum.inl x.val, D.old_of_remainder x⟩
    · induction x using OnePoint.rec with
      | infty => exact ⟨Sum.inr j, rfl⟩
      | coe x => exact ⟨Sum.inl x.2.val, D.old_of_piece j x.1 x.2⟩

/-- The exact underlying-set identification, before transporting the topology. -/
def pointEquiv : X ⊕ ι ≃ D.Model :=
  Equiv.ofBijective (Sum.elim D.old D.added) D.bijective_pointMap

/-- Inclusion of one compactified sequence into the extension. -/
def component (j : ι) : OnePoint (Σ n, D.piece (j, n)) → D.Model :=
  fun x ↦ .inr ⟨j, x⟩

/-- Every compactified sequence is an open subspace. -/
theorem isOpenEmbedding_component (j : ι) : IsOpenEmbedding (D.component j) :=
  IsOpenEmbedding.inr.comp IsOpenEmbedding.sigmaMk

/-- Compactness of each of the old compact pieces as a subtype. -/
instance compactSpace_piece (j : ι) (n : ℕ) : CompactSpace (D.piece (j, n)) :=
  isCompact_iff_compactSpace.1 (D.compact (j, n))

/-- A tail of a compactified sequence, viewed in the whole extension. -/
def tail (j : ι) (m : ℕ) : Set D.Model :=
  D.component j '' CompactSequence.tail (fun n ↦ D.piece (j, n)) m

/-- Every such tail contains its new point. -/
theorem added_mem_tail (j : ι) (m : ℕ) : D.added j ∈ D.tail j m :=
  mem_image_of_mem _ (CompactSequence.infty_mem_tail _ _)

/-- The new point has the expected countable tail neighbourhood basis. -/
theorem hasBasis_nhds_added (j : ι) :
    (𝓝 (D.added j)).HasBasis (fun _ : ℕ ↦ True) (D.tail j) := by
  rw [show D.added j = D.component j ∞ from rfl,
    ← (D.isOpenEmbedding_component j).map_nhds_eq]
  exact (CompactSequence.hasBasis_nhds_infty _).map _

/-- Every tail is open in the extension. -/
theorem isOpen_tail (j : ι) (m : ℕ) : IsOpen (D.tail j m) :=
  (D.isOpenEmbedding_component j).isOpenMap _ (CompactSequence.isClopen_tail _ m).isOpen

/-- Every tail is compact in the extension. -/
theorem isCompact_tail (j : ι) (m : ℕ) : IsCompact (D.tail j m) :=
  (CompactSequence.isCompact_tail _ m).image (D.isOpenEmbedding_component j).continuous

/-- Every tail is closed in the extension. -/
theorem isClosed_tail (j : ι) (m : ℕ) : IsClosed (D.tail j m) :=
  (IsClosedEmbedding.inr.comp IsClosedEmbedding.sigmaMk).isClosedMap _
    (CompactSequence.isClopen_tail (fun n ↦ D.piece (j, n)) m).isClosed

/-- Every tail is clopen in the extension. -/
theorem isClopen_tail (j : ι) (m : ℕ) : IsClopen (D.tail j m) :=
  ⟨D.isClosed_tail j m, D.isOpen_tail j m⟩

end Data

end TopologyByExample.DiscreteCompactExtension
