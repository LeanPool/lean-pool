/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.RelativeOpenEmbedding

/-!
# Completing an open embedding on an exact sum carrier

If the complement of an open embedded copy of a space is parametrized by a
closed embedding, the disjoint sum of the old carrier and the new fibre inherits
an actual topology homeomorphic to the original ambient space. Both prescribed
topologies are retained. This makes no existence assumption about a slit map:
the two embeddings and their complementary ranges are explicit inputs.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample.SlitCompletion

variable (Y : Type*) (T : Type*) [TopologicalSpace Y] [TopologicalSpace T]

/-- Two embeddings that partition the ambient space into an old part and a new fibre. -/
structure Data where
  /-- The actual open embedding of the old space. -/
  oldMap : Y → Y
  /-- The actual parametrization of its missing fibre. -/
  fibreMap : T → Y
  /-- The old topology agrees with the ambient subspace topology. -/
  oldEmbedding : IsOpenEmbedding oldMap
  /-- The fibre topology agrees with the closed complementary subspace. -/
  fibreEmbedding : IsClosedEmbedding fibreMap
  /-- The two coordinate images partition the ambient space. -/
  complementary : range fibreMap = (range oldMap)ᶜ

variable {Y T}

/-- A slit map in an open piece, with local identity at the boundary, supplies ambient
completion data. Closedness of the new fibre follows from the complementary open range. -/
def ofRelative {U : Set Y} (hU : IsOpen U) {g : U → U} (hg : IsOpenEmbedding g)
    (hfix : RelativeOpenEmbedding.BoundaryIdentity g) {r : T → U} (hr : IsEmbedding r)
    (hcomp : range r = (range g)ᶜ) : Data Y T where
  oldMap := RelativeOpenEmbedding.extend g
  fibreMap t := (r t : Y)
  oldEmbedding := RelativeOpenEmbedding.isOpenEmbedding_extend hU hg hfix
  fibreEmbedding := ⟨IsEmbedding.subtypeVal.comp hr, by
    rw [RelativeOpenEmbedding.complementary_range_extend g r hcomp]
    exact (RelativeOpenEmbedding.isOpenEmbedding_extend hU hg hfix).isOpen_range.isClosed_compl⟩
  complementary := RelativeOpenEmbedding.complementary_range_extend g r hcomp

namespace Data

variable (D : Data Y T)

/-- The exact carrier on which the completed topology is placed. -/
def Space (_D : Data Y T) := Y ⊕ T

/-- The two prescribed embeddings combine to a coordinate bijection. -/
def coordinateEquiv : D.Space ≃ Y :=
  Equiv.ofBijective (Sum.elim D.oldMap D.fibreMap) (by
    constructor
    · intro x y h
      cases x with
      | inl x =>
        cases y with
        | inl y => exact congrArg Sum.inl (D.oldEmbedding.injective h)
        | inr y =>
          have hy : D.fibreMap y ∉ range D.oldMap :=
            show D.fibreMap y ∈ (range D.oldMap)ᶜ from
              D.complementary ▸ mem_range_self y
          exact (hy ⟨x, h⟩).elim
      | inr x =>
        cases y with
        | inl y =>
          have hx : D.fibreMap x ∉ range D.oldMap :=
            show D.fibreMap x ∈ (range D.oldMap)ᶜ from
              D.complementary ▸ mem_range_self x
          exact (hx ⟨y, h.symm⟩).elim
        | inr y => exact congrArg Sum.inr (D.fibreEmbedding.injective h)
    · intro y
      by_cases hy : y ∈ range D.oldMap
      · obtain ⟨x, rfl⟩ := hy
        exact ⟨Sum.inl x, rfl⟩
      · have hf : y ∈ range D.fibreMap := D.complementary.symm ▸ hy
        obtain ⟨t, rfl⟩ := hf
        exact ⟨Sum.inr t, rfl⟩)

instance : TopologicalSpace D.Space :=
  TopologicalSpace.induced D.coordinateEquiv inferInstance

/-- The old points retain their exact carrier labels. -/
def old (y : Y) : D.Space := Sum.inl y

/-- The new fibre retains its exact carrier labels. -/
def fibre (t : T) : D.Space := Sum.inr t

/-- The completed topology is homeomorphic to the original ambient space. -/
def coordinate : D.Space ≃ₜ Y :=
  D.coordinateEquiv.toHomeomorphOfIsInducing (.induced _)

@[simp] theorem coordinate_old (y : Y) : D.coordinate (D.old y) = D.oldMap y := rfl

@[simp] theorem coordinate_fibre (t : T) : D.coordinate (D.fibre t) = D.fibreMap t := rfl

/-- The old space embeds openly with its original topology. -/
theorem isOpenEmbedding_old : IsOpenEmbedding D.old := by
  apply D.coordinate.isOpenEmbedding.of_comp
  exact D.oldEmbedding

/-- The new fibre embeds as a closed subspace with its prescribed topology. -/
theorem isClosedEmbedding_fibre : IsClosedEmbedding D.fibre :=
  IsClosedEmbedding.of_comp (hg := D.coordinate.isEmbedding) D.fibreEmbedding

/-- A plane chart of the ambient space is also a plane chart of the completed space. -/
def chart {E : Type*} [TopologicalSpace E] (e : Y ≃ₜ E) : D.Space ≃ₜ E :=
  D.coordinate.trans e

/-- Coordinate convergence to a point on the missing fibre becomes actual convergence
to the corresponding newly inserted point. -/
theorem tendsto_old {A : Type*} {l : Filter A} {u : A → Y} {t : T}
    (h : Tendsto (D.oldMap ∘ u) l (𝓝 (D.fibreMap t))) :
    Tendsto (D.old ∘ u) l (𝓝 (D.fibre t)) := by
  have hc := D.coordinate.symm.continuous.continuousAt.tendsto.comp h
  convert hc using 1
  · funext a
    exact D.coordinate.injective (by simp)
  · apply congrArg nhds
    exact D.coordinate.injective (by simp)

end Data

end TopologyByExample.SlitCompletion
