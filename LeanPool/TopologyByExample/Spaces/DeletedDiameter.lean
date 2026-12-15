/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import LeanPool.TopologyByExample.Spaces.DeletedDiscs

/-!
# The deleted diameter topology

In this file we define `TopologyByExample.DeletedDiameter`, the deleted diameter topology on the
plane: a point `p` has the neighbourhood base of the open discs centred at `p` from which the
horizontal diameter, except for `p` itself, is removed. It is `DeletedDiscPlane S` for
`S = {a | a ≠ 0}`, and most of its properties come from `TopologyByExample.Spaces.DeletedDiscs`.

Every horizontal line is a closed discrete subset of cardinality `𝔠`, since the basic
neighbourhoods of a point meet the horizontal line through it only in that point.

## Main definitions

* `TopologyByExample.DeletedDiameter`: the plane with the deleted diameter topology.
* `TopologyByExample.DeletedDiameter.horizontalLine`: the horizontal line at a given height.

## Main statements

* `TopologyByExample.DeletedDiameter.continuous_toPlane`: the topology is finer than the Euclidean
  one.
* `TopologyByExample.DeletedDiameter.isClosed_isDiscrete_mk_horizontalLine`: every horizontal line
  is a closed discrete set of cardinality `𝔠`.
* `TopologyByExample.DeletedDiameter.continuous_line`: the lines that are not horizontal carry their
  Euclidean topology.
* The values: `separableSpace`, `firstCountableTopology`, `submetrizableSpace`, `baireSpace`,
  `pathPreconnectedSpace`, `locallyPathConnectedSpace`, `exists_closed_discrete_continuum_le`,
  `not_semiregularSpace`, `not_pseudocompactSpace`.

## References

* L. A. Steen and J. A. Seebach, *Counterexamples in Topology*, 2nd ed., Example 76.

## Tags

deleted diameter topology, counterexample

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology Function TopologicalSpace
open scoped Cardinal

namespace TopologyByExample

/-- The deleted diameter topology on the plane: a point `p` has the neighbourhood base of the open
discs centred at `p` with their horizontal diameter, except for `p`, removed. -/
def DeletedDiameter : Type := DeletedDiscPlane {a : ℝ | a ≠ 0}

namespace DeletedDiameter

/-- The deleted diameter topology. -/
instance : TopologicalSpace DeletedDiameter :=
  inferInstanceAs (TopologicalSpace (DeletedDiscPlane {a : ℝ | a ≠ 0}))

/-- The plane with the deleted diameter topology is nonempty. -/
instance : Nonempty DeletedDiameter := inferInstanceAs (Nonempty (DeletedDiscPlane _))

/-- `0` is not a deleted offset. -/
theorem zero_notMem : (0 : ℝ) ∉ {a : ℝ | a ≠ 0} := fun h ↦ h rfl

/-- The non-deleted offsets (only `0`) are closed under addition. -/
theorem add_notMem : ∀ a b : ℝ, a ∉ {a : ℝ | a ≠ 0} → b ∉ {a : ℝ | a ≠ 0} →
    a + b ∉ {a : ℝ | a ≠ 0} := by
  intro a b ha hb
  simp only [mem_ofPred_eq, ne_eq, not_not] at ha hb ⊢
  simp [ha, hb]

/-- The point of the plane under a point of `DeletedDiameter`. -/
def toPlane (p : DeletedDiameter) : ℝ × ℝ := DeletedDiscPlane.toPlane p

/-- The point of `DeletedDiameter` over a point of the plane. -/
def ofPlane (q : ℝ × ℝ) : DeletedDiameter := DeletedDiscPlane.ofPlane q

/-- **The topology is finer than the Euclidean one**: the map to the Euclidean plane is
continuous. -/
theorem continuous_toPlane : Continuous toPlane := DeletedDiscPlane.continuous_toPlane

/-- **Lines that are not horizontal carry their Euclidean topology**: for `v.2 ≠ 0` the map
`t ↦ p + t • v` into `DeletedDiameter` is continuous. -/
theorem continuous_line (p : ℝ × ℝ) {v : ℝ × ℝ} (hv : v.2 ≠ 0) :
    Continuous fun t : ℝ ↦ ofPlane (p + t • v) :=
  DeletedDiscPlane.continuous_line zero_notMem add_notMem p hv

/-- The deleted diameter topology is Hausdorff. -/
instance : T2Space DeletedDiameter := inferInstanceAs (T2Space (DeletedDiscPlane _))

/-- **The deleted diameter topology is submetrizable**: it is finer than the Euclidean one. -/
theorem submetrizableSpace : SubmetrizableSpace DeletedDiameter :=
  DeletedDiscPlane.submetrizableSpace

/-- **The deleted diameter topology is separable**: the points with rational coordinates are
dense. -/
theorem separableSpace : SeparableSpace DeletedDiameter :=
  DeletedDiscPlane.separableSpace

/-- **The deleted diameter topology is first countable.** -/
theorem firstCountableTopology : FirstCountableTopology DeletedDiameter :=
  DeletedDiscPlane.firstCountableTopology zero_notMem add_notMem

/-- **The deleted diameter topology is a Baire space**: every nonempty open set contains a
nonempty Euclidean open set. -/
theorem baireSpace : BaireSpace DeletedDiameter :=
  DeletedDiscPlane.baireSpace

/-- **The deleted diameter topology is path connected.** -/
theorem pathPreconnectedSpace : PathPreconnectedSpace DeletedDiameter :=
  DeletedDiscPlane.pathPreconnectedSpace zero_notMem add_notMem

/-- **The deleted diameter topology is locally path connected**: its basic neighbourhoods are path
connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace DeletedDiameter :=
  DeletedDiscPlane.locallyPathConnectedSpace zero_notMem add_notMem

/-- **The deleted diameter topology is not semiregular.** -/
theorem not_semiregularSpace : ¬SemiregularSpace DeletedDiameter :=
  DeletedDiscPlane.not_semiregularSpace zero_notMem add_notMem fun ε hε ↦
    ⟨ε / 2, (half_pos hε).ne', by rw [abs_of_pos (half_pos hε)]; linarith⟩

/-- **The deleted diameter topology is not pseudocompact**: the first coordinate is an unbounded
continuous function. -/
theorem not_pseudocompactSpace : ¬PseudocompactSpace DeletedDiameter :=
  DeletedDiscPlane.not_pseudocompactSpace

/-- The horizontal line at height `c`. -/
def horizontalLine (c : ℝ) : Set DeletedDiameter := {p | (toPlane p).2 = c}

/-- **Every horizontal line is closed, discrete, and of cardinality `𝔠`.** It is closed since its
complement is Euclidean open, and discrete since the basic neighbourhood of radius `1` at one of its
points meets it only in that point. -/
theorem isClosed_isDiscrete_mk_horizontalLine (c : ℝ) :
    IsClosed (horizontalLine c) ∧ IsDiscrete (horizontalLine c) ∧ #(horizontalLine c) = 𝔠 := by
  refine ⟨?_, ?_, ?_⟩
  · exact isClosed_eq (continuous_snd.comp continuous_toPlane) continuous_const
  · refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun y hy ↦
      ⟨_, DeletedDiscPlane.isOpen_nbhd add_notMem (DeletedDiscPlane.toPlane y) 1, ?_⟩
    ext z
    simp only [mem_singleton_iff]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      have h2 : w.2 = (DeletedDiscPlane.toPlane y).2 := hz.trans hy.symm
      have h1 : w.1 = (DeletedDiscPlane.toPlane y).1 := by
        by_contra h
        exact hw.2 ⟨h2, sub_ne_zero.2 h⟩
      exact Prod.ext h1 h2
    · rintro rfl
      exact ⟨⟨_, DeletedDiscPlane.mem_nbhd_self zero_notMem _ one_pos, rfl⟩, hy⟩
  · rw [← Cardinal.mk_real]
    refine Equiv.cardinal_eq ⟨fun p ↦ (toPlane p.val).1, fun x ↦ ⟨ofPlane (x, c), rfl⟩, ?_, ?_⟩
    · rintro ⟨p, hp⟩
      exact Subtype.ext (Prod.ext rfl hp.symm)
    · intro x
      rfl

/-- **Some closed discrete subset has cardinality at least `𝔠`**: the `x`-axis. -/
theorem exists_closed_discrete_continuum_le :
    ∃ s : Set DeletedDiameter, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s :=
  ⟨horizontalLine 0, (isClosed_isDiscrete_mk_horizontalLine 0).1,
    (isClosed_isDiscrete_mk_horizontalLine 0).2.1, (isClosed_isDiscrete_mk_horizontalLine 0).2.2.ge⟩

end DeletedDiameter

end TopologyByExample
