/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.OrdinalBlocks
public import LeanPool.TopologyByExample.Theorems.DiscreteFamilies

/-!
# Closed discrete ladder strips at a countable stage

If initial rectangles are open in an ordinal strip, a ladder approaching the
stage boundary, crossed with the natural numbers, is closed discrete. This is
the discrete family expanded into compact clopen pieces at the next Nyikos block.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample.OrdinalCombinatorics

/-- The actual ordinal strip strictly before a given first-coordinate bound. -/
abbrev InitialStrip (a : OmegaOne) := {x : OrdinalStrip // x.1 < a}

/-- Every proper initial strip is countable. -/
instance (a : OmegaOne) : Countable (InitialStrip a) := by
  let f : InitialStrip a → Iio a × ℕ := fun x ↦ (⟨x.val.1, x.property⟩, x.val.2)
  apply Function.Injective.countable (f := f)
  intro x y h
  apply Subtype.ext
  exact Prod.ext (congrArg (fun z : Iio a × ℕ ↦ z.1.val) h)
    (congrArg (fun z : Iio a × ℕ ↦ z.2) h)

namespace Ladder

/-- A point of the ladder strip, viewed in the actual earlier carrier. -/
def ladderPoint {a : OmegaOne} (L : Ladder a) (i : ℕ × ℕ) : InitialStrip a :=
  ⟨(L.point i.1, i.2), L.below i.1⟩

/-- Distinct ladder positions and heights give distinct points. -/
theorem injective_ladderPoint {a : OmegaOne} (L : Ladder a) : Function.Injective L.ladderPoint := by
  intro x y h
  exact Prod.ext (L.strictMono.injective (congrArg (fun z : InitialStrip a ↦ z.val.1) h))
    (congrArg (fun z : InitialStrip a ↦ z.val.2) h)

/-- The ladder-point family is locally finite whenever all initial rectangles are open. -/
theorem locallyFinite_ladderPoints {a : OmegaOne} (L : Ladder a)
    [TopologicalSpace (InitialStrip a)]
    (hrect : ∀ b k, IsOpen {x : InitialStrip a | x.val.1 < b ∧ x.val.2 < k}) :
    LocallyFinite (fun i ↦ ({L.ladderPoint i} : Set (InitialStrip a))) := by
  intro x
  obtain ⟨N, hN⟩ := L.cofinal x.val.1 x.property
  let U : Set (InitialStrip a) := {y | y.val.1 < L.point N ∧ y.val.2 < x.val.2 + 1}
  refine ⟨U, (hrect (L.point N) (x.val.2 + 1)).mem_nhds ⟨hN, Nat.lt_succ_self _⟩,
    ((finite_Iio N).prod (finite_Iio (x.val.2 + 1))).subset ?_⟩
  rintro ⟨n, i⟩ ⟨y, hy, hyU⟩
  have he : y = L.ladderPoint (n, i) := hy
  subst y
  exact ⟨L.strictMono.lt_iff_lt.1 hyU.1, hyU.2⟩

/-- The ladder strip is a discrete family of singleton sets. -/
theorem discrete_ladderPoints {a : OmegaOne} (L : Ladder a)
    [TopologicalSpace (InitialStrip a)] [T1Space (InitialStrip a)]
    (hrect : ∀ b k, IsOpen {x : InitialStrip a | x.val.1 < b ∧ x.val.2 < k}) :
    IsDiscreteFamily (fun i ↦ ({L.ladderPoint i} : Set (InitialStrip a))) := by
  apply isDiscreteFamily_of_pairwiseDisjoint_of_isClosed_biUnion
  · intro i j hij
    exact disjoint_singleton.2 (fun h ↦ hij (L.injective_ladderPoint h))
  · intro J
    have hlf := (L.locallyFinite_ladderPoints hrect).comp_injective
      (g := fun i : J ↦ i.val) Subtype.val_injective
    simpa only [iUnion_subtype, Function.comp_def] using
      hlf.isClosed_iUnion (fun _ ↦ isClosed_singleton)

/-- The union of the ladder points is closed in the earlier stage. -/
theorem isClosed_ladderStrip {a : OmegaOne} (L : Ladder a)
    [TopologicalSpace (InitialStrip a)] [T1Space (InitialStrip a)]
    (hrect : ∀ b k, IsOpen {x : InitialStrip a | x.val.1 < b ∧ x.val.2 < k}) :
    IsClosed (range L.ladderPoint) := by
  convert (L.locallyFinite_ladderPoints hrect).isClosed_iUnion
    (fun _ ↦ isClosed_singleton) using 1
  ext x
  simp

end Ladder

end TopologyByExample.OrdinalCombinatorics
