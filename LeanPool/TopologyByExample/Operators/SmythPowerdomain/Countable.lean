/-
Copyright (c) 2026 David R. MacIver, Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver, Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Operators.SmythPowerdomain.Basic

/-!
# Countability of the Smyth hyperspace

If `Y` is second countable, so is `SmythPowerdomain Y` with the upper Vietoris topology:
the boxes `□V`, where `V` runs over the finite unions of members of a
countable basis of `Y`, form a countable subbasis generating the topology. Indeed, a compact set
`K` inside an open set `U` is covered by finitely many basic open sets contained in `U`, so every
box `□U` is the union of the boxes `□V ⊆ □U` of this countable family.

* `SmythRat.secondCountableTopology`: `SmythPowerdomain Y` is second countable;
* `SmythRat.firstCountableTopology`: `SmythPowerdomain Y` is first countable.

The argument was proposed by an AI model (OpenAI's Codex, GPT-6.2 Astra) asked for help on this
problem, and checked by the agents and by Lean. Not claimed as new; not checked by a human.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopologyByExample.SmythPowerdomain

variable {Y : Type*} [TopologicalSpace Y]

/-- A compact set inside an open set is covered by finitely many members of a basis, all contained
in the open set. -/
theorem exists_finite_basis_cover {B : Set (Set Y)} (hB : IsTopologicalBasis B) {K U : Set Y}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ s ⊆ B, s.Finite ∧ K ⊆ ⋃₀ s ∧ ⋃₀ s ⊆ U := by
  have hcov : K ⊆ ⋃ v ∈ {v ∈ B | v ⊆ U}, id v := fun x hx ↦ by
    obtain ⟨v, hvB, hxv, hvU⟩ := hB.exists_subset_of_mem_open (hKU hx) hU
    exact mem_biUnion ⟨hvB, hvU⟩ hxv
  obtain ⟨s, hs, hsf, hKs⟩ :=
    hK.elim_finite_subcover_image (fun v (hv : v ∈ {v ∈ B | v ⊆ U}) ↦ hB.isOpen hv.1) hcov
  refine ⟨s, fun v hv ↦ (hs hv).1, hsf, ?_, sUnion_subset fun v hv ↦ (hs hv).2⟩
  simpa [sUnion_eq_biUnion] using hKs

/-- The countable family of boxes `□V`, `V` a finite union of members of `B`. -/
def finiteUnionBoxes (B : Set (Set Y)) : Set (Set (SmythPowerdomain Y)) :=
  (fun s ↦ box (⋃₀ s)) '' {s | s.Finite ∧ s ⊆ B}

/-- For a basis `B`, the boxes of finite unions of members of `B` generate the upper Vietoris
topology. -/
theorem topology_eq_generateFrom {B : Set (Set Y)} (hB : IsTopologicalBasis B) :
    (inferInstance : TopologicalSpace (SmythPowerdomain Y)) =
      generateFrom (finiteUnionBoxes B) := by
  refine le_antisymm ?_ ?_
  · rw [le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨s, ⟨-, hsB⟩, rfl⟩
    exact isOpen_box (isOpen_sUnion fun v hv ↦ hB.isOpen (hsB hv))
  · change generateFrom (finiteUnionBoxes B) ≤
      generateFrom {S : Set (SmythPowerdomain Y) | ∃ U : Set Y, IsOpen U ∧ S = box U}
    rw [le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨U, hU, rfl⟩
    refine (@isOpen_iff_forall_mem_open _ (generateFrom (finiteUnionBoxes B)) _).2 fun K hK ↦ ?_
    obtain ⟨s, hsB, hsf, hKs, hsU⟩ := exists_finite_basis_cover hB K.isCompact hU hK
    exact ⟨box (⋃₀ s), fun L hL ↦ hL.trans hsU,
      isOpen_generateFrom_of_mem ⟨s, ⟨hsf, hsB⟩, rfl⟩, hKs⟩

variable [SecondCountableTopology Y]

/-- The Smyth hyperspace of a second-countable space is second countable. -/
theorem secondCountableTopology : SecondCountableTopology (SmythPowerdomain Y) := by
  obtain ⟨B, hBc, -, hB⟩ := exists_countable_basis Y
  exact ⟨⟨finiteUnionBoxes B, (countable_ofPred_finite_subset hBc).image _,
    topology_eq_generateFrom hB⟩⟩

/-- The Smyth hyperspace of a second-countable space is first countable. -/
theorem firstCountableTopology : FirstCountableTopology (SmythPowerdomain Y) := by
  have := secondCountableTopology (Y := Y)
  infer_instance

end TopologyByExample.SmythPowerdomain
