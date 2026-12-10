/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DispersionExamples
public import LeanPool.TopologyByExample.Theorems.RightOrderTopologies

/-!
# Cardinality criteria for biconnected hereditarily connected spaces

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X] [HereditarilyConnectedSpace X]

private theorem no_four_embedding [BiconnectedSpace X] (f : Fin 4 ↪ X) : False := by
  let s : Set X := {f 0, f 1}
  have h0 : f 0 ∈ s := by simp [s]
  have h1 : f 1 ∈ s := by simp [s]
  have h2 : f 2 ∈ sᶜ := by simp [s, f.injective.eq_iff]
  have h3 : f 3 ∈ sᶜ := by simp [s, f.injective.eq_iff]
  rcases BiconnectedSpace.partition_subsingleton s sᶜ
    (HereditarilyConnectedSpace.isPreconnected _) (HereditarilyConnectedSpace.isPreconnected _)
    disjoint_compl_right (union_compl_self _) with hs | ht
  · have he := f.injective (hs h0 h1)
    norm_num at he
  · have he := f.injective (ht h2 h3)
    norm_num at he

/-- A hereditarily connected biconnected space is finite. -/
theorem finite_of_hereditarilyConnected_biconnected [BiconnectedSpace X] : Finite X := by
  by_contra hn
  let : Infinite X := not_finite_iff_infinite.mp hn
  exact no_four_embedding (Fin.valEmbedding.trans (Infinite.natEmbedding X))

/-- A hereditarily connected space is biconnected exactly when it has at most three points. -/
theorem biconnectedSpace_iff_finite_card_le_three :
    BiconnectedSpace X ↔ Finite X ∧ Nat.card X ≤ 3 := by
  constructor
  · intro h
    have hF := finite_of_hereditarilyConnected_biconnected (X := X)
    refine ⟨hF, ?_⟩
    let : Fintype X := Fintype.ofFinite X
    by_contra! hn
    have hle : Fintype.card (Fin 4) ≤ Fintype.card X := by
      rw [Fintype.card_fin]
      rw [Nat.card_eq_fintype_card] at hn
      omega
    exact no_four_embedding (Function.Embedding.nonempty_of_card_le hle).some
  · rintro ⟨_, h⟩
    let : PreconnectedSpace X := ⟨HereditarilyConnectedSpace.isPreconnected _⟩
    exact DispersionExamples.biconnected_of_card_le_three h

/-- A hereditarily connected space has a dispersion point exactly when it has one or two points. -/
theorem hasDispersionPoint_iff_finite_card_le_two :
    HasDispersionPoint X ↔ Nonempty X ∧ Finite X ∧ Nat.card X ≤ 2 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_point
    have hF := finite_of_hereditarilyConnected_biconnected (X := X)
    refine ⟨⟨x⟩, hF, ?_⟩
    have hs := hx _ subset_rfl (HereditarilyConnectedSpace.isPreconnected _)
    have hn := ncard_le_one_iff_subsingleton.mpr hs
    rw [ncard_compl, ncard_singleton] at hn
    omega
  · rintro ⟨_, _, h⟩
    let : PreconnectedSpace X := ⟨HereditarilyConnectedSpace.isPreconnected _⟩
    exact DispersionExamples.dispersion_of_card_le_two h

/-- The right-order three-point chain is biconnected. -/
theorem three_point_chain_biconnected : BiconnectedSpace (WithUpper (Fin 3)) := by
  let : HereditarilyConnectedSpace (WithUpper (Fin 3)) :=
    RightOrderTopologies.hereditarilyConnectedSpace
  apply biconnectedSpace_iff_finite_card_le_three.mpr
  refine ⟨Finite.of_equiv (Fin 3) WithUpper.toUpper, ?_⟩
  rw [Nat.card_congr WithUpper.toUpper.symm]
  norm_num

/-- The right-order three-point chain has no dispersion point. -/
theorem three_point_chain_not_hasDispersionPoint : ¬ HasDispersionPoint (WithUpper (Fin 3)) := by
  let : HereditarilyConnectedSpace (WithUpper (Fin 3)) :=
    RightOrderTopologies.hereditarilyConnectedSpace
  intro h
  have hn := (hasDispersionPoint_iff_finite_card_le_two.mp h).2.2
  rw [Nat.card_congr WithUpper.toUpper.symm] at hn
  norm_num at hn

end TopologyByExample
