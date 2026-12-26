/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicBasisExtension
public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicMinorRanks
public import LeanPool.WhitneyTwoIsomorphism.Graphes.SignedCircuitsCocircuits
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Minor.Order
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.Finite
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-! # Graphic matroids of indexed networks -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [DecidableEq E]

/-- The graphic matroid on the actual indexed edges of a network. -/
noncomputable def Network.graphicMatroid (G : Network V E) : Matroid E :=
  (IndepMatroid.ofFinset Set.univ G.IsEdgeIndependent
    G.isEdgeIndependent_empty
    (fun {_I _J} hJ hIJ => hJ.mono hIJ)
    (fun {I J} hI hJ hc => G.isEdgeIndependent_augmentation I J hI hJ hc)
    (fun {I} _ => Set.subset_univ (I : Set E))).matroid

@[simp] theorem Network.graphicMatroid_ground (G : Network V E) :
    G.graphicMatroid.E = Set.univ := rfl

@[simp] theorem Network.graphicMatroid_indep_iff (G : Network V E) (I : Finset E) :
    G.graphicMatroid.Indep (I : Set E) ↔ G.IsEdgeIndependent I := by
  unfold Network.graphicMatroid
  exact IndepMatroid.ofFinset_indep Set.univ G.IsEdgeIndependent G.isEdgeIndependent_empty
    (fun {_I _J} hJ hIJ => hJ.mono hIJ)
    (fun {I J} hI hJ hc => G.isEdgeIndependent_augmentation I J hI hJ hc)
    (fun {I} _ => Set.subset_univ (I : Set E))

variable [Fintype E]

omit [Fintype E] in
instance [Finite E] (G : Network V E) : G.graphicMatroid.Finite where
  ground_finite := by rw [G.graphicMatroid_ground]; exact Set.finite_univ

omit [Fintype E] in
theorem Network.graphicMatroid_indep_set_iff [Finite E] (G : Network V E) (I : Set E) :
    G.graphicMatroid.Indep I ↔ G.IsEdgeIndependent I.toFinite.toFinset := by
  classical
  let := Fintype.ofFinite E
  simpa only [Set.Finite.coe_toFinset] using G.graphicMatroid_indep_iff I.toFinite.toFinset

omit [Fintype E] in
theorem Network.graphicMatroid_isBasis_iff (G : Network V E) (B S : Finset E) :
    G.graphicMatroid.IsBasis (B : Set E) (S : Set E) ↔ G.IsEdgeBasis B S := by
  rw [G.isEdgeBasis_iff_maximal]
  constructor
  · intro h
    refine ⟨Finset.coe_subset.mp h.subset, (G.graphicMatroid_indep_iff B).mp h.indep, ?_⟩
    intro e he hn hi
    apply hn
    exact h.mem_of_insert_indep he
      (by simpa only [Finset.coe_insert] using (G.graphicMatroid_indep_iff (insert e B)).mpr hi)
  · rintro ⟨hs, hi, hm⟩
    apply (G.graphicMatroid_indep_iff B).mpr hi |>.isBasis_of_forall_insert
      (Finset.coe_subset.mpr hs)
    intro e he
    rw [← Matroid.not_indep_iff (by rw [G.graphicMatroid_ground]; exact Set.subset_univ _)]
    intro hind
    exact hm e he.1 he.2 ((G.graphicMatroid_indep_iff (insert e B)).mp
      (by simpa only [Finset.coe_insert] using hind))

theorem Network.graphicMatroid_isBase_iff (G : Network V E) (B : Finset E) :
    G.graphicMatroid.IsBase (B : Set E) ↔ G.IsEdgeBasis B Finset.univ := by
  rw [← Matroid.isBasis_ground_iff, G.graphicMatroid_ground]
  simpa only [Finset.coe_univ] using G.graphicMatroid_isBasis_iff B Finset.univ

omit [Fintype E] in
theorem Network.graphicMatroid_eRk (G : Network V E) (S : Finset E) :
    G.graphicMatroid.eRk (S : Set E) = G.edgeRank S := by
  obtain ⟨B, hB⟩ := G.exists_edgeBasis S
  have hb := (G.graphicMatroid_isBasis_iff B S).mpr hB
  rw [hb.eRk_eq_encard]
  simp [hB.card_eq_rank]

theorem Network.graphicMatroid_eRank (G : Network V E) :
    G.graphicMatroid.eRank = G.edgeRank Finset.univ := by
  simpa only [Finset.coe_univ, Matroid.eRk_univ_eq] using G.graphicMatroid_eRk Finset.univ

omit [Fintype E] in
theorem Network.graphicMatroid_isCircuit_iff [Finite E] (G : Network V E) (C : Finset E) :
    G.graphicMatroid.IsCircuit (C : Set E) ↔ IsCircuit G C := by
  let := Fintype.ofFinite E
  rw [D2_circuit_iff_minimal_dependent, Matroid.isCircuit_iff_forall_ssubset]
  rw [← Matroid.not_indep_iff (by rw [G.graphicMatroid_ground]; exact Set.subset_univ _),
    G.graphicMatroid_indep_iff]
  constructor
  · rintro ⟨hn, hm⟩
    refine ⟨hn, ?_⟩
    intro S hS
    apply (G.graphicMatroid_indep_iff S).mp
    exact hm (by simpa only [Finset.coe_ssubset] using hS)
  · rintro ⟨hn, hm⟩
    refine ⟨hn, ?_⟩
    intro S hS
    apply (G.graphicMatroid_indep_set_iff S).mpr
    apply hm
    apply Finset.coe_ssubset.mp
    simpa only [Set.Finite.coe_toFinset] using hS

omit [DecidableEq E] [Fintype V] in
theorem Network.edgeRank_eq_univ_iff_edgePaths [Finite V] (G : Network V E) (S : Finset E) :
    G.edgeRank S = G.edgeRank Finset.univ ↔
      ∀ e : E, (G.restrictEdges S).Reaches (G.tail e) (G.head e) := by
  let := Fintype.ofFinite V
  rw [G.edgeRank_eq_iff_reaches (Finset.subset_univ S)]
  constructor
  · intro h e
    apply h
    exact Relation.ReflTransGen.single (Or.inl ⟨⟨e, Finset.mem_univ e⟩, rfl, rfl⟩)
  · intro h a b hab
    apply (G.restrictEdges Finset.univ).reaches_transfer_of_edgePaths (G.restrictEdges S) _ hab
    intro e
    exact h e.val

omit [Fintype V] in
theorem Network.edgeRank_compl_lt_iff_exists_cut [Finite V] (G : Network V E) (D : Finset E) :
    G.edgeRank (Finset.univ \ D) < G.edgeRank Finset.univ ↔
      ∃ U : Set V, (G.cutEdges U).Nonempty ∧ G.cutEdges U ⊆ D := by
  classical
  let := Fintype.ofFinite V
  let S : Finset E := Finset.univ \ D
  have hle := G.edgeRank_mono (Finset.subset_univ S)
  change G.edgeRank S < G.edgeRank Finset.univ ↔ _
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, G.edgeRank_eq_univ_iff_edgePaths]
  push Not
  constructor
  · rintro ⟨e, he⟩
    let U : Set V := {v | (G.restrictEdges S).Reaches (G.tail e) v}
    refine ⟨U, ⟨e, ?_⟩, ?_⟩
    · apply (G.mem_cutEdges U e).mpr
      intro h
      exact he (h.mp Relation.ReflTransGen.refl)
    · intro f hf
      by_contra hn
      have hfS : f ∈ S := by simp [S, hn]
      have hp : (G.restrictEdges S).Reaches (G.tail f) (G.head f) :=
        Relation.ReflTransGen.single (Or.inl ⟨⟨f, hfS⟩, rfl, rfl⟩)
      exact (G.mem_cutEdges U f).mp hf
        ⟨fun h => h.trans hp, fun h => h.trans ((G.restrictEdges S).reaches_reverse_path hp)⟩
  · rintro ⟨U, ⟨e, he⟩, hsub⟩
    refine ⟨e, ?_⟩
    intro hp
    have hpres : ∀ a b : V, (G.restrictEdges S).Reaches a b → (a ∈ U ↔ b ∈ U) := by
      intro a b hab
      change Relation.ReflTransGen (G.restrictEdges S).Adj a b at hab
      refine hab.head_induction_on Iff.rfl ?_
      intro x y hxy _ ih
      have hedge : ∀ f : S, G.tail f.val ∈ U ↔ G.head f.val ∈ U := by
        intro f
        by_contra hn
        have hd := hsub ((G.mem_cutEdges U f.val).mpr hn)
        exact (Finset.mem_sdiff.mp f.property).2 hd
      rcases hxy with ⟨f, ht, hh⟩ | ⟨f, ht, hh⟩
      · have hf := hedge f
        change G.tail f.val = x at ht
        change G.head f.val = y at hh
        rw [ht, hh] at hf
        exact hf.trans ih
      · have hf := hedge f
        change G.tail f.val = y at ht
        change G.head f.val = x at hh
        rw [ht, hh] at hf
        exact hf.symm.trans ih
    exact (G.mem_cutEdges U e).mp he (hpres _ _ hp)

theorem Network.graphicMatroid_not_spanning_compl_iff (G : Network V E) (D : Finset E) :
    ¬ G.graphicMatroid.Spanning (G.graphicMatroid.E \ (D : Set E)) ↔
      ∃ U : Set V, (G.cutEdges U).Nonempty ∧ G.cutEdges U ⊆ D := by
  rw [Matroid.spanning_iff_eRk_le (by exact Set.sdiff_subset), not_le]
  rw [G.graphicMatroid_ground, ← Finset.coe_univ, ← Finset.coe_sdiff]
  rw [G.graphicMatroid_eRk, G.graphicMatroid_eRank]
  simpa using G.edgeRank_compl_lt_iff_exists_cut D

theorem Network.graphicMatroid_isCocircuit_iff (G : Network V E) (B : Finset E) :
    G.graphicMatroid.IsCocircuit (B : Set E) ↔ IsBond G B := by
  classical
  rw [Matroid.isCocircuit_iff_minimal_compl_nonspanning, minimal_subset_iff]
  constructor
  · rintro ⟨hn, hm⟩
    obtain ⟨U, hU, hUB⟩ := (G.graphicMatroid_not_spanning_compl_iff B).mp hn
    have he : G.cutEdges U = B := by
      apply Finset.coe_injective
      exact Eq.symm (hm ((G.graphicMatroid_not_spanning_compl_iff (G.cutEdges U)).mpr
        ⟨U, hU, Finset.Subset.rfl⟩)
        (Finset.coe_subset.mpr hUB))
    refine ⟨he ▸ hU, ⟨U, he⟩, ?_⟩
    intro T hT hTB
    apply Finset.coe_injective
    exact Eq.symm (hm ((G.graphicMatroid_not_spanning_compl_iff (G.cutEdges T)).mpr
      ⟨T, hT, Finset.Subset.rfl⟩)
      (Finset.coe_subset.mpr hTB))
  · rintro ⟨hne, ⟨U, hU⟩, hm⟩
    refine ⟨(G.graphicMatroid_not_spanning_compl_iff B).mpr ⟨U, hU.symm ▸ hne, hU.le⟩, ?_⟩
    intro X hX hXB
    have hn : ¬ G.graphicMatroid.Spanning (G.graphicMatroid.E \ (X.toFinite.toFinset : Set E)) := by
      simpa only [Set.Finite.coe_toFinset] using hX
    obtain ⟨T, hT, hTX⟩ := (G.graphicMatroid_not_spanning_compl_iff X.toFinite.toFinset).mp hn
    have hsub : X.toFinite.toFinset ⊆ B :=
      Finset.coe_subset.mp (by simpa only [Set.Finite.coe_toFinset] using hXB)
    have he := hm T hT (hTX.trans hsub)
    apply Eq.symm; apply Set.Subset.antisymm hXB
    have hh := Finset.coe_subset.mpr hTX
    simpa only [he, Set.Finite.coe_toFinset] using hh

end Theorie.Reseaux

namespace Theorie.Reseaux

theorem Network.graphicMatroid_all_indep_of_univ_independent
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Network V E) (h : G.IsEdgeIndependent Finset.univ)
    (X : Set E) : G.graphicMatroid.Indep X := by
  classical
  apply (G.graphicMatroid_indep_set_iff X).mpr
  exact h.mono (Finset.subset_univ _)

end Theorie.Reseaux
