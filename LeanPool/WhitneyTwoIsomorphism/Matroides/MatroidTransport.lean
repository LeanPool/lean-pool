/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Minor.Order
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-! # Matroid extensionality and transport -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Matroides

variable {α : Type*}

/-- Finite-rank matroids are determined by their ground and rank function. -/
theorem matroid_eq_iff_eRk_of_rankFinite (M N : Matroid α)
    [M.RankFinite] [N.RankFinite] :
    M = N ↔ M.E = N.E ∧ ∀ X : Set α, M.eRk X = N.eRk X := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨hE, hr⟩
    apply Matroid.ext_indep hE
    intro I _
    rw [M.indep_iff_eRk_eq_encard, N.indep_iff_eRk_eq_encard, hr I]

end Theorie.Matroides

namespace Theorie.Matroides

section EmbeddingCircuits
variable {α β : Type*}

theorem matroid_mapEmbedding_image_indep_iff (M : Matroid α)
    (f : α ↪ β) (I : Set α) :
    (M.mapEmbedding f).Indep (Set.image f I) ↔ M.Indep I := by
  rw [Matroid.mapEmbedding_indep_iff, Set.preimage_image_eq _ f.injective]
  exact ⟨And.left, fun h => ⟨h, Set.image_subset_range _ _⟩⟩

theorem matroid_mapEmbedding_image_isCircuit_iff (M : Matroid α)
    (f : α ↪ β) (C : Set α) (hC : C ⊆ M.E) :
    (M.mapEmbedding f).IsCircuit (Set.image f C) ↔ M.IsCircuit C := by
  classical
  have hCE : Set.image f C ⊆ (M.mapEmbedding f).E := by
    rw [Matroid.mapEmbedding_ground_eq]
    exact Set.image_mono hC
  rw [Matroid.isCircuit_iff_minimal_not_indep hCE,
    Matroid.isCircuit_iff_minimal_not_indep hC]
  rw [minimal_subset_iff, minimal_subset_iff]
  rw [matroid_mapEmbedding_image_indep_iff]
  constructor
  · rintro ⟨hn, hm⟩
    refine ⟨hn, ?_⟩
    intro X hX hXC
    have he := hm (t := Set.image f X)
      (fun hi => hX ((matroid_mapEmbedding_image_indep_iff M f X).mp hi))
      (Set.image_mono hXC)
    have hh := congrArg (fun Y : Set β => Set.preimage f Y) he
    simpa only [Set.preimage_image_eq _ f.injective] using hh
  · rintro ⟨hn, hm⟩
    refine ⟨hn, ?_⟩
    intro X hX hXC
    have hXR : X ⊆ Set.range f := hXC.trans (Set.image_subset_range _ _)
    have hpre : Set.preimage f X ⊆ C := by
      intro a ha
      obtain ⟨b, hb, heq⟩ := hXC ha
      exact f.injective heq ▸ hb
    have hni : ¬ M.Indep (Set.preimage f X) := by
      intro hi
      exact hX (Matroid.mapEmbedding_indep_iff.mpr ⟨hi, hXR⟩)
    have he := hm hni hpre
    have hh := congrArg (fun Y : Set α => Set.image f Y) he
    simpa only [Set.image_preimage_eq_iff.mpr hXR] using hh

end EmbeddingCircuits

end Theorie.Matroides

namespace Matroid

open scoped Matroid

variable {α β : Type*}

theorem mapEquiv_delete (M : Matroid α) (f : α ≃ β) (D : Set α) :
    (M ＼ D).mapEquiv f = (M.mapEquiv f) ＼ (Set.image f D) := by
  apply ext_indep
  · rw [mapEquiv_ground_eq, delete_ground, delete_ground, mapEquiv_ground_eq,
      Set.image_sdiff f.injective]
  · intro I _
    simp only [mapEquiv_indep_iff, delete_indep_iff]
    have hd : Disjoint (Set.image f.symm I) D ↔ Disjoint I (Set.image f D) := by
      simpa using (Set.disjoint_image_iff (s := Set.image f.symm I) (t := D) f.injective).symm
    rw [hd]

theorem mapEquiv_contract (M : Matroid α) (f : α ≃ β) (C : Set α) :
    (M ／ C).mapEquiv f = (M.mapEquiv f) ／ (Set.image f C) := by
  have hd (N : Matroid α) : (N.mapEquiv f)✶ = N✶.mapEquiv f := by
    simp only [mapEquiv_eq_map, map_dual]
  calc
    (M ／ C).mapEquiv f = ((M✶ ＼ C)✶).mapEquiv f := by rw [dual_delete_dual]
    _ = ((M✶ ＼ C).mapEquiv f)✶ := (hd _).symm
    _ = ((M✶.mapEquiv f) ＼ (Set.image f C))✶ := by rw [mapEquiv_delete]
    _ = ((M.mapEquiv f)✶ ＼ (Set.image f C))✶ := by rw [hd M]
    _ = (M.mapEquiv f) ／ (Set.image f C) := dual_delete_dual _ _

theorem mapEquiv_isMinor_iff (L M : Matroid α) (f : α ≃ β) :
    L.IsMinor M ↔ (L.mapEquiv f).IsMinor (M.mapEquiv f) := by
  have back (N : Matroid α) : (N.mapEquiv f).mapEquiv f.symm = N := by
    apply ext_indep
    · simp
    · intro I _
      simp
  constructor
  · intro h
    obtain ⟨C, D, _, _, _, rfl⟩ := h.exists_eq_contract_delete_disjoint
    rw [mapEquiv_delete, mapEquiv_contract]
    exact contract_delete_isMinor _ _ _
  · intro h
    obtain ⟨C, D, _, _, _, hCD⟩ := h.exists_eq_contract_delete_disjoint
    have he := congrArg (fun N : Matroid β => N.mapEquiv f.symm) hCD
    rw [back L, mapEquiv_delete, mapEquiv_contract, back M] at he
    rw [he]
    exact contract_delete_isMinor _ _ _

end Matroid

namespace Theorie.Reseaux

section WhitneyInverseTransport

variable {α β : Type*}

theorem whitney_mapEquiv_symm_eq (M : Matroid α) (N : Matroid β)
    (f : α ≃ β) (hm : M.mapEquiv f = N) :
    N.mapEquiv f.symm = M := by
  rw [← hm]
  apply Matroid.ext_indep
  · simp only [Matroid.mapEquiv_ground_eq]
    simp
  · intro I _
    simp only [Matroid.mapEquiv_indep_iff, Equiv.symm_symm]
    simp

end WhitneyInverseTransport

end Theorie.Reseaux

namespace Theorie.Matroides

open scoped Matroid

variable {α β : Type*}

/-- Transport by an equivalence commutes with matroid restriction. -/
theorem matroid_mapEquiv_restrict_eq
    (M : Matroid α) (f : α ≃ β) (S : Set α) :
    (M ↾ S).mapEquiv f = (M.mapEquiv f) ↾ (f '' S) := by
  apply Matroid.ext_indep
  · simp only [Matroid.mapEquiv_ground_eq, Matroid.restrict_ground_eq]
  intro I hI
  rw [Matroid.mapEquiv_ground_eq, Matroid.restrict_ground_eq] at hI
  rw [Matroid.mapEquiv_indep_iff, Matroid.restrict_indep_iff,
    Matroid.restrict_indep_iff, Matroid.mapEquiv_indep_iff]
  have hs : f.symm '' I ⊆ S := by
    rintro a ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hcb⟩ := hI hb
    have heq : f.symm b = c := by
      rw [← hcb, Equiv.symm_apply_apply]
    exact heq.symm ▸ hc
  rw [and_iff_left hs, and_iff_left hI]

end Theorie.Matroides
