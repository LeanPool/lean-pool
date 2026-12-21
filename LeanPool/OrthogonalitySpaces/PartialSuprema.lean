/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Lattice.Order
public import LeanPool.OrthogonalitySpaces.Ortholattice

/-!
# Partial suprema of orthogonal families

The map from subsets of an index type to partial suprema preserves joins. When it also
preserves complements, its image satisfies distributivity. An orthogonal family can be
completed to supremum `⊤` by adjoining the orthocomplement of its supremum.
-/

@[expose] public section

namespace LeanPool.OrthogonalitySpaces

open CompleteOrtholattice

variable {α ι : Type*} [CompleteLattice α]

/-- The supremum of the subfamily of `e` indexed by `J`. -/
def partialSup (e : ι → α) (J : Set ι) : α := ⨆ i ∈ J, e i

lemma partialSup_coe_finset (e : ι → α) (s : Finset ι) :
    partialSup e (s : Set ι) = s.sup e :=
  (Finset.sup_eq_iSup s e).symm

lemma partialSup_union (e : ι → α) (J K : Set ι) :
    partialSup e (J ∪ K) = partialSup e J ⊔ partialSup e K := iSup_union

lemma partialSup_singleton (e : ι → α) (i : ι) : partialSup e {i} = e i := by
  simp [partialSup]

variable [CompleteOrtholattice α]

lemma partialSup_le_orth {e : ι → α} (hd : ∀ i j, i ≠ j → e i ≤ orth (e j)) {J K : Set ι}
    (h : Disjoint J K) : partialSup e J ≤ orth (partialSup e K) :=
  iSup₂_le fun i hi => le_orth_comm.1 (iSup₂_le fun j hj =>
    hd j i fun hji => Set.disjoint_left.1 h hi (hji ▸ hj))

lemma partialSup_inter {e : ι → α} (hc : ∀ J, orth (partialSup e J) = partialSup e Jᶜ)
    (J K : Set ι) : partialSup e (J ∩ K) = partialSup e J ⊓ partialSup e K := by
  apply orth_injective
  rw [hc, orth_inf, hc, hc, Set.compl_inter, partialSup_union]

lemma partialSup_distrib {e : ι → α} (hc : ∀ J, orth (partialSup e J) = partialSup e Jᶜ)
    (J K L : Set ι) :
    partialSup e J ⊓ (partialSup e K ⊔ partialSup e L) =
      partialSup e J ⊓ partialSup e K ⊔ partialSup e J ⊓ partialSup e L := by
  rw [← partialSup_union, ← partialSup_inter hc, ← partialSup_inter hc,
    ← partialSup_inter hc, ← partialSup_union, Set.inter_union_distrib_left]

lemma orth_partialSup_eq_partialSup_compl (hOM : IsOrthomodular α) {e : ι → α}
    (hd : ∀ i j, i ≠ j → e i ≤ orth (e j)) (htop : ⨆ i, e i = ⊤) (J : Set ι) :
    orth (partialSup e J) = partialSup e Jᶜ := by
  have hdisjoint := partialSup_le_orth hd (disjoint_compl_right : Disjoint J Jᶜ)
  have hsup : partialSup e J ⊔ partialSup e Jᶜ = ⊤ := by
    rw [← partialSup_union, Set.union_compl_self, partialSup, iSup_univ, htop]
  have h := hOM _ _ hdisjoint
  rw [← orth_sup, hsup, orth_top, sup_bot_eq] at h
  rw [h, orth_orth]

/-- The family `e` completed by the orthocomplement of its supremum. -/
def extendTop (e : ι → α) : Option ι → α := fun o => o.elim (orth (⨆ i, e i)) e

lemma extendTop_orthogonal {e : ι → α} (hd : ∀ i j, i ≠ j → e i ≤ orth (e j)) :
    ∀ i j, i ≠ j → extendTop e i ≤ orth (extendTop e j) := by
  rintro (_ | i) (_ | j) hij
  · exact absurd rfl hij
  · exact orth_le_orth (le_iSup e j)
  · exact (le_iSup e i).trans_eq (orth_orth _).symm
  · exact hd i j fun h => hij (congrArg some h)

lemma iSup_extendTop (e : ι → α) : ⨆ o, extendTop e o = ⊤ := by
  rw [iSup_option]
  exact sup_comm _ (⨆ i, e i) ▸ sup_orth_self _

lemma partialSup_extendTop (e : ι → α) (J : Set (Option ι)) :
    partialSup (extendTop e) J =
      (⨆ (_ : none ∈ J), orth (⨆ i, e i)) ⊔ partialSup e (some ⁻¹' J) :=
  iSup_option _

end LeanPool.OrthogonalitySpaces
