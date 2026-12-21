/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Packing finite sets of labelled points

An ordered pair of points with unequal labels can occur in at most one
member of a weakly intersecting family. The estimates are in natural
numbers and keep the threshold on the left.
-/

@[expose] public section
open Finset
namespace Chowla.Clusters

variable {α : Type*}

/-- A vertex tagged by a natural number. -/
abbrev Pt (α : Type*) := α × ℕ

/-- Ordered pairs bearing distinct labels. -/
def cross (S : Finset (Pt α)) : Finset (Pt α × Pt α) :=
  (S ×ˢ S).filter fun z => z.1.2 ≠ z.2.2

/-- Two sets share a pair of points with distinct tags. -/
def Strong (S T : Finset (Pt α)) : Prop := ¬Disjoint (cross S) (cross T)

lemma strong_iff {S T : Finset (Pt α)} :
    Strong S T ↔ ∃ u ∈ S, u ∈ T ∧ ∃ v ∈ S, v ∈ T ∧ u.2 ≠ v.2 := by
  rw [Strong, not_disjoint_iff]
  constructor
  · rintro ⟨⟨u, v⟩, hS, hT⟩
    simp only [cross, mem_filter, mem_product] at hS hT
    exact ⟨u, hS.1.1, hT.1.1, v, hS.1.2, hT.1.2, hS.2⟩
  · rintro ⟨u, hu, hu', v, hv, hv', hne⟩
    exact ⟨(u, v), by simp [cross, hu, hv, hne], by simp [cross, hu', hv', hne]⟩

lemma Strong.symm {S T : Finset (Pt α)} (h : Strong S T) : Strong T S :=
  fun hd => h hd.symm

/-- A maximal packing built in decreasing size order. -/
theorem greedy (C : Finset (Finset (Pt α))) (hC : ∀ S ∈ C, Strong S S) :
    ∃ F ⊆ C, (F : Set (Finset (Pt α))).PairwiseDisjoint cross ∧
      ∀ S ∈ C, ∃ T ∈ F, Strong S T ∧ S.card ≤ T.card := by
  classical
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with rfl | h
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨T, hT, hmax⟩ := C.exists_max_image card h
    let R := C.filter fun S => ¬Strong S T
    have hR : R ⊆ C := filter_subset _ _
    have hTR : T ∉ R := fun ht => (mem_filter.mp ht).2 (hC T hT)
    have hs : R ⊂ C := ⟨hR, fun h' => hTR (h' hT)⟩
    obtain ⟨G, hG, hpair, hdom⟩ := ih R hs (fun S hS => hC S (hR hS))
    refine ⟨insert T G, insert_subset hT (hG.trans hR), ?_, ?_⟩
    · intro S hS U hU hne
      rcases mem_insert.mp hS with rfl | hS' <;> rcases mem_insert.mp hU with rfl | hU'
      · exact (hne rfl).elim
      · exact (not_not.mp (mem_filter.mp (hG hU')).2).symm
      · exact not_not.mp (mem_filter.mp (hG hS')).2
      · exact hpair hS' hU' hne
    · intro S hS
      by_cases hst : Strong S T
      · exact ⟨T, mem_insert_self _ _, hst, hmax S hS⟩
      obtain ⟨U, hU, hu⟩ := hdom S (mem_filter.mpr ⟨hS, hst⟩)
      exact ⟨U, mem_insert_of_mem hU, hu⟩

/-- A uniform bound for the size of each label fibre. -/
def Thin (S : Finset (Pt α)) (L : ℕ) : Prop :=
  ∀ p : ℕ, (S.filter fun z => z.2 = p).card ≤ L

lemma Thin.mono {S T : Finset (Pt α)} {L : ℕ} (h : Thin T L) (hst : S ⊆ T) : Thin S L :=
  fun p => (card_le_card (filter_subset_filter _ hst)).trans (h p)

lemma Thin.card_le_of_weak [DecidableEq α] {S T : Finset (Pt α)} {L : ℕ}
    (hs : Thin S L) (hw : ¬Strong S T) : (S ∩ T).card ≤ L := by
  rcases (S ∩ T).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [he]
  refine le_trans (card_le_card ?_) (hs x.2)
  intro y hy
  obtain ⟨hyS, hyT⟩ := mem_inter.mp hy
  refine mem_filter.mpr ⟨hyS, ?_⟩
  exact by_contra fun hne => hw (strong_iff.mpr
    ⟨y, hyS, hyT, x, (mem_inter.mp hx).1, (mem_inter.mp hx).2, hne⟩)

lemma Thin.cross_lower {S : Finset (Pt α)} {L : ℕ}
    (hs : Thin S L) (hL : 2 * L ≤ S.card) : S.card ^ 2 ≤ 2 * (cross S).card := by
  classical
  let T := (S ×ˢ S).filter fun z => ¬z.1.2 ≠ z.2.2
  have he : (cross S).card + T.card = S.card * S.card := by
    rw [← card_product]
    exact card_filter_add_card_filter_not _
  have ht : T.card ≤ L * S.card := by
    refine card_le_mul_card_image_of_maps_to (f := Prod.fst)
      (fun z hz => (mem_product.mp (mem_filter.mp hz).1).1) L ?_
    intro u hu
    apply le_trans _ (hs u.2)
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro z hz
      obtain ⟨hT, heq⟩ := mem_filter.mp hz
      obtain ⟨hS, hne⟩ := mem_filter.mp hT
      exact mem_filter.mpr ⟨(mem_product.mp hS).2, heq ▸ (not_not.mp hne).symm⟩
    · intro v hv w hw heq
      exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) heq
  nlinarith only [he, ht, Nat.mul_le_mul_right S.card hL]

lemma Thin.strong_self {S : Finset (Pt α)} {L : ℕ} (hs : Thin S L)
    (hL : 2 * L ≤ S.card) (hS : 0 < S.card) : Strong S S := by
  classical
  have he := hs.cross_lower hL
  have hm : 0 < (cross S).card := by nlinarith
  obtain ⟨a, ha⟩ := card_pos.mp hm
  exact not_disjoint_iff.mpr ⟨a, ha, ha⟩

lemma packing_bound [DecidableEq α] (F : Finset (Finset (Pt α))) (t : ℕ)
    (hp : (F : Set (Finset (Pt α))).PairwiseDisjoint cross)
    (hm : ∀ S ∈ F, t ^ 2 ≤ 2 * (cross S).card) :
    F.card * t ^ 2 ≤ 2 * (F.biUnion cross).card := by
  rw [card_biUnion hp, mul_sum]
  have hh := sum_le_sum hm
  rw [sum_const_nat (m := t ^ 2) (fun _ _ => rfl)] at hh
  exact hh

end Chowla.Clusters
