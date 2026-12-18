/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Comparison

/-! # Packing with bounded intersections

Small pairwise intersections imply a stronger local estimate than the
second-moment bound. Add sets one at a time. The preceding cardinality
bound ensures that at most half the points of each new set are covered.
-/

@[expose] public section
open Finset Chowla.Clusters
namespace Chowla.CentralLift
variable {α : Type*} [DecidableEq α]

/-- The two sets share more than `m` points. -/
def Meets (m : ℕ) (S T : Finset (Pt α)) := m < (S ∩ T).card

/-- Distinct sets in the family share at most `m` points. -/
def Packed (m : ℕ) (G : Finset (Finset (Pt α))) : Prop :=
  ∀ ⦃S⦄, S ∈ G → ∀ ⦃T⦄, T ∈ G → S ≠ T → (S ∩ T).card ≤ m

/-- A maximal packing built in decreasing size order. -/
theorem greedy (m : ℕ) (C : Finset (Finset (Pt α))) (hC : ∀ S ∈ C, Meets m S S) :
    ∃ F ⊆ C, Packed m F ∧
      ∀ S ∈ C, ∃ T ∈ F, Meets m S T ∧ S.card ≤ T.card := by
  classical
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with rfl | h
    · exact ⟨∅, by simp, by simp [Packed], by simp⟩
    obtain ⟨T, hT, hmax⟩ := C.exists_max_image card h
    let R := C.filter fun S => ¬Meets m S T
    have hR : R ⊆ C := filter_subset _ _
    have hTR : T ∉ R := fun ht => (mem_filter.mp ht).2 (hC T hT)
    have hs : R ⊂ C := ⟨hR, fun h' => hTR (h' hT)⟩
    obtain ⟨G, hG, hpair, hdom⟩ := ih R hs (fun S hS => hC S (hR hS))
    refine ⟨insert T G, insert_subset hT (hG.trans hR), ?_, ?_⟩
    · intro S hS U hU hne
      rcases mem_insert.mp hS with rfl | hS' <;> rcases mem_insert.mp hU with rfl | hU'
      · exact (hne rfl).elim
      · rw [inter_comm]
        exact le_of_not_gt (mem_filter.mp (hG hU')).2
      · exact le_of_not_gt (mem_filter.mp (hG hS')).2
      · exact hpair hS' hU' hne
    · intro S hS
      by_cases hst : Meets m S T
      · exact ⟨T, mem_insert_self _ _, hst, hmax S hS⟩
      obtain ⟨U, hU, hu⟩ := hdom S (mem_filter.mpr ⟨hS, hst⟩)
      exact ⟨U, mem_insert_of_mem hU, hu⟩

variable {G : Finset (Finset (Pt α))} {m t : ℕ}

/-- Direct occupancy estimate for any one window U. -/
theorem local_pack (U : Finset (Pt α)) (ht : 0 < t) (hu : 4 * m * U.card ≤ t ^ 2)
    (hG : Packed m G) (hsub : ∀ S ∈ G, S ⊆ U) (hsize : ∀ S ∈ G, t ≤ S.card) :
    G.card * t ≤ 2 * (G.biUnion id).card := by
  induction G using Finset.induction_on with
  | empty => simp
  | @insert S G hS ih =>
    have hinc : G ⊆ insert S G := subset_insert _ _
    have hpair : Packed m G :=
      fun _ ha _ hb hne => hG (hinc ha) (hinc hb) hne
    have him := ih hpair (fun A ha => hsub A (hinc ha)) (fun A ha => hsize A (hinc ha))
    have hU : G.biUnion id ⊆ U := by
      intro x hx
      obtain ⟨A, ha, hx⟩ := mem_biUnion.mp hx
      exact hsub A (hinc ha) hx
    have hcnt : G.card * t ≤ 2 * U.card := him.trans (Nat.mul_le_mul_left _ (card_le_card hU))
    have hbound : 2 * (G.card * m) ≤ t := by
      apply le_of_mul_le_mul_right _ ht
      calc
        _ = 2 * m * (G.card * t) := by ring
        _ ≤ 2 * m * (2 * U.card) := Nat.mul_le_mul_left _ hcnt
        _ = 4 * m * U.card := by ring
        _ ≤ t * t := by simpa only [sq] using hu
    have hov : (S ∩ G.biUnion id).card ≤ G.card * m := by
      rw [inter_biUnion]
      apply card_biUnion_le_card_mul
      intro T hT
      exact hG (mem_insert_self _ _) (hinc hT) (by rintro rfl; exact hS hT)
    have hcard := card_union_add_card_inter S (G.biUnion id)
    have hs := hsize S (mem_insert_self _ _)
    rw [biUnion_insert, card_insert_of_notMem hS, Nat.add_mul, one_mul, id]
    omega

end Chowla.CentralLift
