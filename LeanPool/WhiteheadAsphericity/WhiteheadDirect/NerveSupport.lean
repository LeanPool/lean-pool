/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveData

/-!
# Ordering the support of a point in a two-dimensional nerve

The positive coordinates have a common witness. Distinct indices in the
support therefore have distinct colours. Listing them in increasing order
selects a vertex, edge or triangle without an arbitrary orientation.
-/

@[expose] public section

open Set
namespace WhiteheadDirect.Nerve

variable {ι B : Type} [LinearOrder B]

private theorem ordered [DecidableEq ι] (φ : ι → B) (s : Finset ι) (ne : s.Nonempty)
    (bound : s.card ≤ 3) (inj : ∀ i ∈ s, ∀ j ∈ s, φ i = φ j → i = j) :
    (∃ i, s = {i}) ∨ (∃ i j, φ i < φ j ∧ s = {i,j}) ∨
      ∃ i j k, φ i < φ j ∧ φ j < φ k ∧ s = {i,j,k} := by
  obtain ⟨i,hi,least⟩ := s.exists_min_image φ ne
  have strict (j) (hj : j ∈ s.erase i) : φ i < φ j := by
    obtain ⟨hne,h⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (least _ h) fun eq => hne (inj _ h _ hi eq.symm)
  have hc := Finset.card_erase_of_mem hi
  rcases (show s.card = 1 ∨ (s.erase i).card = 1 ∨ (s.erase i).card = 2 by
    have := Finset.card_pos.mpr ne
    omega) with h|h|h
  · exact .inl (Finset.card_eq_one.mp h)
  · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h
    exact .inr (.inl ⟨i,j,strict j (by rw [hj]; simp),
      (Finset.insert_erase hi).symm.trans (congrArg (insert i) hj)⟩)
  · obtain ⟨j,k,hjk,eq⟩ := Finset.card_eq_two.mp h
    have hj : j ∈ s.erase i := by rw [eq]; simp
    have hk : k ∈ s.erase i := by rw [eq]; simp
    have hn : φ j ≠ φ k := fun he => hjk
      (inj _ (Finset.mem_erase.mp hj).2 _ (Finset.mem_erase.mp hk).2 he)
    have he : s = {i,j,k} := (Finset.insert_erase hi).symm.trans (congrArg (insert i) eq)
    refine .inr (.inr ?_)
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨i,j,k,strict j hj,h,he⟩
    · exact ⟨i,k,j,strict k hk,h,he.trans (by rw [Finset.pair_comm k j])⟩

namespace Coloring
variable {X Y : Type*} [Fintype ι] {V : ι → Set X} {U : B → Set Y} {φ : ι → B}
    (C : Coloring V U φ)

include C in
theorem support [DecidableEq ι] (y : Nerve V) (h : {i | 0 < y.val i}.ncard ≤ 3) :
    ∃ s : Finset ι, (∑ i ∈ s, y.val i) = 1 ∧ (∀ i, i ∉ s → y.val i = 0) ∧
      ((∃ i, s = {i}) ∨ (∃ e : Edge V φ, s = {e.val.1,e.val.2}) ∨
        ∃ a : Face V φ, s = {a.val.1,a.val.2.1,a.val.2.2}) := by
  let s := Finset.univ.filter fun i => 0 < y.val i
  have mem (i : ι) : i ∈ s ↔ 0 < y.val i := by simp [s]
  have hs : (s : Set ι) = {i | 0 < y.val i} := Set.ext mem
  rw [← hs,ncard_coe_finset] at h
  have off (i) (hi : i ∉ s) : y.val i = 0 :=
    le_antisymm (not_lt.mp (mt (mem i).mpr hi)) (y.property.1 i)
  have total : (∑ i ∈ s, y.val i) = 1 :=
    (Finset.sum_subset (Finset.subset_univ s) (fun i _ => off i)).trans y.property.2.1
  obtain ⟨i,hi⟩ := cover V y
  obtain ⟨x,hx⟩ := y.property.2.2
  have hit (i) (hi : i ∈ s) : x ∈ V i := hx i ((mem i).mp hi).ne'
  obtain one|two|three := ordered φ s ⟨i,(mem i).mpr hi⟩ h
    (fun i hi j hj => C.distinct i j x (hit i hi) (hit j hj))
  · exact ⟨s,total,off,.inl one⟩
  · obtain ⟨p,q,hpq,eq⟩ := two
    exact ⟨s,total,off,.inr (.inl ⟨⟨(p,q),hpq,x,hit p (by rw [eq]; simp),
      hit q (by rw [eq]; simp)⟩,eq⟩)⟩
  · obtain ⟨p,q,r,hpq,hqr,eq⟩ := three
    exact ⟨s,total,off,.inr (.inr ⟨⟨(p,q,r),hpq,hqr,x,
      ⟨hit p (by rw [eq]; simp),hit q (by rw [eq]; simp)⟩,hit r (by rw [eq]; simp)⟩,eq⟩)⟩

end Coloring
end WhiteheadDirect.Nerve
