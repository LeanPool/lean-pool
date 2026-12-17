/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveScan

/-! # Exhaustiveness of the width-twelve search -/
public section
namespace LiebAll.Rank.Twelve
open Finset

/-- The reflected product at one evaluation point. -/
def back (T : Finset ℕ) (a : ℕ) := ∏ x ∈ T, (a-x)

/-- The four reflected-product values for a specified strip. -/
def samples (T : Finset ℕ) : Samples := ⟨back T 23,back T 24,back T 25,back T 26⟩

theorem samples_insert {T : Finset ℕ} {x : ℕ} (h : x ∉ T) :
    samples (insert x T) = (samples T).push x := by
  simp only [samples,back,prod_insert h,Samples.push]
  congr 1 <;> exact mul_comm _ _

/-- The alternatives accepted at a terminal strip of the width-twelve search. -/
def Passed (E : List (List ℕ)) (T : Finset ℕ) : Prop :=
  low 12 10 T ≤ raw 12 10 T ∨
  (∃ j : Jet, j.Models (poly 12 T) ∧ basePass (raw 12 10 T) (low 12 10 T) (num T) (samples T) j) ∨
  ∃ L ∈ E, L.toFinset = T

private theorem visit_sound {n lo : ℕ} {j : Jet} {T S : Finset ℕ} {L : List ℕ}
    {E : List (List ℕ)} (hs : S.card = n) (hb : ∀ x ∈ S, lo ≤ x ∧ x ≤ 22)
    (ht : ∀ x ∈ T, x < lo) (hl : L.toFinset = T) (hj : j.Models (poly 12 T))
    (hc : visit E n lo (raw 12 10 T) (low 12 10 T) (num T) (samples T) j L = true) :
    Passed E (T ∪ S) := by
  induction n generalizing T S lo j L with
  | zero =>
    rw [card_eq_zero.mp hs, union_empty]
    simp only [visit, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hc
    rcases hc with (h|h)|h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j,hj,h⟩)
    exact Or.inr (Or.inr ⟨L,h,hl⟩)
  | succ n ih =>
    rw [visit] at hc
    dsimp only at hc
    split at hc
    · left
      have hd : Disjoint T S :=
        disjoint_left.mpr fun x hx hy => (ht x hx).not_ge (hb x hy).1
      have h := prune (by decide : 0 < 22) hs (fun x hx => (hb x hx).2)
        (A := raw 12 10 T) (B := low 12 10 T) (by assumption)
      simpa only [low,raw,prod_union hd,mul_assoc] using h
    have hne := card_pos.mp (show 0 < S.card by omega)
    let x := S.min' hne
    have hx : x ∈ S := S.min'_mem _
    have hx' := hb x hx
    have hsub : S ⊆ Icc x 22 := fun y hy => mem_Icc.mpr ⟨S.min'_le y hy,(hb y hy).2⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hc' := List.all_eq_true.mp hc (x-lo) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le hx'.1] at hc'
    have he : (S.erase x).card = n := by have := card_erase_add_one hx; omega
    have hb' : ∀ y ∈ S.erase x, x+1 ≤ y ∧ y ≤ 22 := by
      intro y hy
      obtain ⟨hne',hy'⟩ := mem_erase.mp hy
      exact ⟨lt_of_le_of_ne (S.min'_le y hy') hne'.symm,(hb y hy').2⟩
    have htx : ∀ t ∈ T, t < x := fun t h => (ht t h).trans_le hx'.1
    have htx' : ∀ t ∈ insert x T, t < x+1 := by
      intro t h
      exact (mem_insert.mp h).elim (fun he => by omega) (fun h => by have := htx t h; omega)
    have hxT : x ∉ T := fun h => (htx x h).false
    have hj' : (j.push (12+x)).Models (poly 12 (insert x T)) := by
      rw [poly, prod_insert hxT, mul_comm]
      exact hj.push _
    have heq : T ∪ S = insert x T ∪ S.erase x := by
      rw [insert_union, ← union_insert, insert_erase hx]
    rw [heq]
    apply ih he hb' htx' (show (x::L).toFinset = insert x T by simp [hl]) hj'
    rw [samples_insert hxT]
    simpa only [raw,low,num,prod_insert hxT,mul_assoc,mul_left_comm,mul_comm] using hc'

theorem scan_sound {E : List (List ℕ)} {S : Finset ℕ}
    (hs : S.card = 12) (hb : ∀ x ∈ S, 2 ≤ x ∧ x ≤ 22)
    (hc : scan E = true) : Passed E S := by
  have h := visit_sound hs hb (T := ∅) (L := []) (j := Jet.unit) (E := E)
    (by simp) (by simp) (by simpa [poly] using Jet.models_unit)
    (by simpa only [scan,prod_empty,mul_one,raw,low,num,samples,back,Samples.unit] using hc)
  rwa [empty_union] at h

end LiebAll.Rank.Twelve
