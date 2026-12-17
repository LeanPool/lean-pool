/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveFast

/-! # Coverage of legal strip subsets -/
public section
namespace LiebAll.Rank.Twelve
open Finset Lieb Lieb.Durfee

theorem choices_cover (L : List ℕ) (T : Finset ℕ) (hn : L.Nodup)
    (hs : T ⊆ L.toFinset) (hc : ∀ x ∈ T, x + 1 ∈ L.toFinset → x + 1 ∈ T) :
    ∃ Y ∈ choices L, Y.Nodup ∧ Y.toFinset = T := by
  induction L generalizing T with
  | nil =>
    have ht : T = ∅ := by simpa using hs
    exact ⟨[],by simp [choices],by simp,by simp [ht]⟩
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hn
    simp only [List.toFinset_cons] at hs hc
    by_cases hm : x ∈ T
    · have he : T.erase x ⊆ xs.toFinset := fun y hy =>
        (mem_insert.mp (hs (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
      have hp : ∀ y ∈ T.erase x, y+1 ∈ xs.toFinset → y+1 ∈ T.erase x := by
        intro y hy hy'
        refine mem_erase.mpr ⟨?_,hc y (mem_erase.mp hy).2 (mem_insert_of_mem hy')⟩
        exact fun heq => hx (heq ▸ List.mem_toFinset.mp hy')
      obtain ⟨Y,hY,hnY,hY'⟩ := ih (T.erase x) hxs he hp
      refine ⟨x::Y,by simp [choices,hY],List.nodup_cons.mpr ⟨?_,hnY⟩,?_⟩
      · intro h
        have hh := List.mem_toFinset.mpr h
        rw [hY'] at hh
        exact notMem_erase _ _ hh
      · rw [List.toFinset_cons,hY',insert_erase hm]
    · have he : T ⊆ xs.toFinset := fun y hy =>
        (mem_insert.mp (hs hy)).resolve_left (fun h => hm (h ▸ hy))
      obtain ⟨Y,hY,hnY,hY'⟩ := ih T hxs he (fun y hy h => hc y hy (mem_insert_of_mem h))
      have hh : x-1 ∉ Y := by
        intro h
        have hu := List.mem_toFinset.mpr h
        rw [hY'] at hu
        cases x with
        | zero => exact hm hu
        | succ x => exact hm (hc x hu (mem_insert_self _ _))
      exact ⟨Y,by simp [choices,hY,hh],hnY,hY'⟩

theorem closed_shift {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 = 12) (hs : IsLegalRemoval γ S) :
    ∀ x ∈ S.image (shift 12), x+1 ∈ (fullStrip γ).image (shift 12) →
      x+1 ∈ S.image (shift 12) := by
  intro x hx h
  by_contra he
  apply sw_ne_zero (by decide) hc hw hs
  unfold sw
  refine prod_eq_zero hx ?_
  refine prod_eq_zero (mem_sdiff.mpr ⟨h,he⟩) ?_
  simp

end LiebAll.Rank.Twelve
