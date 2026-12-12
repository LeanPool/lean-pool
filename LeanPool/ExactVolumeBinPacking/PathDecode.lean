/-
Copyright (c) 2026 Kuber Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kuber Mehta
-/
module

-- Modified for Lean Pool.

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Path Decode
-/

@[expose] public section

namespace PathDecode

open Finset
open Function

private def active {J : Type*} [Fintype J] (lo hi : J → ℚ) (t : ℚ) : Finset J :=
  univ.filter fun i => lo i ≤ t ∧ t < hi i

private theorem assign_intervals {J : Type*} [Fintype J] (lo hi : J → ℚ)
    (hstrict : ∀ i, lo i < hi i) (k : ℕ)
    (hbound : ∀ t, (active lo hi t).card ≤ k) :
    ∃ place : J → Fin k, ∀ i j, i ≠ j → place i = place j →
      hi i ≤ lo j ∨ hi j ≤ lo i := by
  classical
  by_cases hk : 0 < k
  · have step : ∀ T : Finset J, ∃ f : J → Fin k,
        ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f i = f j → hi i ≤ lo j ∨ hi j ≤ lo i := by
      intro T
      induction T using Finset.strongInductionOn
      rename_i T ih
      by_cases hT : T.Nonempty
      · obtain ⟨i, hiT, hmax⟩ := T.exists_max_image lo hT
        let U := T.erase i
        obtain ⟨f, hf⟩ := ih U (erase_ssubset hiT)
        let A := U.filter fun j => lo i < hi j
        have hnot : i ∉ A := by simp [A, U]
        have hsub : insert i A ⊆ active lo hi (lo i) := by
          intro j hj
          rw [mem_insert] at hj
          rcases hj with rfl | hj
          · exact mem_filter.mpr ⟨mem_univ _, le_rfl, hstrict _⟩
          · obtain ⟨hjU, hjhi⟩ := mem_filter.mp hj
            exact mem_filter.mpr ⟨mem_univ _, hmax j (mem_of_mem_erase hjU), hjhi⟩
        have hc := (card_le_card hsub).trans (hbound (lo i))
        rw [card_insert_of_notMem hnot] at hc
        have himage : (A.image f).card < k := by
          have := card_image_le (s := A) (f := f)
          omega
        have hbex : ∃ b : Fin k, b ∉ A.image f := by
          by_contra! hn
          have hcon := card_le_card (fun x (_ : x ∈ (univ : Finset (Fin k))) => hn x)
          rw [card_univ, Fintype.card_fin] at hcon
          omega
        obtain ⟨b, hb⟩ := hbex
        refine ⟨update f i b, ?_⟩
        intro x hx y hy hxy hsame
        by_cases hxi : x = i
        · subst x
          have hyU : y ∈ U := mem_erase.mpr ⟨Ne.symm hxy, hy⟩
          have hyb : f y = b := by simpa [update_of_ne (Ne.symm hxy)] using hsame.symm
          right
          by_contra! hlt
          exact hb (mem_image.mpr ⟨y, mem_filter.mpr ⟨hyU, hlt⟩, hyb⟩)
        · by_cases hyi : y = i
          · subst y
            have hxU : x ∈ U := mem_erase.mpr ⟨hxi, hx⟩
            have hxb : f x = b := by simpa [update_of_ne hxi] using hsame
            left
            by_contra! hlt
            exact hb (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxU, hlt⟩, hxb⟩)
          · exact hf x (mem_erase.mpr ⟨hxi, hx⟩) y (mem_erase.mpr ⟨hyi, hy⟩)
              hxy (by simpa [update_of_ne hxi, update_of_ne hyi] using hsame)
      · have hEmpty : T = ∅ := not_nonempty_iff_eq_empty.mp hT
        refine ⟨fun _ => ⟨0, hk⟩, ?_⟩
        simp [hEmpty]
    obtain ⟨f, hf⟩ := step univ
    exact ⟨f, fun i j => hf i (mem_univ _) j (mem_univ _)⟩
  · have noItems : ∀ i : J, False := by
      intro i
      have hiA : i ∈ active lo hi (lo i) :=
        mem_filter.mpr ⟨mem_univ _, le_rfl, hstrict i⟩
      have hp := card_pos.mpr ⟨i, hiA⟩
      have hc := hbound (lo i)
      omega
    exact ⟨fun i => (noItems i).elim, fun i => (noItems i).elim⟩

private theorem sum_lengths {J : Type*} (lo hi : J → ℚ)
    (hstrict : ∀ i, lo i < hi i) (T : Finset J) (l r : ℚ) (hlr : l ≤ r)
    (hl : ∀ i ∈ T, l ≤ lo i) (hr : ∀ i ∈ T, hi i ≤ r)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) :
    ∑ i ∈ T, (hi i - lo i) ≤ r - l := by
  classical
  induction T using Finset.strongInductionOn generalizing r
  rename_i T ih
  by_cases hT : T.Nonempty
  · obtain ⟨i, hiT, hmax⟩ := T.exists_max_image lo hT
    let U := T.erase i
    have hcont : ∀ j ∈ U, hi j ≤ lo i := by
      intro j hj
      obtain ⟨hne, hjT⟩ := mem_erase.mp hj
      rcases hsep j hjT i hiT hne with h | h
      · exact h
      · exact (not_lt_of_ge (h.trans (hmax j hjT)) (hstrict i)).elim
    have hsum := ih U (erase_ssubset hiT) (lo i) (hl i hiT)
      (fun j hj => hl j (mem_of_mem_erase hj)) hcont
      (fun j hj q hq => hsep j (mem_of_mem_erase hj) q (mem_of_mem_erase hq))
    have hsplit := sum_erase_add T (fun j => hi j - lo j) hiT
    linarith [hr i hiT]
  · have hEmpty : T = ∅ := not_nonempty_iff_eq_empty.mp hT
    simp [hEmpty, sub_nonneg.mpr hlr]

private theorem crossings {S J : Type*} [Fintype S] [Fintype J]
    (h : S → ℚ) (source target : J → S)
    (hs : Injective source) (ht : Injective target)
    (hf : ∀ j, h (source j) ≤ h (target j)) (t : ℚ) :
    (active (h ∘ source) (h ∘ target) t).card ≤ Fintype.card S - Fintype.card J := by
  classical
  let before : Finset S := univ.filter fun x => h x ≤ t
  let outgoing : Finset J := univ.filter fun j => h (source j) ≤ t
  let incoming : Finset J := univ.filter fun j => h (target j) ≤ t
  have hio : incoming ⊆ outgoing := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (hf j).trans (mem_filter.mp hj).2⟩
  have hsource : outgoing.image source ⊆ before := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
  have htarget : incoming.image target ⊆ before := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
  have hmiss : before \ incoming.image target ⊆ univ \ univ.image target := by
    intro x hx
    obtain ⟨hb, hn⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hit
    obtain ⟨j, _, rfl⟩ := mem_image.mp hit
    exact hn (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩)
  have ha : active (h ∘ source) (h ∘ target) t = outgoing \ incoming := by
    ext j
    simp [active, outgoing, incoming]
  have hso := card_le_card hsource
  rw [card_image_of_injective _ hs] at hso
  have hbi := card_sdiff_of_subset htarget
  rw [card_image_of_injective _ ht] at hbi
  have hmi := card_le_card hmiss
  rw [card_sdiff_of_subset (subset_univ _), card_univ,
    card_image_of_injective _ ht, card_univ] at hmi
  have hic := card_le_card htarget
  rw [card_image_of_injective _ ht] at hic
  rw [ha, card_sdiff_of_subset hio]
  omega

/-- Positive jobs carried by a partial permutation with monotonically rising state heights
    fit in as many unit bins as there are missing arcs. Zero-size jobs can be carried as arcs
    and do not require an output bin. -/
theorem pack_positive {S J : Type*} [Fintype S] [Fintype J]
    (h : S → ℚ) (source target : J → S) (s : J → ℚ)
    (hs : Injective source) (ht : Injective target)
    (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1)
    (hn : ∀ j, 0 ≤ s j) (hstep : ∀ j, h (source j) + s j ≤ h (target j))
    (k : ℕ) (hk : Fintype.card S - Fintype.card J ≤ k) :
    ∃ place : {j : J // 0 < s j} → Fin k,
      ∀ b, ∑ j ∈ univ.filter (fun j => place j = b), s j.val ≤ 1 := by
  classical
  let P := {j : J // 0 < s j}
  let lo : P → ℚ := fun j => h (source j.val)
  let hi : P → ℚ := fun j => lo j + s j.val
  have hstrict : ∀ i, lo i < hi i := fun i => lt_add_of_pos_right _ i.property
  have hbound : ∀ t, (active lo hi t).card ≤ k := by
    intro t
    have hinc : (active lo hi t).image (Subtype.val : P → J) ⊆
        active (h ∘ source) (h ∘ target) t := by
      intro j hj
      obtain ⟨i, hiA, rfl⟩ := mem_image.mp hj
      obtain ⟨_, hl, hr⟩ := mem_filter.mp hiA
      exact mem_filter.mpr ⟨mem_univ _, hl, hr.trans_le (hstep _)⟩
    have hcard := card_le_card hinc
    rw [card_image_of_injective _ Subtype.val_injective] at hcard
    exact hcard.trans ((crossings h source target hs ht
      (fun i => by have step := hstep i; have nn := hn i; linarith) t).trans hk)
  obtain ⟨place, hplace⟩ := assign_intervals lo hi hstrict k hbound
  refine ⟨place, ?_⟩
  intro b
  let T : Finset P := univ.filter fun j => place j = b
  have hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i := by
    intro i hiT j hjT hij
    exact hplace i j hij ((mem_filter.mp hiT).2.trans (mem_filter.mp hjT).2.symm)
  have hload := sum_lengths lo hi hstrict T 0 1 (by norm_num)
    (fun j _ => h0 _) (fun j _ => (hstep _).trans (h1 _)) hsep
  simpa [T, hi] using hload


end PathDecode
