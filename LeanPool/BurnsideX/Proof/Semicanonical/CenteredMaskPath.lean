/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Logic.Relation

/-!
A literal center-out path from the empty mask to a fixed target mask.
The visit order is e,e-1,...,0,e+1,...,N-1.  Every visited set is an
interval containing e.  Consequently a pending target label never has
both a visited predecessor and a visited successor.
-/

@[expose] public section

namespace BurnsideX.Proof.CenteredMaskPath

/-- The visit number obtained by reversing the prefix ending at the distinguished label. -/
def visitRank {N : ℕ} (e k : Fin N) : ℕ :=
  if k.val ≤ e.val then e.val - k.val else k.val

theorem visitRank_lt {N : ℕ} (e k : Fin N) : visitRank e k < N := by
  unfold visitRank
  split
  · exact (Nat.sub_le e.val k.val).trans_lt e.isLt
  · exact k.isLt

/-- The prefix reversal as a permutation of the finite label type. -/
def visit {N : ℕ} (e k : Fin N) : Fin N :=
  ⟨visitRank e k, visitRank_lt e k⟩

theorem visit_involutive {N : ℕ} (e k : Fin N) : visit e (visit e k) = k := by
  apply Fin.ext
  change visitRank e (visit e k) = k.val
  by_cases hk : k.val ≤ e.val
  · have hrank : visitRank e k = e.val - k.val := ite_eq_left hk
    have hle : (visit e k).val ≤ e.val := by
      change visitRank e k ≤ e.val
      rw [hrank]
      exact Nat.sub_le e.val k.val
    change (if (visit e k).val ≤ e.val then e.val - (visit e k).val
      else (visit e k).val) = k.val
    rw [ite_eq_left hle]
    change e.val - visitRank e k = k.val
    rw [hrank, Nat.sub_sub_self hk]
  · have hrank : visitRank e k = k.val := ite_eq_right hk
    have hnot : ¬(visit e k).val ≤ e.val := by
      change ¬visitRank e k ≤ e.val
      rw [hrank]
      exact hk
    change (if (visit e k).val ≤ e.val then e.val - (visit e k).val
      else (visit e k).val) = k.val
    rw [ite_eq_right hnot]
    exact hrank

theorem visit_injective {N : ℕ} (e : Fin N) : Function.Injective (visit e) := by
  intro a b hab
  have h := congrArg (visit e) hab
  rw [visit_involutive, visit_involutive] at h
  exact h

theorem visitRank_injective {N : ℕ} (e : Fin N) : Function.Injective (visitRank e) := by
  intro a b hab
  exact visit_injective e (Fin.ext hab)

theorem visitRank_visit {N : ℕ} (e k : Fin N) : visitRank e (visit e k) = k.val :=
  congrArg Fin.val (visit_involutive e k)

theorem visitRank_self {N : ℕ} (e : Fin N) : visitRank e e = 0 := by
  change (if e.val ≤ e.val then e.val - e.val else e.val) = 0
  rw [ite_eq_left (Nat.le_refl e.val), Nat.sub_self]

/-- The target labels visited before the specified cut in centered order. -/
def mask {N : ℕ} (e : Fin N) (T : Finset (Fin N)) (cut : ℕ) : Finset (Fin N) :=
  T.filter (fun k => visitRank e k < cut)

theorem mem_mask {N : ℕ} (e : Fin N) (T : Finset (Fin N)) (cut : ℕ) (k : Fin N) :
    k ∈ mask e T cut ↔ k ∈ T ∧ visitRank e k < cut :=
  Finset.mem_filter

theorem mask_subset {N : ℕ} (e : Fin N) (T : Finset (Fin N)) (cut : ℕ) :
    mask e T cut ⊆ T := by
  intro k hk
  exact (mem_mask e T cut k).mp hk |>.1

theorem mask_zero {N : ℕ} (e : Fin N) (T : Finset (Fin N)) : mask e T 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  exact Nat.not_lt_zero _ ((mem_mask e T 0 k).mp hk).2

theorem mask_end {N : ℕ} (e : Fin N) (T : Finset (Fin N)) : mask e T N = T := by
  apply Finset.Subset.antisymm (mask_subset e T N)
  intro k hk
  exact (mem_mask e T N k).mpr ⟨hk, visitRank_lt e k⟩

theorem seed_mem {N : ℕ} (e : Fin N) (T : Finset (Fin N)) {cut : ℕ}
    (hcut : 0 < cut) (he : e ∈ T) : e ∈ mask e T cut := by
  apply (mem_mask e T cut e).mpr
  refine ⟨he, ?_⟩
  rw [visitRank_self]
  exact hcut

theorem pending_ne_seed {N : ℕ} (e : Fin N) (T : Finset (Fin N)) {cut : ℕ}
    (hcut : 0 < cut) {k : Fin N} (hk : k ∈ T) (hPending : k ∉ mask e T cut) : k ≠ e := by
  intro hke
  exact hPending (hke ▸ seed_mem e T hcut (hke ▸ hk))

theorem visitRank_between {N : ℕ} (e a k b : Fin N) {cut : ℕ}
    (hak : a < k) (hkb : k < b)
    (ha : visitRank e a < cut) (hb : visitRank e b < cut) : visitRank e k < cut := by
  by_cases hk : k.val ≤ e.val
  · have haLe : a.val ≤ e.val := (Nat.le_of_lt hak).trans hk
    have hA : visitRank e a = e.val - a.val := ite_eq_left haLe
    have hK : visitRank e k = e.val - k.val := ite_eq_left hk
    rw [hA] at ha
    rw [hK]
    exact (Nat.sub_le_sub_left (Nat.le_of_lt hak) e.val).trans_lt ha
  · have heK : e.val < k.val := Nat.lt_of_not_ge hk
    have hbNot : ¬b.val ≤ e.val := Nat.not_le_of_gt (heK.trans hkb)
    have hB : visitRank e b = b.val := ite_eq_right hbNot
    have hK : visitRank e k = k.val := ite_eq_right hk
    rw [hB] at hb
    rw [hK]
    exact Nat.lt_trans hkb hb

theorem pending_not_between {N : ℕ} (e : Fin N) (T : Finset (Fin N)) (cut : ℕ)
    {a k b : Fin N} (hk : k ∈ T) (hPending : k ∉ mask e T cut)
    (hak : a < k) (hkb : k < b) : ¬(a ∈ mask e T cut ∧ b ∈ mask e T cut) := by
  rintro ⟨ha, hb⟩
  apply hPending
  exact (mem_mask e T cut k).mpr ⟨hk, visitRank_between e a k b hak hkb
    ((mem_mask e T cut a).mp ha).2 ((mem_mask e T cut b).mp hb).2⟩

/-- A pending target label has an unchanged side: either no predecessor
or no successor is present in the current mask. This directly supplies
the one-neighbor row estimate without a cardinality conversion. -/
theorem pending_one_side_empty {N : ℕ} (e : Fin N) (T : Finset (Fin N)) (cut : ℕ)
    {k : Fin N} (hk : k ∈ T) (hPending : k ∉ mask e T cut) :
    (∀ a : Fin N, a ⋖ k → a ∉ mask e T cut) ∨
      (∀ b : Fin N, k ⋖ b → b ∉ mask e T cut) := by
  classical
  by_cases hLeft : ∃ a : Fin N, a ⋖ k ∧ a ∈ mask e T cut
  · obtain ⟨a, hak, ha⟩ := hLeft
    right
    intro b hkb hb
    exact pending_not_between e T cut hk hPending hak.lt hkb.lt ⟨ha, hb⟩
  · left
    intro a hak ha
    exact hLeft ⟨a, hak, ha⟩

private theorem lt_succ_iff_lt_of_ne {a b : ℕ} (hne : a ≠ b) : a < b + 1 ↔ a < b := by
  constructor
  · intro h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
    · exact hlt
    · exact False.elim (hne heq)
  · exact Nat.lt_succ_of_lt

theorem mask_step {N : ℕ} (e : Fin N) (T : Finset (Fin N))
    (cut : ℕ) (hcut : cut < N) :
    let k := visit e ⟨cut, hcut⟩
    k ∉ mask e T cut ∧
      mask e T (cut + 1) = if k ∈ T then insert k (mask e T cut) else mask e T cut := by
  let k := visit e ⟨cut, hcut⟩
  have hRank : visitRank e k = cut := visitRank_visit e ⟨cut, hcut⟩
  have hNot : k ∉ mask e T cut := by
    intro hk
    have h := ((mem_mask e T cut k).mp hk).2
    rw [hRank] at h
    exact Nat.lt_irrefl cut h
  refine ⟨hNot, ?_⟩
  apply Finset.ext
  intro j
  by_cases hj : j = k
  · subst j
    rw [mem_mask, hRank]
    by_cases hkT : k ∈ T
    · rw [ite_eq_left hkT]
      exact iff_of_true ⟨hkT, Nat.lt_succ_self cut⟩ (Finset.mem_insert_self k _)
    · rw [ite_eq_right hkT]
      exact iff_of_false (fun h => hkT h.1) hNot
  · have hRankNe : visitRank e j ≠ cut := by
      intro hEq
      exact hj (visitRank_injective e (hEq.trans hRank.symm))
    have hSame : j ∈ mask e T (cut + 1) ↔ j ∈ mask e T cut := by
      rw [mem_mask, mem_mask, lt_succ_iff_lt_of_ne hRankNe]
    by_cases hkT : k ∈ T
    · rw [ite_eq_left hkT, Finset.mem_insert]
      exact hSame.trans (or_iff_right hj).symm
    · rw [ite_eq_right hkT]
      exact hSame

theorem exists_centered_mask_interpolation {N : ℕ} (e : Fin N) (T : Finset (Fin N)) :
    ∃ mix : ℕ → Finset (Fin N), mix 0 = ∅ ∧ mix N = T ∧
      (∀ cut, mix cut ⊆ T) ∧
      (∀ cut, 0 < cut → e ∈ T → e ∈ mix cut) ∧
      (∀ cut, ∀ k ∈ T, k ∉ mix cut →
        (∀ a : Fin N, a ⋖ k → a ∉ mix cut) ∨
          (∀ b : Fin N, k ⋖ b → b ∉ mix cut)) ∧
      (∀ cut, cut < N → ∃ k : Fin N, k ∉ mix cut ∧
        mix (cut + 1) = if k ∈ T then insert k (mix cut) else mix cut) := by
  refine ⟨mask e T, mask_zero e T, mask_end e T, mask_subset e T, ?_, ?_, ?_⟩
  · intro cut hcut he
    exact seed_mem e T hcut he
  · intro cut k hk hPending
    exact pending_one_side_empty e T cut hk hPending
  · intro cut hcut
    exact ⟨visit e ⟨cut, hcut⟩, mask_step e T cut hcut⟩

/-- Consumer form: each actual edge is unchanged or inserts a target
label, and every pending row after the initial stage is nonexceptional
with one unchanged neighbor side. -/
theorem exists_centered_insertion_path {N : ℕ} (e : Fin N) (T : Finset (Fin N)) :
    ∃ mix : ℕ → Finset (Fin N), mix 0 = ∅ ∧ mix N = T ∧
      (∀ cut, mix cut ⊆ T) ∧
      (∀ cut, 0 < cut → ∀ k ∈ T, k ∉ mix cut → k ≠ e ∧
        ((∀ a : Fin N, a ⋖ k → a ∉ mix cut) ∨
          (∀ b : Fin N, k ⋖ b → b ∉ mix cut))) ∧
      (∀ cut, cut < N → mix (cut + 1) = mix cut ∨
        ∃ k ∈ T, k ∉ mix cut ∧ mix (cut + 1) = insert k (mix cut)) := by
  obtain ⟨mix, hZero, hEnd, hSubset, hSeed, hSide, hStep⟩ :=
    exists_centered_mask_interpolation e T
  refine ⟨mix, hZero, hEnd, hSubset, ?_, ?_⟩
  · intro cut hcut k hk hPending
    refine ⟨?_, hSide cut k hk hPending⟩
    intro hke
    subst k
    exact hPending (hSeed cut hcut hk)
  · intro cut hcut
    obtain ⟨k, hk, hNext⟩ := hStep cut hcut
    by_cases hkT : k ∈ T
    · rw [ite_eq_left hkT] at hNext
      exact Or.inr ⟨k, hkT, hk, hNext⟩
    · rw [ite_eq_right hkT] at hNext
      exact Or.inl hNext


end BurnsideX.Proof.CenteredMaskPath
