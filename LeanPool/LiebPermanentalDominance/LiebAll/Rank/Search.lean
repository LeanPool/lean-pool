/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.CubicVisit

/-! # Correctness of the full-strip search at degrees one and three -/

public section
namespace LiebAll.Rank
open Finset

/-- Lower bounds on the last three values of q minus content, read backwards. -/
@[expose] def Tips (hi m a b : ℕ) (T : Finset ℕ) : Prop :=
  (∀ x ∈ T, m+x ≤ hi+1) ∧
  (∀ x ∈ T, ∀ y ∈ T, y < x → a+y ≤ hi+1) ∧
  (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, z < y → y < x → b+z ≤ hi+1)

theorem Tips.push {hi m a b x : ℕ} {T : Finset ℕ}
    (h : Tips hi m a b T) (hx : x ≤ hi) (ht : ∀ t ∈ T, t < x) :
    Tips hi (hi+1-x) m a (insert x T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have h' : s ≤ x := (mem_insert.mp hs).elim (fun he => le_of_eq he) (fun h => (ht _ h).le)
    omega
  · intro s hs t ht' hts
    have h' : s ≤ x := (mem_insert.mp hs).elim (fun he => le_of_eq he) (fun h => (ht _ h).le)
    exact h.1 _ ((mem_insert.mp ht').resolve_left (by omega))
  · intro s hs t ht' z hz hzt hts
    have h' : s ≤ x := (mem_insert.mp hs).elim (fun he => le_of_eq he) (fun h => (ht _ h).le)
    exact h.2.1 t ((mem_insert.mp ht').resolve_left (by omega)) z
      ((mem_insert.mp hz).resolve_left (by omega)) hzt

/-- The product for the unadjusted side of the full-strip inequality. -/
@[expose] def raw (q r : ℕ) (Z : Finset ℕ) : ℕ :=
  down q q * ∏ x ∈ Z, (r+q+x)

/-- The product for the lower side of the full-strip inequality. -/
@[expose] def low (q r : ℕ) (Z : Finset ℕ) : ℕ :=
  up r q * ∏ x ∈ Z, x

/-- The numerator factors of the correction product. -/
@[expose] def num (Z : Finset ℕ) := ∏ x ∈ Z, (x+1)

/-- The reflected denominator factors of the correction product. -/
@[expose] def den (q : ℕ) (Z : Finset ℕ) := ∏ x ∈ Z, (2*q-2+1-x)

/-- The search returns either the original comparison or explicit bounds for both gains. -/
theorem search_sound {q r D u v n lo m a b : ℕ} {j : Jet} {T S : Finset ℕ}
    (ha : 0 < r + q) (hs : S.card = n) (hb : ∀ x ∈ S, lo ≤ x ∧ x ≤ 2 * q - 2)
    (ht : ∀ x ∈ T, x < lo) (hg : Tips (2 * q - 2) m a b T)
    (hj : j.Models (poly q T))
    (hc : search q r D u v n lo (raw q r T) (low q r T) (num T) (den q T) m a b j = true) :
    let Z := T ∪ S
    let C := up r q * down q q
    low q r Z ≤ raw q r Z ∨
      ∃ m a b : ℕ, ∃ j : Jet, Tips (2*q-2) m a b Z ∧ j.Models (poly q Z) ∧
      2*low q r Z*D*den q Z + 2*C*(j.price q u v).toNat*den q Z ≤
      2*raw q r Z*D*den q Z + C*reward q u v m a b*num Z := by
  dsimp only
  induction n generalizing T S lo m a b j with
  | zero =>
    rw [card_eq_zero.mp hs, union_empty]
    rw [search] at hc
    exact Or.inr ⟨m,a,b,j,hg,hj,of_decide_eq_true hc⟩
  | succ n ih =>
    rw [search] at hc
    dsimp only at hc
    split at hc
    · left
      have hd : Disjoint T S :=
        disjoint_left.mpr fun x hx hy => (ht x hx).not_ge (hb x hy).1
      have h := prune ha hs (fun x hx => (hb x hx).2)
        (A := raw q r T) (B := low q r T) (by assumption)
      simpa only [low, raw, prod_union hd, mul_assoc] using h
    have hne := card_pos.mp (show 0 < S.card by omega)
    let x := S.min' hne
    have hx : x ∈ S := S.min'_mem _
    have hx' := hb x hx
    have hsub : S ⊆ Icc x (2*q-2) := fun y hy => mem_Icc.mpr ⟨S.min'_le y hy, (hb y hy).2⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hc' := List.all_eq_true.mp hc (x-lo) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le hx'.1] at hc'
    have he : (S.erase x).card = n := by have := card_erase_add_one hx; omega
    have hb' : ∀ y ∈ S.erase x, x+1 ≤ y ∧ y ≤ 2*q-2 := by
      intro y hy
      obtain ⟨hne', hy'⟩ := mem_erase.mp hy
      exact ⟨lt_of_le_of_ne (S.min'_le y hy') hne'.symm, (hb y hy').2⟩
    have htx : ∀ t ∈ T, t < x := fun t h => (ht t h).trans_le hx'.1
    have htx' : ∀ t ∈ insert x T, t < x+1 := by
      intro t h
      exact (mem_insert.mp h).elim (fun h => by omega) (fun h => by have := htx t h; omega)
    have hxT : x ∉ T := fun h => (htx x h).false
    have hj' : (j.push (q+x)).Models (poly q (insert x T)) := by
      rw [poly, prod_insert hxT, mul_comm]
      exact hj.push _
    have heq : T ∪ S = insert x T ∪ S.erase x := by
      ext y
      simp only [mem_union, mem_erase, mem_insert]
      by_cases hy : y = x
      · subst y; simp [hx]
      tauto
    rw [heq]
    apply ih he hb' htx' (hg.push hx'.2 htx) hj'
    simpa only [raw, low, den, num, prod_insert hxT, mul_assoc, mul_left_comm, mul_comm] using hc'

end LiebAll.Rank
