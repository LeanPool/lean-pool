/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxCore

/-! # Edge counts and alternating lists -/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {α : Type}

theorem edge_comm (a b : Fin n) : edge a b = edge b a := by
  by_cases h : a = b
  · subst b; rfl
  · have hn : a.val ≠ b.val := fun he => h (Fin.ext he)
    unfold edge
    split <;> split <;> first | rfl | omega

theorem edge_eq_iff {a b d e : Fin n} :
    edge a b = edge d e ↔ (a = d ∧ b = e) ∨ (a = e ∧ b = d) := by
  constructor
  · unfold edge
    split <;> split <;> simp only [Prod.mk.injEq] <;> grind
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact edge_comm _ _

theorem edge_lt_iff {a b : Fin n} : (edge a b).1.val < (edge a b).2.val ↔ a ≠ b := by
  unfold edge
  split <;> simp only <;> omega

theorem edge_of_lt {e : Edge n} (h : e.1.val < e.2.val) : edge e.1 e.2 = e := by
  simp [edge, Nat.le_of_lt h]

theorem deg_perm {G H : Graph n} (h : G.Perm H) (v : Fin n) : deg G v = deg H v :=
  (h.filter (fun e : Edge n => decide (e.1 = v ∨ e.2 = v))).length_eq

@[simp] theorem deg_append (G H : Graph n) (v : Fin n) :
    deg (G ++ H) v = deg G v + deg H v := by simp [deg]

@[simp] theorem deg_nil (v : Fin n) : deg [] v = 0 := rfl

theorem deg_cons_edge (a b : Fin n) (G : Graph n) (v : Fin n) (hne : a ≠ b) :
    deg (edge a b :: G) v = deg G v + (if a = v then 1 else 0) +
      (if b = v then 1 else 0) := by
  have hi : ((edge a b).1 = v ∨ (edge a b).2 = v) ↔ a = v ∨ b = v := by
    unfold edge
    split
    · rfl
    · exact or_comm
  unfold deg
  rw [List.filter_cons]
  simp only [decide_eq_true_eq, hi]
  by_cases ha : a = v
  · have hb : b ≠ v := fun h => hne (ha.trans h.symm)
    simp [ha, hb]
  · by_cases hb : b = v <;> simp [ha, hb]

@[simp] theorem evens_nil : evens ([] : List α) = [] := rfl
@[simp] theorem odds_nil : odds ([] : List α) = [] := rfl

@[simp] theorem evens_cons (a : α) (x : List α) : evens (a :: x) = a :: odds x := by
  cases x <;> rfl

@[simp] theorem odds_cons (a : α) (x : List α) : odds (a :: x) = evens x := rfl

theorem alt_perm (x : List α) : (evens x ++ odds x).Perm x := by
  induction x with
  | nil => exact List.Perm.refl []
  | cons a x ih =>
    rw [evens_cons, odds_cons, List.cons_append]
    exact List.Perm.cons a (List.perm_append_comm.trans ih)

theorem alt_length (x : List α) : (evens x).length + (odds x).length = x.length := by
  simpa only [List.length_append] using (alt_perm x).length_eq

private theorem alt_append (x y : List α) :
    (x.length % 2 = 0 → evens (x ++ y) = evens x ++ evens y ∧
      odds (x ++ y) = odds x ++ odds y) ∧
    (x.length % 2 = 1 → evens (x ++ y) = evens x ++ odds y ∧
      odds (x ++ y) = odds x ++ evens y) := by
  induction x with
  | nil => simp
  | cons a x ih =>
    constructor <;> intro h <;> rw [List.length_cons] at h
    · obtain ⟨he,ho⟩ := ih.2 (by omega)
      simp only [List.cons_append, evens_cons, odds_cons, he, ho, and_self]
    · obtain ⟨he,ho⟩ := ih.1 (by omega)
      simp only [List.cons_append, evens_cons, odds_cons, he, ho, and_self]

theorem evens_append_even (x y : List α) (h : x.length % 2 = 0) :
    evens (x ++ y) = evens x ++ evens y := ((alt_append x y).1 h).1

theorem odds_append_even (x y : List α) (h : x.length % 2 = 0) :
    odds (x ++ y) = odds x ++ odds y := ((alt_append x y).1 h).2

theorem evens_append_odd (x y : List α) (h : x.length % 2 = 1) :
    evens (x ++ y) = evens x ++ odds y := ((alt_append x y).2 h).1

theorem odds_append_odd (x y : List α) (h : x.length % 2 = 1) :
    odds (x ++ y) = odds x ++ evens y := ((alt_append x y).2 h).2

@[simp] theorem walk_length (a : Fin n) (u : List (Fin n)) (b : Fin n) :
    (walk a u b).length = u.length + 1 := by
  induction u generalizing a with
  | nil => rfl
  | cons x u ih => simp [walk, ih]

theorem walk_split (a : Fin n) (u : List (Fin n)) (b : Fin n) (v : List (Fin n))
    (d : Fin n) : walk a (u ++ b :: v) d = walk a u b ++ walk b v d := by
  induction u generalizing a with
  | nil => rfl
  | cons x u ih => simp [walk, ih]

theorem walk_reverse (a : Fin n) (u : List (Fin n)) (b : Fin n) :
    walk b u.reverse a = (walk a u b).reverse := by
  induction u generalizing a with
  | nil => simp [walk, edge_comm b a]
  | cons x u ih =>
    rw [List.reverse_cons, walk_split, ih, walk, walk, List.reverse_cons, edge_comm x a]

private theorem alt_reverse (x : List α) :
    (x.length % 2 = 0 → evens x.reverse = (odds x).reverse ∧
      odds x.reverse = (evens x).reverse) ∧
    (x.length % 2 = 1 → evens x.reverse = (evens x).reverse ∧
      odds x.reverse = (odds x).reverse) := by
  induction x with
  | nil => simp
  | cons a x ih =>
    constructor <;> intro h <;> rw [List.length_cons] at h <;> rw [List.reverse_cons]
    · have hx : x.length % 2 = 1 := by omega
      have hr : x.reverse.length % 2 = 1 := by simpa using hx
      obtain ⟨he,ho⟩ := ih.2 hx
      rw [evens_append_odd _ _ hr, odds_append_odd _ _ hr, he, ho]
      simp
    · have hx : x.length % 2 = 0 := by omega
      have hr : x.reverse.length % 2 = 0 := by simpa using hx
      obtain ⟨he,ho⟩ := ih.1 hx
      rw [evens_append_even _ _ hr, odds_append_even _ _ hr, he, ho]
      simp

theorem evens_reverse_odd (x : List α) (h : x.length % 2 = 1) :
    evens x.reverse = (evens x).reverse := ((alt_reverse x).2 h).1

theorem odds_reverse_odd (x : List α) (h : x.length % 2 = 1) :
    odds x.reverse = (odds x).reverse := ((alt_reverse x).2 h).2

end DegreeBox
