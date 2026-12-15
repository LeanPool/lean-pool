/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.List.Infix

/-! # Literal first-divergence witnesses -/

@[expose] public section

namespace ART

/-- Distinct first letters after a displayed common prefix bound the length
of every other common prefix. This retains the actual divergence position. -/
theorem common_prefix_length_le_of_first_difference {α : Type*}
    (u v w U V : List α) (x y : α) (hxy : x ≠ y)
    (hu : u = w ++ x :: U) (hv : v = w ++ y :: V)
    (p : List α) (hpu : p <+: u) (hpv : p <+: v) : p.length ≤ w.length := by
  by_contra hlong
  have hx : w ++ [x] <+: p := by
    apply List.prefix_of_prefix_length_le (l₃ := u) _ hpu (by
      simp only [List.length_append, List.length_singleton]
      omega)
    exact ⟨U, by simpa only [List.append_assoc, List.singleton_append] using hu.symm⟩
  have hy : w ++ [y] <+: p := by
    apply List.prefix_of_prefix_length_le (l₃ := v) _ hpv (by
      simp only [List.length_append, List.length_singleton]
      omega)
    exact ⟨V, by simpa only [List.append_assoc, List.singleton_append] using hv.symm⟩
  have hpre : w ++ [x] <+: w ++ [y] :=
    List.prefix_of_prefix_length_le hx hy (by
      simp only [List.length_append, List.length_singleton]
      exact le_rfl)
  have heq : w ++ [x] = w ++ [y] := hpre.eq_of_length (by
    simp only [List.length_append, List.length_singleton])
  exact hxy (List.cons.inj (List.append_cancel_left heq)).1

/-- Two finite words have a common prefix whose length dominates every
common prefix. Only the literal list-prefix API is used. -/
theorem exists_longest_common_prefix {α : Type*} (u v : List α) :
    ∃ w : List α, w <+: u ∧ w <+: v ∧
      ∀ p : List α, p <+: u → p <+: v → p.length ≤ w.length := by
  classical
  induction u generalizing v with
  | nil =>
    refine ⟨[], List.prefix_rfl, List.nil_prefix, ?_⟩
    intro p hp _
    rw [List.prefix_nil.mp hp]
  | cons a u ih =>
    cases v with
    | nil =>
      refine ⟨[], List.nil_prefix, List.prefix_rfl, ?_⟩
      intro p _ hp
      rw [List.prefix_nil.mp hp]
    | cons b v =>
      by_cases hab : a = b
      · subst b
        obtain ⟨w, hwu, hwv, hmax⟩ := ih v
        refine ⟨a :: w, List.cons_prefix_cons.mpr ⟨rfl, hwu⟩,
          List.cons_prefix_cons.mpr ⟨rfl, hwv⟩, ?_⟩
        intro p hpu hpv
        cases p with
        | nil => exact Nat.zero_le _
        | cons c p =>
          have hpu := (List.cons_prefix_cons.mp hpu).2
          have hpv := (List.cons_prefix_cons.mp hpv).2
          exact Nat.succ_le_succ (hmax p hpu hpv)
      · refine ⟨[], List.nil_prefix, List.nil_prefix, ?_⟩
        intro p hpu hpv
        cases p with
        | nil => exact le_rfl
        | cons c p =>
          have hca := (List.cons_prefix_cons.mp hpu).1
          have hcb := (List.cons_prefix_cons.mp hpv).1
          exact False.elim (hab (hca.symm.trans hcb))

/-- Remove a common prefix until one remainder is empty or their first
letters differ. This chooses proof witnesses, not a paper normalization. -/
theorem exists_common_prefix_remainders {α : Type*} (u v : List α) :
    ∃ w x y : List α, u = w ++ x ∧ v = w ++ y ∧
      (x = [] ∨ y = [] ∨ ∃ a b : α, ∃ X Y : List α,
        a ≠ b ∧ x = a :: X ∧ y = b :: Y) := by
  classical
  induction u generalizing v with
  | nil => exact ⟨[], [], v, rfl, rfl, Or.inl rfl⟩
  | cons a u ih =>
    cases v with
    | nil => exact ⟨[], a :: u, [], rfl, rfl, Or.inr (Or.inl rfl)⟩
    | cons b v =>
      by_cases hab : a = b
      · subst b
        obtain ⟨w, x, y, hu, hv, htail⟩ := ih v
        exact ⟨a :: w, x, y, by rw [hu]; rfl, by rw [hv]; rfl, htail⟩
      · exact ⟨[], a :: u, b :: v, rfl, rfl,
          Or.inr (Or.inr ⟨a, b, u, v, hab, rfl, rfl⟩)⟩

end ART
