/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Reduced words of a free group

General facts about the words `List (α × Bool)` of Mathlib's free group, used for Theorem 1:

* `red_nil_iff`: a word reduces to the empty word iff its value is `1`;
* `toWord_mul_eq`: the reduced form of a product `x * y` is `P ++ Q`, where only a suffix `C` of
  the reduced form of `x` and the inverse prefix `C⁻¹` of that of `y` cancel;
* `not_mem_both`: a reduced word over one generator is a power, so it cannot hold both `(a, true)`
  and `(a, false)`.
-/

@[expose] public section

namespace DolevYao1983

open FreeGroup

variable {α : Type*}

theorem mem_invRev {L : List (α × Bool)} {p : α × Bool} : p ∈ invRev L ↔ (p.1, !p.2) ∈ L := by
  obtain ⟨a, b⟩ := p
  simp only [invRev, List.mem_reverse, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨a', b', h, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simpa using h
  · intro h
    exact ⟨a, !b, h, by simp⟩

theorem red_nil_iff {L : List (α × Bool)} : Red L [] ↔ mk L = 1 := by
  rw [one_eq_mk, Red.exact]
  constructor
  · exact fun h => ⟨[], h, Red.refl⟩
  · rintro ⟨c, h1, h2⟩
    rwa [Red.nil_iff.1 h2] at h1

/-- The normal form of a product of two reduced words: only a suffix `C` of the first and the
inverse prefix of the second cancel. -/
theorem exists_junction (s t : List (α × Bool)) (hs : IsReduced s) (ht : IsReduced t) :
    ∃ P C Q : List (α × Bool), s = P ++ C ∧ t = invRev C ++ Q ∧ IsReduced (P ++ Q) := by
  induction s using List.reverseRecOn generalizing t with
  | nil => exact ⟨[], [], t, by simp, by simp, by simpa using ht⟩
  | append_singleton l b ih =>
    match t, ht with
    | [], _ => exact ⟨l ++ [b], [], [], by simp, by simp, by simpa using hs⟩
    | c :: m, ht =>
      by_cases hc : b.1 = c.1 → b.2 = c.2
      · exact ⟨l ++ [b], [], c :: m, by simp, by simp,
          List.IsChain.append hs ht (by simpa using hc)⟩
      · obtain ⟨P, C, Q, h1, h2, h3⟩ := ih m (hs.infix (List.prefix_append l [b]).isInfix)
          (ht.infix (List.suffix_cons c m).isInfix)
        have hc' : c = (b.1, !b.2) := by
          push Not at hc
          obtain ⟨e1, e2⟩ := hc
          ext
          · exact e1.symm
          · revert e2; cases b.2 <;> cases c.2 <;> simp
        exact ⟨P, C ++ [b], Q, by simp [h1], by simp [h2, hc', invRev], h3⟩

theorem toWord_mul_eq [DecidableEq α] (x y : FreeGroup α) :
    ∃ P C Q : List (α × Bool),
      x.toWord = P ++ C ∧ y.toWord = invRev C ++ Q ∧ (x * y).toWord = P ++ Q := by
  obtain ⟨P, C, Q, h1, h2, h3⟩ := exists_junction _ _ (isReduced_toWord (x := x))
    (isReduced_toWord (x := y))
  refine ⟨P, C, Q, h1, h2, ?_⟩
  rw [toWord_mul, h1, h2, ← h3.reduce_eq]
  apply reduce.sound
  simp only [← mul_mk, ← inv_mk]
  rw [mul_assoc, mul_inv_cancel_left]

/-- A reduced word whose letters all belong to the generator `a` holds `(a, false)` or
`(a, true)`, not both. -/
theorem not_mem_both {a : α} {s : List (α × Bool)} (hs : IsReduced s) (ha : ∀ p ∈ s, p.1 = a)
    (h1 : (a, false) ∈ s) (h2 : (a, true) ∈ s) : False := by
  induction s with
  | nil => simp at h1
  | cons p s ih =>
    cases s with
    | nil =>
      simp only [List.mem_singleton] at h1 h2
      exact absurd (h1.trans h2.symm) (by simp)
    | cons q r =>
      have hpq : p = q := by
        have hp := ha p (by simp)
        have hq := ha q (by simp)
        exact Prod.ext (hp.trans hq.symm) ((isReduced_cons_cons.1 hs).1 (hp.trans hq.symm))
      subst hpq
      exact ih (isReduced_cons_cons.1 hs).2 (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (by simpa using h1) (by simpa using h2)

end DolevYao1983
