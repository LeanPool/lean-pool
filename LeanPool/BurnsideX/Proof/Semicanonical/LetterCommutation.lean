/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Relators.Basic

/-! # The single-letter commutation branch in the winner tie-break proof

This repairs ART.tex, `different_sides`, line 2188. Normal-closure membership
alone is insufficient. Literal commutation forces a word of a single repeated
letter, and primitivity then forces the full period to have length one.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A word commuting literally with a one-letter word repeats that letter.
This is a list statement and involves no quotient or subgroup membership. -/
theorem eq_replicate_of_append_singleton_commute {α : Type*} (u : List α) (d : α)
    (h : u ++ [d] = [d] ++ u) : u = List.replicate u.length d := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨hcd, htail⟩ := h
    subst c
    have hu : u = List.replicate u.length d := ih htail
    simpa only [List.length_cons, List.replicate_succ] using congrArg (d :: ·) hu

/-- A primitive full period inside a word commuting literally with one
letter has length one. This supplies the contradiction for relator rank ≥2
in the paper's final tie-break branch. -/
theorem IsPrimitive.length_eq_one_of_prefix_commuting_with_letter {m : ℕ}
    {a : FreeGroup (Fin m)} (ha : IsPrimitive a) (u : List (Fin m × Bool)) (d : Fin m × Bool)
    (hperiod : a.toWord <+: u) (hcomm : u ++ [d] = [d] ++ u) : a.toWord.length = 1 := by
  have hu := eq_replicate_of_append_singleton_commute u d hcomm
  have hlen := hperiod.length_le
  have huper : u <+: List.replicate u.length d := ⟨[], by simpa only [List.append_nil] using hu⟩
  have haper : a.toWord <+: List.replicate u.length d := hperiod.trans huper
  have hrep : List.replicate a.toWord.length d <+: List.replicate u.length d := by
    refine ⟨List.replicate (u.length - a.toWord.length) d, ?_⟩
    rw [← List.replicate_add]
    congr 1
    omega
  have haWord : a.toWord = List.replicate a.toWord.length d :=
    (List.prefix_of_prefix_length_le haper hrep (by simp only [List.length_replicate]; exact
        le_rfl)).eq_of_length
      (by simp only [List.length_replicate])
  have hpower : ∀ k : ℕ, (FreeGroup.mk [d]) ^ k = FreeGroup.mk (List.replicate k d) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', ih, FreeGroup.mul_mk, List.replicate_succ]; rfl
  apply ha.exponent_eq_one (z := FreeGroup.mk [d])
  rw [hpower, ← haWord, FreeGroup.mk_toWord]

/-- A full period of a relator of rank at least two cannot occur inside
a word commuting literally with a single letter. The resulting one-letter
root would already have supplied a rank-one relator. -/
theorem not_append_singleton_commute_of_higher_rank_period {m : ℕ} (n r : ℕ)
    (hn : 0 < n) (hr : 2 ≤ r) (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (u : List (Fin m × Bool)) (d : Fin m × Bool) (hperiod : a.toWord <+: u) :
    u ++ [d] ≠ [d] ++ u := by
  intro hcomm
  have hprim := (root_properties_of_pow_mem_relators n r hn (by omega) a ha).1
  have hlen := IsPrimitive.length_eq_one_of_prefix_commuting_with_letter hprim u d hperiod hcomm
  have hnot := relator_not_mem_earlier_of_definition n r hn (by omega) (a ^ n) ha
  apply hnot
  refine Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨(by omega : 1 ≤ r - 1), ?_⟩⟩
  exact (mem_relators_one_iff n (a ^ n)).mpr ⟨a, hlen, rfl⟩

end BurnsideX.Proof
