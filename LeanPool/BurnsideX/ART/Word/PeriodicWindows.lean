/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment
public import LeanPool.BurnsideX.ART.Word.Powers

/-! # Short factors in a repeated middle and its two end windows -/

@[expose] public section

namespace ART

/-- A phased factor no longer than two periods fits inside three original
copies. The first partial copy accounts for its starting phase. -/
theorem infix_three_copies_of_length_le_two {α : Type*}
    (a u : List α) (N : ℕ) (hu : u <:+: (List.replicate N a).flatten)
    (hlen : u.length ≤ 2 * a.length) : u <:+: (List.replicate 3 a).flatten := by
  obtain ⟨P, Q, hcut, hpre⟩ := exists_cyclic_cut_of_replicate_infix a u N hu
  have htwo : (List.replicate 2 (Q ++ P)).flatten <+:
      (List.replicate (N + 3) (Q ++ P)).flatten := flatten_replicate_prefix _ (by omega)
  have huTwo : u <+: (List.replicate 2 (Q ++ P)).flatten := by
    apply List.prefix_of_prefix_length_le
      (hpre.trans (flatten_replicate_prefix _ (show N + 1 ≤ N + 3 by omega))) htwo
    simpa only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, hcut, List.length_append, Nat.add_comm] using hlen
  obtain ⟨V, hV⟩ := huTwo
  refine ⟨P, V ++ Q, ?_⟩
  calc
    P ++ u ++ (V ++ Q) = P ++ (u ++ V) ++ Q := by simp only [List.append_assoc]
    _ = P ++ (List.replicate 2 (Q ++ P)).flatten ++ Q := by rw [hV]
    _ = _ := by
      simp only [hcut, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.append_assoc]

/-- If a trace contains no two whole copies of the middle period, and its
interior occurrences are shorter than two periods, it lies in one of the
two end windows or in three interior copies. No occurrence is replaced by
another trace in this positional deduction. -/
theorem infix_two_end_windows_or_three_copies {α : Type*}
    (L a R u : List α) (N : ℕ) (hN : 2 ≤ N)
    (hu : u <:+: L ++ (List.replicate N a).flatten ++ R)
    (hno : ¬(List.replicate 2 a).flatten <:+: u)
    (hshort : u <:+: (List.replicate N a).flatten → u.length < 2 * a.length) :
    u <:+: L ++ (List.replicate 2 a).flatten ∨
      u <:+: (List.replicate 2 a).flatten ++ R ∨
      u <:+: (List.replicate 3 a).flatten := by
  obtain ⟨P, S, hwhole⟩ := hu
  let W := L ++ (List.replicate N a).flatten ++ R
  have hocc : W = P ++ u ++ S := hwhole.symm
  have hleft : W = (L ++ (List.replicate 2 a).flatten) ++
      ((List.replicate (N - 2) a).flatten ++ R) := by
    dsimp only [W]
    conv_lhs => rw [show N = 2 + (N - 2) by omega, List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  have hright : W = (L ++ (List.replicate (N - 2) a).flatten) ++
      ((List.replicate 2 a).flatten ++ R) := by
    dsimp only [W]
    conv_lhs => rw [show N = (N - 2) + 2 by omega, List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  have hlen2 : (List.replicate 2 a).flatten.length = 2 * a.length := by
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id]
  have hlenRest : (List.replicate (N - 2) a).flatten.length = (N - 2) * a.length := by
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id]
  have hlenN : (List.replicate N a).flatten.length = N * a.length := by
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id]
  have hsum : N * a.length = (N - 2) * a.length + 2 * a.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hN]
  by_cases hstart : P.length ≤ L.length
  · by_cases hend : P.length + u.length ≤ L.length + 2 * a.length
    · apply Or.inl
      apply isInfix_of_literal_interval_containment W P u S []
        (L ++ (List.replicate 2 a).flatten) ((List.replicate (N - 2) a).flatten ++ R)
        hocc (by simpa only [List.nil_append] using hleft)
      · simp only [List.length_nil]; omega
      · simp only [List.length_nil, List.length_append, hlen2]; omega
    · exact False.elim (hno (isInfix_of_literal_interval_containment W L
        (List.replicate 2 a).flatten ((List.replicate (N - 2) a).flatten ++ R)
        P u S (by simpa only [List.append_assoc] using hleft) hocc hstart
          (by rw [hlen2]; omega)))
  · by_cases hend : L.length + N * a.length ≤ P.length + u.length
    · by_cases hafter : L.length + (N - 2) * a.length ≤ P.length
      · apply Or.inr
        apply Or.inl
        apply isInfix_of_literal_interval_containment W P u S
          (L ++ (List.replicate (N - 2) a).flatten)
          ((List.replicate 2 a).flatten ++ R) [] hocc
            (by simpa only [List.append_nil] using hright)
        · simp only [List.length_append, hlenRest]; exact hafter
        · have hlen := congrArg List.length hocc
          have hlen' := congrArg List.length hright
          simp only [List.length_append] at hlen hlen'
          simp only [List.length_append]
          omega
      · exact False.elim (hno (isInfix_of_literal_interval_containment W
          (L ++ (List.replicate (N - 2) a).flatten) (List.replicate 2 a).flatten R
          P u S (by simpa only [List.append_assoc] using hright) hocc
            (by simp only [List.length_append, hlenRest]; omega)
            (by simp only [List.length_append, hlenRest, hlen2]; omega)))
    · have hmiddle : u <:+: (List.replicate N a).flatten :=
        isInfix_of_literal_interval_containment W P u S L (List.replicate N a).flatten R
          hocc rfl (by omega) (by rw [hlenN]; omega)
      exact Or.inr (Or.inr (infix_three_copies_of_length_le_two a u N hmiddle
        (hshort hmiddle).le))

end ART
