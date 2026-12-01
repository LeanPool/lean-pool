/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodicWindows

/-! # Moving a trace together with its actual neighbouring letters -/

@[expose] public section

namespace ART

/-- A nonempty period admits a proper cyclic cut at the beginning of a
factor. A cut at its final endpoint is replaced by the initial endpoint. -/
theorem exists_proper_cyclic_cut_of_replicate_infix {α : Type*}
    (a u : List α) (ha : a ≠ []) (K : ℕ)
    (hu : u <:+: (List.replicate K a).flatten) :
    ∃ P Q : List α, a = P ++ Q ∧ P.length < a.length ∧
      u <+: (List.replicate (K + 1) (Q ++ P)).flatten := by
  obtain ⟨P, Q, hcut, hpre⟩ := exists_cyclic_cut_of_replicate_infix a u K hu
  by_cases hQ : Q = []
  · refine ⟨[], a, (List.nil_append a).symm, List.length_pos_iff.mpr ha, ?_⟩
    have haP : a = P := by simpa only [hQ, List.append_nil] using hcut
    simpa only [hQ, List.nil_append, List.append_nil, ← haP] using hpre
  · refine ⟨P, Q, hcut, ?_, hpre⟩
    have hpos := List.length_pos_iff.mpr hQ
    rw [hcut, List.length_append]
    omega

/-- A short trace, including its actual adjacent letters, can be moved into
the second copy of a thirty-copy window. The letters are preserved literally;
the window origin shifts by one copy only at the wraparound cut. -/
theorem exists_second_copy_relocation {α : Type*}
    (a X Y W u : List α) (c d : α) (ha : a ≠ [])
    (hword : W = X ++ (List.replicate 30 a).flatten ++ Y)
    (hshort : u.length < 2 * a.length)
    (hext : ([c] ++ u ++ [d]) <:+: (List.replicate 30 a).flatten) :
    ∃ X' L R : List α, ∃ N : ℕ,
      15 ≤ N ∧ W = X' ++ (List.replicate N a).flatten ++ Y ∧ W = L ++ u ++ R ∧
      L.getLast? = some c ∧ R.head? = some d ∧
      X'.length + a.length ≤ L.length ∧ L.length < X'.length + 2 * a.length ∧
      L.length + u.length < X'.length + N * a.length := by
  have hapos : 0 < a.length := List.length_pos_iff.mpr ha
  obtain ⟨P, Q, hcut, hPshort, hpre⟩ :=
    exists_proper_cyclic_cut_of_replicate_infix a ([c] ++ u ++ [d]) ha 30 hext
  have hthree : ([c] ++ u ++ [d]) <+: (List.replicate 3 (Q ++ P)).flatten := by
    apply List.prefix_of_prefix_length_le hpre (flatten_replicate_prefix _ (show 3 ≤ 31 by omega))
    simp only [List.length_append, List.length_singleton, List.length_flatten,
      List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
    have hlen : (Q ++ P).length = a.length := by
      simp only [List.length_append, hcut, Nat.add_comm]
    simp only [List.length_append] at hlen
    omega
  obtain ⟨V, hV⟩ := hthree
  have hfour : P ++ ([c] ++ u ++ [d]) ++ (V ++ Q) = (List.replicate 4 a).flatten := by
    calc
      _ = (P ++ (List.replicate 3 (Q ++ P)).flatten) ++ Q := by
        rw [← hV]
        simp only [List.append_assoc]
      _ = (List.replicate 3 (P ++ Q)).flatten ++ (P ++ Q) := by
        rw [append_flatten_replicate_swap]
        simp only [List.append_assoc]
      _ = _ := by
        rw [← hcut]
        conv_rhs => rw [show 4 = 3 + 1 by omega, List.replicate_succ',
          List.flatten_append, List.flatten_singleton]
  let L := X ++ a ++ P ++ [c]
  let R := d :: (V ++ Q ++ (List.replicate 25 a).flatten ++ Y)
  have hthirty : (List.replicate 30 a).flatten =
      a ++ (List.replicate 4 a).flatten ++ (List.replicate 25 a).flatten := by
    rw [show 30 = 5 + 25 by omega, List.replicate_add, List.flatten_append]
    rw [show 5 = 4 + 1 by omega, List.replicate_succ, List.flatten_cons]
  have hnew : W = L ++ u ++ R := by
    rw [hword, hthirty, ← hfour]
    simp only [L, R, List.append_assoc, List.cons_append, List.nil_append]
  have hlast : L.getLast? = some c := by dsimp only [L]; rw [List.getLast?_concat]
  have hhead : R.head? = some d := rfl
  have hLlen : L.length = X.length + a.length + P.length + 1 := by
    simp only [L, List.length_append, List.length_singleton]
  by_cases hwrap : P.length + 1 = a.length
  · refine ⟨X ++ a, L, R, 29, by omega, ?_, hnew, hlast, hhead, ?_, ?_, ?_⟩
    · rw [hword, show 30 = 29 + 1 by omega, List.replicate_succ, List.flatten_cons]
      simp only [List.append_assoc]
    · simp only [List.length_append]; omega
    · simp only [List.length_append]; omega
    · simp only [List.length_append]; omega
  · exact ⟨X, L, R, 30, by omega, hword, hnew, hlast, hhead,
      by omega, by omega, by omega⟩

end ART
