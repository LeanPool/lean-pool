/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.FineWilf

/-! # Delete a whole-period block at its actual position -/

@[expose] public section

namespace ART

/-- Deleting a block whose length is a multiple of a period gives the same
word as dropping that many letters at the beginning. The actual middle
block need not start at the beginning of an aligned period. -/
theorem delete_periodic_block_eq_drop {α : Type*} (S Q T : List α) (p : ℕ)
    (hperiod : List.HasPeriod (S ++ Q ++ T) p) (hq : p ∣ Q.length) :
    S ++ T = (S ++ Q ++ T).drop Q.length := by
  let w := S ++ Q ++ T
  have hwlen : w.length = S.length + Q.length + T.length := by
    simp only [w, List.length_append]
  have hlen : (w.drop Q.length).length = (S ++ T).length := by
    simp only [List.length_drop, List.length_append]
    omega
  have hshift (i : ℕ) (hi : i < S.length + T.length) : w[i]? = w[Q.length + i]? := by
    have hfirst := hperiod.getElem?_mod p i w (by omega)
    have hsecond := hperiod.getElem?_mod p (Q.length + i) w (by omega)
    have hmod : (Q.length + i) % p = i % p := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hq, Nat.zero_add, Nat.mod_mod]
    rw [hmod] at hsecond
    exact hfirst.symm.trans hsecond
  apply List.ext_getElem?'
  intro i hi
  change i < max (S ++ T).length (w.drop Q.length).length at hi
  rw [hlen, Nat.max_self] at hi
  have hiST : i < S.length + T.length := by simpa only [List.length_append] using hi
  by_cases hfirst : i < S.length
  · calc
      (S ++ T)[i]? = S[i]? := List.getElem?_append_left hfirst
      _ = w[i]? := by
        dsimp only [w]
        rw [List.append_assoc, List.getElem?_append_left hfirst]
      _ = w[Q.length + i]? := hshift i hiST
      _ = (w.drop Q.length)[i]? := by rw [List.getElem?_drop]
  · rw [List.getElem?_append_right (by omega : S.length ≤ i), List.getElem?_drop]
    change T[i - S.length]? = (S ++ Q ++ T)[Q.length + i]?
    rw [List.getElem?_append_right (by simp only [List.length_append]; omega)]
    congr 1
    simp only [List.length_append]
    omega

/-- In a word with an explicitly aligned period, move an internal deletion
of whole copies to the prefix. The same literal remaining word is retained. -/
theorem periodic_prefix_eq_copies_append_delete {α : Type*} (a S Q T : List α) (K N : ℕ)
    (hprefix : S ++ Q ++ T <+: (List.replicate K a).flatten)
    (hQ : Q.length = N * a.length) :
    S ++ Q ++ T = (List.replicate N a).flatten ++ S ++ T := by
  let w := S ++ Q ++ T
  let copies := (List.replicate N a).flatten
  have hcopiesLen : copies.length = Q.length := by
    simp only [copies, List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, hQ]
  have hcopies : copies <+: w := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix a (le_max_left N K))
      (hprefix.trans (flatten_replicate_prefix a (le_max_right N K)))
    rw [hcopiesLen]
    simp only [List.length_append]
    omega
  have htake : w.take Q.length = copies := by
    obtain ⟨rest, hword⟩ := hcopies
    rw [← hword, ← hcopiesLen, List.take_left]
  have hperiod : List.HasPeriod w a.length :=
    (hasPeriod_flatten_replicate a K).infix hprefix.isInfix
  have hdiv : a.length ∣ Q.length := ⟨N, hQ.trans (Nat.mul_comm N a.length)⟩
  have hdelete := delete_periodic_block_eq_drop S Q T a.length hperiod hdiv
  have htotal := List.take_append_drop Q.length w
  rw [htake, ← hdelete] at htotal
  simpa only [w, copies, List.append_assoc] using htotal.symm

end ART
