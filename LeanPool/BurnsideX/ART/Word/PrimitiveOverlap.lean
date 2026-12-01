/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Primitive

/-! # Primitive periods determined by a long literal power -/

@[expose] public section

namespace ART

/-- A long enough literal power of one primitive cyclic period inside
powers of another identifies the first period with an actual rotation of
the second. The phase is supplied by the containing occurrence. -/
theorem exists_rotate_eq_of_long_power_infix {m : ℕ}
    (a b : FreeGroup (Fin m)) (ha : IsPrimitive a) (hb : IsPrimitive b)
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hbcyc : FreeGroup.IsCyclicallyReduced b.toWord)
    (N K : ℕ) (hN : 0 < N)
    (hlarge : a.toWord.length + b.toWord.length ≤ N * a.toWord.length)
    (hsub : (List.replicate N a.toWord).flatten <:+:
      (List.replicate K b.toWord).flatten) :
    ∃ k : ℕ, a = FreeGroup.mk (b.toWord.rotate k) := by
  obtain ⟨P, Q, hbword, hp⟩ := exists_cyclic_cut_of_replicate_infix
    b.toWord (List.replicate N a.toWord).flatten K hsub
  let c := FreeGroup.mk (b.toWord.rotate P.length)
  have hcprim : IsPrimitive c := hb.rotate P.length
  have hcrotate : c.toWord = b.toWord.rotate P.length := by
    change (FreeGroup.mk (b.toWord.rotate P.length)).toWord = b.toWord.rotate P.length
    rw [FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate b.toWord hbcyc P.length).isReduced.reduce_eq]
  have hccyc : FreeGroup.IsCyclicallyReduced c.toWord := by
    rw [hcrotate]
    exact cyclicallyReduced_rotate b.toWord hbcyc P.length
  have hcword : c.toWord = Q ++ P := by
    rw [hcrotate, hbword, List.rotate_append_length_eq]
  have hclen : c.toWord.length = b.toWord.length := by
    rw [hcword, hbword, List.length_append, List.length_append, Nat.add_comm]
  let J := max N (K + 1)
  have hpa : (List.replicate N a.toWord).flatten <+: (a ^ J).toWord := by
    rw [word_pow_of_cyclicallyReduced a hacyc J]
    exact flatten_replicate_prefix _ (Nat.le_max_left _ _)
  have hpc : (List.replicate N a.toWord).flatten <+: (c ^ J).toWord := by
    rw [word_pow_of_cyclicallyReduced c hccyc J, hcword]
    exact hp.trans (flatten_replicate_prefix _ (Nat.le_max_right _ _))
  have hac : a = c := by
    by_contra hne
    have hshort := common_prefix_length_lt_of_distinct_primitives a c ha hcprim
      hacyc hccyc hne J (lt_of_lt_of_le hN (Nat.le_max_left _ _))
      (List.replicate N a.toWord).flatten hpa hpc
    have hlength : (List.replicate N a.toWord).flatten.length = N * a.toWord.length := by
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
        nsmul_eq_mul, Nat.cast_id]
    rw [hlength, hclen] at hshort
    exact (not_lt_of_ge hlarge) (hshort.trans_le (Nat.sub_le _ _))
  exact ⟨P.length, hac⟩

end ART
