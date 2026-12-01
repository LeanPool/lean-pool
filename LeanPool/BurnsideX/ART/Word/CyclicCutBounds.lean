/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Primitive

/-! # Fractional bounds across a two-piece cyclic cut -/

@[expose] public section

namespace ART

/-- A cyclic cut splits just one of two pieces. A weak bound on the larger
piece and a strict bound on the smaller piece give the stated sharp sum. -/
theorem infix_length_lt_two_piece_cyclic_cut {α : Type*}
    (X Y P Q V : List α) (p q : ℕ) (hqp : q ≤ p)
    (hX : ∀ u, u <:+: X → u <:+: V → u.length ≤ p)
    (hY : ∀ u, u <:+: Y → u <:+: V → u.length < q)
    (hcut : X ++ Y = P ++ Q)
    (u : List α) (hu : u <:+: Q ++ P) (hV : u <:+: V) :
    u.length < 2 * p + q := by
  have hparts (A B C : List α) (h : u <:+: A ++ B ++ C) :
      ∃ a b c : List α, u = a ++ b ++ c ∧
        a <:+: A ∧ b <:+: B ∧ c <:+: C ∧
        a <:+: V ∧ b <:+: V ∧ c <:+: V := by
    obtain ⟨a, b, c, habc, ha, hb, hc⟩ := exists_infix_three_parts u A B C h
    have habcV : a ++ b ++ c <:+: V := habc ▸ hV
    exact ⟨a, b, c, habc, ha, hb, hc,
      List.infix_append_left.trans (List.infix_append_left.trans habcV),
      List.infix_append_right.trans (List.infix_append_left.trans habcV),
      List.infix_append_right.trans habcV⟩
  rcases List.append_eq_append_iff.mp hcut with ⟨J, hP, hYword⟩ | ⟨J, hXword, hQ⟩
  · have hJ : J <+: Y := ⟨Q, hYword.symm⟩
    have hQsub : Q <:+ Y := ⟨J, hYword.symm⟩
    have hword : u <:+: Q ++ X ++ J := by
      simpa only [hP, List.append_assoc] using hu
    obtain ⟨a, b, c, habc, ha, hb, hc, haV, hbV, hcV⟩ := hparts Q X J hword
    have haq := hY a (ha.trans hQsub.isInfix) haV
    have hbp := hX b hb hbV
    have hcq := hY c (hc.trans hJ.isInfix) hcV
    rw [habc, List.length_append, List.length_append]
    omega
  · have hPsub : P <+: X := ⟨J, hXword.symm⟩
    have hJ : J <:+ X := ⟨P, hXword.symm⟩
    have hword : u <:+: J ++ Y ++ P := by
      simpa only [hQ, List.append_assoc] using hu
    obtain ⟨a, b, c, habc, ha, hb, hc, haV, hbV, hcV⟩ := hparts J Y P hword
    have hap := hX a (ha.trans hJ.isInfix) haV
    have hbq := hY b hb hbV
    have hcp := hX c (hc.trans hPsub.isInfix) hcV
    rw [habc, List.length_append, List.length_append]
    omega

/-- The merging argument with an explicit cyclic-cut bound. The threshold
is one more than that bound, independently of any particular constants. -/
theorem isConj_pow_of_long_power_infix_of_cyclic_cut_bound {m : ℕ}
    (b c : FreeGroup (Fin m))
    (hbcyc : FreeGroup.IsCyclicallyReduced b.toWord)
    (hccyc : FreeGroup.IsCyclicallyReduced c.toWord) (hc : IsPrimitive c)
    (t : ℕ)
    (hcuts : ∀ P Q : List (Fin m × Bool), b.toWord = P ++ Q →
      ¬(List.replicate t c.toWord).flatten <:+: Q ++ P)
    (N : ℕ) (hinfix : (List.replicate (t + 1) c.toWord).flatten <:+:
      (List.replicate N b.toWord).flatten) :
    ∃ s : ℕ, IsConj b (c ^ s) := by
  obtain ⟨P, Q, hcut, hprefix⟩ := exists_cyclic_cut_of_replicate_infix
    b.toWord (List.replicate (t + 1) c.toWord).flatten N hinfix
  have hrotcyc : FreeGroup.IsCyclicallyReduced (Q ++ P) :=
    cyclicallyReduced_append_comm P Q (by rw [← hcut]; exact hbcyc)
  let x : FreeGroup (Fin m) := FreeGroup.mk (Q ++ P)
  have hxword : x.toWord = Q ++ P := by
    rw [FreeGroup.toWord_mk, hrotcyc.isReduced.reduce_eq]
  have hxcyc : FreeGroup.IsCyclicallyReduced x.toWord := by rw [hxword]; exact hrotcyc
  have hrotprefix : Q ++ P <+: (List.replicate (N + 1) (Q ++ P)).flatten := by
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil] using
      flatten_replicate_prefix (Q ++ P) (show 1 ≤ N + 1 by omega)
  have hshort : (Q ++ P).length < t * c.toWord.length := by
    by_contra hlen
    apply hcuts P Q hcut
    have hpre := (flatten_replicate_prefix c.toWord (Nat.le_succ t)).trans hprefix
    have hsize : (List.replicate t c.toWord).flatten.length ≤ (Q ++ P).length := by
      simpa only [List.length_flatten, List.map_replicate, List.sum_replicate,
        nsmul_eq_mul, Nat.cast_id] using le_of_not_gt hlen
    exact (List.prefix_of_prefix_length_le hpre hrotprefix hsize).isInfix
  let k := max (N + 1) (t + 1)
  have hcx : (List.replicate (t + 1) c.toWord).flatten <+: (x ^ k).toWord := by
    rw [word_pow_of_cyclicallyReduced x hxcyc k, hxword]
    exact hprefix.trans (flatten_replicate_prefix _ (le_max_left _ _))
  have hcy : (List.replicate (t + 1) c.toWord).flatten <+: (c ^ k).toWord := by
    rw [word_pow_of_cyclicallyReduced c hccyc k]
    exact flatten_replicate_prefix _ (le_max_right _ _)
  have hlen : x.toWord.length + c.toWord.length - Nat.gcd x.toWord.length c.toWord.length ≤
      (List.replicate (t + 1) c.toWord).flatten.length := by
    rw [hxword]
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨s, hxs⟩ := eq_pow_of_common_prefix_primitive x c hxcyc hccyc hc k
    (by dsimp only [k]; omega) _ hcx hcy hlen
  refine ⟨s, ?_⟩
  have hrotate : b.toWord.rotate P.length = Q ++ P := by
    rw [hcut, List.rotate_append_length_eq]
  have hconj : IsConj b x := by
    simpa only [hrotate, FreeGroup.mk_toWord] using mk_rotate_isConj b.toWord P.length
  rw [← hxs]
  exact hconj

end ART
