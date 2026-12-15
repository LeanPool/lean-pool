/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.LocalMaximality
public import LeanPool.BurnsideX.ART.Word.PeriodGluing

/-! # Maximality after deleting whole periods from a long occurrence -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Deleting whole initial periods while retaining sixteen periods preserves
maximality. Both endpoint tests are proved: a left extension glues across the
long retained prefix, while a right extension recovers the deleted periods. -/
theorem IsMaximalRankOccurrence.of_periodic_prefix_contraction (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (L u v R : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hwordB : B.toWord = L ++ v ++ R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K N : ℕ)
    (hv : v <+: (List.replicate K a.toWord).flatten)
    (hprefix : v <+: u) (hdelete : u = (List.replicate N a.toWord).flatten ++ v)
    (hlong : 16 * a.toWord.length ≤ v.length) : IsMaximalRankOccurrence n r B L v R := by
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  apply isMaximalRankOccurrence_of_no_one_letter_extension m n hm hn hbound r hr hprev
    B L v R hwordB ⟨a, K, ha, hv⟩
  · intro c L' hL b J hb hcv
    have hvin : v <:+: (List.replicate J b.toWord).flatten :=
      (show v <:+: c :: v from ⟨[c], [], by simp only [List.append_nil,
          List.singleton_append]⟩).trans hcv.isInfix
    have hblen := rank_period_length_eq_of_long_overlap m n hm hn hbound r hr hprev
      a b ha hb v K J hv hvin hlong
    obtain ⟨t, ht⟩ := hprefix
    have hfirst : List.HasPeriod ([c] ++ v) b.toWord.length := by
      simpa only [List.singleton_append] using (hasPeriod_flatten_replicate b.toWord J).infix
          hcv.isInfix
    have hsecond : List.HasPeriod (v ++ t) b.toWord.length := by
      have huperiod : List.HasPeriod u a.toWord.length := by
        rw [hdelete]
        have hp : (List.replicate N a.toWord).flatten ++ v <+:
            (List.replicate (N + K) a.toWord).flatten := by
          obtain ⟨q, hq⟩ := hv
          refine ⟨q, ?_⟩
          rw [List.replicate_add, List.flatten_append]
          simpa only [List.append_assoc] using congrArg (fun w => (List.replicate N
              a.toWord).flatten ++ w) hq
        exact (hasPeriod_flatten_replicate a.toWord (N + K)).infix hp.isInfix
      simpa only [ht, hblen] using huperiod
    have hall := hasPeriod_append_of_overlap [c] v t b.toWord.length hfirst hsecond (by omega)
    have hbpos : 0 < b.toWord.length := by omega
    have hJ : 1 ≤ J := by
      have hsize := hcv.length_le
      simp only [List.length_cons, List.length_flatten, List.map_replicate,
        List.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hsize
      by_contra hz
      have hzero : J = 0 := by omega
      rw [hzero, zero_mul] at hsize
      omega
    have hbp : b.toWord <+: (List.replicate J b.toWord).flatten := by
      simpa only [List.replicate_one, List.flatten_singleton] using flatten_replicate_prefix
          b.toWord hJ
    have hbv : b.toWord <+: c :: v := List.prefix_of_prefix_length_le hbp hcv
      (by simp only [List.length_cons]; omega)
    have hcvu : c :: v <+: c :: u := ⟨t, by
      simpa only [List.cons_append] using congrArg (List.cons c) ht⟩
    obtain ⟨M, hperiod⟩ := exists_replicate_prefix_of_hasPeriod b.toWord (c :: u)
      (List.length_pos_iff.mp hbpos) (hbv.trans hcvu) (by
        simpa only [List.singleton_append, List.cons_append, List.nil_append, ht] using hall)
    exact hmax.not_extend_left b M hb c hperiod L' hL
  · intro c R' hR b J hb hvc
    have hvb : v <+: (List.replicate J b.toWord).flatten := (List.prefix_append v [c]).trans hvc
    have hab := eq_of_aligned_rank_periods_long n r (by omega) hr a b ha hb v K J hv hvb hlong
    subst b
    have huc : u ++ [c] <+: (List.replicate (N + J) a.toWord).flatten := by
      obtain ⟨t, ht⟩ := hvc
      refine ⟨t, ?_⟩
      rw [hdelete, List.replicate_add, List.flatten_append]
      simpa only [List.append_assoc] using congrArg (fun w => (List.replicate N a.toWord).flatten
          ++ w) ht
    exact hmax.not_extend_right a (N + J) ha c huc R' hR

end BurnsideX.Proof
