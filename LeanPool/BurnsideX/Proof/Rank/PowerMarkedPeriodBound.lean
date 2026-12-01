/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SuccessorInterface
public import LeanPool.BurnsideX.ART.Word.CyclicCutBounds
import LeanPool.BurnsideX.Proof.Word.CyclicTrace
public import LeanPool.BurnsideX.Proof.Turns.FreeFragments
public import LeanPool.BurnsideX.Proof.Semicanonical.BoundedFragments

/-! # The sharp periodic-merging dichotomy for the chosen square period -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher, the quantitative last part of `lem:power with 3tau+2`. The
actual old square triangle and its chosen smoothing middle determine D.
A trace meeting at most three pieces costs at most two marked pieces and a free cap.
A longer trace contains both full pieces and forces
a conjugate positive power of a primitive next-rank relator root. -/
theorem rank_marked_square_period_bound_or_relator_power (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (_hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (_hcore : RankCoreHypotheses m n (r + 1) triangles)
    (C p q X d₁ d₂ d₃ D : FreeGroup (Fin m)) (M : List (Fin m × Bool))
    (_hC : C ∈ canonicalWords n r)
    (hreal : TriangleRealizes n r C C p q X d₁ d₂ d₃)
    (hcut : FreeGroup.reduceCyclically C.toWord = d₂.toWord ++ M ++ d₁.toWord)
    (hD : D.toWord = d₃.toWord ++ M)
    (hcyc : FreeGroup.IsCyclicallyReduced D.toWord) (hne : D ≠ 1)
    (pMax : ℕ) (hMin : 15 ≤ pMax) (hbounded : ¬HasLargeRankPower n (r + 1) pMax C) :
    (∀ N : ℕ, 1 ≤ N → ¬HasLargeRankPower n (r + 1) ((2 * pMax + 15 : ℕ) : ℚ) (D ^ N)) ∨
      ∃ a : FreeGroup (Fin m), IsPrimitive a ∧ a ^ n ∈ relators n (r + 1) ∧
        ∃ k : ℕ, 0 < k ∧ IsConj D (a ^ k) := by
  classical
  have hnPos : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos 490) hbound
  by_cases hlarge : ∃ N : ℕ, 1 ≤ N ∧ HasLargeRankPower n (r + 1) ((2 * pMax + 15 : ℕ) : ℚ) (D ^ N)
  · obtain ⟨N, _, hlarge⟩ := hlarge
    obtain ⟨c, _, _, hc, K, u, hperiod, hu, hlong⟩ :=
      (hasLargeRankPower_iff n (r + 1) ((2 * pMax + 15 : ℕ) : ℚ) (D ^ N)).mp hlarge
    have hprevCore : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
      fun i hi => (hprev i (by simpa only [Nat.add_sub_cancel] using hi)).toRankCoreHypotheses
    obtain ⟨a, J, ha, halen, hup⟩ := exists_aligned_rank_period m n hm hn hbound
      (r + 1) (Nat.succ_pos r) hprevCore c hc u K hperiod
    obtain ⟨haprim, hacyc⟩ := root_properties_of_pow_mem_relators n (r + 1)
      hnPos (Nat.succ_pos r) a ha
    have hpower : (List.replicate (2 * pMax + 15) a.toWord).flatten <+: u := by
      apply List.prefix_of_prefix_length_le
        (flatten_replicate_prefix a.toWord (Nat.le_add_left _ J))
        (hup.trans (flatten_replicate_prefix a.toWord (Nat.le_add_right J _)))
      have hlen : (2 * pMax + 15) * a.toWord.length < u.length := by
        rw [halen]
        have hmeasure : (((2 * pMax + 15) * c.toWord.length : ℕ) : ℚ) < u.length := by
          rw [Nat.cast_mul]
          exact hlong
        exact Nat.cast_lt.mp hmeasure
      simpa only [List.length_flatten, List.map_replicate, List.sum_replicate,
        nsmul_eq_mul, Nat.cast_id] using hlen.le
    have hpowerD : (List.replicate (2 * pMax + 15) a.toWord).flatten <:+:
        (List.replicate N D.toWord).flatten := by
      rw [word_pow_of_cyclicallyReduced D hcyc N] at hu
      exact hpower.isInfix.trans hu
    have hM : M <:+: C.toWord := by
      apply List.IsInfix.trans (l₂ := FreeGroup.reduceCyclically C.toWord)
      · rw [hcut]
        exact List.infix_append_right.trans List.infix_append_left
      · exact cyclicCore_isInfix C.toWord
    have hd₃ : IsPowerFreeModulo n ((r + 1) - 1) 15 d₃ := by
      simpa only [Nat.add_sub_cancel] using
        ((triangleRealizes_iff n r C C p q X d₁ d₂ d₃).mp hreal).1.free.2.2
    let V := (List.replicate (2 * pMax + 15) a.toWord).flatten
    let P := pMax * a.toWord.length
    let Q := 15 * a.toWord.length
    have hsize : V.length = P + Q + P := by
      simp only [V, P, Q, List.length_flatten, List.map_replicate, List.sum_replicate,
        nsmul_eq_mul, Nat.cast_id, Nat.add_mul, two_mul]
      rw [Nat.add_right_comm]
    have hQP : Q ≤ P := Nat.mul_le_mul_right a.toWord.length hMin
    have hMbound (v : List (Fin m × Bool)) (hvm : v <:+: M) (hvv : v <:+: V) :
        v.length ≤ P := by
      have h := rank_fractional_infix_length_le_of_bounded n (r + 1)
        hnPos (Nat.succ_pos r) pMax C a hbounded ha (2 * pMax + 15) v (hvm.trans hM) hvv
      exact Nat.cast_le.mp (show (v.length : ℚ) ≤ ((pMax * a.toWord.length : ℕ) : ℚ) by
        rw [Nat.cast_mul]
        exact h)
    have hfree (v : List (Fin m × Bool)) (hvd : v <:+: d₃.toWord) (hvv : v <:+: V) :
        v.length < Q := rank_fractional_infix_length_lt_of_powerFreeModulo m n hm hn hbound
          (r + 1) (Nat.succ_pos r) hprevCore a d₃ ha 15 (2 * pMax + 15) hd₃ v hvd hvv
    have htrace : V <:+: (List.replicate N (d₃.toWord ++ M)).flatten := hD ▸ hpowerD
    obtain hboth | hcap | hmid := infix_replicate_two_piece_cases d₃.toWord M V N htrace
    case inr.inl =>
      obtain ⟨b, c, d, heq, hb, hc, hd⟩ := exists_infix_three_parts V d₃.toWord M d₃.toWord hcap
      have hbV : b <:+: V := heq ▸ List.infix_append_left.trans List.infix_append_left
      have hcV : c <:+: V := heq ▸ List.infix_append_right.trans List.infix_append_left
      have hdV : d <:+: V := heq ▸ List.infix_append_right
      have hlen := Nat.add_lt_add_of_le_of_lt
        (Nat.add_le_add (hfree b hb hbV).le (hMbound c hc hcV)) (hfree d hd hdV)
      have hsum : Q + P + Q ≤ P + Q + P := by
        rw [Nat.add_comm Q P]
        exact Nat.add_le_add_left hQP _
      rw [← List.length_append, ← List.length_append, ← heq, hsize] at hlen
      exact False.elim ((Nat.not_lt_of_ge hsum) hlen)
    case inr.inr =>
      obtain ⟨b, c, d, heq, hb, hc, hd⟩ := exists_infix_three_parts V M d₃.toWord M hmid
      have hbV : b <:+: V := heq ▸ List.infix_append_left.trans List.infix_append_left
      have hcV : c <:+: V := heq ▸ List.infix_append_right.trans List.infix_append_left
      have hdV : d <:+: V := heq ▸ List.infix_append_right
      have hlen := Nat.add_lt_add_of_lt_of_le
        (Nat.add_lt_add_of_le_of_lt (hMbound b hb hbV) (hfree c hc hcV)) (hMbound d hd hdV)
      rw [← List.length_append, ← List.length_append, ← heq, hsize] at hlen
      exact False.elim ((Nat.lt_irrefl _) hlen)
    have hDshort : D.toWord.length < (pMax + 15) * a.toWord.length := by
      rw [hD, List.length_append, Nat.add_mul, Nat.add_comm (pMax * a.toWord.length)]
      exact Nat.add_lt_add_of_lt_of_le (hfree _ (List.infix_refl _) hboth.1)
        (hMbound _ (List.infix_refl _) hboth.2)
    have hcuts (S T : List (Fin m × Bool)) (hST : D.toWord = S ++ T) :
        ¬(List.replicate (pMax + 15) a.toWord).flatten <:+: T ++ S := by
      intro hin
      have hlen := hin.length_le
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
        Nat.cast_id, List.length_append] at hlen
      rw [hST, List.length_append, Nat.add_comm] at hDshort
      exact (Nat.not_le_of_gt hDshort) hlen
    have hcount : pMax + 15 + 1 ≤ 2 * pMax + 15 := by
      rw [Nat.add_right_comm, two_mul]
      exact Nat.add_le_add_right (Nat.add_le_add_left
        ((Nat.le_add_left 1 14).trans hMin) pMax) 15
    have hpartial := (flatten_replicate_prefix a.toWord hcount).isInfix.trans hpowerD
    obtain ⟨k, hconj⟩ := isConj_pow_of_long_power_infix_of_cyclic_cut_bound
      D a hcyc hacyc haprim (pMax + 15) hcuts N hpartial
    have hk : 0 < k := by
      by_contra hnot
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos hnot
      rw [hk0, pow_zero] at hconj
      exact hne (isConj_one_left.mp hconj)
    exact Or.inr ⟨a, haprim, ha, k, hk, hconj⟩
  · exact Or.inl (fun N hN h => hlarge ⟨N, hN, h⟩)

end BurnsideX.Proof
