/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.BoundedFragments
public import LeanPool.BurnsideX.Proof.Turns.FreeFragments
public import LeanPool.BurnsideX.ART.Word.OccurrenceIntersection
public import Mathlib.Tactic.Linarith

/-! # Long occurrences across a bounded product seam -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A sufficiently long fractional occurrence between two bounded contexts
and a q-free middle has the specified number of periods in each outside context. The bounds
refer to the actual positioned intersections, including empty-middle cases. -/
theorem bounded_free_middle_occurrence_has_two_traces (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (q trace : ℕ) (htrace : 0 < trace) (B P S a : FreeGroup (Fin m)) (Q : List
        (Fin m × Bool))
    (hword : B.toWord = P.toWord ++ Q ++ S.toWord)
    (hP : ¬HasLargeRankPower n r κ P) (hS : ¬HasLargeRankPower n r κ S)
    (hQ : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate q b.toWord).flatten <:+: Q)
    (L u R : List (Fin m × Bool)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hocc : B.toWord = L ++ u ++ R)
    (hlarge : (κ + q + trace) * a.toWord.length ≤ (u.length : ℚ)) :
    L.length + trace * a.toWord.length ≤ P.toWord.length ∧
      P.toWord.length + Q.length + trace * a.toWord.length ≤ L.length + u.length := by
  have hperiod := hu.isInfix
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have ht : (0 : ℚ) < trace := Nat.cast_pos.mpr htrace
  have hTracePos := Nat.mul_pos htrace hapos
  have hthreshold : κ * a.toWord.length < (κ + q + trace) * a.toWord.length :=
    mul_lt_mul_of_pos_right (by have hq := Nat.cast_nonneg (α := ℚ) q; linarith only [ht, hq])
        (Nat.cast_pos.mpr hapos)
  have hleft : P.toWord.length ≤ L.length + u.length := by
    by_contra hnot
    have hsub := isInfix_of_literal_interval_containment B.toWord L u R [] P.toWord
      (Q ++ S.toWord) hocc (by simpa only [List.nil_append, List.append_assoc] using hword)
      (by simp only [List.length_nil]; omega) (by simp only [List.length_nil]; omega)
    have hsmall := rank_fractional_infix_length_le_of_bounded n r (by omega) hr κ P a hP ha K u
        hsub hperiod
    exact (hthreshold.trans_le hlarge).not_ge hsmall
  have hright : L.length ≤ P.toWord.length + Q.length := by
    by_contra hnot
    have hlen := congrArg List.length hocc
    have hlen' := congrArg List.length hword
    simp only [List.length_append] at hlen hlen'
    have hsub := isInfix_of_literal_interval_containment B.toWord L u R (P.toWord ++ Q)
      S.toWord [] hocc (by simpa only [List.append_nil] using hword)
      (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    have hsmall := rank_fractional_infix_length_le_of_bounded n r (by omega) hr κ S a hS ha K u
        hsub hperiod
    exact (hthreshold.trans_le hlarge).not_ge hsmall
  obtain ⟨x, y, z, hpieces, hxP, hyQ, hzS, hxpos, hypos⟩ :=
    exists_positioned_three_intersection B.toWord L u R P.toWord Q S.toWord hocc hword hleft hright
  have hxU : x <:+: u := by rw [hpieces]; exact List.infix_append_left.trans List.infix_append_left
  have hyU : y <:+: u := ⟨x, z, hpieces.symm⟩
  have hzU : z <:+: u := by rw [hpieces]; exact List.infix_append_right
  have hxbound := rank_fractional_infix_length_le_of_bounded n r (by omega) hr κ P a hP ha K x hxP
    (hxU.trans hperiod)
  have hzbound := rank_fractional_infix_length_le_of_bounded n r (by omega) hr κ S a hS ha K z hzS
    (hzU.trans hperiod)
  have hyshort := rank_fractional_infix_length_lt_of_rank_power_free m n hm hn hbound r hr hprev
    a ha q K Q y hQ hyQ (hyU.trans hperiod)
  have hyshortQ : (y.length : ℚ) < (q : ℚ) * a.toWord.length := by exact_mod_cast hyshort
  have hsum : (u.length : ℚ) = (x.length : ℚ) + y.length + z.length := by
    rw [hpieces, List.length_append, List.length_append, Nat.cast_add, Nat.cast_add]
  simp only [add_mul] at hlarge
  have hxlong : trace * a.toWord.length ≤ x.length := by
    have hq : (trace : ℚ) * a.toWord.length ≤ x.length := by linarith only [hlarge, hsum, hzbound,
        hyshortQ]
    exact_mod_cast hq
  have hzlong : trace * a.toWord.length ≤ z.length := by
    have hq : (trace : ℚ) * a.toWord.length ≤ z.length := by linarith only [hlarge, hsum, hxbound,
        hyshortQ]
    exact_mod_cast hq
  have hulen := congrArg List.length hpieces
  simp only [List.length_append] at hulen
  constructor <;> omega

/-- A sufficiently long fractional occurrence between two bounded contexts
and a q-free middle has the specified number of periods in each outside context. The bounds
refer to the actual positioned intersections, including empty-middle cases. -/
theorem bounded_free_middle_occurrence_has_two_scaled_traces (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (q trace scale : ℕ) (htrace : 0 < trace) (hscale : 0 < scale) (B P S a : FreeGroup
        (Fin m)) (Q : List (Fin m × Bool))
    (hword : B.toWord = P.toWord ++ Q ++ S.toWord)
    (hP : ¬HasLargeRankPower n r κ P) (hS : ¬HasLargeRankPower n r κ S)
    (hQ : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate q b.toWord).flatten <:+: Q)
    (L u R : List (Fin m × Bool)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hocc : B.toWord = L ++ u ++ R)
    (hlarge : (κ + q + (trace : ℚ) / scale) * a.toWord.length ≤ (u.length : ℚ)) :
    scale * L.length + trace * a.toWord.length ≤ scale * P.toWord.length ∧
      scale * (P.toWord.length + Q.length) + trace * a.toWord.length ≤ scale * (L.length +
          u.length) := by
  have hnpos := (Nat.succ_pos 490).trans_le hbound
  have hperiod := hu.isInfix
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r hnpos hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have ht : (0 : ℚ) < trace := Nat.cast_pos.mpr htrace
  have hscaleQ : (0 : ℚ) < scale := Nat.cast_pos.mpr hscale
  have htraceQ := div_pos ht hscaleQ
  have hthreshold : κ * a.toWord.length < (κ + q + (trace : ℚ) / scale) * a.toWord.length :=
    mul_lt_mul_of_pos_right (by
      rw [add_assoc]
      exact lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg q) htraceQ))
      (Nat.cast_pos.mpr hapos)
  have hleft : P.toWord.length ≤ L.length + u.length := by
    by_contra hnot
    have hsub := isInfix_of_literal_interval_containment B.toWord L u R [] P.toWord
      (Q ++ S.toWord) hocc (by simpa only [List.nil_append, List.append_assoc] using hword)
      (by rw [List.length_nil]; exact Nat.zero_le _)
      (by rw [List.length_nil, Nat.zero_add]; exact (lt_of_not_ge hnot).le)
    have hsmall := rank_fractional_infix_length_le_of_bounded n r hnpos hr κ P a hP ha K u hsub
        hperiod
    exact (hthreshold.trans_le hlarge).not_ge hsmall
  have hright : L.length ≤ P.toWord.length + Q.length := by
    by_contra hnot
    have hlen := congrArg List.length hocc
    have hlen' := congrArg List.length hword
    simp only [List.length_append] at hlen hlen'
    have hsub := isInfix_of_literal_interval_containment B.toWord L u R (P.toWord ++ Q)
      S.toWord [] hocc (by simpa only [List.append_nil] using hword)
      (by rw [List.length_append]; exact (lt_of_not_ge hnot).le)
      (by rw [List.length_append]
          exact (Nat.le_add_right (L.length + u.length) R.length).trans (hlen.symm.trans hlen').le)
    have hsmall := rank_fractional_infix_length_le_of_bounded n r hnpos hr κ S a hS ha K u hsub
        hperiod
    exact (hthreshold.trans_le hlarge).not_ge hsmall
  obtain ⟨x, y, z, hpieces, hxP, hyQ, hzS, hxpos, hypos⟩ :=
    exists_positioned_three_intersection B.toWord L u R P.toWord Q S.toWord hocc hword hleft hright
  have hxU : x <:+: u := by rw [hpieces]; exact List.infix_append_left.trans List.infix_append_left
  have hyU : y <:+: u := ⟨x, z, hpieces.symm⟩
  have hzU : z <:+: u := by rw [hpieces]; exact List.infix_append_right
  have hxbound := rank_fractional_infix_length_le_of_bounded n r hnpos hr κ P a hP ha K x hxP
    (hxU.trans hperiod)
  have hzbound := rank_fractional_infix_length_le_of_bounded n r hnpos hr κ S a hS ha K z hzS
    (hzU.trans hperiod)
  have hyshort := rank_fractional_infix_length_lt_of_rank_power_free m n hm hn hbound r hr hprev
    a ha q K Q y hQ hyQ (hyU.trans hperiod)
  have hyshortQ : (y.length : ℚ) < (q : ℚ) * a.toWord.length := by
    rw [← Nat.cast_mul]
    exact Nat.cast_lt.mpr hyshort
  have hsum : (u.length : ℚ) = (x.length : ℚ) + y.length + z.length := by
    rw [hpieces, List.length_append, List.length_append, Nat.cast_add, Nat.cast_add]
  have hsplit : (κ * (a.toWord.length : ℚ) + (q : ℚ) * a.toWord.length) +
      ((trace : ℚ) / scale) * a.toWord.length ≤ (u.length : ℚ) := by
    simpa only [add_mul] using hlarge
  have charge {x y z : ℚ} (h : (u.length : ℚ) = x + y + z)
      (hy : y < (q : ℚ) * a.toWord.length) (hz : z ≤ κ * a.toWord.length) :
      ((trace : ℚ) / scale) * a.toWord.length ≤ x := by
    apply le_of_lt
    apply lt_of_add_lt_add_left (a := κ * a.toWord.length + (q : ℚ) * a.toWord.length)
    calc
      _ ≤ (u.length : ℚ) := hsplit
      _ = (z + y) + x := by rw [h, add_comm _ z, add_comm x y, ← add_assoc]
      _ < _ := add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hz hy) le_rfl
  have scale_trace {x : ℕ} (h : ((trace : ℚ) / scale) * a.toWord.length ≤ x) :
      trace * a.toWord.length ≤ scale * x := by
    have hq : ((trace : ℚ) * a.toWord.length) / scale ≤ (x : ℚ) := by
      rw [mul_div_right_comm]
      exact h
    have hq' := (div_le_iff₀ hscaleQ).mp hq
    rw [mul_comm (x : ℚ)] at hq'
    apply (Nat.cast_le (α := ℚ)).mp
    simpa only [Nat.cast_mul] using hq'
  have hxlong := scale_trace (charge hsum hyshortQ hzbound)
  have hzlong := scale_trace (charge (x := z.length) (y := y.length) (z := x.length)
    (hsum.trans (by rw [add_right_comm, add_comm (x.length : ℚ) (z.length : ℚ), add_right_comm
        (z.length : ℚ)])) hyshortQ hxbound)
  have hxPositive := (Nat.mul_pos htrace hapos).trans_le hxlong
  have hzPositive := (Nat.mul_pos htrace hapos).trans_le hzlong
  have hl : L.length ≤ P.toWord.length := by
    apply le_of_not_gt
    intro hh
    rw [max_eq_left hh.le] at hxpos
    have hz := Nat.add_left_cancel (hxpos.trans (Nat.add_zero L.length).symm)
    rw [hz, Nat.mul_zero] at hxPositive
    exact Nat.lt_irrefl 0 hxPositive
  have hr' : P.toWord.length + Q.length ≤ L.length + u.length := by
    apply le_of_not_gt
    intro hh
    rw [min_eq_left hh.le] at hypos
    have hu' : u.length = (x.length + y.length) + z.length := by
      rw [hpieces, List.length_append, List.length_append, Nat.add_assoc]
    rw [hu', ← Nat.add_assoc, ← Nat.add_assoc] at hypos
    have hz := Nat.add_left_cancel (hypos.symm.trans (Nat.add_zero _).symm)
    rw [hz, Nat.mul_zero] at hzPositive
    exact Nat.lt_irrefl 0 hzPositive
  rw [max_eq_right hl] at hxpos
  rw [min_eq_right hr'] at hypos
  have hu' : u.length = (x.length + y.length) + z.length := by
    rw [hpieces, List.length_append, List.length_append, Nat.add_assoc]
  constructor
  · rw [← hxpos, Nat.mul_add]
    exact Nat.add_le_add_left hxlong _
  · rw [hu', ← Nat.add_assoc, ← Nat.add_assoc, hypos, Nat.mul_add scale (P.toWord.length +
      Q.length) z.length]
    exact Nat.add_le_add_left hzlong _

/-- A sufficiently long fractional occurrence between two bounded contexts
and a q-free middle has sixteen periods in each outside context. The bounds
refer to the actual positioned intersections, including empty-middle cases. -/
theorem bounded_free_middle_occurrence_has_two_long_traces (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (q : ℕ) (B P S a : FreeGroup (Fin m)) (Q : List (Fin m × Bool))
    (hword : B.toWord = P.toWord ++ Q ++ S.toWord)
    (hP : ¬HasLargeRankPower n r κ P) (hS : ¬HasLargeRankPower n r κ S)
    (hQ : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate q b.toWord).flatten <:+: Q)
    (L u R : List (Fin m × Bool)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hocc : B.toWord = L ++ u ++ R)
    (hlarge : (κ + q + 16) * a.toWord.length ≤ (u.length : ℚ)) :
    L.length + 16 * a.toWord.length ≤ P.toWord.length ∧
      P.toWord.length + Q.length + 16 * a.toWord.length ≤ L.length + u.length := by
  exact bounded_free_middle_occurrence_has_two_traces
    m n hm hn hbound r hr hprev κ q 16 (Nat.succ_pos 15) B P S a Q hword hP hS hQ L u R ha K hu
        hocc hlarge

end BurnsideX.Proof
