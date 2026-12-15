/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.RetainedBound
public import LeanPool.BurnsideX.Proof.Turns.TraceTransport

/-! # The prefix already passed by a left-to-right normalization scan -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The prefix through a κ-bounded retained complement is (κ+31)-bounded
when the old left context is κ-bounded. The right context is unrestricted.
This controls a passed prefix without assuming the full output is bounded. -/
theorem not_hasLargeRankPower_in_prefix_through_retained_middle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hκ : 0 ≤ κ) (B P S H a c : FreeGroup (Fin m))
    (X v Y L₀ v₀ R₀ : List (Fin m × Bool))
    (hword : B.toWord = P.toWord ++ X ++ v ++ Y ++ S.toWord)
    (hH : H.toWord = L₀ ++ v₀) (hP : ¬HasLargeRankPower n r κ P)
    (ha : a ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r) (K I : ℕ)
    (hv : v <+: (List.replicate K a.toWord).flatten)
    (hv₀ : v₀ <+: (List.replicate I c.toWord).flatten)
    (hvlong : 16 * a.toWord.length ≤ v.length)
    (hmax₀ : IsMaximalRankOccurrence n r B L₀ v₀ R₀)
    (hstart : L₀.length ≤ P.toWord.length + X.length)
    (hend : P.toWord.length + X.length + v.length ≤ L₀.length + v₀.length)
    (hcentral : (v₀.length : ℚ) ≤ κ * c.toWord.length)
    (hX : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 15 b.toWord).flatten <:+: X)
    (hY : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 15 b.toWord).flatten <:+: Y) :
    ¬HasLargeRankPower n r (κ + 31) H := by
  intro hbad
  obtain ⟨N, x, U, d, J, hxMax, hd, hx, hlarge⟩ := hbad.exists_maximal_occurrence
    m n hm hn hbound r hr hprev (κ + 31) (by linarith) H
  have hxlong : 16 * d.toWord.length ≤ x.length := by
    have hq := (mul_le_mul_of_nonneg_right (by linarith : (16 : ℚ) ≤ κ + 31) (Nat.cast_nonneg
        d.toWord.length)).trans hlarge.le
    exact_mod_cast hq
  have hHword := ((isMaximalRankOccurrence_iff n r H N x U).mp hxMax).2.1
  have hBword := ((isMaximalRankOccurrence_iff n r B L₀ v₀ R₀).mp hmax₀).2.1
  have htrace : B.toWord = N ++ x ++ (U ++ R₀) := by
    rw [← hH, hHword] at hBword
    simpa only [List.append_assoc] using hBword
  obtain ⟨L, u, R, b, M, hmax, hb, hu, hblen, hleft, hright, hxu⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound r hr hprev
      B N x (U ++ R₀) htrace d hd J hx hxlong
  have hprefixLen := congrArg List.length (hHword.symm.trans hH)
  simp only [List.length_append] at hprefixLen
  by_cases heq : L = L₀ ∧ u = v₀ ∧ R = R₀
  · have hxv₀ : x <:+: v₀ := by simpa only [heq.2.1] using hxu
    have hxc : x <:+: (List.replicate I c.toWord).flatten := hxv₀.trans hv₀.isInfix
    have hclen := rank_period_length_eq_of_long_overlap m n hm hn hbound r hr hprev
      d c hd hc x J I hx hxc hxlong
    have hlen : x.length ≤ v₀.length := by simpa only [heq.2.1] using hxu.length_le
    have hsmall : (x.length : ℚ) ≤ κ * d.toWord.length :=
      (Nat.cast_le.mpr hlen).trans (by simpa only [hclen] using hcentral)
    have hdnonneg : (0 : ℚ) ≤ d.toWord.length := Nat.cast_nonneg _
    rw [add_mul] at hlarge
    linarith only [hlarge, hsmall, hdnonneg]
  · have hmeet := (maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr hprev
      B L u R L₀ v₀ R₀ hmax hmax₀ heq b c hb hc M I hu hv₀).1
    have hstartBefore : L.length < L₀.length := by
      by_contra hnot
      rw [hblen] at hmeet
      omega
    have hstop : L.length + u.length < P.toWord.length + X.length + v.length := by
      by_contra hnot
      apply heq
      exact IsMaximalRankOccurrence.eq_of_contains_long_occurrence m n hm hn hbound r hprev B
        (P.toWord ++ X) v (Y ++ S.toWord) (by simpa only [List.append_assoc] using hword)
        a ha K hv hvlong L u R L₀ v₀ R₀ hmax hmax₀
        (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega)
    have hgeometry := noncentral_complement_intersection_lt_thirtyone m n hm hn hbound r hr hprev
      B P.toWord X v Y S.toWord L u R L₀ v₀ R₀ hword hmax hmax₀ heq a b ha hb K M hv hu
      hvlong hstart hend hX hY
    have hsmall := fractional_occurrence_lt_of_short_middle_before_end n r (by omega) hr κ 31
        (by omega)
      B P S b (X ++ v ++ Y) L u R (by simpa only [List.append_assoc] using hword) hP hb M hu
      ((isMaximalRankOccurrence_iff n r B L u R).mp hmax).2.1
      (by simpa only [List.length_append, Nat.add_assoc] using hgeometry.1)
      (by simp only [List.length_append]; omega)
    rw [hblen] at hsmall
    exact hlarge.not_ge (hsmall.le.trans' (Nat.cast_le.mpr hxu.length_le))

end BurnsideX.Proof
