/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.TraceTransport
public import LeanPool.BurnsideX.ART.Word.OccurrenceCrossing

/-! # Old boundary credits at any counting threshold of at least sixteen -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A prefix trace reaching the supplied counting threshold has a counted maximal extension in
the old word. Its start is strictly before the common-prefix boundary, so it
cannot be the turned occurrence when that occurrence starts at or after it. -/
theorem exists_old_credit_of_prefix_trace_at_least (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (threshold : ℕ) (hthreshold : 16 ≤ threshold)
    (A : FreeGroup (Fin m)) (P T L x : List (Fin m × Bool))
    (hword : A.toWord = P ++ T) (hP : P = L ++ x)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hx : x <+: (List.replicate K a.toWord).flatten)
    (hlong : threshold * a.toWord.length ≤ x.length) :
    ∃ L' v R' : List (Fin m × Bool), ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
      IsMaximalRankOccurrence n r A L' v R' ∧ b ^ n ∈ relators n r ∧
      v <+: (List.replicate J b.toWord).flatten ∧ b.toWord.length = a.toWord.length ∧
      L'.length ≤ L.length ∧ P.length ≤ L'.length + v.length ∧
      L'.length < P.length ∧ threshold * b.toWord.length ≤ v.length := by
  have hthresholdMul : 16 * a.toWord.length ≤ threshold * a.toWord.length :=
    Nat.mul_le_mul_right _ hthreshold
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hw : A.toWord = L ++ x ++ T := by rw [hword, hP]
  obtain ⟨L', v, R', b, J, hmax, hb, hv, hlen, hstart, hend, hsub⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound r hr
      hprev A L x T hw a ha K hx (by omega)
  have hPlen : P.length = L.length + x.length := by rw [hP, List.length_append]
  have hxlen := hsub.length_le
  refine ⟨L', v, R', b, J, hmax, hb, hv, hlen, hstart, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [hlen]
    omega

/-- A suffix trace reaching the supplied counting threshold has a counted old maximal
extension ending strictly after the common-suffix boundary. The aligned root
may rotate, but its length and the measure denominator are retained. -/
theorem exists_old_credit_of_suffix_trace_at_least (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (threshold : ℕ) (hthreshold : 16 ≤ threshold)
    (A : FreeGroup (Fin m)) (T Q x R : List (Fin m × Bool))
    (hword : A.toWord = T ++ Q) (hQ : Q = x ++ R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hx : x <:+: (List.replicate K a.toWord).flatten)
    (hlong : threshold * a.toWord.length ≤ x.length) :
    ∃ L' v R' : List (Fin m × Bool), ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
      IsMaximalRankOccurrence n r A L' v R' ∧ b ^ n ∈ relators n r ∧
      v <+: (List.replicate J b.toWord).flatten ∧ b.toWord.length = a.toWord.length ∧
      L'.length ≤ T.length ∧ T.length + x.length ≤ L'.length + v.length ∧
      T.length < L'.length + v.length ∧ threshold * b.toWord.length ≤ v.length := by
  have hthresholdMul : 16 * a.toWord.length ≤ threshold * a.toWord.length :=
    Nat.mul_le_mul_right _ hthreshold
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  obtain ⟨c, N, hc, hclen, hxc⟩ := exists_aligned_rank_period m n hm hn hbound r hr
    hprev a ha x K hx
  have hw : A.toWord = T ++ x ++ R := by
    simpa only [hQ, List.append_assoc] using hword
  obtain ⟨L', v, R', b, J, hmax, hb, hv, hlen, hstart, hend, hsub⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound r hr
      hprev A T x R hw c hc N hxc (by rw [hclen]; omega)
  have hblen := hlen.trans hclen
  have hxlen := hsub.length_le
  refine ⟨L', v, R', b, J, hmax, hb, hv, hblen, hstart, hend, ?_, ?_⟩
  · omega
  · rw [hblen]
    omega

/-- A new maximal occurrence reaching the supplied threshold before the common
prefix cut supplies an actual counted old occurrence across that cut. -/
theorem exists_old_credit_at_prefix_cut_at_least (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (threshold : ℕ) (hthreshold : 16 ≤ threshold)
    (A B : FreeGroup (Fin m)) (P T₁ T₂ L u R : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ T₁) (hwordB : B.toWord = P ++ T₂)
    (hmax : IsMaximalRankOccurrence n r B L u R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hcross : P.length ≤ L.length + u.length)
    (hlong : L.length + threshold * a.toWord.length ≤ P.length) :
    ∃ L' v R' : List (Fin m × Bool), ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
      IsMaximalRankOccurrence n r A L' v R' ∧ b ^ n ∈ relators n r ∧
      v <+: (List.replicate J b.toWord).flatten ∧ b.toWord.length = a.toWord.length ∧
      L'.length < P.length ∧ P.length ≤ L'.length + v.length ∧
      threshold * b.toWord.length ≤ v.length ∧ P.length - L.length ≤ v.length := by
  have hw := ((isMaximalRankOccurrence_iff n r B L u R).mp hmax).2.1
  have htotal := congrArg List.length hw
  have htotal' := congrArg List.length hwordB
  simp only [List.length_append] at htotal htotal'
  obtain ⟨x, y, t, hP, hU, _, _⟩ := exists_pieces_of_crossing_literal_intervals
    B.toWord L u R P T₂ [] hw (by simpa only [List.append_nil] using hwordB)
      (by omega) (by omega) hcross
  have hx : x <+: (List.replicate K a.toWord).flatten :=
    (show x <+: u from ⟨y, hU.symm⟩).trans hu
  have hxlen := congrArg List.length hP
  simp only [List.length_append] at hxlen
  obtain ⟨L', v, R', b, J, hm', hb, hv, hlen, hleft, hend, hstart, hcounted⟩ :=
    exists_old_credit_of_prefix_trace_at_least m n hm hn hbound r hr hprev threshold hthreshold A
        P T₁ L x
      hwordA hP a ha K hx (by omega)
  have hsub : x <:+: v := isInfix_of_literal_interval_containment
    A.toWord L x T₁ L' v R' (by rw [hwordA, hP])
      ((isMaximalRankOccurrence_iff n r A L' v R').mp hm').2.1
      hleft
      (by omega)
  exact ⟨L', v, R', b, J, hm', hb, hv, hlen, hstart, hend, hcounted,
    by have h := hsub.length_le; omega⟩

/-- The corresponding credit at a common suffix cut retains the old cut's
position rather than confusing it with the shifted position in the new word. -/
theorem exists_old_credit_at_suffix_cut_at_least (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (threshold : ℕ) (hthreshold : 16 ≤ threshold)
    (A B : FreeGroup (Fin m)) (T₁ T₂ S L u R : List (Fin m × Bool))
    (hwordA : A.toWord = T₁ ++ S) (hwordB : B.toWord = T₂ ++ S)
    (hmax : IsMaximalRankOccurrence n r B L u R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hcross : L.length ≤ T₂.length)
    (hlong : T₂.length + threshold * a.toWord.length ≤ L.length + u.length) :
    ∃ L' v R' : List (Fin m × Bool), ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
      IsMaximalRankOccurrence n r A L' v R' ∧ b ^ n ∈ relators n r ∧
      v <+: (List.replicate J b.toWord).flatten ∧ b.toWord.length = a.toWord.length ∧
      L'.length ≤ T₁.length ∧ T₁.length < L'.length + v.length ∧
      threshold * b.toWord.length ≤ v.length ∧ L.length + u.length - T₂.length ≤ v.length := by
  have hw := ((isMaximalRankOccurrence_iff n r B L u R).mp hmax).2.1
  obtain ⟨t, y, x, hL, hT, hU, hS⟩ := exists_pieces_of_crossing_literal_intervals
    B.toWord [] T₂ S L u R (by simpa only [List.nil_append] using hwordB) hw
      (by simp only [List.length_nil]; omega)
      (by simpa only [List.length_nil, Nat.zero_add] using hlong.trans' (Nat.le_add_right _ _))
      (by simpa only [List.length_nil, Nat.zero_add] using hcross)
  have hTlen := congrArg List.length hT
  have hUlen := congrArg List.length hU
  have htlen : t.length = L.length := by
    have h := congrArg List.length hL
    simpa only [List.length_nil, List.length_append, Nat.zero_add] using h.symm
  simp only [List.length_append] at hTlen hUlen
  have hx : x <:+: (List.replicate K a.toWord).flatten :=
    (show x <:+: u from ⟨y, [], by simpa only [List.append_nil] using hU.symm⟩).trans hu.isInfix
  obtain ⟨L', v, R', b, J, hm', hb, hv, hlen, hstart, hend, hstrict, hcounted⟩ :=
    exists_old_credit_of_suffix_trace_at_least m n hm hn hbound r hr hprev threshold hthreshold A
        T₁ S x R
      hwordA hS a ha K hx (by omega)
  have hsub : x <:+: v := isInfix_of_literal_interval_containment
    A.toWord T₁ x R L' v R' (by simpa only [hS, List.append_assoc] using hwordA)
      ((isMaximalRankOccurrence_iff n r A L' v R').mp hm').2.1 hstart hend
  exact ⟨L', v, R', b, J, hm', hb, hv, hlen, hstart, hstrict, hcounted,
    by have h := hsub.length_le; omega⟩

end BurnsideX.Proof
