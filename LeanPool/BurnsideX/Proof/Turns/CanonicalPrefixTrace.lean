/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.BoundaryCorrespondence
public import LeanPool.BurnsideX.Proof.Turns.ComplementIntersection

/-! # A long occurrence retained when a prefix is canonicalized -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The prefix triangle can remove fewer than fifteen periods from a
positioned long trace. The retained trace keeps the entire original left
context, even when the cut lies beyond the trace. -/
theorem exists_retained_trace_in_canonical_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A P a : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (hP : P.toWord <+: A.toWord) (ha : a ^ n ∈ relators n r)
    (L x T : List (Fin m × Bool)) (K : ℕ)
    (hword : P.toWord = L ++ x ++ T)
    (hx : x <+: (List.replicate K a.toWord).flatten)
    (hlong : 31 * a.toWord.length ≤ x.length) :
    ∃ z t V : List (Fin m × Bool), x = z ++ t ∧
      (rankCanonicalForm n (r - 1) P).toWord = L ++ z ++ V ∧
      x.length < z.length + 15 * a.toWord.length ∧
      16 * a.toWord.length ≤ z.length := by
  obtain ⟨p, d₁, d₃, htri, hcut, hcan⟩ :=
    (hprev (r - 1) le_rfl).prefix_triangle A hA P hP
  have hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 15 b.toWord).flatten <:+: d₁.toWord := by
    intro b hb
    exact (isPowerFreeModulo_iff n (r - 1) 15 d₁).mp htri.free.1 b
      (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1
      (relator_not_mem_earlier_of_definition n r (by omega) hr (b ^ n) hb)
  have hside := rank_fractional_interval_intersection_lt m n hm hn hbound r hr hprev
    a ha K 15 (by omega) P.toWord L x T p.toWord d₁.toWord [] hword
      (by simpa only [List.append_nil] using hcut) hx hfree
  have hlen := congrArg List.length (hword.symm.trans hcut)
  simp only [List.length_append] at hlen
  let z := x.take (p.toWord.length - L.length)
  let t := x.drop (p.toWord.length - L.length)
  have hzt : x = z ++ t := (List.take_append_drop _ x).symm
  have hzlen : z.length = min (p.toWord.length - L.length) x.length := List.length_take
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hstart : L.length ≤ p.toWord.length := by omega
  have hlongz : 16 * a.toWord.length ≤ z.length := by omega
  have hpref : L ++ z <+: P.toWord := by
    rw [hword, hzt]
    exact ⟨t ++ T, by simp only [List.append_assoc]⟩
  obtain ⟨V, hV⟩ := List.prefix_of_prefix_length_le hpref
    (show p.toWord <+: P.toWord from ⟨d₁.toWord, hcut.symm⟩)
    (by simp only [List.length_append]; omega)
  refine ⟨z, t, V ++ d₃.toWord, hzt, ?_, ?_, hlongz⟩
  · rw [hcan, ← hV]
    simp only [List.append_assoc]
  · omega

/-- Canonicalizing a prefix containing at least 31 periods preserves the
starting cut of the original maximal occurrence. Its maximal prolongation
has the original aligned root and loses fewer than fifteen periods. -/
theorem exists_maximal_occurrence_in_canonical_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A P a : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (hP : P.toWord <+: A.toWord) (ha : a ^ n ∈ relators n r)
    (L x y R T : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L (x ++ y) R)
    (hperiod : x ++ y <+: (List.replicate K a.toWord).flatten)
    (hword : P.toWord = L ++ x ++ T)
    (hlong : 31 * a.toWord.length ≤ x.length) :
    ∃ v S : List (Fin m × Bool), ∃ J : ℕ,
      IsMaximalRankOccurrence n r (rankCanonicalForm n (r - 1) P) L v S ∧
      v <+: (List.replicate J a.toWord).flatten ∧
      x.length < v.length + 15 * a.toWord.length := by
  have hx := (List.prefix_append x y).trans hperiod
  obtain ⟨z, t, V, hzt, hret, hloss, hzlong⟩ :=
    exists_retained_trace_in_canonical_prefix m n hm hn hbound r hr hprev A P a hA hP ha
      L x T K hword hx hlong
  have hz : z <+: (List.replicate K a.toWord).flatten :=
    (show z <+: x from ⟨t, hzt.symm⟩).trans hx
  obtain ⟨M, v, S, b, J, hmaxV, hb, hv, _, hstart, hend, _⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound r hr hprev
      (rankCanonicalForm n (r - 1) P) L z V hret a ha K hz hzlong
  have hmax' : IsMaximalRankOccurrence n r A L (z ++ (t ++ y)) R := by
    simpa only [hzt, List.append_assoc] using hmax
  have hperiod' : z ++ (t ++ y) <+: (List.replicate K a.toWord).flatten := by
    simpa only [hzt, List.append_assoc] using hperiod
  have hML := hmax'.left_eq_of_shared_long_prefix m n hm hn hbound r hr hprev A
    (rankCanonicalForm n (r - 1) P) L z (t ++ y) R V M v S hret hmaxV a ha K
      hperiod' hzlong hstart hend
  rw [hML] at hmaxV hend
  have hnewWord := ((isMaximalRankOccurrence_iff n r _ L v S).mp hmaxV).2.1
  have htail : z ++ V = v ++ S := by
    apply List.append_cancel_left (as := L)
    simpa only [List.append_assoc] using hret.symm.trans hnewWord
  have hzv : z <+: v := List.prefix_of_prefix_length_le (List.prefix_append z V)
    ⟨S, htail.symm⟩ (by omega)
  have hroot := eq_of_aligned_rank_periods_long n r (by omega) hr a b ha hb z K J hz
    (hzv.trans hv) hzlong
  exact ⟨v, S, J, hmaxV, by simpa only [hroot] using hv, by omega⟩

end BurnsideX.Proof
