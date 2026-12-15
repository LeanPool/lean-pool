/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.MaximalIntersection
public import LeanPool.BurnsideX.Proof.Turns.FreeFragments
public import LeanPool.BurnsideX.ART.Word.OccurrenceIntersection

/-! # Other occurrences meet a retained-complement middle in fewer than 31 periods -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Power exclusion bounds the actual positioned intersection with a word,
including disjoint intervals. -/
theorem rank_fractional_interval_intersection_lt (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r) (K q : ℕ) (hq : 0 < q)
    (w L u R P Q S : List (Fin m × Bool))
    (hword : w = L ++ u ++ R) (hcontext : w = P ++ Q ++ S)
    (hu : u <+: (List.replicate K b.toWord).flatten)
    (hfree : ∀ c : FreeGroup (Fin m), c ^ n ∈ relators n r →
      ¬(List.replicate q c.toWord).flatten <:+: Q) :
    min (L.length + u.length) (P.length + Q.length) - max L.length P.length < q *
        b.toWord.length := by
  have hbpos : 0 < b.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hqpos := Nat.mul_pos hq hbpos
  by_cases hleft : P.length ≤ L.length + u.length
  · by_cases hright : L.length ≤ P.length + Q.length
    · obtain ⟨x, y, z, hU, hyQ, hxpos, hypos⟩ := exists_positioned_middle_intersection
        w L u R P Q S hword hcontext hleft hright
      have hyperiod : y <:+: (List.replicate K b.toWord).flatten :=
        (show y <:+: u from ⟨x, z, hU.symm⟩).trans hu.isInfix
      have hshort := rank_fractional_infix_length_lt_of_rank_power_free
        m n hm hn hbound r hr hprev b hb q K Q y hfree hyQ hyperiod
      omega
    · omega
  · omega

/-- A maximal occurrence different from the maximal extension of a retained
sixteen-period middle cannot span that middle. Its intersection with the
middle and the two 15-free triangle fragments has measure below 31. -/
theorem noncentral_complement_intersection_lt_thirtyone (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (P X v Y S L u R L₀ v₀ R₀ : List (Fin m × Bool))
    (hword : A.toWord = P ++ X ++ v ++ Y ++ S)
    (huMax : IsMaximalRankOccurrence n r A L u R)
    (hvMax : IsMaximalRankOccurrence n r A L₀ v₀ R₀)
    (hne : ¬(L = L₀ ∧ u = v₀ ∧ R = R₀))
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J : ℕ) (hv : v <+: (List.replicate K a.toWord).flatten)
    (hu : u <+: (List.replicate J b.toWord).flatten)
    (hvlong : 16 * a.toWord.length ≤ v.length)
    (hstart : L₀.length ≤ P.length + X.length)
    (hend : P.length + X.length + v.length ≤ L₀.length + v₀.length)
    (hX : ∀ c : FreeGroup (Fin m), c ^ n ∈ relators n r →
      ¬(List.replicate 15 c.toWord).flatten <:+: X)
    (hY : ∀ c : FreeGroup (Fin m), c ^ n ∈ relators n r →
      ¬(List.replicate 15 c.toWord).flatten <:+: Y) :
    min (L.length + u.length) (P.length + X.length + v.length + Y.length) -
        max L.length P.length < 31 * b.toWord.length ∧
      ¬(L.length ≤ P.length ∧ P.length + X.length + v.length + Y.length ≤ L.length + u.length) := by
  have hnot : ¬(L.length ≤ P.length + X.length ∧
      P.length + X.length + v.length ≤ L.length + u.length) := by
    intro hcontains
    apply hne
    exact IsMaximalRankOccurrence.eq_of_contains_long_occurrence m n hm hn hbound r hprev A
      (P ++ X) v (Y ++ S) (by simpa only [List.append_assoc] using hword)
      a ha K hv hvlong L u R L₀ v₀ R₀ huMax hvMax
      (by simpa only [List.length_append] using hcontains.1)
      (by simpa only [List.length_append] using hcontains.2)
      (by simpa only [List.length_append] using hstart)
      (by simpa only [List.length_append] using hend)
  obtain ⟨_, _, ⟨c, N, hc, hv₀⟩, _⟩ := (isMaximalRankOccurrence_iff n r A L₀ v₀ R₀).mp hvMax
  have hmeet := (maximal_rank_occurrence_intersection_lt_sixteen
    m n hm hn hbound r hr hprev A L u R L₀ v₀ R₀ huMax hvMax hne b c hb hc J N hu hv₀).1
  have hseed : min (L.length + u.length) (P.length + X.length + v.length) -
      max L.length (P.length + X.length) < 16 * b.toWord.length := by omega
  have hw := ((isMaximalRankOccurrence_iff n r A L u R).mp huMax).2.1
  have hleft := rank_fractional_interval_intersection_lt m n hm hn hbound r hr hprev b hb J 15
    (by omega) A.toWord L u R P X (v ++ Y ++ S) hw
      (by simpa only [List.append_assoc] using hword) hu hX
  have hright := rank_fractional_interval_intersection_lt m n hm hn hbound r hr hprev b hb J 15
    (by omega) A.toWord L u R (P ++ X ++ v) Y S hw hword hu hY
  simp only [List.length_append] at hright
  constructor
  · by_cases hbefore : L.length ≤ P.length + X.length
    · have hstop : L.length + u.length < P.length + X.length + v.length := by omega
      omega
    · omega
  · intro hspan
    exact hnot ⟨by omega, by omega⟩

end BurnsideX.Proof
