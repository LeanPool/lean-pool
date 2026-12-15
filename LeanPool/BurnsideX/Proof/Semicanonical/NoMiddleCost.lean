/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.RetainedSuffixCost

/-! # Cost decrease for both no-middle turn outputs -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Both no-middle output forms decrease the cost. The displayed right tail
is compared with the actual old right context before any credit is assigned. -/
theorem rankOccurrenceCost_decreases_of_no_middle_output (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (L u R P X Y q b : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hP : P <+: L) (hwordB : B.toWord = P ++ X ++ Y ++ q)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K k s : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (hbshort : b.length < a.toWord.length) (hsk : s ≤ k) (hs : s < 30)
    (hq : q <:+ (List.replicate s a.toWord).flatten ++ b ++ R)
    (hcounted : (78 : ℚ) * a.toWord.length ≤ u.length)
    (hlarge : (n : ℚ) / 2 + 9 * 15 < (u.length : ℚ) / a.toWord.length)
    (hX : ∀ c : FreeGroup (Fin m), c ^ n ∈ relators n r →
      ¬(List.replicate 15 c.toWord).flatten <:+: X)
    (hY : ∀ c : FreeGroup (Fin m), c ^ n ∈ relators n r →
      ¬(List.replicate 15 c.toWord).flatten <:+: Y) :
    rankOccurrenceCost n r B + 1 ≤ rankOccurrenceCost n r A := by
  have hRsuffix : R <:+ (List.replicate s a.toWord).flatten ++ b ++ R := List.suffix_append _ _
  by_cases hshort : q.length ≤ R.length
  · obtain ⟨E, hE⟩ := List.suffix_of_suffix_length_le hq hRsuffix hshort
    obtain ⟨D, hD⟩ := hP
    have hAword := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
    apply rankOccurrenceCost_free_middle_decreases m n hm hn hbound r hr hprev A B P D u E q
        (X ++ Y)
      (by simpa only [hD, hE, List.append_assoc] using hAword)
      (by simpa only [List.append_assoc] using hwordB)
      (by simpa only [hD, hE] using hmax) a ha K hu hcounted hlarge
    intro c hc h46
    have h30 := not_replicate_infix_append c.toWord X Y 15 15 (hX c hc) (hY c hc)
    exact h30 ((flatten_replicate_prefix c.toWord (show 30 ≤ 46 by omega)).isInfix.trans h46)
  · obtain ⟨t, ht⟩ := List.suffix_of_suffix_length_le hRsuffix hq (by omega)
    obtain ⟨W, hW⟩ := hq
    have htsuffix : t <:+ (List.replicate s a.toWord).flatten ++ b := by
      refine ⟨W, ?_⟩
      apply List.append_cancel_right (bs := R)
      simpa only [← ht, List.append_assoc] using hW
    have htail : (List.replicate s a.toWord).flatten ++ b <:+ u := by
      refine ⟨(List.replicate (k - s) a.toWord).flatten, ?_⟩
      rw [hdecomp, ← List.append_assoc, ← List.flatten_append, ← List.replicate_add,
        Nat.sub_add_cancel hsk]
    have htlen := htsuffix.length_le
    simp only [List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, Nat.cast_id] at htlen
    have hmul := Nat.mul_le_mul_right a.toWord.length (show s ≤ 29 by omega)
    have htshort : t.length < 30 * a.toWord.length := by omega
    exact rankOccurrenceCost_decreases_of_short_retained_suffix m n hm hn hbound r hr hprev
      A B L u R P X Y t hmax hP (by simpa only [← ht, List.append_assoc] using hwordB)
      a ha K hu (htsuffix.trans htail) htshort hcounted hlarge hX hY

end BurnsideX.Proof
