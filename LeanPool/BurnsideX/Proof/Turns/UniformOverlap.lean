/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.OverlapBounds

/-! # Overlap bounds measured in either participating period -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Distinct aligned roots have common prefixes shorter than sixteen copies
of either root, without choosing an ordering of their period lengths. -/
theorem rank_period_common_prefix_lt_sixteen_both {m : ℕ} (n r : ℕ)
    (hn : 16 ≤ n) (hr : 0 < r) (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r) (hne : a ≠ b)
    (c : List (Fin m × Bool)) (K M : ℕ)
    (hca : c <+: (List.replicate K a.toWord).flatten)
    (hcb : c <+: (List.replicate M b.toWord).flatten) :
    c.length < 16 * a.toWord.length ∧ c.length < 16 * b.toWord.length := by
  by_cases hlen : a.toWord.length ≤ b.toWord.length
  · have h := rank_period_common_prefix_length_lt n r hn hr a b ha hb hne hlen c K M hca hcb
    constructor <;> omega
  · have h := rank_period_common_prefix_length_lt n r hn hr b a hb ha hne.symm
      (by omega) c M K hcb hca
    constructor <;> omega

/-- A crossing overlap is short in the measure of either occurrence. Root
alignment is performed at the overlap; if it gives equal roots, a full-period
overlap would prolong the original maximal occurrence. -/
theorem IsMaximalRankOccurrence.overlap_lt_sixteen_both
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (P s c t R : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A P (s ++ c) (t ++ R))
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K M : ℕ) (hfirst : s ++ c <+: (List.replicate K a.toWord).flatten)
    (hsecond : c ++ t <+: (List.replicate M b.toWord).flatten) (ht : t ≠ []) :
    c.length < 16 * a.toWord.length ∧ c.length < 16 * b.toWord.length := by
  have hr := ((isMaximalRankOccurrence_iff n r A P (s ++ c) (t ++ R)).mp hmax).1
  have hcfactor : c <:+: (List.replicate K a.toWord).flatten :=
    (show c <:+: s ++ c from ⟨s, [], by simp only [List.append_nil]⟩).trans hfirst.isInfix
  obtain ⟨a', N, ha', halen, hca'⟩ := exists_aligned_rank_period
    m n hm hn hbound r hr hprev a ha c K hcfactor
  have hcb : c <+: (List.replicate M b.toWord).flatten := (List.prefix_append c t).trans hsecond
  by_cases heq : a' = b
  · by_cases hshort : c.length < a.toWord.length
    · have hlen : b.toWord.length = a.toWord.length := by simpa only [heq] using halen
      constructor <;> omega
    · have hsecondPeriod : List.HasPeriod (c ++ t) a.toWord.length := by
        have h := (hasPeriod_flatten_replicate b.toWord M).infix hsecond.isInfix
        simpa only [← heq, halen] using h
      have han : a.toWord ≠ [] := fun h =>
        (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp h)
      have hunion : A.toWord = P ++ (s ++ c ++ t) ++ R := by
        simpa only [List.append_assoc] using
          (((isMaximalRankOccurrence_iff n r A P (s ++ c) (t ++ R)).mp hmax).2.1)
      exact False.elim (ht (hmax.right_extension_eq_nil A P s c t (t ++ R) R
        a ha han K hfirst hsecondPeriod (by omega) hunion))
  · have h := rank_period_common_prefix_lt_sixteen_both n r (by omega) hr
      a' b ha' hb heq c N M hca' hcb
    simpa only [halen] using h

end BurnsideX.Proof
