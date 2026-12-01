/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FreeFragments
public import LeanPool.BurnsideX.ART.Word.OccurrenceIntersection

/-! # A sixteen-period trace meets a longer middle in a whole period -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The trace cannot lie in a free cap or cross BOTH caps, since the
middle is longer than the trace. The one remaining cap contributes less
than fifteen periods, leaving a whole period in the actual middle. -/
theorem sixteen_period_trace_middle_intersection (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (A D P E a : FreeGroup (Fin m))
    (hword : A.toWord = D.toWord ++ P.toWord ++ E.toWord)
    (hD : IsPowerFreeModulo n (s - 1) 15 D)
    (hE : IsPowerFreeModulo n (s - 1) 15 E)
    (ha : a ^ n ∈ relators n s) (Y z T : List (Fin m × Bool))
    (htrace : A.toWord = Y ++ z ++ T) (K : ℕ)
    (hz : z <+: (List.replicate K a.toWord).flatten)
    (hzlen : z.length = 16 * a.toWord.length)
    (hPlong : 16 * a.toWord.length < P.toWord.length) :
    a.toWord.length ≤
      min (Y.length + z.length) (D.toWord.length + P.toWord.length) -
        max Y.length D.toWord.length := by
  have htotal := congrArg List.length hword
  have htotal' := congrArg List.length htrace
  simp only [List.length_append] at htotal htotal'
  have hleft : D.toWord.length ≤ Y.length + z.length := by
    by_contra hbefore
    have hzD : z <:+: D.toWord := isInfix_of_literal_interval_containment
      A.toWord Y z T [] D.toWord (P.toWord ++ E.toWord) htrace
      (by simpa only [List.nil_append, List.append_assoc] using hword)
      (by simp only [List.length_nil]; omega) (by simp only [List.length_nil]; omega)
    have hshort := rank_fractional_infix_length_lt_of_powerFreeModulo
      m n hm hn hbound s hs hprev a D ha 15 K hD z hzD hz.isInfix
    omega
  have hright : Y.length ≤ D.toWord.length + P.toWord.length := by
    by_contra hafter
    have hzE : z <:+: E.toWord := isInfix_of_literal_interval_containment
      A.toWord Y z T (D.toWord ++ P.toWord) E.toWord [] htrace
      (by simpa only [List.append_nil] using hword)
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
    have hshort := rank_fractional_infix_length_lt_of_powerFreeModulo
      m n hm hn hbound s hs hprev a E ha 15 K hE z hzE hz.isInfix
    omega
  obtain ⟨x, y, t, hparts, hx, _, ht, hxpos, hypos⟩ :=
    exists_positioned_three_intersection A.toWord Y z T D.toWord P.toWord E.toWord
      htrace hword hleft hright
  have hxz : x <:+: z := by rw [hparts]; exact List.infix_append_left.trans List.infix_append_left
  have htz : t <:+: z := by rw [hparts]; exact List.infix_append_right
  have hxshort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound s hs hprev a D ha 15 K hD x hx (hxz.trans hz.isInfix)
  have htshort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound s hs hprev a E ha 15 K hE t ht (htz.trans hz.isInfix)
  have hlen := congrArg List.length hparts
  simp only [List.length_append] at hlen
  have hone : x.length = 0 ∨ t.length = 0 := by omega
  rcases hone with hxzero | htzero <;> omega

end BurnsideX.Proof
