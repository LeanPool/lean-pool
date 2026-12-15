/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.BoundaryCorrespondence

/-! # A shared long prefix trace fixes a maximal occurrence's left context -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Maximal extensions of the same positioned long trace in two words
sharing their prefix through that trace have the same starting context.
Their right ends may differ. The proof compares the earlier of the two starts
and uses maximality in the other word. -/
theorem maximal_left_context_eq_of_common_prefix_trace (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (P x R S M u T N v U : List (Fin m × Bool)) (K : ℕ)
    (hA : A.toWord = P ++ x ++ R) (hB : B.toWord = P ++ x ++ S)
    (hx : x <+: (List.replicate K a.toWord).flatten) (hlong : 16 * a.toWord.length ≤ x.length)
    (hmaxA : IsMaximalRankOccurrence n r A M u T)
    (hmaxB : IsMaximalRankOccurrence n r B N v U)
    (hstartA : M.length ≤ P.length) (hendA : P.length + x.length ≤ M.length + u.length)
    (hstartB : N.length ≤ P.length) (hendB : P.length + x.length ≤ N.length + v.length) :
    M = N := by
  have oriented (A B : FreeGroup (Fin m)) (R S M u T N v U : List (Fin m × Bool))
      (hA : A.toWord = P ++ x ++ R) (hB : B.toWord = P ++ x ++ S)
      (hmaxA : IsMaximalRankOccurrence n r A M u T)
      (hmaxB : IsMaximalRankOccurrence n r B N v U)
      (hstartA : M.length ≤ P.length) (hendA : P.length + x.length ≤ M.length + u.length)
      (hendB : P.length + x.length ≤ N.length + v.length) (hNM : N.length ≤ M.length) : N = M := by
    have hwordA := ((isMaximalRankOccurrence_iff n r A M u T).mp hmaxA).2.1
    obtain ⟨s, t, hP, _, hu⟩ := exists_pieces_of_literal_interval_containment
      A.toWord P x R M u T hA hwordA hstartA hendA
    have hxU : x <:+: u := ⟨s, t, hu.symm⟩
    obtain ⟨b, J, hb, hperiod, hblen⟩ := hmaxA.exists_period_length_eq_of_long_infix
      m n hm hn hbound r hprev A M u T a ha x K hx hlong hxU
    have hmax' : IsMaximalRankOccurrence n r A M ((s ++ x) ++ t) T := by
      simpa only [hu, List.append_assoc] using hmaxA
    have hperiod' : (s ++ x) ++ t <+: (List.replicate J b.toWord).flatten := by
      simpa only [hu, List.append_assoc] using hperiod
    have hwordB : B.toWord = M ++ (s ++ x) ++ S := by
      rw [hB, hP]
      simp only [List.append_assoc]
    have hPlen := congrArg List.length hP
    simp only [List.length_append] at hPlen
    exact hmax'.left_eq_of_shared_long_prefix m n hm hn hbound r hr hprev
      A B M (s ++ x) t T S N v U hwordB hmaxB b hb J hperiod'
      (by rw [hblen, List.length_append]; omega) hNM (by simp only [List.length_append]; omega)
  by_cases hNM : N.length ≤ M.length
  · exact (oriented A B R S M u T N v U hA hB hmaxA hmaxB hstartA hendA hendB hNM).symm
  · exact oriented B A S R N v U M u T hB hA hmaxB hmaxA hstartB hendB hendA (by omega)

end BurnsideX.Proof
