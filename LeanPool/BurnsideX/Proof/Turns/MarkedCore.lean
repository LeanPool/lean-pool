/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Alignment
public import LeanPool.BurnsideX.ART.Word.ProtectedCore

/-! # Choosing fixed long marked traces for an initial occurrence family -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Reserve thirty-one periods at both ends of a long occurrence and align
the remaining core's rank period at its actual start. No new paper object
is implemented: these are witnesses used in the transport proof. -/
theorem exists_rank_occurrence_protected_core (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (u : List (Fin m × Bool)) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten) (hlo : 78 * a.toWord.length ≤ u.length) :
    ∃ P w Q : List (Fin m × Bool), ∃ b : FreeGroup (Fin m),
      u = P ++ w ++ Q ∧ P.length = 31 * a.toWord.length ∧ Q.length = 31 * a.toWord.length ∧
      b ^ n ∈ relators n r ∧ b.toWord.length = a.toWord.length ∧
      (∃ J : ℕ, w <+: (List.replicate J b.toWord).flatten) ∧ 16 * a.toWord.length ≤ w.length := by
  obtain ⟨P, w, Q, hword, hP, hQ, hlong⟩ := exists_protected_middle u a.toWord.length hlo
  have hw : w <:+: u := ⟨P, Q, hword.symm⟩
  obtain ⟨b, J, hb, hblen, hperiod⟩ := exists_aligned_rank_period m n hm hn hbound r hr hprev
    a ha w K (hw.trans hu.isInfix)
  exact ⟨P, w, Q, b, hword, hP, hQ, hb, hblen, ⟨J, hperiod⟩, hlong⟩

end BurnsideX.Proof
