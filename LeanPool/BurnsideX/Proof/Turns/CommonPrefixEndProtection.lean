/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.InteriorTransport
public import LeanPool.BurnsideX.Proof.Turns.EndpointUniqueness

/-! # A marked right crosser still reaches a retained prefix

The endpoint is protected by maximality and its actual unchanged START.
No comparison of period lengths or assumed long retained trace is needed.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem IsMaximalRankOccurrence.end_not_before_common_prefix
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (A B : FreeGroup (Fin m)) (P tailA tailB L u R M v S : List (Fin m × Bool))
    (hA : A.toWord = P ++ tailA) (hB : B.toWord = P ++ tailB)
    (hMaxA : IsMaximalRankOccurrence n s A L u R)
    (hMaxB : IsMaximalRankOccurrence n s B M v S)
    (hStart : L.length = M.length) (hCross : P.length ≤ L.length + u.length) :
    P.length ≤ M.length + v.length := by
  by_contra hNot
  obtain ⟨rest, _hne, _hCut, _hTail, hBack⟩ :=
    exists_maximalRankOccurrence_in_common_prefix m n hm hn hbound s hprev
      B A P tailB tailA M v S hB hA hMaxB (lt_of_not_ge hNot)
  have hEq := maximalRankOccurrence_start_injOn n s A
    (x₁ := (L, u, R)) (x₂ := (M, v, rest ++ tailA)) hMaxA hBack hStart
  have hBody := congrArg (fun x => x.2.1.length) hEq
  dsimp only at hBody
  omega

end BurnsideX.Proof
