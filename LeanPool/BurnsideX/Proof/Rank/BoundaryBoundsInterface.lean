/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Definitions

/-! # Low-layer boundary criterion for immediate canonicality -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A positioned maximal mark with an actual aligned period and the initial
family's 78-period length floor. This uses the low-layer raw maximal predicate. -/
@[reducible] def IsCountedRankMark {m : ℕ} (n r : ℕ) (A : FreeGroup (Fin m))
    (occ : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (a : FreeGroup (Fin m)) : Prop :=
  StageRaw.maximal m n r (StageRaw.input n r) A occ.1 occ.2.1 occ.2.2 ∧
    a ^ n ∈ relators n r ∧
    ∃ K : ℕ, occ.2.1 <+: (List.replicate K a.toWord).flatten ∧
      78 * a.toWord.length ≤ occ.2.1.length

/-- All rank powers lie below the endpoint bound. Only counted maximal marks
with a counted mark on each side are subject to the sharper interior bound. -/
@[reducible] def RankPowerBoundaryBounds {m : ℕ} (n r interior : ℕ)
    (A : FreeGroup (Fin m)) : Prop :=
  ¬HasLargeRankPower n r 180 A ∧
    ∀ occ a, IsCountedRankMark n r A occ a →
      (∃ prev b, IsCountedRankMark n r A prev b ∧ prev.1.length < occ.1.length) →
      (∃ next c, IsCountedRankMark n r A next c ∧ occ.1.length < next.1.length) →
      occ.2.1.length ≤ interior * a.toWord.length

end BurnsideX.Proof
