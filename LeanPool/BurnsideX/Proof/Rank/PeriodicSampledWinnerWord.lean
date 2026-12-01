/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicNoInteriorOutputCuts
public import LeanPool.BurnsideX.Proof.Rank.PeriodicInteriorOutputCuts

/-! # One actual winner template on sampled primitive-period inputs

Only the displayed inputs at step*N are assumed canonical and bounded.
Both geometric cases preserve the same physical sample difference.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem exists_sampled_rank_periodic_winner_word (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (a L R : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
    (step : ℕ) (hStep : 0 < step) (Nbase : ℕ) (hbase : 15 ≤ Nbase)
    (hscan : ∀ N, Nbase ≤ N →
      FreeGroup.IsReduced (L.toWord ++ (List.replicate (step * N) a.toWord).flatten ++ R.toWord) ∧
        L * a ^ (step * N) * R ∈ canonicalWords n r ∧
          ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) (L * a ^ (step * N) * R)) :
    ∃ P b Q : FreeGroup (Fin m), ∃ Nseed : ℕ, Nbase ≤ Nseed ∧
      ∀ N, Nseed ≤ N → ∃ B : FreeGroup (Fin m),
        IsRankWinnerOutput n (r + 1) (L * a ^ (step * N) * R) B ∧
        B.toWord = P.toWord ++ (List.replicate (step * (N - Nseed)) b.toWord).flatten ++
            Q.toWord := by
  classical
  by_cases hInterior : ∃ (sourceLeft u sourceRight : List (Fin m × Bool)) (b : FreeGroup (Fin m))
      (K : ℕ),
      IsMaximalRankOccurrence n (r + 1) (L * a ^ (step * Nbase) * R) sourceLeft u sourceRight ∧
      b ^ n ∈ relators n (r + 1) ∧ u <+: (List.replicate K b.toWord).flatten ∧
      78 * b.toWord.length ≤ u.length ∧
      L.toWord.length < sourceLeft.length ∧
      sourceLeft.length + u.length < L.toWord.length + (step * Nbase) * a.toWord.length
  · obtain ⟨sourceLeft, u, sourceRight, b, K, hMax, hb, hFraction, hLong, hLeft,
      hRight⟩ := hInterior
    exact exists_periodic_interior_winner_template_sampled m n hm hn hbound r hr triangles hprev
      a L R ha hnot step hStep Nbase hbase hscan sourceLeft u sourceRight b K hMax hb hFraction
          hLong hLeft hRight
  · obtain ⟨P, Q, Nseed, hSeed, hWords⟩ := exists_periodic_no_interior_winner_template_sampled
      m n hm hn hbound r hr triangles hprev a L R ha hnot step hStep Nbase hbase hscan
      (by
        intro sourceLeft u sourceRight b K hMax hb hFraction hLong hInside
        exact hInterior ⟨sourceLeft, u, sourceRight, b, K, hMax, hb, hFraction, hLong, hInside⟩)
    exact ⟨P, a, Q, Nseed, hSeed, hWords⟩

end BurnsideX.Proof
