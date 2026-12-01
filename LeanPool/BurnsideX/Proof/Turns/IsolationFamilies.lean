/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.IsolationInterface
public import LeanPool.BurnsideX.Proof.Turns.IsolationBetween
public import LeanPool.BurnsideX.Proof.Turns.FiniteOccurrences
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter

/-! # At most one close neighbour on each side of a long family -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A middle maximal occurrence of at least forty-seven periods isolates
any earlier maximal occurrence from any later one. The outside periods are
obtained from maximality; only the middle needs a longness hypothesis. -/
theorem isRankIsolatedToRight_of_long_middle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m))
    (x y z : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hx : IsMaximalRankOccurrence n r A x.1 x.2.1 x.2.2)
    (hy : IsMaximalRankOccurrence n r A y.1 y.2.1 y.2.2)
    (hz : IsMaximalRankOccurrence n r A z.1 z.2.1 z.2.2)
    (b : FreeGroup (Fin m)) (K : ℕ) (hb : b ^ n ∈ relators n r)
    (hp : y.2.1 <+: (List.replicate K b.toWord).flatten) (hlo : 47 * b.toWord.length ≤ y.2.1.length)
    (hxy : x.1.length < y.1.length) (hyz : y.1.length < z.1.length) :
    IsRankIsolatedToRight n r A x z := by
  obtain ⟨a, K₁, ha, hp₁⟩ := ((isMaximalRankOccurrence_iff n r A x.1 x.2.1 x.2.2).mp hx).2.2.1
  obtain ⟨c, K₃, hc, hp₃⟩ := ((isMaximalRankOccurrence_iff n r A z.1 z.2.1 z.2.2).mp hz).2.2.1
  obtain ⟨M, d, hd, _, hM, hR, hpower⟩ := exists_rank_power_in_gap_of_long_middle m n hm hn hbound
      r hr hprev
    A a b c ha hb hc x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 z.1 z.2.1 z.2.2 K₁ K K₃ 15
    hx hy hz hp₁ hp hp₃ hxy hyz (by omega) (by simpa only [show 15 + 32 = 47 by omega] using hlo)
  exact (isRankIsolatedToRight_iff n r A x z).mpr ⟨hx, hz, M, d, hd, hM, hR, hpower⟩

end BurnsideX.Proof
