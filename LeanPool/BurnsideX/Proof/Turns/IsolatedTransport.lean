/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.IsolationInterface
public import LeanPool.BurnsideX.Proof.Turns.IsolatedTurns

/-! # Literal transport before an isolated designated turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A designated turn to the right of an isolated occurrence preserves that
occurrence's literal word and starting context in the actual output. -/
theorem IsRankIsolatedToRight.exists_left_occurrence_after_turn (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r)
    (L u R M w T : List (Fin m × Bool)) (K : ℕ)
    (hiso : IsRankIsolatedToRight n r A (M, w, T) (L, u, R))
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlo : 15 * a.toWord.length ≤ u.length) (hhi : u.length ≤ (n - 30) * a.toWord.length)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)) :
    ∃ T' : List (Fin m × Bool), IsMaximalRankOccurrence n r B M w T' := by
  obtain ⟨hwMax, huMax, G, d, hd, hleft, hright, hgap⟩ :=
    (isRankIsolatedToRight_iff n r A (M, w, T) (L, u, R)).mp hiso
  dsimp only at hleft hright
  obtain ⟨C, T', _, hC, hnew⟩ := exists_isolated_turn_preserving_left m n hm hn hbound r hr hprev
    A a d hA ha hd M w G u R K (by simpa only [← hright] using hwMax)
    (by simpa only [← hleft] using huMax) hu hlo hhi hgap
  have hCB : C = B := hC.trans (by simpa only [← hleft] using hB.symm)
  rw [hCB] at hnew
  exact ⟨T', hnew⟩

end BurnsideX.Proof
