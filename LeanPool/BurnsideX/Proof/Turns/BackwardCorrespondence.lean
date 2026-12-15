/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Correspondence
public import LeanPool.BurnsideX.Proof.Turns.FiniteOccurrences
public import Mathlib.Tactic.Linarith

/-! # Every other long output occurrence has an actual old counterpart -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The left-side coverage keeps the actual starting context. A new
occurrence above θ+31 has an old counterpart above θ at that same cut. -/
theorem exists_old_large_left_occurrence_of_inverse_turn (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (θ : ℚ) (hθ : 16 ≤ θ) (A B b c : FreeGroup (Fin m))
    (hB : B ∈ canonicalWords n (r - 1)) (hb : b ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (M v T L w R : List (Fin m × Bool)) (I J : ℕ)
    (hmaxV : IsMaximalRankOccurrence n r B M v T) (hmaxW : IsMaximalRankOccurrence n r B L w R)
    (hleft : L.length < M.length)
    (hv : v <+: (List.replicate I b.toWord).flatten) (hw : w <+: (List.replicate J
        c.toWord).flatten)
    (hvlo : 16 * b.toWord.length ≤ v.length) (hvhi : v.length ≤ (n - 46) * b.toWord.length)
    (hlarge : (θ + 31) * c.toWord.length < (w.length : ℚ))
    (hinverse : A = rankCanonicalForm n (r - 1)
      (FreeGroup.mk M * (b ^ n)⁻¹ * FreeGroup.mk v * FreeGroup.mk T)) :
    ∃ w' R' : List (Fin m × Bool), ∃ N : ℕ,
      IsMaximalRankOccurrence n r A L w' R' ∧ w' <+: (List.replicate N c.toWord).flatten ∧
      θ * c.toWord.length < (w'.length : ℚ) := by
  have hwlo : 47 * c.toWord.length ≤ w.length := by
    have hq := (mul_le_mul_of_nonneg_right (by linarith : (47 : ℚ) ≤ θ + 31) (Nat.cast_nonneg
        c.toWord.length)).trans hlarge.le
    exact_mod_cast hq
  obtain ⟨C, w', R', N, _, _, hC, hnew, hperiod, _, _, _, hchange, _, _, _⟩ :=
    exists_rank_turn_with_left_correspondence m n hm hn hbound r hr hprev
      B b c hB hb hc M v T L w R I J hmaxV hmaxW hv hw hvlo hvhi hwlo hleft
  have hCA : C = A := hC.trans hinverse.symm
  rw [hCA] at hnew
  refine ⟨w', R', N, hnew, hperiod, ?_⟩
  have hchangeQ : (w.length : ℚ) < (w'.length : ℚ) + 31 * c.toWord.length := by exact_mod_cast
      hchange
  rw [add_mul] at hlarge
  linarith only [hlarge, hchangeQ]

end BurnsideX.Proof
