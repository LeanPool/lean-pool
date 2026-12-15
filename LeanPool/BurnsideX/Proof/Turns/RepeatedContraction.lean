/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Unchanged

/-! # Contracting the same protected periodic block in every repeated copy -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Repeat the old canonical exponent-replacement law in the SAME actual
ambient word. Each copy retains at least fifteen periods, and both literal
outer contexts survive every step. This does not assume the new period is
already cyclically canonical or invoke any future rank construction. -/
theorem RankCoreHypotheses.replace_periodic_block_in_replicates {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (h : RankCoreHypotheses m n r triangles) (a : FreeGroup (Fin m))
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ j ≤ r, relators n j))
    (P Q L R : List (Fin m × Bool)) (k t N : ℕ) (hk : 15 ≤ k) (ht : 15 ≤ t)
    (hcan : FreeGroup.mk (L ++
      (List.replicate N (P ++ (List.replicate k a.toWord).flatten ++ Q)).flatten ++ R) ∈
        canonicalWords n r)
    (hred : FreeGroup.IsReduced (L ++
      (List.replicate N (P ++ (List.replicate k a.toWord).flatten ++ Q)).flatten ++ R)) :
    FreeGroup.mk (L ++
      (List.replicate N (P ++ (List.replicate t a.toWord).flatten ++ Q)).flatten ++ R) ∈
        canonicalWords n r ∧
    FreeGroup.IsReduced (L ++
      (List.replicate N (P ++ (List.replicate t a.toWord).flatten ++ Q)).flatten ++ R) := by
  induction N generalizing L with
  | zero =>
    constructor
    · simpa only [List.replicate_zero, List.flatten_nil, List.append_nil] using hcan
    · simpa only [List.replicate_zero, List.flatten_nil, List.append_nil] using hred
  | succ N ih =>
    obtain ⟨hnew, hnewRed⟩ := h.replace_periodic_exponent a ha hnot (L ++ P)
      (Q ++ (List.replicate N (P ++ (List.replicate k a.toWord).flatten ++ Q)).flatten ++ R)
      k t hk ht
        (by simpa only [List.replicate_succ, List.flatten_cons, List.append_assoc] using hcan)
        (by simpa only [List.replicate_succ, List.flatten_cons, List.append_assoc] using hred)
    have hrest := ih (L ++ (P ++ (List.replicate t a.toWord).flatten ++ Q))
      (by simpa only [List.append_assoc] using hnew)
      (by simpa only [List.append_assoc] using hnewRed)
    simpa only [List.replicate_succ, List.flatten_cons, List.append_assoc] using hrest

end BurnsideX.Proof
