/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.MarkedCubeComparison

/-! # Ordered reindexing of an actual marked turn cube -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Restrict a marked cube along an injective ordered label map. Its faces
are the literal images of the old masks, so every retained outside context
is the original one. -/
theorem RankMarkedTurnCubeHypotheses.reindex
    {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {m n r : ℕ} {words : Finset κ → FreeGroup (Fin m)}
    {occ : Finset κ → κ →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : Finset κ → κ → FreeGroup (Fin m)}
    (h : RankMarkedTurnCubeHypotheses m n r words occ roots)
    (f : ι → κ) (hf : StrictMono f) :
    RankMarkedTurnCubeHypotheses m n r
      (fun T => words (T.image f)) (fun T j => occ (T.image f) (f j))
      (fun T j => roots (T.image f) (f j)) := by
  classical
  have hnot (T : Finset ι) (i : ι) (hi : i ∉ T) : f i ∉ T.image f := by
    intro hmem
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
    exact hi (hf.injective hji ▸ hj)
  refine {
    maximal := fun T j hj => h.maximal (T.image f) (f j) (hnot T j hj)
    relator := fun T j hj => h.relator (T.image f) (f j) (hnot T j hj)
    fractional := fun T j hj => h.fractional (T.image f) (f j) (hnot T j hj)
    long := fun T j hj => h.long (T.image f) (f j) (hnot T j hj)
    output := ?_
    before := ?_
    after := ?_ }
  · intro T i hi
    simpa only [Finset.image_insert] using h.output (T.image f) (f i) (hnot T i hi)
  · intro T i j hi hj hji
    have h := h.before (T.image f) (f i) (f j) (hnot T i hi)
      (by simpa only [Finset.image_insert] using hnot (insert i T) j hj) (hf hji)
    simpa only [Finset.image_insert] using h
  · intro T i j hi hj hij
    have h := h.after (T.image f) (f i) (f j) (hnot T i hi)
      (by simpa only [Finset.image_insert] using hnot (insert i T) j hj) (hf hij)
    simpa only [Finset.image_insert] using h

end BurnsideX.Proof
