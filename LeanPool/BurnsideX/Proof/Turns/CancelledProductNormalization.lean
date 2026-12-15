/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Core

/-! # The normalized product after cancelling the old right context -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Cancellation in the actual right factor leaves precisely the short
uncancelled part of the old occurrence. Normalizing the left factor first
does not alter this product normal form. -/
theorem canonicalForm_mul_of_cancelled_suffix {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles)
    (B C L g u X c R s : FreeGroup (Fin m))
    (hB : B = rankCanonicalForm n i (L * g * u * X))
    (hC : C = X⁻¹ * c⁻¹ * R) (hu : u = s * c) :
    rankCanonicalForm n i (B * C) = rankCanonicalForm n i (L * g * s * R) := by
  rw [hB, rankCanonicalForm_mul_left hcore, hC, hu]
  simp only [mul_assoc, mul_inv_cancel_left]

end BurnsideX.Proof
