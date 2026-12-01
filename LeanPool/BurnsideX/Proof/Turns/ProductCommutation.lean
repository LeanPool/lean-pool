/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Core

/-! # A localized turn commutes with multiplication when its left cut survives -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The first merging diagram is the equivariance of the preceding normal
form under the same left action. Geometry must still supply the retained
cut and the maximal occurrence; this lemma assumes neither new relator dies. -/
theorem canonicalForm_turn_mul_of_retained_left_context {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles)
    (A B C Z L u R v S g : FreeGroup (Fin m))
    (hA : A = L * u * R) (hZ : Z = rankCanonicalForm n i (A * C))
    (hretained : Z = L * v * S)
    (hB : B = rankCanonicalForm n i (L * g * u * R)) :
    rankCanonicalForm n i (L * g * v * S) = rankCanonicalForm n i (B * C) := by
  let H := L * g * L⁻¹
  have hleft : H * A = L * g * u * R := by rw [hA]; simp only [H, mul_assoc, inv_mul_cancel_left]
  have hright : H * Z = L * g * v * S := by rw [hretained]; simp only [H, mul_assoc,
      inv_mul_cancel_left]
  calc
    _ = rankCanonicalForm n i (H * Z) := congrArg (rankCanonicalForm n i) hright.symm
    _ = rankCanonicalForm n i (H * (A * C)) := by rw [hZ, rankCanonicalForm_mul_right hcore]
    _ = rankCanonicalForm n i ((H * A) * C) := congrArg (rankCanonicalForm n i) (mul_assoc H A
        C).symm
    _ = rankCanonicalForm n i (rankCanonicalForm n i (H * A) * C) := (rankCanonicalForm_mul_left
        hcore _ _).symm
    _ = rankCanonicalForm n i (B * C) := by rw [hleft, ← hB]

end BurnsideX.Proof
