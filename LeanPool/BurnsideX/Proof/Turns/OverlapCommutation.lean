/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Correspondence
public import LeanPool.BurnsideX.Proof.Turns.SuffixPhase

/-! # Commuting neighbouring turns through their surviving endpoint phases -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The algebra behind neighbour commutation. The left replacement has a
fixed left context, while the right replacement has a fixed right endpoint
relator. These identities are used in the preceding quotient only. -/
theorem canonicalForm_commutes_of_endpoint_correspondence {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles)
    (A L U R M Z T P Q Y U' R' Z' S₁ S₂ S₃ : FreeGroup (Fin m))
    (hA₁ : A = L * U * R) (hA₂ : A = M * Z * T)
    (hP : P = rankCanonicalForm n i (L * S₁⁻¹ * U * R))
    (hQ : Q = rankCanonicalForm n i (M * S₂⁻¹ * Z * T))
    (hPword : P = Y * Z' * T) (hQword : Q = L * U' * R')
    (hphase : Z'⁻¹ * S₃ * Z' = Z⁻¹ * S₂ * Z) :
    rankCanonicalForm n i (Y * S₃⁻¹ * Z' * T) =
      rankCanonicalForm n i (L * S₁⁻¹ * U' * R') := by
  let H := L * S₁⁻¹ * L⁻¹
  let K := T⁻¹ * Z⁻¹ * S₂⁻¹ * Z * T
  have hP' : P = rankCanonicalForm n i (H * A) := by
    rw [hP]
    congr 1
    simp only [H, hA₁, mul_assoc, inv_mul_cancel_left]
  have hQ' : Q = rankCanonicalForm n i (A * K) := by
    rw [hQ]
    congr 1
    simp only [K, hA₂, mul_assoc, mul_inv_cancel_left]
  have hmove : S₃⁻¹ * Z' = Z' * (Z⁻¹ * S₂⁻¹ * Z) := by
    calc
      S₃⁻¹ * Z' = Z' * (Z'⁻¹ * S₃ * Z')⁻¹ := by
        simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
      _ = Z' * (Z⁻¹ * S₂⁻¹ * Z) := by rw [hphase]; simp only [mul_inv_rev, inv_inv, mul_assoc]
  have hsecond₁ : Y * S₃⁻¹ * Z' * T = P * K := by
    rw [hPword]
    calc
      Y * S₃⁻¹ * Z' * T = Y * (S₃⁻¹ * Z') * T := by simp only [mul_assoc]
      _ = Y * (Z' * (Z⁻¹ * S₂⁻¹ * Z)) * T := by rw [hmove]
      _ = Y * Z' * T * K := by simp only [K, mul_assoc, mul_inv_cancel_left]
  have hsecond₂ : L * S₁⁻¹ * U' * R' = H * Q := by
    simp only [H, hQword, mul_assoc, inv_mul_cancel_left]
  rw [hsecond₁, hsecond₂, hP', hQ', rankCanonicalForm_mul_left hcore,
    rankCanonicalForm_mul_right hcore, mul_assoc]

end BurnsideX.Proof
