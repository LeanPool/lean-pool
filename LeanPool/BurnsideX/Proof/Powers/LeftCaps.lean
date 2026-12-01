/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.CoherentCaps

/-! # Left-context formulas from the coherent inverse-period cap -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Invert the suffix occurrence and use the given inverse-period cap. The
result uses the already chosen Y, rather than making another boundary choice. -/
theorem fractional_left_cap_of_inverse_right_cap {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles) (a Y : FreeGroup (Fin m))
    (hcap : ∀ (b : List (Fin m × Bool)), b <:+ (a⁻¹).toWord →
      ∀ (L : FreeGroup (Fin m)) (M : ℕ),
        30 * (a⁻¹).toWord.length ≤ b.length + M * (a⁻¹).toWord.length →
        (∃ A ∈ canonicalWords n i,
          L.toWord ++ b ++ (List.replicate M (a⁻¹).toWord).flatten <+: A.toWord) →
        (rankCanonicalForm n i (L * FreeGroup.mk b * a⁻¹ ^ M)).toWord =
          L.toWord ++ b ++ (List.replicate (M - 15) (a⁻¹).toWord).flatten ++ (Y⁻¹).toWord)
    (b : List (Fin m × Bool)) (hb : b <+: a.toWord)
    (R : FreeGroup (Fin m)) (M : ℕ)
    (hlong : 30 * a.toWord.length ≤ b.length + M * a.toWord.length)
    (hsuffix : ∃ A ∈ canonicalWords n i,
      (List.replicate M a.toWord).flatten ++ b ++ R.toWord <:+ A.toWord) :
    (rankCanonicalForm n i (a ^ M * FreeGroup.mk b * R)).toWord =
      Y.toWord ++ (List.replicate (M - 15) a.toWord).flatten ++ b ++ R.toWord := by
  obtain ⟨A, hA, hsuf⟩ := hsuffix
  have hbinv : FreeGroup.invRev b <:+ (a⁻¹).toWord := by
    simpa only [FreeGroup.toWord_inv] using invRev_isPrefix hb
  have hinvpref : (R⁻¹).toWord ++ FreeGroup.invRev b ++
      (List.replicate M (a⁻¹).toWord).flatten <+: (A⁻¹).toWord := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append,
      invRev_flatten_replicate, List.append_assoc] using invRev_isSuffix hsuf
  have h := hcap (FreeGroup.invRev b) hbinv R⁻¹ M (by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hlong)
      ⟨A⁻¹, canonicalWords_inv hcore A hA, hinvpref⟩
  have hgroup : R⁻¹ * FreeGroup.mk (FreeGroup.invRev b) * a⁻¹ ^ M =
      (a ^ M * FreeGroup.mk b * R)⁻¹ := by
    simp only [mul_inv_rev, ← FreeGroup.inv_mk, inv_pow, mul_assoc]
  rw [hgroup, hcore.inv, FreeGroup.toWord_inv] at h
  simpa only [FreeGroup.invRev_append, invRev_flatten_replicate,
    FreeGroup.toWord_inv, FreeGroup.invRev_invRev, List.append_assoc] using
      congrArg FreeGroup.invRev h

end BurnsideX.Proof
