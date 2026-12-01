/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.InverseNormalization

/-! # Recovering a normalized product through one correcting triangle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Undoing a complement after one triangle recovers the normalized target,
even when its displayed literal input was not already canonical. The proof
reuses the two-triangle quotient calculation with a trivial second triangle. -/
theorem canonicalForm_inverse_complement_one_triangle {m : ℕ} (n i : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles)
    (p R d₁ d₂ d₃ a s v z : FreeGroup (Fin m))
    (hD : IsCanonicalTriangle n i d₁ d₂ d₃)
    (hv : v = (a ^ n)⁻¹ * s) (hz : v = d₂ * z) :
    rankCanonicalForm n i (p * d₃ * (d₂⁻¹ * a ^ n * d₂) * z * R) =
      rankCanonicalForm n i (p * d₁ * s * R) := by
  have hquot := quotient_inverse_complement_context
    (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) p R d₁ d₂ d₃ 1 1 1 (a ^ n) s v z
    ((isCanonicalTriangle_iff n i d₁ d₂ d₃).mp hD).2.2.2 (by simp only [mul_one, inv_one,
        Subgroup.one_mem])
    hv (by simpa only [mul_one] using hz)
  apply (hcore.classify _ _).mpr
  simpa only [mul_one] using hquot

end BurnsideX.Proof
