/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Core

/-! # Reversing an actual earlier-rank correcting triangle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Inverting a triangle reverses its two input sides. Its three freeness
laws and its quotient relation are proved from the bounded preceding corpus. -/
theorem IsCanonicalTriangle.inv {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    {d₁ d₂ d₃ : FreeGroup (Fin m)} (h : IsCanonicalTriangle n r d₁ d₂ d₃) :
    IsCanonicalTriangle n r d₂⁻¹ d₁⁻¹ d₃⁻¹ := by
  refine (isCanonicalTriangle_iff n r d₂⁻¹ d₁⁻¹ d₃⁻¹).mpr
    ⟨h.free.2.1.inv_upto hcore, h.free.1.inv_upto hcore, h.free.2.2.inv_upto hcore, ?_⟩
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  have hforward : f (d₁ * d₂) = f d₃ := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa only [div_eq_mul_inv] using
      ((isCanonicalTriangle_iff n r d₁ d₂ d₃).mp h).2.2.2
  have hbackward : f (d₂⁻¹ * d₁⁻¹) = f d₃⁻¹ := by
    simpa only [map_mul, mul_inv_rev, map_inv] using congrArg Inv.inv hforward
  simpa only [div_eq_mul_inv] using QuotientGroup.eq_iff_div_mem.mp hbackward

end BurnsideX.Proof
