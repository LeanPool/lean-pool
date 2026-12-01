/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Definitions
public import LeanPool.BurnsideX.Proof.Parameters

/-! # Set-level canonical hypotheses below normalization construction -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Canonical-set properties used by geometry. Their construction is proved
separately; importing this interface supplies no existence or normalization. -/
structure RankCanonicalSetHypotheses (m n s : ℕ) : Prop where
  nested : canonicalWords (m := m) n s ⊆ canonicalWords n (s - 1)
  immediate : ∀ x ∈ canonicalWords (m := m) n (s - 1),
    ¬HasLargeRankPower n s (rankImmediateThreshold n : ℚ) x → x ∈ canonicalWords n s
  inv : ∀ x ∈ canonicalWords (m := m) n s, x⁻¹ ∈ canonicalWords n s
  bounded : ∀ x ∈ canonicalWords (m := m) n s,
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) x

end BurnsideX.Proof
