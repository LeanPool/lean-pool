/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Core

/-!
# Powers: Description

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- An eventual literal periodic description contains any requested number of
periods once the exponent exceeds both the onset and the required length. -/
theorem exists_power_infix_of_periodic_description {m n r : ℕ}
    (x b : FreeGroup (Fin m))
    (hshape : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (x ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord)
    (N : ℕ) :
    ∃ M, (List.replicate N b.toWord).flatten <:+:
      (rankCanonicalForm n r (x ^ M)).toWord := by
  obtain ⟨K, M₀, W, Z, hshape⟩ := hshape
  let M := max M₀ (K + N)
  have hlarge : N ≤ M - K := by
    have hKN : K + N ≤ M := le_max_right _ _
    omega
  have hprefix := flatten_replicate_prefix b.toWord hlarge
  exact ⟨M, hprefix.isInfix.trans ⟨W.toWord, Z.toWord,
    (hshape M (le_max_left _ _)).symm⟩⟩

/-- The literal periodic description itself gives conjugacy in the finite-rank
quotient. This supplies the rank-specific relation needed for context arguments,
even if a caller has previously retained only conjugacy in the full quotient. -/
theorem rank_periodic_description_isConj (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (_hm : 2 ≤ m) (_hn : Odd n) (_hbound : 491 ≤ n) (r : ℕ)
    (hcore : RankCoreHypotheses m n r triangles) (A b : FreeGroup (Fin m))
    (hshape : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (A ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord) :
    IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) A)
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) b) := by
  obtain ⟨K, M₀, W, Z, hshape⟩ := hshape
  apply isConj_of_eventual_power_shape _ _
    (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) W)
    (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) Z) K M₀
  intro M hM
  have hgroup : rankCanonicalForm n r (A ^ M) = W * b ^ (M - K) * Z := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk (hshape M hM)
  have hquot := congrArg
    (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i))) hgroup
  rw [rankCanonicalForm_preserves_coset hcore,
    map_pow, map_mul, map_mul, map_pow] at hquot
  exact hquot

end BurnsideX.Proof
