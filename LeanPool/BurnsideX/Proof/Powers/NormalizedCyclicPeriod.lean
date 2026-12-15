/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.CyclicContexts

/-! # Old normalization retains the actual cyclic period in its powers -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The existing fixed-context theorem supplies the SAME cyclic period E
for powers of its old normal form. Equality is proved in the OLD quotient,
before taking powers and classifying, without current-rank classification. -/
theorem exists_power_shape_of_normalized_cyclic_period (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : ∀ j, j ≤ r → RankCoreHypotheses m n j triangles)
    (E U : FreeGroup (Fin m)) (hE : IsCyclicallyCanonical n r E)
    (hU : U = rankCanonicalForm n r E) :
    ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (U ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) E.toWord).flatten ++ Z.toWord := by
  obtain ⟨K, M₀, W, Z, hshape⟩ :=
    canonical_power_shape_in_context_of_cyclically_canonical m n hm hn hbound r hr
      hcore E 1 1 hE
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ r, relators (m := m) n j))
  have hquot : f U = f E := by
    rw [hU]
    exact rankCanonicalForm_preserves_coset (hcore r le_rfl) E
  refine ⟨K, M₀, W, Z, ?_⟩
  intro M hM
  have heq : rankCanonicalForm n r (U ^ M) = rankCanonicalForm n r (E ^ M) := by
    apply ((hcore r le_rfl).classify _ _).mpr
    simpa only [map_pow] using congrArg (fun z => z ^ M) hquot
  rw [heq]
  simpa only [one_mul, mul_one] using hshape M hM

end BurnsideX.Proof
