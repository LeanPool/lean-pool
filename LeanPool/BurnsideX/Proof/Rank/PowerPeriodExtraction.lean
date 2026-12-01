/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.Description
public import LeanPool.BurnsideX.Proof.CyclicWords

/-! # The cyclic canonicality of an actual chosen periodic core -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- An actual eventual periodic core is cyclically canonical at that
rank when its n-th power does not vanish. The core itself may be a proper
positive power of its primitive root. -/
theorem cyclically_canonical_of_eventual_rank_power_shape (m n s : ℕ)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hcore : RankCoreHypotheses m n s triangles)
    (A b : FreeGroup (Fin m))
    (hshape : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n s (A ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord)
    (hnon : b ^ n ∉ Subgroup.normalClosure (⋃ i ≤ s, relators n i)) :
    IsCyclicallyCanonical n s b := by
  have hb : b ≠ 1 := by
    intro hb
    apply hnon
    rw [hb, one_pow]
    exact Subgroup.one_mem _
  obtain ⟨M, hsub⟩ := exists_power_infix_of_periodic_description A b hshape 15
  have hcan := rankCanonicalForm_mem hcore (A ^ M)
  have htwo : b.toWord ++ b.toWord <+: (List.replicate 15 b.toWord).flatten := by
    have heq : (List.replicate 2 b.toWord).flatten = b.toWord ++ b.toWord := by
      simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil]
    rw [← heq]
    exact flatten_replicate_prefix b.toWord (by omega)
  have hcyc := cyclicallyReduced_of_repeated_infix _ _ FreeGroup.isReduced_toWord
    (htwo.isInfix.trans hsub)
  by_cases hs : s = 0
  · subst s
    exact (isCyclicallyCanonical_zero_iff n b).mpr hcyc
  · obtain ⟨c, k, hc, hk, hroot⟩ := exists_primitive_root b hb
    apply (isCyclicallyCanonical_pos_iff n s (by omega) b).mpr
    refine ⟨hcyc, ⟨rankCanonicalForm n s (A ^ M), hcan, hsub⟩, c, k, hc, hk, hroot, ?_⟩
    intro hearly
    have hcn : c ^ n ∈ Subgroup.normalClosure (⋃ i ≤ s, relators n i) :=
      Subgroup.subset_normalClosure hearly
    apply hnon
    have heq : b ^ n = (c ^ n) ^ k := by
      rw [hroot, ← pow_mul, ← pow_mul, Nat.mul_comm k n]
    rw [heq]
    exact Subgroup.pow_mem _ hcn k

end BurnsideX.Proof
