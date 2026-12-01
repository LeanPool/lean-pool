/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.CyclicWords

/-! # A literal power occurrence certifies a nonvanishing cyclic period -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The period need not be primitive. Its primitive root is extracted
after the actual literal occurrence and nonvanishing have been supplied. -/
theorem isCyclicallyCanonical_of_nonvanishing_power_occurrence {m n r : ℕ}
    (a : FreeGroup (Fin m))
    (hnon : a ^ n ∉ Subgroup.normalClosure (⋃ j ≤ r, relators n j))
    (hocc : ∃ A ∈ canonicalWords n r,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord) :
    IsCyclicallyCanonical n r a := by
  obtain ⟨A, hA, hsub⟩ := hocc
  have htwo : a.toWord ++ a.toWord <+: (List.replicate 15 a.toWord).flatten := by
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil] using
      flatten_replicate_prefix a.toWord (show 2 ≤ 15 by omega)
  have hcyc := cyclicallyReduced_of_repeated_infix _ _ FreeGroup.isReduced_toWord
    (htwo.isInfix.trans hsub)
  by_cases hr : r = 0
  · subst r
    exact (isCyclicallyCanonical_zero_iff n a).mpr hcyc
  have hane : a ≠ 1 := by
    intro hzero
    apply hnon
    rw [hzero, one_pow]
    exact Subgroup.one_mem _
  obtain ⟨b, k, hb, hk, hroot⟩ := exists_primitive_root a hane
  apply (isCyclicallyCanonical_pos_iff n r (by omega) a).mpr
  refine ⟨hcyc, ⟨A, hA, hsub⟩, b, k, hb, hk, hroot, ?_⟩
  intro hrel
  apply hnon
  rw [hroot, ← pow_mul, Nat.mul_comm k n, pow_mul]
  exact Subgroup.pow_mem _ (Subgroup.subset_normalClosure hrel) k

end BurnsideX.Proof
