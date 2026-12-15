/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.Quotients
public import LeanPool.BurnsideX.Proof.Rank.Interface

/-! # Passing an old-quotient turn core to the current relator quotient -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The inserted inverse relator dies in the current quotient. Thus an
old-quotient cyclic core of the actual raw turn is currently conjugate to
the original period. No current canonical classification is used. -/
theorem quotient_isConj_of_old_relator_turn_core {m : ℕ} (n r : ℕ)
    (a D C : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n (r + 1))
    (hcore : IsConj
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) ((a ^ n)⁻¹ * D))
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) C)) :
    IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) D)
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) C) := by
  have hconj := quotient_isConj_mono (rankNormalClosure_mono (Nat.le_succ r))
    ((a ^ n)⁻¹ * D) C hcore
  have hzero : QuotientGroup.mk'
      (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) (a ^ n) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_normalClosure
      (Set.mem_iUnion.mpr ⟨r + 1, Set.mem_iUnion.mpr ⟨le_rfl, ha⟩⟩)
  simpa only [map_mul, map_inv, hzero, inv_one, one_mul] using hconj

end BurnsideX.Proof
