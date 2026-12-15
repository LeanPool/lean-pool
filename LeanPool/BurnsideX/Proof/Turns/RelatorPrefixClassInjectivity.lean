/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Relators.Nesting
public import LeanPool.BurnsideX.Proof.Rank.PrefixClasses

/-! # Old-quotient injectivity on actual new-root periodic prefixes -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two finite prefixes of the same new-root periodic ray cannot have the
same old quotient class at different cuts. Construct a common old-canonical
containing word by the existing cyclic-canonical witness and old IH 11,
then apply canonical prefix-class injectivity at those actual positions.
The containing exponents are arbitrary and need not be bounded by n. -/
theorem rank_new_relator_periodic_prefix_eq_of_coset_eq (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 2 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hCore : RankCoreHypotheses m n (r - 1) triangles)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (U V : List (Fin m × Bool)) (K J : ℕ)
    (hU : U <+: (List.replicate K a.toWord).flatten)
    (hV : V <+: (List.replicate J a.toWord).flatten)
    (hclass :
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i)) (FreeGroup.mk U) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i)) (FreeGroup.mk V)) :
    U = V := by
  have hcyclic := cyclicallyCanonical_of_pow_mem_relators n r (by omega) (by omega) a ha
  obtain ⟨hcyc, ⟨A, hA, hmarker⟩, _⟩ :=
    (isCyclicallyCanonical_pos_iff n (r - 1) (by omega) a).mp hcyclic
  have hprimitive := (root_properties_of_pow_mem_relators n r (by omega) (by omega) a ha).1
  have hnot := relator_not_mem_earlier_of_definition n r (by omega) (by omega) (a ^ n) ha
  obtain ⟨B, hB, hpower⟩ := exists_canonical_with_power m n hm hn hbound (r - 1)
    hCore a hprimitive hcyc hnot ⟨A, hA, hmarker⟩ (K + J + 15) (by omega)
  obtain ⟨L, R, hword⟩ := hpower
  have hUlong := hU.trans (flatten_replicate_prefix a.toWord (by omega : K ≤ K + J + 15))
  have hVlong := hV.trans (flatten_replicate_prefix a.toWord (by omega : J ≤ K + J + 15))
  have hUprefix : L ++ U <+: B.toWord := by
    obtain ⟨S, hS⟩ := hUlong
    refine ⟨S ++ R, ?_⟩
    simpa only [← hS, List.append_assoc] using hword
  have hVprefix : L ++ V <+: B.toWord := by
    obtain ⟨S, hS⟩ := hVlong
    refine ⟨S ++ R, ?_⟩
    simpa only [← hS, List.append_assoc] using hword
  have hclasses :
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk (L ++ U)) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk (L ++ V)) := by
    simp only [← FreeGroup.mul_mk, map_mul, hclass]
  exact List.append_cancel_left (hCore.eq_of_prefixes_of_coset_eq B hB
    (L ++ U) (L ++ V) hUprefix hVprefix hclasses)

end BurnsideX.Proof
