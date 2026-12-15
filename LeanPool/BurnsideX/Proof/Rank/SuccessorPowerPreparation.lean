/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerBoundaryBound

/-! # Preparing a uniformly bounded primitive power family -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Assemble the input preparation in the bounded branch of `prop:IH 18`:
old-rank power boundaries turn the raw uniform mu-15 bound into a fixed-cap
primitive family in the mu-semicanonical domain. The sampled quotient identity
retains the original positive-power period rather than replacing it silently
by its primitive root. Only already selected earlier ranks are available. -/
theorem exists_rank_semicanonical_power_contexts (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (C a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (k : ℕ) (hk : 0 < k) (hroot : C = a ^ k)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
    (hC : IsCyclicallyCanonical n r C)
    (hbounded : ∀ M : ℕ, 1 ≤ M →
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 138) (C ^ M)) :
    ∃ L R : FreeGroup (Fin m), ∃ δ Nbase Mbase : ℕ, 15 ≤ Nbase ∧
      (∀ N, Nbase ≤ N →
        FreeGroup.IsReduced (L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord) ∧
        L * a ^ N * R ∈ canonicalWords n r ∧
        ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) (L * a ^ N * R)) ∧
      ∀ M, Mbase ≤ M →
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) (C ^ M) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
          (L * a ^ (k * M - δ) * R) := by
  have hnotOld : a ^ n ∉ (⋃ i ≤ r, relators n i) := by
    intro hearly
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hearly
    obtain ⟨hir, hrel⟩ := Set.mem_iUnion.mp hi
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hir.trans (Nat.le_succ r), hrel⟩⟩)
  obtain ⟨_, ⟨A, hA, hoccC⟩, _⟩ := (isCyclicallyCanonical_pos_iff n r (by omega) C).mp hC
  have hrep := flatten_replicate_word_pow a hacyc k 15
  rw [← hroot] at hrep
  have hp := flatten_replicate_prefix a.toWord (show 15 ≤ k * 15 by omega)
  rw [← hrep] at hp
  have hocc : ∃ D ∈ canonicalWords n r,
      (List.replicate 15 a.toWord).flatten <:+: D.toWord := ⟨A, hA, hp.isInfix.trans hoccC⟩
  have hraw : ∀ M : ℕ, 1 ≤ M →
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 138) (a ^ M) := by
    intro M hM hlarge
    have hlength : M ≤ k * M := by
      simpa only [one_mul] using Nat.mul_le_mul_right M (show 1 ≤ k by omega)
    have hword : (C ^ M).toWord = (List.replicate (k * M) a.toWord).flatten := by
      rw [hroot, ← pow_mul, word_pow_of_cyclicallyReduced a hacyc]
    have hinfix : (a ^ M).toWord <:+: (C ^ M).toWord := by
      rw [hword, word_pow_of_cyclicallyReduced a hacyc]
      exact (flatten_replicate_prefix a.toWord hlength).isInfix
    obtain ⟨b, hb, hbcyc, hrel, J, u, hperiod, hsub, hmeasure⟩ :=
      (hasLargeRankPower_iff n (r + 1) ((n : ℚ) - 138) (a ^ M)).mp hlarge
    exact hbounded M hM ((hasLargeRankPower_iff n (r + 1) ((n : ℚ) - 138) (C ^ M)).mpr
      ⟨b, hb, hbcyc, hrel, J, u, hperiod, hsub.trans hinfix, hmeasure⟩)
  obtain ⟨L, R, _, _, hleft, hright, hshape⟩ := canonical_power_shape_with_boundaries
    m n hm hn hbound r (fun i hi => (hprev i hi).toRankCoreHypotheses)
      a ha hacyc hnotOld hocc
  obtain ⟨Nbase, hbase, hcap⟩ := exists_rank_power_boundary_semicanonical_bound
    m n hm hn hbound r hr triangles hprev a L R ha hacyc hnot hleft hright hshape hraw
  refine ⟨L, R, 30, Nbase, 60, by omega, ?_, ?_⟩
  · intro N hN
    have hword : (rankCanonicalForm n r (a ^ (N + 30))).toWord =
        L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord := by
      simpa only [Nat.add_sub_cancel] using hshape (N + 30) (by omega)
    have hgroup : rankCanonicalForm n r (a ^ (N + 30)) = L * a ^ N * R := by
      simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
        congrArg FreeGroup.mk hword
    refine ⟨?_, ?_, hcap N hN⟩
    · rw [← hword]
      exact FreeGroup.isReduced_toWord
    · rw [← hgroup]
      exact rankCanonicalForm_mem (hprev r le_rfl).toRankCoreHypotheses _
  · intro M hM
    have hmul : M ≤ k * M := by
      simpa only [one_mul] using Nat.mul_le_mul_right M (show 1 ≤ k by omega)
    have hword : (rankCanonicalForm n r (C ^ M)).toWord =
        L.toWord ++ (List.replicate (k * M - 30) a.toWord).flatten ++ R.toWord := by
      rw [hroot, ← pow_mul]
      exact hshape (k * M) (by omega)
    have hgroup : rankCanonicalForm n r (C ^ M) = L * a ^ (k * M - 30) * R := by
      simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
        congrArg FreeGroup.mk hword
    have heq := (rankCanonicalForm_preserves_coset (hprev r le_rfl).toRankCoreHypotheses
      (C ^ M)).symm.trans
        (congrArg (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i))) hgroup)
    exact QuotientGroup.eq_iff_div_mem.mpr (rankNormalClosure_mono (Nat.le_succ r)
      (QuotientGroup.eq_iff_div_mem.mp heq))

end BurnsideX.Proof
