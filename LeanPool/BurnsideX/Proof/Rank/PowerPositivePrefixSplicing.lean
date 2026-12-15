/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerGreedySplicing
public import LeanPool.BurnsideX.Proof.Rank.PowerCyclicContractionCost
public import LeanPool.BurnsideX.Proof.Turns.CyclicContraction
public import LeanPool.BurnsideX.Proof.Powers.NormalizedCyclicPeriod
public import LeanPool.BurnsideX.Proof.Powers.Quotients

/-! # The actual cyclic period after a protected positive prefix deletion -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Construct the actual new period and its old canonical power family.
Only the separately named literal finite cost estimate remains Higher. -/
theorem exists_splicing_of_long_positive_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ r → RankCoreHypotheses m n j triangles)
    (a D U : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n (r + 1))
    (hD : IsCyclicallyCanonical n r D)
    (hDnon : D ^ n ∉ Subgroup.normalClosure (⋃ j ≤ r + 1, relators n j))
    (T : List (Fin m × Bool)) (k : ℕ) (hk : n + 15 ≤ k)
    (hDword : D.toWord = (List.replicate k a.toWord).flatten ++ T)
    (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D)) :
    ∃ E : FreeGroup (Fin m), RankGreedySplicingHypotheses m n r (by omega) U E D := by
  let V := (List.replicate (k - n) a.toWord).flatten ++ T
  let E := FreeGroup.mk V
  have hdelete : D.toWord = (List.replicate n a.toWord).flatten ++ V := by
    rw [hDword]
    dsimp only [V]
    rw [← List.append_assoc, ← List.flatten_append, ← List.replicate_add,
      Nat.add_sub_of_le (by omega : n ≤ k)]
  have hVred : FreeGroup.IsReduced V := by
    have hred : FreeGroup.IsReduced ((List.replicate n a.toWord).flatten ++ V) := by
      rw [← hdelete]
      exact FreeGroup.isReduced_toWord
    exact hred.right_of_append
  have hEword : E.toWord = V := by rw [FreeGroup.toWord_mk, hVred.reduce_eq]
  have hEgroup : E = a ^ (k - n) * FreeGroup.mk T := by
    simp only [E, V, ← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
  have heq : E = (a ^ n)⁻¹ * D := by
    simpa only [FreeGroup.mk_toWord] using hEgroup.trans
      (complement_eq_power_sub_mul_remainder a n k (by omega) D.toWord T hDword).symm
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ r + 1, relators (m := m) n j))
  have hrelone : f (a ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure
      (Set.mem_iUnion.mpr ⟨r + 1, Set.mem_iUnion.mpr ⟨le_rfl, ha⟩⟩))
  have hquot : f D = f E := by
    rw [heq, map_mul, map_inv, hrelone, inv_one, one_mul]
  have hEnon : E ^ n ∉ Subgroup.normalClosure (⋃ j ≤ r, relators n j) := by
    intro hmem
    apply hDnon
    apply pow_mem_of_quotient_isConj _ D E n (by rw [hquot])
    exact rankNormalClosure_mono (Nat.le_succ r) hmem
  have hroot := root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) a ha
  have hnot := relator_not_mem_earlier_of_definition n (r + 1) (by omega) (by omega)
    (a ^ n) ha
  have hEcyc := (hprev r le_rfl).cyclicallyCanonical_of_periodic_contraction
    (by omega) a D E hroot.1 (by simpa only [Nat.add_sub_cancel] using hnot) hD
      [] T k (k - n) (by omega) (by omega)
      (by simpa only [List.nil_append] using hDword)
      (by simpa only [List.nil_append, V] using hEword) hEnon
  refine ⟨E, {
    periodic := exists_power_shape_of_normalized_cyclic_period m n hm hn hbound r
      (by omega) hprev E U hEcyc (by simpa only [heq] using hU)
    paired_splicing := ?_ }⟩
  exact exists_paired_cut_decrease_of_long_periodic_contraction m n hm hn hbound r hr
    hprev a D E ha hD hEcyc hDnon [] T k hk
      (by simpa only [List.nil_append] using hDword)
      (by simpa only [List.nil_append, V] using hEword)

end BurnsideX.Proof
