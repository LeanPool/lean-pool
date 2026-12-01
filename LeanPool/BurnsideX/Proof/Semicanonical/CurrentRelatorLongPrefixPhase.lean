/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SuccessorInterface
public import LeanPool.BurnsideX.Proof.Relators.Nesting
public import LeanPool.BurnsideX.ART.Word.PowerRemainder

/-! # The SAME old phase in every sufficiently long aligned relator prefix -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The coherent old left cap retains sixteen actual periods and its
conjugation phase. The prefix need not be a balanced half; its displayed
whole-period count is at least forty-six. No upper count is assumed. -/
theorem exists_old_normalized_long_relator_prefix_phase (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ j, j ≤ s - 1 → RankConstructionHypotheses m n j triangles)
    (a U : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n s)
    (k : ℕ) (b : List (Fin m × Bool)) (hb : b <+: a.toWord)
    (hUword : U.toWord = (List.replicate k a.toWord).flatten ++ b) (hk : 46 ≤ k) :
    ∃ Y : FreeGroup (Fin m), ∃ T : List (Fin m × Bool),
      (rankCanonicalForm n (s - 1) U).toWord =
        Y.toWord ++ (List.replicate 16 a.toWord).flatten ++ T ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ s - 1, relators n j))
          (Y * a ^ n * Y⁻¹) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ s - 1, relators n j)) (a ^ n) := by
  have hroot := root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha
  have haprim := hroot.1
  have hcyc := hroot.2
  have hcores : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles :=
    fun j hj => (hprev j hj).toRankCoreHypotheses
  have hcore := hcores (s - 1) le_rfl
  have hnot := relator_not_mem_earlier_of_definition n s (by omega) (by omega) (a ^ n) ha
  have holdcyc := cyclicallyCanonical_of_pow_mem_relators n s (by omega) (by omega) a ha
  obtain ⟨_, hocc, _⟩ :=
    (isCyclicallyCanonical_pos_iff n (s - 1) (by omega) a).mp holdcyc
  obtain ⟨Y, X, hY, _, _, _, hshape⟩ := canonical_power_shape_with_boundaries
    m n hm hn hbound (s - 1) hcores a haprim hcyc hnot hocc
  let W := rankCanonicalForm n (s - 1) (a ^ (k + 60))
  have hW : W ∈ canonicalWords n (s - 1) := rankCanonicalForm_mem hcore _
  have hWword : W.toWord =
      Y.toWord ++ (List.replicate (k + 60 - 30) a.toWord).flatten ++ X.toWord :=
    hshape (k + 60) (by omega)
  have hsplit : (List.replicate (k + 60 - 30) a.toWord).flatten =
      (List.replicate (k - 15) a.toWord).flatten ++ a.toWord ++
        (List.replicate 44 a.toWord).flatten := by
    rw [show k + 60 - 30 = (k - 15) + 1 + 44 by omega,
      List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append]
    simp only [List.replicate_one, List.flatten_singleton, List.append_assoc]
  have hpre : Y.toWord ++ (List.replicate (k - 15) a.toWord).flatten ++ b <+: W.toWord := by
    obtain ⟨t, ht⟩ := hb
    refine ⟨t ++ (List.replicate 44 a.toWord).flatten ++ X.toWord, ?_⟩
    rw [hWword, hsplit, ← ht]
    simp only [List.append_assoc]
  have hred : FreeGroup.IsReduced
      (Y.toWord ++ (List.replicate (k - 15) a.toWord).flatten ++ b) := by
    obtain ⟨t, ht⟩ := hpre
    have h := FreeGroup.isReduced_toWord (x := W)
    rw [← ht] at h
    exact h.left_of_append
  let Z := FreeGroup.mk (Y.toWord ++ (List.replicate (k - 15) a.toWord).flatten ++ b)
  have hZword : Z.toWord =
      Y.toWord ++ (List.replicate (k - 15) a.toWord).flatten ++ b := by
    rw [FreeGroup.toWord_mk, hred.reduce_eq]
  have hZpre : Z.toWord <+: W.toWord := by rw [hZword]; exact hpre
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ s - 1, relators (m := m) n j))
  have hUgroup : U = a ^ k * FreeGroup.mk b := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk hUword
  have hZgroup : Z = Y * a ^ (k - 15) * FreeGroup.mk b := by
    dsimp only [Z]
    simp only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
  have hcoset : f Z = f U := by
    rw [hZgroup, hUgroup]
    simp only [map_mul]
    rw [hY, ← map_mul, ← pow_add, show 15 + (k - 15) = k by omega]
  have hnormal := (hcore.classify Z U).mpr hcoset
  obtain ⟨p, e₁, e₃, htri, hin, hout⟩ := hcore.prefix_triangle W hW Z hZpre
  have hZsplit : Z.toWord = (Y.toWord ++ (List.replicate 16 a.toWord).flatten) ++
      ((List.replicate (k - 31) a.toWord).flatten ++ b) := by
    rw [hZword, show k - 15 = 16 + (k - 31) by omega,
      List.replicate_add, List.flatten_append]
    simp only [List.append_assoc]
  have hmarker : (List.replicate 15 a.toWord).flatten <+:
      (List.replicate (k - 31) a.toWord).flatten ++ b :=
    (flatten_replicate_prefix a.toWord (show 15 ≤ k - 31 by omega)).trans
      (List.prefix_append _ _)
  have hno : ¬((List.replicate (k - 31) a.toWord).flatten ++ b) <:+: e₁.toWord := by
    intro h
    exact (isPowerFreeModulo_iff n (s - 1) 15 e₁).mp htri.free.1 a haprim hnot
      (hmarker.isInfix.trans h)
  have hretained : Y.toWord ++ (List.replicate 16 a.toWord).flatten <+:
      (rankCanonicalForm n (s - 1) Z).toWord :=
    (isPrefix_of_suffix_avoids _ _ _ _ (hZsplit.symm.trans hin) hno).trans
      ⟨e₃.toWord, hout.symm⟩
  rw [hnormal] at hretained
  obtain ⟨T, hT⟩ := hretained
  refine ⟨Y, T, hT.symm, ?_⟩
  change f (Y * a ^ n * Y⁻¹) = f (a ^ n)
  rw [map_mul, map_mul, map_inv, hY, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  rw [← pow_add, show 15 + n = n + 15 by omega, pow_add,
    mul_assoc, mul_inv_cancel, mul_one]

end BurnsideX.Proof
