/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Interface

/-!
# Unchanged long-complement turns

Two marker positions in one canonical word give the basic contraction step.
If at least fifteen periods survive the complement, the literal modified word
is already canonical at the previous rank, so normalization changes nothing.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- IH 11 gives contraction as well as extension: any canonical occurrence of
at least fifteen periods can be replaced by any other exponent at least fifteen,
with its two literal outer contexts unchanged. -/
theorem RankCoreHypotheses.replace_periodic_exponent {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (h : RankCoreHypotheses m n i triangles) (a : FreeGroup (Fin m))
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ j ≤ i, relators n j))
    (L R : List (Fin m × Bool)) (k N : ℕ) (hk : 15 ≤ k) (hN : 15 ≤ N)
    (hcan : FreeGroup.mk (L ++ (List.replicate k a.toWord).flatten ++ R) ∈ canonicalWords n i)
    (hred : FreeGroup.IsReduced (L ++ (List.replicate k a.toWord).flatten ++ R)) :
    FreeGroup.mk (L ++ (List.replicate N a.toWord).flatten ++ R) ∈ canonicalWords n i ∧
      FreeGroup.IsReduced (L ++ (List.replicate N a.toWord).flatten ++ R) := by
  have hfirstRep : (List.replicate k a.toWord).flatten =
      (List.replicate 15 a.toWord).flatten ++ (List.replicate (k - 15) a.toWord).flatten := by
    rw [← List.flatten_append, ← List.replicate_add, show 15 + (k - 15) = k by omega]
  have hlastRep : (List.replicate k a.toWord).flatten =
      (List.replicate (k - 15) a.toWord).flatten ++ (List.replicate 15 a.toWord).flatten := by
    rw [← List.flatten_append, ← List.replicate_add, Nat.sub_add_cancel hk]
  have hfirst :
      FreeGroup.mk (L ++ (List.replicate 15 a.toWord).flatten ++
        ((List.replicate (k - 15) a.toWord).flatten ++ R)) ∈ canonicalWords n i ∧
      FreeGroup.IsReduced (L ++ (List.replicate 15 a.toWord).flatten ++
        ((List.replicate (k - 15) a.toWord).flatten ++ R)) := by
    simpa only [hfirstRep, List.append_assoc] using And.intro hcan hred
  have hlast :
      FreeGroup.mk ((L ++ (List.replicate (k - 15) a.toWord).flatten) ++
        (List.replicate 15 a.toWord).flatten ++ R) ∈ canonicalWords n i ∧
      FreeGroup.IsReduced ((L ++ (List.replicate (k - 15) a.toWord).flatten) ++
        (List.replicate 15 a.toWord).flatten ++ R) := by
    simpa only [hlastRep, List.append_assoc] using And.intro hcan hred
  have hbase := canonicalWords_marker_splice h a ha hnot
    L ((List.replicate (k - 15) a.toWord).flatten ++ R)
    (L ++ (List.replicate (k - 15) a.toWord).flatten) R hfirst hlast
  have hLword : (FreeGroup.mk L).toWord = L := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hbase.2.left_of_append.left_of_append]
  have hRword : (FreeGroup.mk R).toWord = R := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hbase.2.right_of_append]
  have hgroup (t : ℕ) : FreeGroup.mk (L ++ (List.replicate t a.toWord).flatten ++ R) =
      FreeGroup.mk L * a ^ t * FreeGroup.mk R := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
  have hbaseMem : FreeGroup.mk L * a ^ 15 * FreeGroup.mk R ∈ canonicalWords n i := by
    rw [← hgroup]
    exact hbase.1
  have hbaseRed : FreeGroup.IsReduced
      ((FreeGroup.mk L).toWord ++ (List.replicate 15 a.toWord).flatten ++ (FreeGroup.mk
          R).toWord) := by
    rw [hLword, hRword]
    exact hbase.2
  obtain ⟨hnew, hnewRed⟩ := h.extend a ha hnot (FreeGroup.mk L) (FreeGroup.mk R)
    (FreeGroup.mk L) (FreeGroup.mk R) hbaseRed hbaseRed hbaseMem hbaseMem N hN
  rw [hLword, hRword] at hnewRed
  exact ⟨by rwa [hgroup], hnewRed⟩

/-- The group complement in the long-power case has a nonnegative natural
exponent; the literal remainder is retained on the right. -/
theorem complement_eq_power_sub_mul_remainder {m : ℕ} (a : FreeGroup (Fin m))
    (n k : ℕ) (hnk : n ≤ k) (u a₁ : List (Fin m × Bool))
    (hu : u = (List.replicate k a.toWord).flatten ++ a₁) :
    (a ^ n)⁻¹ * FreeGroup.mk u = a ^ (k - n) * FreeGroup.mk a₁ := by
  have hpow : a ^ k = a ^ n * a ^ (k - n) := by
    rw [← pow_add, show n + (k - n) = k by omega]
  rw [hu, ← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord, hpow]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- Source Type 1: if at least fifteen periods remain after complementation,
the literal modified word is already canonical at the preceding rank. The
chosen maximal occurrence and its supplied period define an actual rank turn. -/
theorem exists_unchanged_rank_turn_of_long_power {m : ℕ} (n r : ℕ)
    (hn : 0 < n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n (r - 1) triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (L u R : List (Fin m × Bool)) (hmax : IsMaximalRankOccurrence n r A L u R)
    (a : FreeGroup (Fin m)) (hrel : a ^ n ∈ relators n r)
    (k : ℕ) (a₁ : List (Fin m × Bool))
    (hu : u = (List.replicate k a.toWord).flatten ++ a₁)
    (ha₁ : a₁ <+: a.toWord) (hk : n + 15 ≤ k) :
    ∃ B : FreeGroup (Fin m), IsRankTurn n r A B ∧ B ∈ canonicalWords n (r - 1) ∧
      B = FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R ∧
      B.toWord = L ++ (List.replicate (k - n) a.toWord).flatten ++ a₁ ++ R := by
  have ha := (root_properties_of_pow_mem_relators n r hn hr a hrel).1
  have hnot := relator_not_mem_earlier_of_definition n r hn hr (a ^ n) hrel
  have hword := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  have hraw : L ++ (List.replicate k a.toWord).flatten ++ (a₁ ++ R) = A.toWord := by
    rw [hword, hu]
    simp only [List.append_assoc]
  have hcan : FreeGroup.mk (L ++ (List.replicate k a.toWord).flatten ++ (a₁ ++ R)) ∈
      canonicalWords n (r - 1) := by
    rw [hraw, FreeGroup.mk_toWord]
    exact hA
  have hred : FreeGroup.IsReduced
      (L ++ (List.replicate k a.toWord).flatten ++ (a₁ ++ R)) := by
    rw [hraw]
    exact FreeGroup.isReduced_toWord
  obtain ⟨hnew, hnewRed⟩ := hprev.replace_periodic_exponent a ha hnot
    L (a₁ ++ R) k (k - n) (by omega) (by omega) hcan hred
  let B := FreeGroup.mk (L ++ (List.replicate (k - n) a.toWord).flatten ++ (a₁ ++ R))
  have hBword : B.toWord = L ++ (List.replicate (k - n) a.toWord).flatten ++ a₁ ++ R := by
    rw [FreeGroup.toWord_mk, hnewRed.reduce_eq]
    simp only [List.append_assoc]
  have hBgroup : B = FreeGroup.mk L * a ^ (k - n) * FreeGroup.mk a₁ * FreeGroup.mk R := by
    change FreeGroup.mk (L ++ (List.replicate (k - n) a.toWord).flatten ++ (a₁ ++ R)) = _
    simp only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord, mul_assoc]
  have hcomplement := complement_eq_power_sub_mul_remainder a n k (by omega) u a₁ hu
  have hmodified : FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R = B := by
    rw [mul_assoc (FreeGroup.mk L) ((a ^ n)⁻¹) (FreeGroup.mk u), hcomplement]
    simpa only [mul_assoc] using hBgroup.symm
  have hperiod : u <+: (List.replicate (k + 1) a.toWord).flatten := by
    obtain ⟨T, hT⟩ := ha₁
    refine ⟨T, ?_⟩
    rw [hu, List.replicate_succ', List.flatten_append, List.flatten_singleton,
      List.append_assoc, hT]
  have hturn : IsRankTurn n r A B := by
    apply (isRankTurn_iff n r A B).mpr
    refine ⟨hA, L, u, R, a, k + 1, hmax, hrel, hperiod, ?_⟩
    rw [hmodified, hprev.fixed B hnew]
  exact ⟨B, hturn, hnew, hmodified.symm, hBword⟩

end BurnsideX.Proof
