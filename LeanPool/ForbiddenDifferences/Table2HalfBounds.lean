/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dean, Haley Havard, Elizabeth
   Hawkins, Patch Heard, Andrew Lott, Alex Rice, "Notes and computations on forbidden
   differences", arXiv:2508.03650, https://arxiv.org/abs/2508.03650. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See the Lean Pool project card for the upstream source.
-/

public import LeanPool.ForbiddenDifferences.Defs

import LeanPool.ForbiddenDifferences.TableCertDefs
import LeanPool.ForbiddenDifferences.Table2HalfCerts01
import LeanPool.ForbiddenDifferences.Table2HalfNodes01
import LeanPool.ForbiddenDifferences.Table2HalfNodes02
import LeanPool.ForbiddenDifferences.Table2HalfNodes04

/-!
# Kernel-Verified Upper Bounds for `Table2` (`136 ≤ N ≤ 500`)

Combines verified `pm1HalfSet` certificate trees via `forbidDiffMax_primeSubOne_two_mul_le` to
establish `D(ℙ - 1, 2 * M) ≤ 2 * b` for all breakpoints covering `136 ≤ N ≤ 500`.
-/

public section

namespace ForbiddenDifferences

private lemma pm1HalfCand_all_of_segs {N cand : Nat} (hN : N ≤ 250)
    (hseg : ∀ k : Nat, k < 5 →
      (List.range 50).all (fun i ↦
        let d := k * 50 + i
        decide (N ≤ d) || decide (d = 0) || decide (d ∈ pm1HalfDiffs250Lo) ||
          decide (d ∈ pm1HalfDiffs250Hi) || natBit cand d) = true) :
    (List.range N).all
      (fun d ↦ decide (d = 0) || decide (d ∈ pm1HalfDiffs250) || natBit cand d) = true := by
  rw [List.all_eq_true]
  intro d hd
  rw [List.mem_range] at hd
  have hlt : d < 250 := lt_of_lt_of_le hd hN
  have hs := List.all_eq_true.mp (hseg (d / 50) (by omega)) (d % 50) (List.mem_range.mpr (by omega))
  dsimp only at hs
  have hdiv : d / 50 * 50 + d % 50 = d := by omega
  rw [hdiv] at hs
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hs ⊢
  rcases hs with (((hge | h0) | hlo) | hhi) | hbit
  · omega
  · exact Or.inl (Or.inl h0)
  · exact Or.inl (Or.inr (List.mem_append.mpr (Or.inl hlo)))
  · exact Or.inl (Or.inr (List.mem_append.mpr (Or.inr hhi)))
  · exact Or.inr hbit

/-- Kernel-verified upper bound `D(pm1HalfSet, 76) ≤ 7`. -/
private theorem forbidDiffMax_pm1Half_76_le :
    forbidDiffMax pm1HalfSet 76 ≤ 7 :=
  forbidDiffMax_pm1Half_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table2Half_76_chunk_0

/-- Kernel-verified upper bound `D(ℙ - 1, 152) ≤ 14`. -/
theorem forbidDiffMax_primeSubOne_152_le :
    forbidDiffMax (shiftSet primeSet (-1)) 152 ≤ 14 := by
  have h : forbidDiffMax (shiftSet primeSet (-1)) 152 ≤ 2 * forbidDiffMax pm1HalfSet 76 :=
    forbidDiffMax_primeSubOne_two_mul_le 76
  have hm := forbidDiffMax_pm1Half_76_le
  omega

/-- Kernel-verified upper bound `D(pm1HalfSet, 104) ≤ 8`. -/
private theorem forbidDiffMax_pm1Half_104_le :
    forbidDiffMax pm1HalfSet 104 ≤ 8 :=
  forbidDiffMax_pm1Half_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table2Half_104_chunk_1

/-- Kernel-verified upper bound `D(ℙ - 1, 208) ≤ 16`. -/
theorem forbidDiffMax_primeSubOne_208_le :
    forbidDiffMax (shiftSet primeSet (-1)) 208 ≤ 16 := by
  have h : forbidDiffMax (shiftSet primeSet (-1)) 208 ≤ 2 * forbidDiffMax pm1HalfSet 104 :=
    forbidDiffMax_primeSubOne_two_mul_le 104
  have hm := forbidDiffMax_pm1Half_104_le
  omega

/-- Kernel-verified upper bound `D(pm1HalfSet, 121) ≤ 10`. -/
private theorem forbidDiffMax_pm1Half_121_le :
    forbidDiffMax pm1HalfSet 121 ≤ 10 :=
  forbidDiffMax_pm1Half_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table2Half_121_chunk_2

/-- Kernel-verified upper bound `D(ℙ - 1, 242) ≤ 20`. -/
theorem forbidDiffMax_primeSubOne_242_le :
    forbidDiffMax (shiftSet primeSet (-1)) 242 ≤ 20 := by
  have h : forbidDiffMax (shiftSet primeSet (-1)) 242 ≤ 2 * forbidDiffMax pm1HalfSet 121 :=
    forbidDiffMax_primeSubOne_two_mul_le 121
  have hm := forbidDiffMax_pm1Half_121_le
  omega

/-- Kernel-verified upper bound `D(pm1HalfSet, 149) ≤ 11`. -/
private theorem forbidDiffMax_pm1Half_149_le :
    forbidDiffMax pm1HalfSet 149 ≤ 11 :=
  forbidDiffMax_pm1Half_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table2Half_149_node_12

/-- Kernel-verified upper bound `D(ℙ - 1, 298) ≤ 22`. -/
theorem forbidDiffMax_primeSubOne_298_le :
    forbidDiffMax (shiftSet primeSet (-1)) 298 ≤ 22 := by
  have h : forbidDiffMax (shiftSet primeSet (-1)) 298 ≤ 2 * forbidDiffMax pm1HalfSet 149 :=
    forbidDiffMax_primeSubOne_two_mul_le 149
  have hm := forbidDiffMax_pm1Half_149_le
  omega

private lemma pm1Half_244_cand_ok :
    (List.range 244).all
      (fun d ↦ decide (d = 0) || decide (d ∈ pm1HalfDiffs250) ||
        natBit 0x77d2ed679eebb5b769edfa5fbcb36de697df279b5b3cd7e92ed659b4b3490 d) = true := by
  refine pm1HalfCand_all_of_segs (by omega) fun k hk ↦ ?_
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Kernel-verified upper bound `D(pm1HalfSet, 244) ≤ 12`. -/
private theorem forbidDiffMax_pm1Half_244_le :
    forbidDiffMax pm1HalfSet 244 ≤ 12 :=
  forbidDiffMax_pm1Half_le_succ_of_exists_checkNatCert (by decide) pm1Half_244_cand_ok
    Table2Half_244_node_143

/-- Kernel-verified upper bound `D(ℙ - 1, 488) ≤ 24`. -/
theorem forbidDiffMax_primeSubOne_488_le :
    forbidDiffMax (shiftSet primeSet (-1)) 488 ≤ 24 := by
  have h : forbidDiffMax (shiftSet primeSet (-1)) 488 ≤ 2 * forbidDiffMax pm1HalfSet 244 :=
    forbidDiffMax_primeSubOne_two_mul_le 244
  have hm := forbidDiffMax_pm1Half_244_le
  omega

private lemma pm1Half_250_cand_ok :
    (List.range 250).all
      (fun d ↦ decide (d = 0) || decide (d ∈ pm1HalfDiffs250) ||
        natBit 0x1d77d2ed679eebb5b769edfa5fbcb36de697df279b5b3cd7e92ed659b4b3490 d) = true := by
  refine pm1HalfCand_all_of_segs (by omega) fun k hk ↦ ?_
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Kernel-verified upper bound `D(pm1HalfSet, 250) ≤ 13`. -/
private theorem forbidDiffMax_pm1Half_250_le :
    forbidDiffMax pm1HalfSet 250 ≤ 13 :=
  forbidDiffMax_pm1Half_le_succ_of_exists_checkNatCert (by decide) pm1Half_250_cand_ok
    Table2Half_250_node_88

/-- Kernel-verified upper bound `D(ℙ - 1, 500) ≤ 26`. -/
theorem forbidDiffMax_primeSubOne_500_le :
    forbidDiffMax (shiftSet primeSet (-1)) 500 ≤ 26 := by
  have h : forbidDiffMax (shiftSet primeSet (-1)) 500 ≤ 2 * forbidDiffMax pm1HalfSet 250 :=
    forbidDiffMax_primeSubOne_two_mul_le 250
  have hm := forbidDiffMax_pm1Half_250_le
  omega

end ForbiddenDifferences
