/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.C109PhysicalSecondElimination
public import LeanPool.WeightedClockIdentifiability.Compatible31EightAddressCover

/-!
C109 DRE21 PRIME31 arithmetic, derived from the literal inputs in
C109-review-025 (DRE20). This module is included in the pinned Palomar build.
No extra trusted evaluation, true-pencil assumption, or rational-competitor premise.
-/

@[expose] public section

namespace C109DRE21.Prime31Data
open Polynomial Matrix
open scoped BigOperators
open CXS6106n.ObservationSeparation
open CXS6106n.ActualTwoPort29 CXS6106n.ActualTwoPort29.PhysicalTwoPort
open C109DRE20
open C109DRE20.Compatible31PhysicalQx
open C109DRE20.Compatible31PhysicalQuadratics
open C109DRE20.Compatible31NumeratorSources
open C109DRE20.Compatible31JointPairNecessity
open C109DRE20.PhysicalJointPair
open C109DRE20.PhysicalFirstElimination
open C109DRE20.PhysicalSecondElimination
noncomputable section

/-- Binary support code; never an extra observation. -/
def supportCode (F : Finset (Fin 5)) : ℕ := ∑ i ∈ F, 2 ^ i.val

/-- Measured singleton and pair readings at increment one, indexed by support code. -/
def rawLevel1 : ℕ → ℝ
  | 1 => (15529/46002 : ℝ)
  | 2 => (19493/58807 : ℝ)
  | 4 => (8453/25446 : ℝ)
  | 8 => (18703/56082 : ℝ)
  | 16 => (20073/59753 : ℝ)
  | 3 => (12346/36925 : ℝ)
  | 5 => (22969/68076 : ℝ)
  | 9 => (25345/75378 : ℝ)
  | 17 => (5463/16118 : ℝ)
  | 6 => (28757/87583 : ℝ)
  | 10 => (32171/97039 : ℝ)
  | 18 => (34521/103447 : ℝ)
  | 12 => (1059/3199 : ℝ)
  | 20 => (5801/17342 : ℝ)
  | 24 => (16100/47951 : ℝ)
  | _ => 0

/-- Measured singleton and pair readings at increment two, indexed by support code. -/
def rawLevel2 : ℕ → ℝ
  | 1 => (9860/29031 : ℝ)
  | 2 => (3456/10459 : ℝ)
  | 4 => (11237/33921 : ℝ)
  | 8 => (13034/39111 : ℝ)
  | 16 => (7202/21391 : ℝ)
  | 3 => (607/1814 : ℝ)
  | 5 => (19172/56229 : ℝ)
  | 9 => (22127/65643 : ℝ)
  | 17 => (24697/72396 : ℝ)
  | 6 => (13392/41219 : ℝ)
  | 10 => (6363/19232 : ℝ)
  | 18 => (7029/21061 : ℝ)
  | 12 => (23010/69947 : ℝ)
  | 20 => (4450/13291 : ℝ)
  | 24 => (10431/30980 : ℝ)
  | _ => 0

/-- One literal baseline plus precisely the fifteen supports at two levels. -/
def PRIME31 : Readings31 where
  baseline := (5669/16971 : ℝ)
  level1 F := rawLevel1 (supportCode F.val)
  level2 F := rawLevel2 (supportCode F.val)

/-- The normalized observation table for the literal PRIME31 readings. -/
abbrev primeData := PRIME31.normalized

theorem literal_protocol_count : 1 + 2 * Fintype.card Support31 = 31 := by
  rw [support31_card]

theorem baseline_positive : 0 < PRIME31.baseline := by norm_num [PRIME31]

private theorem prime_singleton_raw_ne (i : Fin 5) :
    rawLevel1 (2 ^ i.val) ≠ rawLevel2 (2 ^ i.val) := by
  fin_cases i <;> norm_num [rawLevel1, rawLevel2]

private theorem prime_pair_raw_ne (i j : Fin 5) (hij : i ≠ j) :
    rawLevel1 (2 ^ i.val + 2 ^ j.val) ≠ rawLevel2 (2 ^ i.val + 2 ^ j.val) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [rawLevel1, rawLevel2]

theorem prime_nonflat : NonflatTable (fun i j : Fin 5 => i ≠ j) primeData := by
  constructor
  · intro i
    have hcode : supportCode (singletonSupport i).val = 2 ^ i.val := by
      simp [supportCode, singletonSupport]
    change PRIME31.level1 (singletonSupport i) / PRIME31.baseline ≠
      PRIME31.level2 (singletonSupport i) / PRIME31.baseline
    apply mt (div_left_inj₀ baseline_positive.ne').mp
    simp only [PRIME31, hcode]
    exact prime_singleton_raw_ne i
  · intro i j hij
    have hcode : supportCode (pairSupport i j hij).val = 2 ^ i.val + 2 ^ j.val := by
      simp [supportCode, pairSupport, hij]
    change (if h : i = j then 0 else PRIME31.level1 (pairSupport i j h) / PRIME31.baseline) ≠
      (if h : i = j then 0 else PRIME31.level2 (pairSupport i j h) / PRIME31.baseline)
    simp only [dite_eq_right hij]
    apply mt (div_left_inj₀ baseline_positive.ne').mp
    simp only [PRIME31, hcode]
    exact prime_pair_raw_ne i j hij

@[simp] theorem diagonalA_value (i : Fin 5) :
    extractedDiagonalA primeData i =
      ![(2010/5657 : ℝ), (24865/33942 : ℝ),
        (2825/5657 : ℝ), (3690/5657 : ℝ), (25811/33942 : ℝ)] i := by
  fin_cases i <;> norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_01 : extractedMinorA primeData 0 1 = (2983/33942 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_10 : extractedMinorA primeData 1 0 = (2983/33942 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_02 : extractedMinorA primeData 0 2 = (854/5657 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_20 : extractedMinorA primeData 2 0 = (854/5657 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_03 : extractedMinorA primeData 0 3 = (1206/5657 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_30 : extractedMinorA primeData 3 0 = (1206/5657 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_04 : extractedMinorA primeData 0 4 = (8777/33942 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_40 : extractedMinorA primeData 4 0 = (8777/33942 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_12 : extractedMinorA primeData 1 2 = (1971/5657 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_21 : extractedMinorA primeData 2 1 = (1971/5657 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_13 : extractedMinorA primeData 1 3 = (2682/5657 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_31 : extractedMinorA primeData 3 1 = (2682/5657 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_14 : extractedMinorA primeData 1 4 = (18829/33942 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_41 : extractedMinorA primeData 4 1 = (18829/33942 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_23 : extractedMinorA primeData 2 3 = (6943/33942 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_32 : extractedMinorA primeData 3 2 = (6943/33942 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_24 : extractedMinorA primeData 2 4 = (10007/33942 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_42 : extractedMinorA primeData 4 2 = (10007/33942 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_34 : extractedMinorA primeData 3 4 = (14009/33942 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorA_43 : extractedMinorA primeData 4 3 = (14009/33942 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem diagonalB_value (i : Fin 5) :
    extractedDiagonalB primeData i =
      ![(4191/11338 : ℝ), (8155/11338 : ℝ),
        (2784/5669 : ℝ), (7365/11338 : ℝ), (8735/11338 : ℝ)] i := by
  fin_cases i <;> norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_01 : extractedMinorB primeData 0 1 = (504/5669 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_10 : extractedMinorB primeData 1 0 = (504/5669 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_02 : extractedMinorB primeData 0 2 = (936/5669 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_20 : extractedMinorB primeData 2 0 = (936/5669 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_03 : extractedMinorB primeData 0 3 = (2451/11338 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_30 : extractedMinorB primeData 3 0 = (2451/11338 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_04 : extractedMinorB primeData 0 4 = (3051/11338 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_40 : extractedMinorB primeData 4 0 = (3051/11338 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_12 : extractedMinorB primeData 1 2 = (1848/5669 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_21 : extractedMinorB primeData 2 1 = (1848/5669 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_13 : extractedMinorB primeData 1 3 = (5313/11338 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_31 : extractedMinorB primeData 3 1 = (5313/11338 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_14 : extractedMinorB primeData 1 4 = (6293/11338 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_41 : extractedMinorB primeData 4 1 = (6293/11338 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_23 : extractedMinorB primeData 2 3 = (1102/5669 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_32 : extractedMinorB primeData 3 2 = (1102/5669 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_24 : extractedMinorB primeData 2 4 = (1682/5669 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_42 : extractedMinorB primeData 4 2 = (1682/5669 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_34 : extractedMinorB primeData 3 4 = (2381/5669 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem minorB_43 : extractedMinorB primeData 4 3 = (2381/5669 : ℝ) := by
  norm_num [rawLevel1, rawLevel2, PRIME31, primeData, supportCode,
    Readings31.normalized, singletonSupport, pairSupport, extractedDiagonalA, extractedDiagonalB,
    extractedMinorA, extractedMinorB, extractedProductA, extractedProductB,
    singletonA, singletonB, pairA, pairB, pairH]

@[simp] theorem productB_01 : extractedProductB primeData 0 1 = (22748901/128550244 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_10 : extractedProductB primeData 1 0 = (22748901/128550244 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_02 : extractedProductB primeData 0 2 = (527688/32137561 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_20 : extractedProductB primeData 2 0 = (527688/32137561 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_03 : extractedProductB primeData 0 3 = (3077277/128550244 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_30 : extractedProductB primeData 3 0 = (3077277/128550244 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_04 : extractedProductB primeData 0 4 = (2016147/128550244 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_40 : extractedProductB primeData 4 0 = (2016147/128550244 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_12 : extractedProductB primeData 1 2 = (875448/32137561 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_21 : extractedProductB primeData 2 1 = (875448/32137561 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_13 : extractedProductB primeData 1 3 = (-177219/128550244 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_31 : extractedProductB primeData 3 1 = (-177219/128550244 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_14 : extractedProductB primeData 1 4 = (-116109/128550244 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_41 : extractedProductB primeData 4 1 = (-116109/128550244 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_23 : extractedProductB primeData 2 3 = (4004842/32137561 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_32 : extractedProductB primeData 3 2 = (4004842/32137561 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_24 : extractedProductB primeData 2 4 = (2623862/32137561 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_42 : extractedProductB primeData 4 2 = (2623862/32137561 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_34 : extractedProductB primeData 3 4 = (10341719/128550244 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem productB_43 : extractedProductB primeData 4 3 = (10341719/128550244 : ℝ) := by
  norm_num [extractedProductB]

@[simp] theorem gap_0 : gap primeData 0 = (-919107/64139066 : ℝ) := by norm_num [gap]

@[simp] theorem gap_1 : gap primeData 1 = (1280590/96208599 : ℝ) := by norm_num [gap]

@[simp] theorem gap_2 : gap primeData 2 = (265837/32069533 : ℝ) := by norm_num [gap]

@[simp] theorem gap_3 : gap primeData 3 = (173415/64139066 : ℝ) := by norm_num [gap]

@[simp] theorem gap_4 : gap primeData 4 = (-959563/96208599 : ℝ) := by norm_num [gap]

@[simp] theorem pairK_01 : pairK primeData 0 1 = (-9528200717/2181626190924 : ℝ) := by
  norm_num [pairK]

@[simp] theorem pairK_02 : pairK primeData 0 2 = (3698540567/363604365154 : ℝ) := by
  norm_num [pairK]

@[simp] theorem pairK_03 : pairK primeData 0 3 = (-967296072/181802182577 : ℝ) := by
  norm_num [pairK]

@[simp] theorem pairK_04 : pairK primeData 0 4 = (-9206130697/2181626190924 : ℝ) := by
  norm_num [pairK]

@[simp] theorem pairK_12 : pairK primeData 1 2 = (-3612595719/363604365154 : ℝ) := by
  norm_num [pairK]

@[simp] theorem pairK_13 : pairK primeData 1 3 = (3700999475/727208730308 : ℝ) := by
  norm_num [pairK]

@[simp] theorem pairK_14 : pairK primeData 1 4 = (1227764941/363604365154 : ℝ) := by
  norm_num [pairK]

@[simp] theorem pairK_23 : pairK primeData 2 3 = (-1882651616/545406547731 : ℝ) := by
  norm_num [pairK]

@[simp] theorem pairK_24 : pairK primeData 2 4 = (1834282955/545406547731 : ℝ) := by
  norm_num [pairK]

@[simp] theorem pairK_34 : pairK primeData 3 4 = (6270489863/2181626190924 : ℝ) := by
  norm_num [pairK]

@[simp] theorem dataA_value : dataA primeData = (11/3 : ℝ) := by norm_num [dataA]

@[simp] theorem dataB_value : dataB primeData = (13/7 : ℝ) := by norm_num [dataB]

theorem forest_guards :
    (∀ i, 0 < extractedDiagonalA primeData i ∧ extractedDiagonalA primeData i ≤ 1 ∧
      0 < extractedDiagonalB primeData i ∧ extractedDiagonalB primeData i ≤ 1) ∧
    (∀ i j, i ≠ j → 0 < extractedMinorA primeData i j ∧ extractedMinorA primeData i j ≤ 1 ∧
      0 < extractedMinorB primeData i j ∧ extractedMinorB primeData i j ≤ 1) := by
  constructor
  · intro i; fin_cases i <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num

theorem all_product_guards (i j : Fin 5) (hij : i ≠ j) :
    extractedProductB primeData i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num

theorem all_signal_guards (i : Fin 5) : gap primeData i ≠ 0 := by
  fin_cases i <;> norm_num

/-- Ascending coefficients. Exact polynomial identities, not sampled evaluations. -/
def poly : List ℝ → Polynomial ℝ
  | [] => 0
  | a :: xs => C a + X * poly xs

@[simp] theorem poly_eval_nil (u : ℝ) : (poly []).eval u = 0 := by simp [poly]

/-- Addressed candidate root for the initial x coordinate. -/
def rootX (b : Bool) : ℝ := if b then (39819/124718 : ℝ) else (3183/11338 : ℝ)

theorem quadraticX_identity :
    C109DRE20.PhysicalQx.Qx primeData =
      poly [(42247959/128550244 : ℝ), (-12472/5669 : ℝ), (11/3 : ℝ)] := by
  apply Polynomial.funext
  intro u
  simp only [C109DRE20.PhysicalQx.Qx, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  change dataA primeData * u^2 -
    (dataA primeData * extractedDiagonalB primeData 0 +
      dataB primeData * extractedDiagonalB primeData 1 - extractedDiagonalB primeData 2) * u +
    dataB primeData * extractedProductB primeData 0 1 = _
  norm_num [poly]
  ring

theorem factorX : C109DRE20.PhysicalQx.Qx primeData =
    C ((C109DRE20.PhysicalQx.Qx primeData).coeff 2) * (X-C (rootX false)) * (X-C (rootX true)) := by
  simp only [quadraticX_identity]
  have hc : (poly [(42247959/128550244 : ℝ), (-12472/5669 : ℝ),
      (11/3 : ℝ)]).coeff 2 =
      (11/3 : ℝ) := by
    simp [poly]
  rw [hc]
  apply Polynomial.funext
  intro u
  norm_num [poly, rootX]
  ring

/-- Exact two-root factorization certificate for the x quadratic. -/
noncomputable def coverX : QuadraticCover (C109DRE20.PhysicalQx.Qx primeData) where
  root₀ := rootX false
  root₁ := rootX true
  coeff_two_ne := by rw [quadraticX_identity]; norm_num [poly]
  factor := factorX

@[simp] theorem coverX_at (b : Bool) : coverX.rootAt b = rootX b := by
  cases b <;> rfl

/-- Addressed candidate root for the initial q coordinate. -/
def rootQ (b : Bool) : ℝ := if b then (7469/65689 : ℝ) else (-1 : ℝ)

theorem quadraticQ_identity :
    Qq primeData =
      poly [(-649803/128550244 : ℝ), (1266285/32137561 : ℝ), (5714943/128550244 : ℝ)] := by
  apply Polynomial.funext
  intro u
  norm_num [Qq, poly]
  ring

theorem factorQ : Qq primeData =
    C ((Qq primeData).coeff 2) * (X-C (rootQ false)) * (X-C (rootQ true)) := by
  simp only [quadraticQ_identity]
  have hc : (poly [(-649803/128550244 : ℝ), (1266285/32137561 : ℝ),
      (5714943/128550244 : ℝ)]).coeff 2 =
      (5714943/128550244 : ℝ) := by
    simp [poly]
  rw [hc]
  apply Polynomial.funext
  intro u
  norm_num [poly, rootQ]
  ring

/-- Exact two-root factorization certificate for the q quadratic. -/
noncomputable def coverQ : QuadraticCover (Qq primeData) where
  root₀ := rootQ false
  root₁ := rootQ true
  coeff_two_ne := by rw [quadraticQ_identity]; norm_num [poly]
  factor := factorQ

@[simp] theorem coverQ_at (b : Bool) : coverQ.rootAt b = rootQ b := by
  cases b <;> rfl

/-- Addressed candidate root for the initial z coordinate. -/
def rootZ (b : Bool) : ℝ := if b then (7469/65689 : ℝ) else (-1 : ℝ)

theorem quadraticZ_identity :
    Qz primeData =
      poly [(-425733/128550244 : ℝ), (829635/32137561 : ℝ), (3744273/128550244 : ℝ)] := by
  apply Polynomial.funext
  intro u
  norm_num [Qz, poly]
  ring

theorem factorZ : Qz primeData =
    C ((Qz primeData).coeff 2) * (X-C (rootZ false)) * (X-C (rootZ true)) := by
  simp only [quadraticZ_identity]
  have hc : (poly [(-425733/128550244 : ℝ), (829635/32137561 : ℝ),
      (3744273/128550244 : ℝ)]).coeff 2 =
      (3744273/128550244 : ℝ) := by
    simp [poly]
  rw [hc]
  apply Polynomial.funext
  intro u
  norm_num [poly, rootZ]
  ring

/-- Exact two-root factorization certificate for the z quadratic. -/
noncomputable def coverZ : QuadraticCover (Qz primeData) where
  root₀ := rootZ false
  root₁ := rootZ true
  coeff_two_ne := by rw [quadraticZ_identity]; norm_num [poly]
  factor := factorZ

@[simp] theorem coverZ_at (b : Bool) : coverZ.rootAt b = rootZ b := by
  cases b <;> rfl

/- This concrete table forces rational coordinate values; competitor rates
remain arbitrary real. The inherited cover theorem permits irrational and
repeated factor roots generally. No square-free predicate is used. -/
end
end C109DRE21.Prime31Data
