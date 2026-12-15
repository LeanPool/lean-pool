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

import LeanPool.ForbiddenDifferences.NatCertificate
import LeanPool.ForbiddenDifferences.SquareShiftTwoCertDefs
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts01
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts02
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts03
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts04
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts05
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts06
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts07
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts08
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts09
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts10
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts11
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts12
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts13
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts14
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts15
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts16
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts17
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts18
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts19
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts20
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts21
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts22
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts23
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts24
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts25
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts26
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts27
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts28
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts29
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts30
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts31
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts32
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts33
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts34
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts35
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts36
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts37
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts38
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts39
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts40
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts41
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts42
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts43
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts44
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts45
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts46
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts47
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts48
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts49
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts50
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts51
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts52
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts53
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts54
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts55
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts56
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts57
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts58
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts59
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts60
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts61
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts62
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts63
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts64
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts65
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts66
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts67
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts68
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts69
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts70
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts71
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts72
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts73
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts74
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts75
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts76
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts77
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts78
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts79
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts80
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts81
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts82
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts83
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts84
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts85
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts86
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts87
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts88
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts89
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts90
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts91
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts92
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts93
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts94
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts95
import LeanPool.ForbiddenDifferences.SquareShiftTwoCerts96

/-!
# Kernel-Verified Upper Bounds for $D(S + 2, N)$ Breakpoints

Combines the verified branch-and-bound certificate chunks to establish exact upper bounds
`forbidDiffMax (shiftSet posSquareSet 2) N ≤ b` at the 19 subadditivity breakpoints
covering all `51 ≤ N ≤ 150`.
-/

public section

namespace ForbiddenDifferences

/-- Kernel-verified upper bound `D(S + 2, 9) ≤ 3`. -/
theorem forbidDiffMax_posSquareSet_add_two_9_le :
    forbidDiffMax (shiftSet posSquareSet 2) 9 ≤ 3 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_9_chunk_0

/-- Kernel-verified upper bound `D(S + 2, 21) ≤ 6`. -/
theorem forbidDiffMax_posSquareSet_add_two_21_le :
    forbidDiffMax (shiftSet posSquareSet 2) 21 ≤ 6 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_21_chunk_1

/-- Kernel-verified upper bound `D(S + 2, 54) ≤ 15`. -/
theorem forbidDiffMax_posSquareSet_add_two_54_le :
    forbidDiffMax (shiftSet posSquareSet 2) 54 ≤ 15 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_54_chunk_2

/-- Kernel-verified upper bound `D(S + 2, 58) ≤ 16`. -/
theorem forbidDiffMax_posSquareSet_add_two_58_le :
    forbidDiffMax (shiftSet posSquareSet 2) 58 ≤ 16 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_58_chunk_3

/-- Kernel-verified upper bound `D(S + 2, 62) ≤ 17`. -/
theorem forbidDiffMax_posSquareSet_add_two_62_le :
    forbidDiffMax (shiftSet posSquareSet 2) 62 ≤ 17 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_62_chunk_4

/-- Kernel-verified upper bound `D(S + 2, 69) ≤ 18`. -/
theorem forbidDiffMax_posSquareSet_add_two_69_le :
    forbidDiffMax (shiftSet posSquareSet 2) 69 ≤ 18 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_69_chunk_5

/-- Kernel-verified upper bound `D(S + 2, 74) ≤ 20`. -/
theorem forbidDiffMax_posSquareSet_add_two_74_le :
    forbidDiffMax (shiftSet posSquareSet 2) 74 ≤ 20 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_74_chunk_6

/-- Kernel-verified upper bound `D(S + 2, 82) ≤ 22`. -/
theorem forbidDiffMax_posSquareSet_add_two_82_le :
    forbidDiffMax (shiftSet posSquareSet 2) 82 ≤ 22 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_82_chunk_7

/-- Kernel-verified upper bound `D(S + 2, 86) ≤ 23`. -/
theorem forbidDiffMax_posSquareSet_add_two_86_le :
    forbidDiffMax (shiftSet posSquareSet 2) 86 ≤ 23 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_86_chunk_8

private theorem sp2_94_node_3 :
    ∃ c : NatCert, checkNatCert 94 sp2Diffs150 sp2Mask150
      0x3ff7fffbfff7bfbff7fbf7b6 24 c = true :=
  exists_checkNatCert_branch (v := 70) (by decide) (by decide) (by decide) (by decide)
    sp2_94_chunk_10 sp2_94_chunk_11

private theorem sp2_94_node_4 :
    ∃ c : NatCert, checkNatCert 94 sp2Diffs150 sp2Mask150
      0x3ff7fffbfff7ffbff7fbf7b6 24 c = true :=
  exists_checkNatCert_branch (v := 46) (by decide) (by decide) (by decide) (by decide)
    sp2_94_chunk_9 sp2_94_node_3

/-- Kernel-verified upper bound `D(S + 2, 94) ≤ 25`. -/
theorem forbidDiffMax_posSquareSet_add_two_94_le :
    forbidDiffMax (shiftSet posSquareSet 2) 94 ≤ 25 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_94_node_4

private theorem sp2_98_node_4 :
    ∃ c : NatCert, checkNatCert 98 sp2Diffs150 sp2Mask150
      0x3fff77ffbfdf7ffbff7fbf7b6 25 c = true :=
  exists_checkNatCert_branch (v := 42) (by decide) (by decide) (by decide) (by decide)
    sp2_98_chunk_14 sp2_98_chunk_15

private theorem sp2_98_node_5 :
    ∃ c : NatCert, checkNatCert 98 sp2Diffs150 sp2Mask150
      0x3fff7fffbfdf7ffbff7fbf7b6 25 c = true :=
  exists_checkNatCert_branch (v := 79) (by decide) (by decide) (by decide) (by decide)
    sp2_98_chunk_13 sp2_98_node_4

private theorem sp2_98_node_6 :
    ∃ c : NatCert, checkNatCert 98 sp2Diffs150 sp2Mask150
      0x3fff7fffbfff7ffbff7fbf7b6 25 c = true :=
  exists_checkNatCert_branch (v := 57) (by decide) (by decide) (by decide) (by decide)
    sp2_98_chunk_12 sp2_98_node_5

/-- Kernel-verified upper bound `D(S + 2, 98) ≤ 26`. -/
theorem forbidDiffMax_posSquareSet_add_two_98_le :
    forbidDiffMax (shiftSet posSquareSet 2) 98 ≤ 26 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_98_node_6

private theorem sp2_105_node_9 :
    ∃ c : NatCert, checkNatCert 105 sp2Diffs150 sp2Mask150
      0x1bffff7fffbb7e6bfbff5dbf7b6 26 c = true :=
  exists_checkNatCert_branch (v := 24) (by decide) (by decide) (by decide) (by decide)
    sp2_105_chunk_23 sp2_105_chunk_24

private theorem sp2_105_node_10 :
    ∃ c : NatCert, checkNatCert 105 sp2Diffs150 sp2Mask150
      0x1bffff7fffbb7e7bfbff5dbf7b6 26 c = true :=
  exists_checkNatCert_branch (v := 48) (by decide) (by decide) (by decide) (by decide)
    sp2_105_chunk_22 sp2_105_node_9

private theorem sp2_105_node_11 :
    ∃ c : NatCert, checkNatCert 105 sp2Diffs150 sp2Mask150
      0x1bffff7fffbb7e7bfbff5fbf7b6 26 c = true :=
  exists_checkNatCert_branch (v := 21) (by decide) (by decide) (by decide) (by decide)
    sp2_105_chunk_21 sp2_105_node_10

private theorem sp2_105_node_12 :
    ∃ c : NatCert, checkNatCert 105 sp2Diffs150 sp2Mask150
      0x1bffff7fffbb7e7ffbff5fbf7b6 26 c = true :=
  exists_checkNatCert_branch (v := 46) (by decide) (by decide) (by decide) (by decide)
    sp2_105_chunk_20 sp2_105_node_11

private theorem sp2_105_node_13 :
    ∃ c : NatCert, checkNatCert 105 sp2Diffs150 sp2Mask150
      0x1bffff7fffbb7e7ffbff7fbf7b6 26 c = true :=
  exists_checkNatCert_branch (v := 25) (by decide) (by decide) (by decide) (by decide)
    sp2_105_chunk_19 sp2_105_node_12

private theorem sp2_105_node_14 :
    ∃ c : NatCert, checkNatCert 105 sp2Diffs150 sp2Mask150
      0x1bffff7fffbbfe7ffbff7fbf7b6 26 c = true :=
  exists_checkNatCert_branch (v := 59) (by decide) (by decide) (by decide) (by decide)
    sp2_105_chunk_18 sp2_105_node_13

private theorem sp2_105_node_15 :
    ∃ c : NatCert, checkNatCert 105 sp2Diffs150 sp2Mask150
      0x1bffff7fffbbff7ffbff7fbf7b6 26 c = true :=
  exists_checkNatCert_branch (v := 52) (by decide) (by decide) (by decide) (by decide)
    sp2_105_chunk_17 sp2_105_node_14

private theorem sp2_105_node_16 :
    ∃ c : NatCert, checkNatCert 105 sp2Diffs150 sp2Mask150
      0x1bffff7fffbfff7ffbff7fbf7b6 26 c = true :=
  exists_checkNatCert_branch (v := 62) (by decide) (by decide) (by decide) (by decide)
    sp2_105_chunk_16 sp2_105_node_15

/-- Kernel-verified upper bound `D(S + 2, 105) ≤ 27`. -/
theorem forbidDiffMax_posSquareSet_add_two_105_le :
    forbidDiffMax (shiftSet posSquareSet 2) 105 ≤ 27 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_105_node_16

private theorem sp2_110_node_2 :
    ∃ c : NatCert, checkNatCert 110 sp2Diffs150 sp2Mask150
      0x2dbdfbf5ffbbfdf7fbbff5fbf7b6 27 c = true :=
  exists_checkNatCert_branch (v := 84) (by decide) (by decide) (by decide) (by decide)
    sp2_110_chunk_25 sp2_110_chunk_26

private theorem sp2_110_node_10 :
    ∃ c : NatCert, checkNatCert 110 sp2Diffs150 sp2Mask150
      0x2fbffef7fffbfbc7ffbff7dbf7b6 28 c = true :=
  exists_checkNatCert_branch (v := 73) (by decide) (by decide) (by decide) (by decide)
    sp2_110_chunk_32 sp2_110_chunk_33

private theorem sp2_110_node_11 :
    ∃ c : NatCert, checkNatCert 110 sp2Diffs150 sp2Mask150
      0x2fbffef7fffbffc7ffbff7dbf7b6 28 c = true :=
  exists_checkNatCert_branch (v := 58) (by decide) (by decide) (by decide) (by decide)
    sp2_110_chunk_31 sp2_110_node_10

private theorem sp2_110_node_12 :
    ∃ c : NatCert, checkNatCert 110 sp2Diffs150 sp2Mask150
      0x2fbffef7fffbffe7ffbff7dbf7b6 28 c = true :=
  exists_checkNatCert_branch (v := 53) (by decide) (by decide) (by decide) (by decide)
    sp2_110_chunk_30 sp2_110_node_11

private theorem sp2_110_node_13 :
    ∃ c : NatCert, checkNatCert 110 sp2Diffs150 sp2Mask150
      0x2fbffff7fffbffe7ffbff7dbf7b6 28 c = true :=
  exists_checkNatCert_branch (v := 88) (by decide) (by decide) (by decide) (by decide)
    sp2_110_chunk_29 sp2_110_node_12

private theorem sp2_110_node_14 :
    ∃ c : NatCert, checkNatCert 110 sp2Diffs150 sp2Mask150
      0x2fbffff7fffbfff7ffbff7dbf7b6 28 c = true :=
  exists_checkNatCert_branch (v := 52) (by decide) (by decide) (by decide) (by decide)
    sp2_110_chunk_28 sp2_110_node_13

private theorem sp2_110_node_15 :
    ∃ c : NatCert, checkNatCert 110 sp2Diffs150 sp2Mask150
      0x2fbffff7fffbfff7ffbff7fbf7b6 28 c = true :=
  exists_checkNatCert_branch (v := 21) (by decide) (by decide) (by decide) (by decide)
    sp2_110_chunk_27 sp2_110_node_14

private theorem sp2_110_node_16 :
    ∃ c : NatCert, checkNatCert 110 sp2Diffs150 sp2Mask150
      0x3fbffff7fffbfff7ffbff7fbf7b6 28 c = true :=
  exists_checkNatCert_branch (v := 108) (by decide) (by decide) (by decide) (by decide)
    sp2_110_node_2 sp2_110_node_15

/-- Kernel-verified upper bound `D(S + 2, 110) ≤ 29`. -/
theorem forbidDiffMax_posSquareSet_add_two_110_le :
    forbidDiffMax (shiftSet posSquareSet 2) 110 ≤ 29 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_110_node_16

private theorem sp2_118_node_9 :
    ∃ c : NatCert, checkNatCert 118 sp2Diffs150 sp2Mask150
      0x3ff7bffbd7f7fb5ff7ffbff7dbf7b6 30 c = true :=
  exists_checkNatCert_branch (v := 19) (by decide) (by decide) (by decide) (by decide)
    sp2_118_chunk_41 sp2_118_chunk_42

private theorem sp2_118_node_10 :
    ∃ c : NatCert, checkNatCert 118 sp2Diffs150 sp2Mask150
      0x3ff7bffbd7fffb5ff7ffbff7dbf7b6 30 c = true :=
  exists_checkNatCert_branch (v := 75) (by decide) (by decide) (by decide) (by decide)
    sp2_118_chunk_40 sp2_118_node_9

private theorem sp2_118_node_11 :
    ∃ c : NatCert, checkNatCert 118 sp2Diffs150 sp2Mask150
      0x3ff7bffbf7fffb5ff7ffbff7dbf7b6 30 c = true :=
  exists_checkNatCert_branch (v := 85) (by decide) (by decide) (by decide) (by decide)
    sp2_118_chunk_39 sp2_118_node_10

private theorem sp2_118_node_12 :
    ∃ c : NatCert, checkNatCert 118 sp2Diffs150 sp2Mask150
      0x3fffbffbf7fffb5ff7ffbff7dbf7b6 30 c = true :=
  exists_checkNatCert_branch (v := 107) (by decide) (by decide) (by decide) (by decide)
    sp2_118_chunk_38 sp2_118_node_11

private theorem sp2_118_node_13 :
    ∃ c : NatCert, checkNatCert 118 sp2Diffs150 sp2Mask150
      0x3fffbffbf7fffb7ff7ffbff7dbf7b6 30 c = true :=
  exists_checkNatCert_branch (v := 61) (by decide) (by decide) (by decide) (by decide)
    sp2_118_chunk_37 sp2_118_node_12

private theorem sp2_118_node_14 :
    ∃ c : NatCert, checkNatCert 118 sp2Diffs150 sp2Mask150
      0x3fffbffff7fffb7ff7ffbff7dbf7b6 30 c = true :=
  exists_checkNatCert_branch (v := 90) (by decide) (by decide) (by decide) (by decide)
    sp2_118_chunk_36 sp2_118_node_13

private theorem sp2_118_node_15 :
    ∃ c : NatCert, checkNatCert 118 sp2Diffs150 sp2Mask150
      0x3fffbffff7fffb7ff7ffbff7fbf7b6 30 c = true :=
  exists_checkNatCert_branch (v := 21) (by decide) (by decide) (by decide) (by decide)
    sp2_118_chunk_35 sp2_118_node_14

private theorem sp2_118_node_16 :
    ∃ c : NatCert, checkNatCert 118 sp2Diffs150 sp2Mask150
      0x3fffbffff7fffbfff7ffbff7fbf7b6 30 c = true :=
  exists_checkNatCert_branch (v := 63) (by decide) (by decide) (by decide) (by decide)
    sp2_118_chunk_34 sp2_118_node_15

/-- Kernel-verified upper bound `D(S + 2, 118) ≤ 31`. -/
theorem forbidDiffMax_posSquareSet_add_two_118_le :
    forbidDiffMax (shiftSet posSquareSet 2) 118 ≤ 31 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_118_node_16

private theorem sp2_122_node_11 :
    ∃ c : NatCert, checkNatCert 122 sp2Diffs150 sp2Mask150
      0x3ffffbfedd77ffbffd7ef3f76fbf7b6 31 c = true :=
  exists_checkNatCert_branch (v := 107) (by decide) (by decide) (by decide) (by decide)
    sp2_122_chunk_52 sp2_122_chunk_53

private theorem sp2_122_node_12 :
    ∃ c : NatCert, checkNatCert 122 sp2Diffs150 sp2Mask150
      0x3ffffbfedd77ffbffd7ff3f76fbf7b6 31 c = true :=
  exists_checkNatCert_branch (v := 44) (by decide) (by decide) (by decide) (by decide)
    sp2_122_chunk_51 sp2_122_node_11

private theorem sp2_122_node_13 :
    ∃ c : NatCert, checkNatCert 122 sp2Diffs150 sp2Mask150
      0x3ffffbfedd77ffbfff7ff3f76fbf7b6 31 c = true :=
  exists_checkNatCert_branch (v := 53) (by decide) (by decide) (by decide) (by decide)
    sp2_122_chunk_50 sp2_122_node_12

private theorem sp2_122_node_14 :
    ∃ c : NatCert, checkNatCert 122 sp2Diffs150 sp2Mask150
      0x3ffffbfedd77ffbfff7ff3f77fbf7b6 31 c = true :=
  exists_checkNatCert_branch (v := 24) (by decide) (by decide) (by decide) (by decide)
    sp2_122_chunk_49 sp2_122_node_13

private theorem sp2_122_node_15 :
    ∃ c : NatCert, checkNatCert 122 sp2Diffs150 sp2Mask150
      0x3ffffbfedd7fffbfff7ff3f77fbf7b6 31 c = true :=
  exists_checkNatCert_branch (v := 79) (by decide) (by decide) (by decide) (by decide)
    sp2_122_chunk_48 sp2_122_node_14

private theorem sp2_122_node_16 :
    ∃ c : NatCert, checkNatCert 122 sp2Diffs150 sp2Mask150
      0x3ffffbfefd7fffbfff7ff3f77fbf7b6 31 c = true :=
  exists_checkNatCert_branch (v := 89) (by decide) (by decide) (by decide) (by decide)
    sp2_122_chunk_47 sp2_122_node_15

private theorem sp2_122_node_17 :
    ∃ c : NatCert, checkNatCert 122 sp2Diffs150 sp2Mask150
      0x3ffffbfffd7fffbfff7ff3f77fbf7b6 31 c = true :=
  exists_checkNatCert_branch (v := 92) (by decide) (by decide) (by decide) (by decide)
    sp2_122_chunk_46 sp2_122_node_16

private theorem sp2_122_node_18 :
    ∃ c : NatCert, checkNatCert 122 sp2Diffs150 sp2Mask150
      0x3ffffbffff7fffbfff7ff3f77fbf7b6 31 c = true :=
  exists_checkNatCert_branch (v := 85) (by decide) (by decide) (by decide) (by decide)
    sp2_122_chunk_45 sp2_122_node_17

private theorem sp2_122_node_19 :
    ∃ c : NatCert, checkNatCert 122 sp2Diffs150 sp2Mask150
      0x3ffffbffff7fffbfff7ffbf77fbf7b6 31 c = true :=
  exists_checkNatCert_branch (v := 39) (by decide) (by decide) (by decide) (by decide)
    sp2_122_chunk_44 sp2_122_node_18

private theorem sp2_122_node_20 :
    ∃ c : NatCert, checkNatCert 122 sp2Diffs150 sp2Mask150
      0x3ffffbffff7fffbfff7ffbff7fbf7b6 31 c = true :=
  exists_checkNatCert_branch (v := 31) (by decide) (by decide) (by decide) (by decide)
    sp2_122_chunk_43 sp2_122_node_19

/-- Kernel-verified upper bound `D(S + 2, 122) ≤ 32`. -/
theorem forbidDiffMax_posSquareSet_add_two_122_le :
    forbidDiffMax (shiftSet posSquareSet 2) 122 ≤ 32 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_122_node_20

private theorem sp2_130_node_2 :
    ∃ c : NatCert, checkNatCert 130 sp2Diffs150 sp2Mask150
      0x3f7ff7fbfbff77ffbff77bf3b65b9f3b4 32 c = true :=
  exists_checkNatCert_branch (v := 52) (by decide) (by decide) (by decide) (by decide)
    sp2_130_chunk_54 sp2_130_chunk_55

private theorem sp2_130_node_15 :
    ∃ c : NatCert, checkNatCert 130 sp2Diffs150 sp2Mask150
      0x3f7effebdfff7fd7beff7e7b7e6fbf7b6 33 c = true :=
  exists_checkNatCert_branch (v := 72) (by decide) (by decide) (by decide) (by decide)
    sp2_130_chunk_66 sp2_130_chunk_67

private theorem sp2_130_node_16 :
    ∃ c : NatCert, checkNatCert 130 sp2Diffs150 sp2Mask150
      0x3f7effebdfff7fd7beff7e7bfe6fbf7b6 33 c = true :=
  exists_checkNatCert_branch (v := 35) (by decide) (by decide) (by decide) (by decide)
    sp2_130_chunk_65 sp2_130_node_15

private theorem sp2_130_node_17 :
    ∃ c : NatCert, checkNatCert 130 sp2Diffs150 sp2Mask150
      0x3f7effebdfff7fdfbeff7e7bfe6fbf7b6 33 c = true :=
  exists_checkNatCert_branch (v := 71) (by decide) (by decide) (by decide) (by decide)
    sp2_130_chunk_64 sp2_130_node_16

private theorem sp2_130_node_18 :
    ∃ c : NatCert, checkNatCert 130 sp2Diffs150 sp2Mask150
      0x3f7efffbdfff7fdfbeff7e7bfe6fbf7b6 33 c = true :=
  exists_checkNatCert_branch (v := 104) (by decide) (by decide) (by decide) (by decide)
    sp2_130_chunk_63 sp2_130_node_17

private theorem sp2_130_node_19 :
    ∃ c : NatCert, checkNatCert 130 sp2Diffs150 sp2Mask150
      0x3f7efffbdfff7fdfbfff7e7bfe6fbf7b6 33 c = true :=
  exists_checkNatCert_branch (v := 60) (by decide) (by decide) (by decide) (by decide)
    sp2_130_chunk_62 sp2_130_node_18

private theorem sp2_130_node_20 :
    ∃ c : NatCert, checkNatCert 130 sp2Diffs150 sp2Mask150
      0x3f7efffbdfff7fffbfff7e7bfe6fbf7b6 33 c = true :=
  exists_checkNatCert_branch (v := 73) (by decide) (by decide) (by decide) (by decide)
    sp2_130_chunk_61 sp2_130_node_19

private theorem sp2_130_node_21 :
    ∃ c : NatCert, checkNatCert 130 sp2Diffs150 sp2Mask150
      0x3f7ffffbdfff7fffbfff7e7bfe6fbf7b6 33 c = true :=
  exists_checkNatCert_branch (v := 116) (by decide) (by decide) (by decide) (by decide)
    sp2_130_chunk_60 sp2_130_node_20

private theorem sp2_130_node_22 :
    ∃ c : NatCert, checkNatCert 130 sp2Diffs150 sp2Mask150
      0x3f7ffffbdfff7fffbfff7efbfe6fbf7b6 33 c = true :=
  exists_checkNatCert_branch (v := 43) (by decide) (by decide) (by decide) (by decide)
    sp2_130_chunk_59 sp2_130_node_21

private theorem sp2_130_node_23 :
    ∃ c : NatCert, checkNatCert 130 sp2Diffs150 sp2Mask150
      0x3f7ffffbdfff7fffbfff7efbfe7fbf7b6 33 c = true :=
  exists_checkNatCert_branch (v := 24) (by decide) (by decide) (by decide) (by decide)
    sp2_130_chunk_58 sp2_130_node_22

private theorem sp2_130_node_24 :
    ∃ c : NatCert, checkNatCert 130 sp2Diffs150 sp2Mask150
      0x3f7ffffbdfff7fffbfff7ffbfe7fbf7b6 33 c = true :=
  exists_checkNatCert_branch (v := 44) (by decide) (by decide) (by decide) (by decide)
    sp2_130_chunk_57 sp2_130_node_23

private theorem sp2_130_node_25 :
    ∃ c : NatCert, checkNatCert 130 sp2Diffs150 sp2Mask150
      0x3f7ffffbffff7fffbfff7ffbfe7fbf7b6 33 c = true :=
  exists_checkNatCert_branch (v := 97) (by decide) (by decide) (by decide) (by decide)
    sp2_130_chunk_56 sp2_130_node_24

private theorem sp2_130_node_26 :
    ∃ c : NatCert, checkNatCert 130 sp2Diffs150 sp2Mask150
      0x3f7ffffbffff7fffbfff7ffbff7fbf7b6 33 c = true :=
  exists_checkNatCert_branch (v := 28) (by decide) (by decide) (by decide) (by decide)
    sp2_130_node_2 sp2_130_node_25

/-- Kernel-verified upper bound `D(S + 2, 130) ≤ 34`. -/
theorem forbidDiffMax_posSquareSet_add_two_130_le :
    forbidDiffMax (shiftSet posSquareSet 2) 130 ≤ 34 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_130_node_26

private theorem sp2_134_node_16 :
    ∃ c : NatCert, checkNatCert 134 sp2Diffs150 sp2Mask150
      0x3ff7fbfb3bfff5fdfbdfe6bf3ee6fbf7b6 34 c = true :=
  exists_checkNatCert_branch (v := 22) (by decide) (by decide) (by decide) (by decide)
    sp2_134_chunk_82 sp2_134_chunk_83

private theorem sp2_134_node_17 :
    ∃ c : NatCert, checkNatCert 134 sp2Diffs150 sp2Mask150
      0x3ff7fbfb3bfff5fdfbdfe6bf3fe6fbf7b6 34 c = true :=
  exists_checkNatCert_branch (v := 32) (by decide) (by decide) (by decide) (by decide)
    sp2_134_chunk_81 sp2_134_node_16

private theorem sp2_134_node_18 :
    ∃ c : NatCert, checkNatCert 134 sp2Diffs150 sp2Mask150
      0x3ff7fbfb3bfff5fdfbffe6bf3fe6fbf7b6 34 c = true :=
  exists_checkNatCert_branch (v := 61) (by decide) (by decide) (by decide) (by decide)
    sp2_134_chunk_80 sp2_134_node_17

private theorem sp2_134_node_19 :
    ∃ c : NatCert, checkNatCert 134 sp2Diffs150 sp2Mask150
      0x3ff7fbfb3bfff5fdfbffe6ff3fe6fbf7b6 34 c = true :=
  exists_checkNatCert_branch (v := 46) (by decide) (by decide) (by decide) (by decide)
    sp2_134_chunk_79 sp2_134_node_18

private theorem sp2_134_node_20 :
    ∃ c : NatCert, checkNatCert 134 sp2Diffs150 sp2Mask150
      0x3ff7fbfbbbfff5fdfbffe6ff3fe6fbf7b6 34 c = true :=
  exists_checkNatCert_branch (v := 103) (by decide) (by decide) (by decide) (by decide)
    sp2_134_chunk_78 sp2_134_node_19

private theorem sp2_134_node_21 :
    ∃ c : NatCert, checkNatCert 134 sp2Diffs150 sp2Mask150
      0x3ff7fbffbbfff5fdfbffe6ff3fe6fbf7b6 34 c = true :=
  exists_checkNatCert_branch (v := 106) (by decide) (by decide) (by decide) (by decide)
    sp2_134_chunk_77 sp2_134_node_20

private theorem sp2_134_node_22 :
    ∃ c : NatCert, checkNatCert 134 sp2Diffs150 sp2Mask150
      0x3ff7fbffbffff5fdfbffe6ff3fe6fbf7b6 34 c = true :=
  exists_checkNatCert_branch (v := 98) (by decide) (by decide) (by decide) (by decide)
    sp2_134_chunk_76 sp2_134_node_21

private theorem sp2_134_node_23 :
    ∃ c : NatCert, checkNatCert 134 sp2Diffs150 sp2Mask150
      0x3ff7ffffbffff5fdfbffe6ff3fe6fbf7b6 34 c = true :=
  exists_checkNatCert_branch (v := 114) (by decide) (by decide) (by decide) (by decide)
    sp2_134_chunk_75 sp2_134_node_22

private theorem sp2_134_node_24 :
    ∃ c : NatCert, checkNatCert 134 sp2Diffs150 sp2Mask150
      0x3ff7ffffbffff5fdfbffe6ff3fe7fbf7b6 34 c = true :=
  exists_checkNatCert_branch (v := 24) (by decide) (by decide) (by decide) (by decide)
    sp2_134_chunk_74 sp2_134_node_23

private theorem sp2_134_node_25 :
    ∃ c : NatCert, checkNatCert 134 sp2Diffs150 sp2Mask150
      0x3ff7ffffbffff5fffbffe6ff3fe7fbf7b6 34 c = true :=
  exists_checkNatCert_branch (v := 73) (by decide) (by decide) (by decide) (by decide)
    sp2_134_chunk_73 sp2_134_node_24

private theorem sp2_134_node_26 :
    ∃ c : NatCert, checkNatCert 134 sp2Diffs150 sp2Mask150
      0x3ff7ffffbffff5fffbffe6ff3ff7fbf7b6 34 c = true :=
  exists_checkNatCert_branch (v := 28) (by decide) (by decide) (by decide) (by decide)
    sp2_134_chunk_72 sp2_134_node_25

private theorem sp2_134_node_27 :
    ∃ c : NatCert, checkNatCert 134 sp2Diffs150 sp2Mask150
      0x3ff7ffffbffff5fffbfff6ff3ff7fbf7b6 34 c = true :=
  exists_checkNatCert_branch (v := 52) (by decide) (by decide) (by decide) (by decide)
    sp2_134_chunk_71 sp2_134_node_26

private theorem sp2_134_node_28 :
    ∃ c : NatCert, checkNatCert 134 sp2Diffs150 sp2Mask150
      0x3ff7ffffbffff7fffbfff6ff3ff7fbf7b6 34 c = true :=
  exists_checkNatCert_branch (v := 81) (by decide) (by decide) (by decide) (by decide)
    sp2_134_chunk_70 sp2_134_node_27

private theorem sp2_134_node_29 :
    ∃ c : NatCert, checkNatCert 134 sp2Diffs150 sp2Mask150
      0x3ff7ffffbffff7fffbfff6ffbff7fbf7b6 34 c = true :=
  exists_checkNatCert_branch (v := 39) (by decide) (by decide) (by decide) (by decide)
    sp2_134_chunk_69 sp2_134_node_28

private theorem sp2_134_node_30 :
    ∃ c : NatCert, checkNatCert 134 sp2Diffs150 sp2Mask150
      0x3ff7ffffbffff7fffbfff7ffbff7fbf7b6 34 c = true :=
  exists_checkNatCert_branch (v := 48) (by decide) (by decide) (by decide) (by decide)
    sp2_134_chunk_68 sp2_134_node_29

/-- Kernel-verified upper bound `D(S + 2, 134) ≤ 35`. -/
theorem forbidDiffMax_posSquareSet_add_two_134_le :
    forbidDiffMax (shiftSet posSquareSet 2) 134 ≤ 35 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_134_node_30

private theorem sp2_142_node_2 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3efff77ffebff7f6ff7af6d37bb7f3fb77b2 35 c = true :=
  exists_checkNatCert_branch (v := 79) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_84 sp2_142_chunk_85

private theorem sp2_142_node_6 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x1ffef7dfef9edb677edb7fc7ff3ff6fbf736 35 c = true :=
  exists_checkNatCert_branch (v := 114) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_87 sp2_142_chunk_88

private theorem sp2_142_node_7 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x1ffef7dfef9edb677efb7fc7ff3ff6fbf736 35 c = true :=
  exists_checkNatCert_branch (v := 69) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_86 sp2_142_node_6

private theorem sp2_142_node_11 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3ffdf7fef7bdfbe7fdfafdc5b6b7e7f3f6b6 35 c = true :=
  exists_checkNatCert_branch (v := 21) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_90 sp2_142_chunk_91

private theorem sp2_142_node_16 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3dfef5edb6b5ebf5fefbf7d7afbff7fbf6b6 35 c = true :=
  exists_checkNatCert_branch (v := 56) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_94 sp2_142_chunk_95

private theorem sp2_142_node_28 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3fbff7bfb7bdfbf1eff9ff52bfbff7fbd7b6 36 c = true :=
  exists_checkNatCert_branch (v := 84) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_105 sp2_142_chunk_106

private theorem sp2_142_node_29 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3fbff7bfb7bdfbf1eff9ff56bfbff7fbd7b6 36 c = true :=
  exists_checkNatCert_branch (v := 50) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_104 sp2_142_node_28

private theorem sp2_142_node_30 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3fbff7bfb7bdfbf1eff9ff57bfbff7fbd7b6 36 c = true :=
  exists_checkNatCert_branch (v := 48) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_103 sp2_142_node_29

private theorem sp2_142_node_31 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3fbff7bfb7bdfbf5eff9ff57bfbff7fbd7b6 36 c = true :=
  exists_checkNatCert_branch (v := 82) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_102 sp2_142_node_30

private theorem sp2_142_node_32 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3fbff7bfb7bdfbf5effbff57bfbff7fbd7b6 36 c = true :=
  exists_checkNatCert_branch (v := 65) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_101 sp2_142_node_31

private theorem sp2_142_node_33 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3ffff7bfb7bdfbf5effbff57bfbff7fbd7b6 36 c = true :=
  exists_checkNatCert_branch (v := 134) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_100 sp2_142_node_32

private theorem sp2_142_node_34 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3ffff7ffb7bdfbf5effbff57bfbff7fbd7b6 36 c = true :=
  exists_checkNatCert_branch (v := 118) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_99 sp2_142_node_33

private theorem sp2_142_node_35 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3ffff7ffb7bdfbf5effbff57bfbff7fbf7b6 36 c = true :=
  exists_checkNatCert_branch (v := 13) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_98 sp2_142_node_34

private theorem sp2_142_node_36 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3ffff7ffb7bdfbf5fffbff57bfbff7fbf7b6 36 c = true :=
  exists_checkNatCert_branch (v := 76) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_97 sp2_142_node_35

private theorem sp2_142_node_37 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3ffff7ffb7bdfbf5fffbffd7bfbff7fbf7b6 36 c = true :=
  exists_checkNatCert_branch (v := 55) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_96 sp2_142_node_36

private theorem sp2_142_node_38 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3ffff7fff7bdfbf5fffbffd7bfbff7fbf7b6 36 c = true :=
  exists_checkNatCert_branch (v := 110) (by decide) (by decide) (by decide) (by decide)
    sp2_142_node_16 sp2_142_node_37

private theorem sp2_142_node_39 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3ffff7fff7bffbf5fffbffd7bfbff7fbf7b6 36 c = true :=
  exists_checkNatCert_branch (v := 97) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_93 sp2_142_node_38

private theorem sp2_142_node_40 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3ffff7fff7bffbf7fffbffd7bfbff7fbf7b6 36 c = true :=
  exists_checkNatCert_branch (v := 81) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_92 sp2_142_node_39

private theorem sp2_142_node_41 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3ffff7fff7bffbf7fffbffd7ffbff7fbf7b6 36 c = true :=
  exists_checkNatCert_branch (v := 46) (by decide) (by decide) (by decide) (by decide)
    sp2_142_node_11 sp2_142_node_40

private theorem sp2_142_node_42 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3ffff7ffffbffbf7fffbffd7ffbff7fbf7b6 36 c = true :=
  exists_checkNatCert_branch (v := 107) (by decide) (by decide) (by decide) (by decide)
    sp2_142_chunk_89 sp2_142_node_41

private theorem sp2_142_node_43 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3ffff7ffffbffff7fffbffd7ffbff7fbf7b6 36 c = true :=
  exists_checkNatCert_branch (v := 90) (by decide) (by decide) (by decide) (by decide)
    sp2_142_node_7 sp2_142_node_42

private theorem sp2_142_node_44 :
    ∃ c : NatCert, checkNatCert 142 sp2Diffs150 sp2Mask150
      0x3ffff7ffffbffff7fffbfff7ffbff7fbf7b6 36 c = true :=
  exists_checkNatCert_branch (v := 53) (by decide) (by decide) (by decide) (by decide)
    sp2_142_node_2 sp2_142_node_43

/-- Kernel-verified upper bound `D(S + 2, 142) ≤ 37`. -/
theorem forbidDiffMax_posSquareSet_add_two_142_le :
    forbidDiffMax (shiftSet posSquareSet 2) 142 ≤ 37 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_142_node_44

private theorem sp2_149_node_6 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0xbff7fe7f7cf2db7b77fbaf7b7bfbf76fbb7b6 36 c = true :=
  exists_checkNatCert_branch (v := 147) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_111 sp2_149_chunk_112

private theorem sp2_149_node_7 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0xbff7fe7f7cf2db7b77fbaf7f7bfbf76fbb7b6 36 c = true :=
  exists_checkNatCert_branch (v := 54) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_110 sp2_149_node_6

private theorem sp2_149_node_8 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0xbff7fe7f7cf2db7b77fbaf7f7bfbf77fbb7b6 36 c = true :=
  exists_checkNatCert_branch (v := 24) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_109 sp2_149_node_7

private theorem sp2_149_node_9 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0xbff7fe7f7cf2db7b77fbbf7f7bfbf77fbb7b6 36 c = true :=
  exists_checkNatCert_branch (v := 64) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_108 sp2_149_node_8

private theorem sp2_149_node_10 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0xbff7fe7f7ef2db7b77fbbf7f7bfbf77fbb7b6 36 c = true :=
  exists_checkNatCert_branch (v := 109) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_107 sp2_149_node_9

private theorem sp2_149_node_18 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x19ffbfd7bdb69cfd76fddbfef7fdbbe6faf796 36 c = true :=
  exists_checkNatCert_branch (v := 29) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_118 sp2_149_chunk_119

private theorem sp2_149_node_19 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x19ffbfd7bdb69cfd76fddbfef7fdbbf6faf796 36 c = true :=
  exists_checkNatCert_branch (v := 28) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_117 sp2_149_node_18

private theorem sp2_149_node_20 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x19ffbfd7bdb69cfd76fddbfef7fdbbf6fbf796 36 c = true :=
  exists_checkNatCert_branch (v := 16) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_116 sp2_149_node_19

private theorem sp2_149_node_21 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x19ffbfd7bdb69cfd76ffdbfef7fdbbf6fbf796 36 c = true :=
  exists_checkNatCert_branch (v := 73) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_115 sp2_149_node_20

private theorem sp2_149_node_22 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x19ffbfd7bdb69cfd76ffdbfef7fdbff6fbf796 36 c = true :=
  exists_checkNatCert_branch (v := 34) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_114 sp2_149_node_21

private theorem sp2_149_node_23 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x19ffbfd7bdb69cfdf6ffdbfef7fdbff6fbf796 36 c = true :=
  exists_checkNatCert_branch (v := 87) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_113 sp2_149_node_22

private theorem sp2_149_node_32 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x19dffff3dff5bdfb77dffbfd73d92de3dbe7b4 36 c = true :=
  exists_checkNatCert_branch (v := 81) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_126 sp2_149_chunk_127

private theorem sp2_149_node_33 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bdffff3dff5bdfb77dffbfd73d92de3dbe7b4 36 c = true :=
  exists_checkNatCert_branch (v := 145) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_125 sp2_149_node_32

private theorem sp2_149_node_34 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bdffff3fff5bdfb77dffbfd73d92de3dbe7b4 36 c = true :=
  exists_checkNatCert_branch (v := 117) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_124 sp2_149_node_33

private theorem sp2_149_node_35 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bdffff3fff5bdfb77dffbfd73d92de7dbe7b4 36 c = true :=
  exists_checkNatCert_branch (v := 26) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_123 sp2_149_node_34

private theorem sp2_149_node_36 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bdffff3fff5bdfb77dffbfdf3d92de7dbe7b4 36 c = true :=
  exists_checkNatCert_branch (v := 55) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_122 sp2_149_node_35

private theorem sp2_149_node_37 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bdffff3fff5bdfbf7dffbfdf3d92de7dbe7b4 36 c = true :=
  exists_checkNatCert_branch (v := 87) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_121 sp2_149_node_36

private theorem sp2_149_node_38 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bdffff3fff5bdfbf7dffbfdf3db2de7dbe7b4 36 c = true :=
  exists_checkNatCert_branch (v := 41) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_120 sp2_149_node_37

private theorem sp2_149_node_41 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bfefff77ff6bdf7f6ff7af6d37b37f3fb77b2 36 c = true :=
  exists_checkNatCert_branch (v := 139) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_128 sp2_149_chunk_129

private theorem sp2_149_node_48 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1b7ef6d37bf5b9ff77fafbf7d6f33ff77bf7b2 36 c = true :=
  exists_checkNatCert_branch (v := 21) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_134 sp2_149_chunk_135

private theorem sp2_149_node_49 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1b7ef6d37bf7b9ff77fafbf7d6f33ff77bf7b2 36 c = true :=
  exists_checkNatCert_branch (v := 105) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_133 sp2_149_node_48

private theorem sp2_149_node_50 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1b7ef6d37bf7b9ff77fafbf7d6fb3ff77bf7b2 36 c = true :=
  exists_checkNatCert_branch (v := 43) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_132 sp2_149_node_49

private theorem sp2_149_node_51 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1b7ef6d37bf7b9ff77fafbf7d7fb3ff77bf7b2 36 c = true :=
  exists_checkNatCert_branch (v := 48) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_131 sp2_149_node_50

private theorem sp2_149_node_52 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1b7ef6d37bf7b9ff77fbfbf7d7fb3ff77bf7b2 36 c = true :=
  exists_checkNatCert_branch (v := 72) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_130 sp2_149_node_51

private theorem sp2_149_node_61 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bb9b6d4fdf6bddff2fef9ffd6f73bd7fbf6b6 36 c = true :=
  exists_checkNatCert_branch (v := 100) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_142 sp2_149_chunk_143

private theorem sp2_149_node_62 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bb9b6d4fdf6bddff2fff9ffd6f73bd7fbf6b6 36 c = true :=
  exists_checkNatCert_branch (v := 72) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_141 sp2_149_node_61

private theorem sp2_149_node_63 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bb9b6d4fdf6bddff6fff9ffd6f73bd7fbf6b6 36 c = true :=
  exists_checkNatCert_branch (v := 82) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_140 sp2_149_node_62

private theorem sp2_149_node_64 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bb9b6d4fdf6bddff6fff9ffd6f73fd7fbf6b6 36 c = true :=
  exists_checkNatCert_branch (v := 34) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_139 sp2_149_node_63

private theorem sp2_149_node_65 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bbdb6d4fdf6bddff6fff9ffd6f73fd7fbf6b6 36 c = true :=
  exists_checkNatCert_branch (v := 138) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_138 sp2_149_node_64

private theorem sp2_149_node_66 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bbdb6d4fdf6bddff6fff9ffd6ff3fd7fbf6b6 36 c = true :=
  exists_checkNatCert_branch (v := 43) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_137 sp2_149_node_65

private theorem sp2_149_node_67 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bbdb6d6fdf6bddff6fff9ffd6ff3fd7fbf6b6 36 c = true :=
  exists_checkNatCert_branch (v := 121) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_136 sp2_149_node_66

private theorem sp2_149_node_70 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bbff7d5fff7bdffd7ffbbfdd7bf1fb5b2d6b4 36 c = true :=
  exists_checkNatCert_branch (v := 35) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_144 sp2_149_chunk_145

private theorem sp2_149_node_74 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bdff3d5fbd32defd7edf9ffc7ff1ff7e3f7b4 36 c = true :=
  exists_checkNatCert_branch (v := 127) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_147 sp2_149_chunk_148

private theorem sp2_149_node_88 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bffd397ffc71dfef7f9fbdfd7df3ff7b3f7b6 37 c = true :=
  exists_checkNatCert_branch (v := 63) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_160 sp2_149_chunk_161

private theorem sp2_149_node_89 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bffd797ffc71dfef7f9fbdfd7df3ff7b3f7b6 37 c = true :=
  exists_checkNatCert_branch (v := 130) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_159 sp2_149_node_88

private theorem sp2_149_node_90 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bffd797ffc71dfff7f9fbdfd7df3ff7b3f7b6 37 c = true :=
  exists_checkNatCert_branch (v := 88) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_158 sp2_149_node_89

private theorem sp2_149_node_91 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bffd797ffc71dfff7fdfbdfd7df3ff7b3f7b6 37 c = true :=
  exists_checkNatCert_branch (v := 74) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_157 sp2_149_node_90

private theorem sp2_149_node_92 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bffd797ffc71dfff7fdfbdfd7df3ff7f3f7b6 37 c = true :=
  exists_checkNatCert_branch (v := 22) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_156 sp2_149_node_91

private theorem sp2_149_node_93 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bffd797ffc71dfff7fdfbdfd7ff3ff7f3f7b6 37 c = true :=
  exists_checkNatCert_branch (v := 45) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_155 sp2_149_node_92

private theorem sp2_149_node_94 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bffd7d7ffc71dfff7fdfbdfd7ff3ff7f3f7b6 37 c = true :=
  exists_checkNatCert_branch (v := 126) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_154 sp2_149_node_93

private theorem sp2_149_node_95 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bffd7d7ffd71dfff7fdfbdfd7ff3ff7f3f7b6 37 c = true :=
  exists_checkNatCert_branch (v := 108) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_153 sp2_149_node_94

private theorem sp2_149_node_96 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bffd7d7fff71dfff7fdfbdfd7ff3ff7f3f7b6 37 c = true :=
  exists_checkNatCert_branch (v := 109) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_152 sp2_149_node_95

private theorem sp2_149_node_97 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bfff7d7fff71dfff7fdfbdfd7ff3ff7f3f7b6 37 c = true :=
  exists_checkNatCert_branch (v := 133) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_151 sp2_149_node_96

private theorem sp2_149_node_98 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bfff7d7fff71dfff7fdfbffd7ff3ff7f3f7b6 37 c = true :=
  exists_checkNatCert_branch (v := 61) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_150 sp2_149_node_97

private theorem sp2_149_node_99 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bfff7d7fff73dfff7fdfbffd7ff3ff7f3f7b6 37 c = true :=
  exists_checkNatCert_branch (v := 101) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_149 sp2_149_node_98

private theorem sp2_149_node_100 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bfff7d7fff7bdfff7fdfbffd7ff3ff7f3f7b6 37 c = true :=
  exists_checkNatCert_branch (v := 103) (by decide) (by decide) (by decide) (by decide)
    sp2_149_node_74 sp2_149_node_99

private theorem sp2_149_node_101 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bfff7d7fff7bdfff7fffbffd7ff3ff7f3f7b6 37 c = true :=
  exists_checkNatCert_branch (v := 73) (by decide) (by decide) (by decide) (by decide)
    sp2_149_chunk_146 sp2_149_node_100

private theorem sp2_149_node_102 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bfff7d7fff7bdfff7fffbffd7ff3ff7fbf7b6 37 c = true :=
  exists_checkNatCert_branch (v := 19) (by decide) (by decide) (by decide) (by decide)
    sp2_149_node_70 sp2_149_node_101

private theorem sp2_149_node_103 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bffffd7fff7bdfff7fffbffd7ff3ff7fbf7b6 37 c = true :=
  exists_checkNatCert_branch (v := 131) (by decide) (by decide) (by decide) (by decide)
    sp2_149_node_67 sp2_149_node_102

private theorem sp2_149_node_104 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bfffff7fff7bdfff7fffbffd7ff3ff7fbf7b6 37 c = true :=
  exists_checkNatCert_branch (v := 125) (by decide) (by decide) (by decide) (by decide)
    sp2_149_node_52 sp2_149_node_103

private theorem sp2_149_node_105 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bfffff7fff7bdfff7fffbfff7ff3ff7fbf7b6 37 c = true :=
  exists_checkNatCert_branch (v := 53) (by decide) (by decide) (by decide) (by decide)
    sp2_149_node_41 sp2_149_node_104

private theorem sp2_149_node_106 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bfffff7fff7bdfff7fffbfff7ffbff7fbf7b6 37 c = true :=
  exists_checkNatCert_branch (v := 39) (by decide) (by decide) (by decide) (by decide)
    sp2_149_node_38 sp2_149_node_105

private theorem sp2_149_node_107 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bfffff7ffffbdfff7fffbfff7ffbff7fbf7b6 37 c = true :=
  exists_checkNatCert_branch (v := 107) (by decide) (by decide) (by decide) (by decide)
    sp2_149_node_23 sp2_149_node_106

private theorem sp2_149_node_108 :
    ∃ c : NatCert, checkNatCert 149 sp2Diffs150 sp2Mask150
      0x1bfffff7ffffbffff7fffbfff7ffbff7fbf7b6 37 c = true :=
  exists_checkNatCert_branch (v := 97) (by decide) (by decide) (by decide) (by decide)
    sp2_149_node_10 sp2_149_node_107

/-- Kernel-verified upper bound `D(S + 2, 149) ≤ 38`. -/
theorem forbidDiffMax_posSquareSet_add_two_149_le :
    forbidDiffMax (shiftSet posSquareSet 2) 149 ≤ 38 :=
  forbidDiffMax_sp2_le_succ_of_exists_checkNatCert (by decide) (by decide)
    sp2_149_node_108

end ForbiddenDifferences
