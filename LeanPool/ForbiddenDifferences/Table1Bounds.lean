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
import LeanPool.ForbiddenDifferences.TableCertDefs
import LeanPool.ForbiddenDifferences.Table1Certs01
import LeanPool.ForbiddenDifferences.Table1Certs02
import LeanPool.ForbiddenDifferences.Table1Certs03

/-!
# Kernel-Verified Upper Bounds for `Table1`

Combines verified certificate chunks to establish exact upper bounds.
-/

public section

namespace ForbiddenDifferences

/-- Kernel-verified upper bound at `N = 5`. -/
theorem forbidDiffMax_posSquareSet_5_le :
    forbidDiffMax posSquareSet 5 ≤ 2 :=
  forbidDiffMax_sq_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table1_5_chunk_0

/-- Kernel-verified upper bound at `N = 34`. -/
theorem forbidDiffMax_posSquareSet_34_le :
    forbidDiffMax posSquareSet 34 ≤ 10 :=
  forbidDiffMax_sq_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table1_34_chunk_1

/-- Kernel-verified upper bound at `N = 37`. -/
theorem forbidDiffMax_posSquareSet_37_le :
    forbidDiffMax posSquareSet 37 ≤ 11 :=
  forbidDiffMax_sq_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table1_37_chunk_2

/-- Kernel-verified upper bound at `N = 42`. -/
theorem forbidDiffMax_posSquareSet_42_le :
    forbidDiffMax posSquareSet 42 ≤ 12 :=
  forbidDiffMax_sq_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table1_42_chunk_3

/-- Kernel-verified upper bound at `N = 47`. -/
theorem forbidDiffMax_posSquareSet_47_le :
    forbidDiffMax posSquareSet 47 ≤ 13 :=
  forbidDiffMax_sq_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table1_47_chunk_4

/-- Kernel-verified upper bound at `N = 52`. -/
theorem forbidDiffMax_posSquareSet_52_le :
    forbidDiffMax posSquareSet 52 ≤ 14 :=
  forbidDiffMax_sq_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table1_52_chunk_5

/-- Kernel-verified upper bound at `N = 57`. -/
theorem forbidDiffMax_posSquareSet_57_le :
    forbidDiffMax posSquareSet 57 ≤ 15 :=
  forbidDiffMax_sq_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table1_57_chunk_6

private theorem Table1_65_node_2 :
    ∃ c : NatCert, checkNatCert 65 sqDiffs75 sqMask75
      0xfffdffeffdfefdec 15 c = true :=
  exists_checkNatCert_branch (v := 46) (by decide) (by decide) (by decide) (by decide)
    Table1_65_chunk_7 Table1_65_chunk_8

/-- Kernel-verified upper bound at `N = 65`. -/
theorem forbidDiffMax_posSquareSet_65_le :
    forbidDiffMax posSquareSet 65 ≤ 16 :=
  forbidDiffMax_sq_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table1_65_node_2

end ForbiddenDifferences
