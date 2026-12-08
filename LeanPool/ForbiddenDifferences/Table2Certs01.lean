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

public import LeanPool.ForbiddenDifferences.NatCertificate
public import LeanPool.ForbiddenDifferences.TableCertDefs

/-!
# Branch-and-Bound Certificates for Table2 (Part 1)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c0_0 : NatCert :=
  (.leaf [0x07050303])

private theorem ok_Table2_c0_0 :
    checkNatCert 8 pm1Diffs135 pm1Mask135
      0xa8 1 t_Table2_c0_0 = true := by
  decide

/-- Verified branch-and-bound certificate chunk `Table2_8_chunk_0`. -/
theorem Table2_8_chunk_0 :
    ∃ c : NatCert, checkNatCert 8 pm1Diffs135 pm1Mask135
      0xa8 1 c = true :=
  ⟨t_Table2_c0_0, ok_Table2_c0_0⟩

private def t_Table2_c1_0 : NatCert :=
  (.leaf [0x1a0e1808041b0b0503])

private theorem ok_Table2_c1_0 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0xd004920 2 t_Table2_c1_0 = true := by
  decide

private def t_Table2_c1_1 : NatCert :=
  (.leaf [0x0b051103080e1403])

private theorem ok_Table2_c1_1 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0x124920 2 t_Table2_c1_1 = true := by
  decide

private def t_Table2_c1_2 : NatCert :=
  (.leaf [0x180e141a0417111d03])

private theorem ok_Table2_c1_2 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0x25924000 2 t_Table2_c1_2 = true := by
  decide

private def t_Table2_c1_3 : NatCert :=
  (.leaf [0x1f0302])

private theorem ok_Table2_c1_3 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0x80000008 1 t_Table2_c1_3 = true := by
  decide

private def t_Table2_c1_4 : NatCert :=
  (.leaf [0x1f0302])

private theorem ok_Table2_c1_4 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0x80000008 1 t_Table2_c1_4 = true := by
  decide

private def t_Table2_c1_5 : NatCert :=
  (.leaf [0x150f050304])

private theorem ok_Table2_c1_5 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0x208028 1 t_Table2_c1_5 = true := by
  decide

private def t_Table2_c1_6 : NatCert :=
  (.leaf [0x151b0517040f0d1f0304])

private theorem ok_Table2_c1_6 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0x88a0a028 2 t_Table2_c1_6 = true := by
  decide

private def t_Table2_c1_7 : NatCert :=
  .branch 29 t_Table2_c1_5 t_Table2_c1_6

private theorem ok_Table2_c1_7 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0xa8a0a028 2 t_Table2_c1_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x208028)
    (m2 := 0x208028)
    (m3 := 0x208028) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c1_5 ok_Table2_c1_6

private def t_Table2_c1_8 : NatCert :=
  .branch 11 t_Table2_c1_4 t_Table2_c1_7

private theorem ok_Table2_c1_8 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0xa8a0a828 2 t_Table2_c1_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x80000008)
    (m2 := 0x80000008)
    (m3 := 0x80000008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c1_4 ok_Table2_c1_7

private def t_Table2_c1_9 : NatCert :=
  .branch 17 t_Table2_c1_3 t_Table2_c1_8

private theorem ok_Table2_c1_9 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0xa8a2a828 2 t_Table2_c1_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x80000008)
    (m2 := 0x80000008)
    (m3 := 0x80000008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c1_3 ok_Table2_c1_8

private def t_Table2_c1_10 : NatCert :=
  (.leaf [0x0f031f030e1a1403])

private theorem ok_Table2_c1_10 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0x8410c008 2 t_Table2_c1_10 = true := by
  decide

private def t_Table2_c1_11 : NatCert :=
  (.leaf [0x1a141803071d02])

private theorem ok_Table2_c1_11 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0x25100080 2 t_Table2_c1_11 = true := by
  decide

private def t_Table2_c1_12 : NatCert :=
  (.leaf [0x0e1a141804031f02])

private theorem ok_Table2_c1_12 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0x85104008 2 t_Table2_c1_12 = true := by
  decide

private def t_Table2_c1_13 : NatCert :=
  (.leaf [0x0e1a141804031f02])

private theorem ok_Table2_c1_13 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0x85104008 2 t_Table2_c1_13 = true := by
  decide

private def t_Table2_c1_14 : NatCert :=
  (.leaf [0x0d071d030e1a1803])

private theorem ok_Table2_c1_14 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0x25006080 2 t_Table2_c1_14 = true := by
  decide

private def t_Table2_c1_15 : NatCert :=
  (.leaf [0x1a1418031b0502])

private theorem ok_Table2_c1_15 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0xd100020 2 t_Table2_c1_15 = true := by
  decide

private def t_Table2_c1_16 : NatCert :=
  (.leaf [0x1b1f1d03030705031a0e141804])

private theorem ok_Table2_c1_16 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0xad1040a8 3 t_Table2_c1_16 = true := by
  decide

private def t_Table2_c1_17 : NatCert :=
  .branch 13 t_Table2_c1_15 t_Table2_c1_16

private theorem ok_Table2_c1_17 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0xad1060a8 3 t_Table2_c1_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xd100020)
    (m2 := 0xd100020)
    (m3 := 0xd100020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c1_15 ok_Table2_c1_16

private def t_Table2_c1_18 : NatCert :=
  .branch 21 t_Table2_c1_14 t_Table2_c1_17

private theorem ok_Table2_c1_18 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0xad3060a8 3 t_Table2_c1_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x25006080)
    (m2 := 0x25006080)
    (m3 := 0x25006080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c1_14 ok_Table2_c1_17

private def t_Table2_c1_19 : NatCert :=
  .branch 11 t_Table2_c1_13 t_Table2_c1_18

private theorem ok_Table2_c1_19 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0xad3068a8 3 t_Table2_c1_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x85104008)
    (m2 := 0x85104008)
    (m3 := 0x85104008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c1_13 ok_Table2_c1_18

private def t_Table2_c1_20 : NatCert :=
  .branch 17 t_Table2_c1_12 t_Table2_c1_19

private theorem ok_Table2_c1_20 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0xad3268a8 3 t_Table2_c1_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x85104008)
    (m2 := 0x85104008)
    (m3 := 0x85104008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c1_12 ok_Table2_c1_19

private def t_Table2_c1_21 : NatCert :=
  .branch 15 t_Table2_c1_11 t_Table2_c1_20

private theorem ok_Table2_c1_21 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0xad32e8a8 3 t_Table2_c1_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x25100080)
    (m2 := 0x25100080)
    (m3 := 0x25100080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c1_11 ok_Table2_c1_20

private def t_Table2_c1_22 : NatCert :=
  .branch 23 t_Table2_c1_10 t_Table2_c1_21

private theorem ok_Table2_c1_22 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0xadb2e8a8 3 t_Table2_c1_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8410c008)
    (m2 := 0x8410c008)
    (m3 := 0x8410c008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c1_10 ok_Table2_c1_21

private def t_Table2_c1_23 : NatCert :=
  .branch 8 t_Table2_c1_9 t_Table2_c1_22

private theorem ok_Table2_c1_23 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0xadb2e9a8 3 t_Table2_c1_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa8a2a828)
    (m2 := 0xa8a2a828)
    (m3 := 0xa8a2a828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c1_9 ok_Table2_c1_22

private def t_Table2_c1_24 : NatCert :=
  .branch 9 t_Table2_c1_2 t_Table2_c1_23

private theorem ok_Table2_c1_24 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0xadb2eba8 3 t_Table2_c1_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa5924000)
    (m2 := 0x25924000)
    (m3 := 0x25924000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c1_2 ok_Table2_c1_23

private def t_Table2_c1_25 : NatCert :=
  .branch 25 t_Table2_c1_1 t_Table2_c1_24

private theorem ok_Table2_c1_25 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0xafb2eba8 3 t_Table2_c1_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x124928)
    (m2 := 0x124920)
    (m3 := 0x124920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c1_1 ok_Table2_c1_24

private def t_Table2_c1_26 : NatCert :=
  .branch 19 t_Table2_c1_0 t_Table2_c1_25

private theorem ok_Table2_c1_26 :
    checkNatCert 32 pm1Diffs135 pm1Mask135
      0xafbaeba8 3 t_Table2_c1_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xd004920)
    (m2 := 0xd004920)
    (m3 := 0xd004920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c1_0 ok_Table2_c1_25

/-- Verified branch-and-bound certificate chunk `Table2_32_chunk_1`. -/
theorem Table2_32_chunk_1 :
    ∃ c : NatCert, checkNatCert 32 pm1Diffs135 pm1Mask135
      0xafbaeba8 3 c = true :=
  ⟨t_Table2_c1_26, ok_Table2_c1_26⟩

private def t_Table2_c2_0 : NatCert :=
  (.leaf [0x272d2b031a180e0804211b0b05042c20222604])

private theorem ok_Table2_c2_0 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0x38c70d004920 4 t_Table2_c2_0 = true := by
  decide

private def t_Table2_c2_1 : NatCert :=
  (.leaf [0x0e081814042026222c0423292f03070d0303])

private theorem ok_Table2_c2_1 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0x924d01106188 4 t_Table2_c2_1 = true := by
  decide

private def t_Table2_c2_2 : NatCert :=
  (.leaf [0x2d270221110b05040e08140320262c2204])

private theorem ok_Table2_c2_2 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0x30c700124920 4 t_Table2_c2_2 = true := by
  decide

private def t_Table2_c2_3 : NatCert :=
  (.leaf [0x08262c030e1a141804070d0903292f02])

private theorem ok_Table2_c2_3 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0x924005106380 4 t_Table2_c2_3 = true := by
  decide

private def t_Table2_c2_4 : NatCert :=
  (.leaf [0x0e081a14040f0903031f2b252f04262c202204])

private theorem ok_Table2_c2_4 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0x98658410c308 4 t_Table2_c2_4 = true := by
  decide

private def t_Table2_c2_5 : NatCert :=
  (.leaf [0x090b020f152b03041a262c20040e08141804])

private theorem ok_Table2_c2_5 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0x18410530cb08 4 t_Table2_c2_5 = true := by
  decide

private def t_Table2_c2_6 : NatCert :=
  (.leaf [0x292b022f111d03180e1a14042c20262204])

private theorem ok_Table2_c2_6 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0x9a4525124000 4 t_Table2_c2_6 = true := by
  decide

private def t_Table2_c2_7 : NatCert :=
  (.leaf [0x292702072f1d0318081a1404262c202204])

private theorem ok_Table2_c2_7 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0x92c525100180 4 t_Table2_c2_7 = true := by
  decide

private def t_Table2_c2_8 : NatCert :=
  (.leaf [0x11010703022c2202])

private theorem ok_Table2_c2_8 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0x100400020088 3 t_Table2_c2_8 = true := by
  decide

private def t_Table2_c2_9 : NatCert :=
  (.leaf [0x111d0b0d042d0503032c2202])

private theorem ok_Table2_c2_9 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0x300420022828 3 t_Table2_c2_9 = true := by
  decide

private def t_Table2_c2_10 : NatCert :=
  (.leaf [0x1d112d27042b030d1f042f0b0705042c2202])

private theorem ok_Table2_c2_10 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xb884a00228a8 4 t_Table2_c2_10 = true := by
  decide

private def t_Table2_c2_11 : NatCert :=
  .branch 37 t_Table2_c2_9 t_Table2_c2_10

private theorem ok_Table2_c2_11 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xb8a4a00228a8 4 t_Table2_c2_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3004200228a8)
    (m2 := 0x300420022828)
    (m3 := 0x300420022828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c2_9 ok_Table2_c2_10

private def t_Table2_c2_12 : NatCert :=
  .branch 41 t_Table2_c2_8 t_Table2_c2_11

private theorem ok_Table2_c2_12 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xbaa4a00228a8 4 t_Table2_c2_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1004000228a8)
    (m2 := 0x100400020088)
    (m3 := 0x100400020088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c2_8 ok_Table2_c2_11

private def t_Table2_c2_13 : NatCert :=
  (.leaf [0x181a0e0327292d032c202226041f1502])

private theorem ok_Table2_c2_13 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0x32c585204000 4 t_Table2_c2_13 = true := by
  decide

private def t_Table2_c2_14 : NatCert :=
  (.leaf [0x1a180e0804262022031d01110b0503])

private theorem ok_Table2_c2_14 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0x4525024920 4 t_Table2_c2_14 = true := by
  decide

private def t_Table2_c2_15 : NatCert :=
  (.leaf [0x1a180e08042c262220041101150302])

private theorem ok_Table2_c2_15 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0x104505224108 4 t_Table2_c2_15 = true := by
  decide

private def t_Table2_c2_16 : NatCert :=
  (.leaf [0x0e181a08042c2022031f0d022f0502])

private theorem ok_Table2_c2_16 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0x900585006120 4 t_Table2_c2_16 = true := by
  decide

private def t_Table2_c2_17 : NatCert :=
  (.leaf [0x110d0b1d040e1a1808042d0503032c202203])

private theorem ok_Table2_c2_17 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0x300525026928 4 t_Table2_c2_17 = true := by
  decide

private def t_Table2_c2_18 : NatCert :=
  (.leaf [0x1f0315032c202226040d0b1d0311052d2f041a080e1804])

private theorem ok_Table2_c2_18 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xb045a5226928 5 t_Table2_c2_18 = true := by
  decide

private def t_Table2_c2_19 : NatCert :=
  .branch 37 t_Table2_c2_17 t_Table2_c2_18

private theorem ok_Table2_c2_19 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xb065a5226928 5 t_Table2_c2_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x300525026928)
    (m2 := 0x300525026928)
    (m3 := 0x300525026928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c2_17 ok_Table2_c2_18

private def t_Table2_c2_20 : NatCert :=
  .branch 39 t_Table2_c2_16 t_Table2_c2_19

private theorem ok_Table2_c2_20 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xb0e5a5226928 5 t_Table2_c2_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x900585026928)
    (m2 := 0x900585006120)
    (m3 := 0x900585006120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c2_16 ok_Table2_c2_19

private def t_Table2_c2_21 : NatCert :=
  .branch 41 t_Table2_c2_15 t_Table2_c2_20

private theorem ok_Table2_c2_21 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xb2e5a5226928 5 t_Table2_c2_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x104505226928)
    (m2 := 0x104505224108)
    (m3 := 0x104505224108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c2_15 ok_Table2_c2_20

private def t_Table2_c2_22 : NatCert :=
  .branch 43 t_Table2_c2_14 t_Table2_c2_21

private theorem ok_Table2_c2_22 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xbae5a5226928 5 t_Table2_c2_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x4525226928)
    (m2 := 0x4525024920)
    (m3 := 0x4525024920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c2_14 ok_Table2_c2_21

private def t_Table2_c2_23 : NatCert :=
  .branch 7 t_Table2_c2_13 t_Table2_c2_22

private theorem ok_Table2_c2_23 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xbae5a52269a8 5 t_Table2_c2_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xbae5a5204000)
    (m2 := 0x32c585204000)
    (m3 := 0x32c585204000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c2_13 ok_Table2_c2_22

private def t_Table2_c2_24 : NatCert :=
  .branch 20 t_Table2_c2_12 t_Table2_c2_23

private theorem ok_Table2_c2_24 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xbae5a53269a8 5 t_Table2_c2_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xbaa4a00228a8)
    (m2 := 0xbaa4a00228a8)
    (m3 := 0xbaa4a00228a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c2_12 ok_Table2_c2_23

private def t_Table2_c2_25 : NatCert :=
  .branch 15 t_Table2_c2_7 t_Table2_c2_24

private theorem ok_Table2_c2_25 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xbae5a532e9a8 5 t_Table2_c2_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xbae525100180)
    (m2 := 0x92c525100180)
    (m3 := 0x92c525100180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c2_7 ok_Table2_c2_24

private def t_Table2_c2_26 : NatCert :=
  .branch 9 t_Table2_c2_6 t_Table2_c2_25

private theorem ok_Table2_c2_26 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xbae5a532eba8 5 t_Table2_c2_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xbae5a5124000)
    (m2 := 0x9a4525124000)
    (m3 := 0x9a4525124000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c2_6 ok_Table2_c2_25

private def t_Table2_c2_27 : NatCert :=
  .branch 35 t_Table2_c2_5 t_Table2_c2_26

private theorem ok_Table2_c2_27 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xbaeda532eba8 5 t_Table2_c2_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x18410530eba8)
    (m2 := 0x18410530cb08)
    (m3 := 0x18410530cb08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c2_5 ok_Table2_c2_26

private def t_Table2_c2_28 : NatCert :=
  .branch 23 t_Table2_c2_4 t_Table2_c2_27

private theorem ok_Table2_c2_28 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xbaeda5b2eba8 5 t_Table2_c2_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb8658410c308)
    (m2 := 0x98658410c308)
    (m3 := 0x98658410c308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c2_4 ok_Table2_c2_27

private def t_Table2_c2_29 : NatCert :=
  .branch 33 t_Table2_c2_3 t_Table2_c2_28

private theorem ok_Table2_c2_29 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xbaefa5b2eba8 5 t_Table2_c2_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x924005106ba8)
    (m2 := 0x924005106380)
    (m3 := 0x924005106380) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c2_3 ok_Table2_c2_28

private def t_Table2_c2_30 : NatCert :=
  .branch 25 t_Table2_c2_2 t_Table2_c2_29

private theorem ok_Table2_c2_30 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xbaefa7b2eba8 5 t_Table2_c2_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb0c700124928)
    (m2 := 0x30c700124920)
    (m3 := 0x30c700124920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c2_2 ok_Table2_c2_29

private def t_Table2_c2_31 : NatCert :=
  .branch 27 t_Table2_c2_1 t_Table2_c2_30

private theorem ok_Table2_c2_31 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xbaefafb2eba8 5 t_Table2_c2_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x924d011061a8)
    (m2 := 0x924d01106188)
    (m3 := 0x924d01106188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c2_1 ok_Table2_c2_30

private def t_Table2_c2_32 : NatCert :=
  .branch 19 t_Table2_c2_0 t_Table2_c2_31

private theorem ok_Table2_c2_32 :
    checkNatCert 48 pm1Diffs135 pm1Mask135
      0xbaefafbaeba8 5 t_Table2_c2_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xbac70d004920)
    (m2 := 0x38c70d004920)
    (m3 := 0x38c70d004920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c2_0 ok_Table2_c2_31

/-- Verified branch-and-bound certificate chunk `Table2_48_chunk_2`. -/
theorem Table2_48_chunk_2 :
    ∃ c : NatCert, checkNatCert 48 pm1Diffs135 pm1Mask135
      0xbaefafbaeba8 5 c = true :=
  ⟨t_Table2_c2_32, ok_Table2_c2_32⟩

private def t_Table2_c3_0 : NatCert :=
  (.leaf [0x404c5e0362440241432503181402472902])

private theorem ok_Table2_c3_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x44000109b0000022001100000 6 t_Table2_c3_0 = true := by
  decide

private def t_Table2_c3_1 : NatCert :=
  (.leaf [0x4c185e03560e02414302472b2903403e02])

private theorem ok_Table2_c3_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4040108b40000a0001004000 6 t_Table2_c3_1 = true := by
  decide

private def t_Table2_c3_2 : NatCert :=
  (.leaf [0x4a01404c5e03412543032b47290322503203])

private theorem ok_Table2_c3_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4001148b00040a2400000000 6 t_Table2_c3_2 = true := by
  decide

private def t_Table2_c3_3 : NatCert :=
  (.leaf [0x544a0e2004143208300444383e6204364c185e04412543032b472903, 0x5650402204])

private theorem ok_Table2_c3_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x44051149b41450a2501104100 7 t_Table2_c3_3 = true := by
  decide

private def t_Table2_c3_4 : NatCert :=
  .branch 26 t_Table2_c3_2 t_Table2_c3_3

private theorem ok_Table2_c3_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x44051149b41450a2505104100 7 t_Table2_c3_4 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x44051149b41450a2400000000)
    (m2 := 0x44051148b00040a2400000000)
    (m3 := 0x4001148b00040a2400000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_2 ok_Table2_c3_3

private def t_Table2_c3_5 : NatCert :=
  .branch 38 t_Table2_c3_1 t_Table2_c3_4

private theorem ok_Table2_c3_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x44051149b41450a6505104100 7 t_Table2_c3_5 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x44051149b40000a0001004100)
    (m2 := 0x44040108b40000a0001004000)
    (m3 := 0x4040108b40000a0001004000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_1 ok_Table2_c3_4

private def t_Table2_c3_6 : NatCert :=
  .branch 44 t_Table2_c3_0 t_Table2_c3_5

private theorem ok_Table2_c3_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x44051149b41451a6505104100 7 t_Table2_c3_6 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x44051149b0000022001104100)
    (m2 := 0x44000109b0000022001100000)
    (m3 := 0x44000109b0000022001100000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_0 ok_Table2_c3_5

private def t_Table2_c3_7 : NatCert :=
  (.leaf [0x4a01632902503202224c5e03390b0f03])

private theorem ok_Table2_c3_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8400114000204020400008800 6 t_Table2_c3_7 = true := by
  decide

private def t_Table2_c3_8 : NatCert :=
  (.leaf [0x62011b0f02390b63290432140803224c02])

private theorem ok_Table2_c3_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc000010000204020408108900 6 t_Table2_c3_8 = true := by
  decide

private def t_Table2_c3_9 : NatCert :=
  (.leaf [0x384a5622045062443e042614203004364c185e041b0f02390b632904, 0x322c080e04])

private theorem ok_Table2_c3_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc40411410434512450910c900 7 t_Table2_c3_9 = true := by
  decide

private def t_Table2_c3_10 : NatCert :=
  .branch 84 t_Table2_c3_8 t_Table2_c3_9

private theorem ok_Table2_c3_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc40511410434512450910c900 7 t_Table2_c3_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc00001000434512450910c900)
    (m2 := 0xc00001000020402040910c900)
    (m3 := 0xc000010000204020408108900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_8 ok_Table2_c3_9

private def t_Table2_c3_11 : NatCert :=
  .branch 26 t_Table2_c3_7 t_Table2_c3_10

private theorem ok_Table2_c3_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc40511410434512450d10c900 7 t_Table2_c3_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc405114104345020400008800)
    (m2 := 0xc405114000204020400008800)
    (m3 := 0x8400114000204020400008800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_7 ok_Table2_c3_10

private def t_Table2_c3_12 : NatCert :=
  (.leaf [0x4a014c405e03225032030701430f02])

private theorem ok_Table2_c3_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x400114090004000400008080 6 t_Table2_c3_12 = true := by
  decide

private def t_Table2_c3_13 : NatCert :=
  (.leaf [0x4a014c405e03225032034701430f021701])

private theorem ok_Table2_c3_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x400114890004000400808000 6 t_Table2_c3_13 = true := by
  decide

private def t_Table2_c3_14 : NatCert :=
  (.leaf [0x0b1d63034a01172305034c405e03353b2b0322503203])

private theorem ok_Table2_c3_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8400114010824080c20800820 6 t_Table2_c3_14 = true := by
  decide

private def t_Table2_c3_15 : NatCert :=
  (.leaf [0x35252b3b044d476353040717231d040b39050f044a014c405e0322503203])

private theorem ok_Table2_c3_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8400934810a24082c208088a0 7 t_Table2_c3_15 = true := by
  decide

private def t_Table2_c3_16 : NatCert :=
  .branch 67 t_Table2_c3_14 t_Table2_c3_15

private theorem ok_Table2_c3_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8400934890a24082c208088a0 7 t_Table2_c3_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8400114010824082c208088a0)
    (m2 := 0x8400114010824080c208008a0)
    (m3 := 0x8400114010824080c20800820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_14 ok_Table2_c3_15

private def t_Table2_c3_17 : NatCert :=
  .branch 47 t_Table2_c3_13 t_Table2_c3_16

private theorem ok_Table2_c3_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8400934890a24882c208088a0 7 t_Table2_c3_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84009348900040004008088a0)
    (m2 := 0x400114890004000400808000)
    (m3 := 0x400114890004000400808000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_13 ok_Table2_c3_16

private def t_Table2_c3_18 : NatCert :=
  .branch 41 t_Table2_c3_12 t_Table2_c3_17

private theorem ok_Table2_c3_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8400934890a248a2c208088a0 7 t_Table2_c3_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84009348900040004000088a0)
    (m2 := 0x8400114090004000400008080)
    (m3 := 0x400114090004000400008080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_12 ok_Table2_c3_17

private def t_Table2_c3_19 : NatCert :=
  (.leaf [0x0e56024c185e030f1b02430702403e02])

private theorem ok_Table2_c3_19 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x40401009400000000900c080 6 t_Table2_c3_19 = true := by
  decide

private def t_Table2_c3_20 : NatCert :=
  (.leaf [0x4c185e03560e023b2b02403e0223014301])

private theorem ok_Table2_c3_20 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x404010094800080801004000 6 t_Table2_c3_20 = true := by
  decide

private def t_Table2_c3_21 : NatCert :=
  (.leaf [0x4c185e03631d023b352b03560e02403e024301])

private theorem ok_Table2_c3_21 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8404010094820080021004000 6 t_Table2_c3_21 = true := by
  decide

private def t_Table2_c3_22 : NatCert :=
  (.leaf [0x2f3b4d630435472b5304071d172304391b430f040e56024c185e03403e02])

private theorem ok_Table2_c3_22 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8404830894a2088082980c080 7 t_Table2_c3_22 = true := by
  decide

private def t_Table2_c3_23 : NatCert :=
  .branch 5 t_Table2_c3_21 t_Table2_c3_22

private theorem ok_Table2_c3_23 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8404830894a2088082980c0a0 7 t_Table2_c3_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8404830894a20880829004000)
    (m2 := 0x8404830894820080021004000)
    (m3 := 0x8404010094820080021004000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_21 ok_Table2_c3_22

private def t_Table2_c3_24 : NatCert :=
  .branch 11 t_Table2_c3_20 t_Table2_c3_23

private theorem ok_Table2_c3_24 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8404830894a2088082980c8a0 7 t_Table2_c3_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8404830894a20880801004000)
    (m2 := 0x8404830894800080801004000)
    (m3 := 0x404010094800080801004000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_20 ok_Table2_c3_23

private def t_Table2_c3_25 : NatCert :=
  .branch 41 t_Table2_c3_19 t_Table2_c3_24

private theorem ok_Table2_c3_25 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8404830894a208a082980c8a0 7 t_Table2_c3_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x840483089400000000900c8a0)
    (m2 := 0x840401009400000000900c080)
    (m3 := 0x40401009400000000900c080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_19 ok_Table2_c3_24

private def t_Table2_c3_26 : NatCert :=
  (.leaf [0x3201080702431b0f031462024c224003])

private theorem ok_Table2_c3_26 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4000010090004000408108180 6 t_Table2_c3_26 = true := by
  decide

private def t_Table2_c3_27 : NatCert :=
  (.leaf [0x6201391b0f033214024c224003634702])

private theorem ok_Table2_c3_27 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc000010810204000408108000 6 t_Table2_c3_27 = true := by
  decide

private def t_Table2_c3_28 : NatCert :=
  (.leaf [0x4d4702252b0262014c224003321408031701])

private theorem ok_Table2_c3_28 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4000030810004082400900100 6 t_Table2_c3_28 = true := by
  decide

private def t_Table2_c3_29 : NatCert :=
  (.leaf [0x2f0b4d0504231d170347353b2b041b250f4304636202321408034c224003])

private theorem ok_Table2_c3_29 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc000030890824882c28908920 7 t_Table2_c3_29 = true := by
  decide

private def t_Table2_c3_30 : NatCert :=
  .branch 57 t_Table2_c3_28 t_Table2_c3_29

private theorem ok_Table2_c3_30 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc000030890a24882c28908920 7 t_Table2_c3_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc000030810004082c28908920)
    (m2 := 0x4000030810004082400900100)
    (m3 := 0x4000030810004082400900100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_28 ok_Table2_c3_29

private def t_Table2_c3_31 : NatCert :=
  .branch 7 t_Table2_c3_27 t_Table2_c3_30

private theorem ok_Table2_c3_31 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc000030890a24882c289089a0 7 t_Table2_c3_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc000030890a24882c28108000)
    (m2 := 0xc000030890204000408108000)
    (m3 := 0xc000010810204000408108000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_27 ok_Table2_c3_30

private def t_Table2_c3_32 : NatCert :=
  .branch 41 t_Table2_c3_26 t_Table2_c3_31

private theorem ok_Table2_c3_32 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc000030890a248a2c289089a0 7 t_Table2_c3_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc0000308900040004081089a0)
    (m2 := 0xc000010090004000408108180)
    (m3 := 0x4000010090004000408108180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_26 ok_Table2_c3_31

private def t_Table2_c3_33 : NatCert :=
  (.leaf [0x2c4a22500456140e38040708024462203e041b430f0318404c5e04, 0x32363003])

private theorem ok_Table2_c3_33 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x440411419414510050910c180 7 t_Table2_c3_33 = true := by
  decide

private def t_Table2_c3_34 : NatCert :=
  (.leaf [0x56504a4004383e6244043220143004224c5e1804391b0f0363475303, 0x362c0e03])

private theorem ok_Table2_c3_34 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc40491491434510050910c000 7 t_Table2_c3_34 = true := by
  decide

private def t_Table2_c3_35 : NatCert :=
  (.leaf [0x44623e030b1b1705042f39631d043b47352b0453254d4304404c305e04, 0x232202])

private theorem ok_Table2_c3_35 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc400830994a21882c28800820 7 t_Table2_c3_35 = true := by
  decide

private def t_Table2_c3_36 : NatCert :=
  (.leaf [0x18404c5e045008020f011b17024347022001])

private theorem ok_Table2_c3_36 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x400110890000000109808100 6 t_Table2_c3_36 = true := by
  decide

private def t_Table2_c3_37 : NatCert :=
  (.leaf [0x56504a44043e1462200432362c080422404c5e041b0f02181702434702])

private theorem ok_Table2_c3_37 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4404114994044100509908100 7 t_Table2_c3_37 = true := by
  decide

private def t_Table2_c3_38 : NatCert :=
  .branch 56 t_Table2_c3_36 t_Table2_c3_37

private theorem ok_Table2_c3_38 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4404114994144100509908100 7 t_Table2_c3_38 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x4404110890000000509908100)
    (m2 := 0x400110890000000109808100)
    (m3 := 0x400110890000000109808100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_36 ok_Table2_c3_37

private def t_Table2_c3_39 : NatCert :=
  (.leaf [0x0b17050336350247434d53044462021408300339633b1d04252b1b0f04])

private theorem ok_Table2_c3_39 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc000820980a61082028908920 7 t_Table2_c3_39 = true := by
  decide

private def t_Table2_c3_40 : NatCert :=
  (.leaf [0x0b39050353430247634d3b041d2317031b250f2b04443e4a036250561404])

private theorem ok_Table2_c3_40 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc004924984a00082828908820 7 t_Table2_c3_40 = true := by
  decide

private def t_Table2_c3_41 : NatCert :=
  (.leaf [0x56504a08043e146238042c32302004404c5e18042b3b02444302252302])

private theorem ok_Table2_c3_41 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4404114194905182901100100 7 t_Table2_c3_41 = true := by
  decide

private def t_Table2_c3_42 : NatCert :=
  (.leaf [0x1401302c023b47634d0453252b350423171d03391b050f044c185e03])

private theorem ok_Table2_c3_42 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8400830800a21182829908020 7 t_Table2_c3_42 = true := by
  decide

private def t_Table2_c3_43 : NatCert :=
  (.leaf [0x5650080314323020044a3e3803404c185e042c2b0223170503250f4303])

private theorem ok_Table2_c3_43 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x404114094105182901908120 7 t_Table2_c3_43 = true := by
  decide

private def t_Table2_c3_44 : NatCert :=
  (.leaf [0x564a50080414623e38042c3230200417231d0339431b0f04184c405e04, 0x25352b3b04474d055304])

private theorem ok_Table2_c3_44 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4404934894b25182929908120 8 t_Table2_c3_44 = true := by
  decide

private def t_Table2_c3_45 : NatCert :=
  .branch 99 t_Table2_c3_43 t_Table2_c3_44

private theorem ok_Table2_c3_45 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc404934894b25182929908120 8 t_Table2_c3_45 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x404134894b25182929908120)
    (m2 := 0x404114094105182929908120)
    (m3 := 0x404114094105182901908120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_43 ok_Table2_c3_44

private def t_Table2_c3_46 : NatCert :=
  .branch 68 t_Table2_c3_42 t_Table2_c3_45

private theorem ok_Table2_c3_46 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc404934994b25182929908120 8 t_Table2_c3_46 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc400830800a21182929908120)
    (m2 := 0x8400830800a21182829908120)
    (m3 := 0x8400830800a21182829908020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_42 ok_Table2_c3_45

private def t_Table2_c3_47 : NatCert :=
  .branch 11 t_Table2_c3_41 t_Table2_c3_46

private theorem ok_Table2_c3_47 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc404934994b25182929908920 8 t_Table2_c3_47 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc404934994b25182901100100)
    (m2 := 0xc404934994905182901100100)
    (m3 := 0x4404114194905182901100100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_41 ok_Table2_c3_46

private def t_Table2_c3_48 : NatCert :=
  .branch 54 t_Table2_c3_40 t_Table2_c3_47

private theorem ok_Table2_c3_48 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc404934994b65182929908920 8 t_Table2_c3_48 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc404934984a00082929908920)
    (m2 := 0xc004924984a00082828908820)
    (m3 := 0xc004924984a00082828908820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_40 ok_Table2_c3_47

private def t_Table2_c3_49 : NatCert :=
  .branch 34 t_Table2_c3_39 t_Table2_c3_48

private theorem ok_Table2_c3_49 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc404934994b65182d29908920 8 t_Table2_c3_49 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc404934994b61082028908920)
    (m2 := 0xc400820980a61082028908920)
    (m3 := 0xc000820980a61082028908920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_39 ok_Table2_c3_48

private def t_Table2_c3_50 : NatCert :=
  .branch 47 t_Table2_c3_38 t_Table2_c3_49

private theorem ok_Table2_c3_50 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc404934994b65982d29908920 8 t_Table2_c3_50 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc404934994144100509908920)
    (m2 := 0x4404114994144100509908100)
    (m3 := 0x4404114994144100509908100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_38 ok_Table2_c3_49

private def t_Table2_c3_51 : NatCert :=
  .branch 14 t_Table2_c3_35 t_Table2_c3_50

private theorem ok_Table2_c3_51 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc404934994b65982d2990c920 8 t_Table2_c3_51 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc404934994b65982c28800820)
    (m2 := 0xc404934994a21882c28800820)
    (m3 := 0xc400830994a21882c28800820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_35 ok_Table2_c3_50

private def t_Table2_c3_52 : NatCert :=
  .branch 7 t_Table2_c3_34 t_Table2_c3_51

private theorem ok_Table2_c3_52 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc404934994b65982d2990c9a0 8 t_Table2_c3_52 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc404934994b65982d2910c000)
    (m2 := 0xc40493499434510050910c000)
    (m3 := 0xc40491491434510050910c000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_34 ok_Table2_c3_51

private def t_Table2_c3_53 : NatCert :=
  .branch 41 t_Table2_c3_33 t_Table2_c3_52

private theorem ok_Table2_c3_53 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc404934994b659a2d2990c9a0 8 t_Table2_c3_53 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc40493499414510050910c9a0)
    (m2 := 0xc40411419414510050910c180)
    (m3 := 0x440411419414510050910c180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_33 ok_Table2_c3_52

private def t_Table2_c3_54 : NatCert :=
  .branch 84 t_Table2_c3_32 t_Table2_c3_53

private theorem ok_Table2_c3_54 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc405934994b659a2d2990c9a0 8 t_Table2_c3_54 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc000030894b659a2d2990c9a0)
    (m2 := 0xc000030890a248a2c2990c9a0)
    (m3 := 0xc000030890a248a2c289089a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_32 ok_Table2_c3_53

private def t_Table2_c3_55 : NatCert :=
  .branch 38 t_Table2_c3_25 t_Table2_c3_54

private theorem ok_Table2_c3_55 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc405934994b659a6d2990c9a0 8 t_Table2_c3_55 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc405934994a208a082980c9a0)
    (m2 := 0xc404830894a208a082980c8a0)
    (m3 := 0x8404830894a208a082980c8a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_25 ok_Table2_c3_54

private def t_Table2_c3_56 : NatCert :=
  .branch 26 t_Table2_c3_18 t_Table2_c3_55

private theorem ok_Table2_c3_56 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc405934994b659a6d2d90c9a0 8 t_Table2_c3_56 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc405934994b658a2c208088a0)
    (m2 := 0xc405934890a248a2c208088a0)
    (m3 := 0x8400934890a248a2c208088a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_18 ok_Table2_c3_55

private def t_Table2_c3_57 : NatCert :=
  .branch 65 t_Table2_c3_11 t_Table2_c3_56

private theorem ok_Table2_c3_57 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc4059349b4b659a6d2d90c9a0 8 t_Table2_c3_57 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc4051141043451a6d2d90c9a0)
    (m2 := 0xc40511410434512450d10c9a0)
    (m3 := 0xc40511410434512450d10c900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_11 ok_Table2_c3_56

private def t_Table2_c3_58 : NatCert :=
  .branch 17 t_Table2_c3_6 t_Table2_c3_57

private theorem ok_Table2_c3_58 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc4059349b4b659a6d2d92c9a0 8 t_Table2_c3_58 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc4059349b4b659a6505104100)
    (m2 := 0xc4059349b41451a6505104100)
    (m3 := 0x44051149b41451a6505104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c3_6 ok_Table2_c3_57

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_3`. -/
theorem Table2_104_chunk_3 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc4059349b4b659a6d2d92c9a0 8 c = true :=
  ⟨t_Table2_c3_58, ok_Table2_c3_58⟩

end ForbiddenDifferences
