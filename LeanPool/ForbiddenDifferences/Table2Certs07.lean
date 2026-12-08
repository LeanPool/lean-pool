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
# Branch-and-Bound Certificates for Table2 (Part 7)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c26_0 : NatCert :=
  (.leaf [0x2307020b1153030d29473b0405031503224c4003380e1a03])

private theorem ok_Table2_c26_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x810810900020c042268a8 7 t_Table2_c26_0 = true := by
  decide

private def t_Table2_c26_1 : NatCert :=
  (.leaf [0x07010b115359040d473b2904140e0230360205150303081a4403])

private theorem ok_Table2_c26_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x208009008410200043269a8 7 t_Table2_c26_1 = true := by
  decide

private def t_Table2_c26_2 : NatCert :=
  (.leaf [0x0b53021107593b044729230305150303305e4c03403e02442602])

private theorem ok_Table2_c26_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4208109148010248002208a8 7 t_Table2_c26_2 = true := by
  decide

private def t_Table2_c26_3 : NatCert :=
  (.leaf [0x0b530211073b59040d47292304050315035e014c404a03181a02])

private theorem ok_Table2_c26_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4208148108000208052228a8 7 t_Table2_c26_3 = true := by
  decide

private def t_Table2_c26_4 : NatCert :=
  (.leaf [0x0b530211073b59040d4729230405150303504a02404c5e03])

private theorem ok_Table2_c26_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4209148108000208002228a8 7 t_Table2_c26_4 = true := by
  decide

private def t_Table2_c26_5 : NatCert :=
  (.leaf [0x0b530211073b59040d4729230405150303145c02503e4a4404])

private theorem ok_Table2_c26_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x1209049048000208003228a8 7 t_Table2_c26_5 = true := by
  decide

private def t_Table2_c26_6 : NatCert :=
  (.leaf [0x143e5c38040b115303470d29230407593b03404c185e0405150303, 0x4a50084404262c302004])

private theorem ok_Table2_c26_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x5209149149011249013229a8 8 t_Table2_c26_6 = true := by
  decide

private def t_Table2_c26_7 : NatCert :=
  .branch 54 t_Table2_c26_5 t_Table2_c26_6

private theorem ok_Table2_c26_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x5209149149411249013229a8 8 t_Table2_c26_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x5209149048000209013229a8)
    (m2 := 0x1209049048000208003228a8)
    (m3 := 0x1209049048000208003228a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c26_5 ok_Table2_c26_6

private def t_Table2_c26_8 : NatCert :=
  .branch 26 t_Table2_c26_4 t_Table2_c26_7

private theorem ok_Table2_c26_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x5209149149411249053229a8 8 t_Table2_c26_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x5209149149410208002228a8)
    (m2 := 0x5209148108000208002228a8)
    (m3 := 0x4209148108000208002228a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c26_4 ok_Table2_c26_7

private def t_Table2_c26_9 : NatCert :=
  .branch 50 t_Table2_c26_3 t_Table2_c26_8

private theorem ok_Table2_c26_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x5209149149451249053229a8 8 t_Table2_c26_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x5209148108000208053229a8)
    (m2 := 0x4208148108000208052228a8)
    (m3 := 0x4208148108000208052228a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c26_3 ok_Table2_c26_8

private def t_Table2_c26_10 : NatCert :=
  .branch 14 t_Table2_c26_2 t_Table2_c26_9

private theorem ok_Table2_c26_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x5209149149451249053269a8 8 t_Table2_c26_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x5209149149451248002208a8)
    (m2 := 0x5209149148010248002208a8)
    (m3 := 0x4208109148010248002208a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c26_2 ok_Table2_c26_9

private def t_Table2_c26_11 : NatCert :=
  .branch 34 t_Table2_c26_1 t_Table2_c26_10

private theorem ok_Table2_c26_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x520914914945124d053269a8 8 t_Table2_c26_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x5209149149410200043269a8)
    (m2 := 0x5208009008410200043269a8)
    (m3 := 0x208009008410200043269a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c26_1 ok_Table2_c26_10

private def t_Table2_c26_12 : NatCert :=
  .branch 90 t_Table2_c26_0 t_Table2_c26_11

private theorem ok_Table2_c26_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x560914914945124d053269a8 8 t_Table2_c26_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x810914945124d053269a8)
    (m2 := 0x810810900020d053269a8)
    (m3 := 0x810810900020c042268a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c26_0 ok_Table2_c26_11

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_26`. -/
theorem Table2_104_chunk_26 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0x560914914945124d053269a8 8 c = true :=
  ⟨t_Table2_c26_12, ok_Table2_c26_12⟩

private def t_Table2_c27_0 : NatCert :=
  (.leaf [0x33014f2502652947034c18405e043d670303500802373802])

private theorem ok_Table2_c27_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0400190812188022001000108 7 t_Table2_c27_0 = true := by
  decide

private def t_Table2_c27_1 : NatCert :=
  (.leaf [0x65470233012925023d1f6703043738021a300236185e03])

private theorem ok_Table2_c27_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa04000008021c9022085000008 7 t_Table2_c27_1 = true := by
  decide

private def t_Table2_c27_2 : NatCert :=
  (.leaf [0x653747032925021f6703033d334f0362014c224003381a0e03])

private theorem ok_Table2_c27_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4000090812188022484004008 7 t_Table2_c27_2 = true := by
  decide

private def t_Table2_c27_3 : NatCert :=
  (.leaf [0x30404c5e04330165294703254f023d1f670304180802])

private theorem ok_Table2_c27_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0400090812009022081000108 7 t_Table2_c27_3 = true := by
  decide

private def t_Table2_c27_4 : NatCert :=
  (.leaf [0x37016703024c5e02651f4729045c403e033d334f03180e02])

private theorem ok_Table2_c27_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0500090816088020081004008 7 t_Table2_c27_4 = true := by
  decide

private def t_Table2_c27_5 : NatCert :=
  (.leaf [0x6701651f4729045e18023d370303254f024c404a03621a02])

private theorem ok_Table2_c27_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4400094812080022085000008 7 t_Table2_c27_5 = true := by
  decide

private def t_Table2_c27_6 : NatCert :=
  (.leaf [0x37330265294703254f023d1f6703044a01404c225e04])

private theorem ok_Table2_c27_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0400094812088022480000008 7 t_Table2_c27_6 = true := by
  decide

private def t_Table2_c27_7 : NatCert :=
  (.leaf [0x405c4c5e0465374703293302254f023d1f670304181402624402])

private theorem ok_Table2_c27_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4500090912088022081100008 7 t_Table2_c27_7 = true := by
  decide

private def t_Table2_c27_8 : NatCert :=
  (.leaf [0x4c365e30041814080e043e62440337330265294703254f023d1f670304, 0x405c4a2204])

private theorem ok_Table2_c27_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa45000949160c9022481104108 8 t_Table2_c27_8 = true := by
  decide

private def t_Table2_c27_9 : NatCert :=
  .branch 44 t_Table2_c27_7 t_Table2_c27_8

private theorem ok_Table2_c27_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa45000949160c9122481104108 8 t_Table2_c27_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4500094912088022081104108)
    (m2 := 0xa4500090912088022081100008)
    (m3 := 0xa4500090912088022081100008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c27_7 ok_Table2_c27_8

private def t_Table2_c27_10 : NatCert :=
  .branch 26 t_Table2_c27_6 t_Table2_c27_9

private theorem ok_Table2_c27_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa45000949160c9122485104108 8 t_Table2_c27_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa45000949160c9022480000008)
    (m2 := 0xa4500094812088022480000008)
    (m3 := 0xa0400094812088022480000008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c27_6 ok_Table2_c27_9

private def t_Table2_c27_11 : NatCert :=
  .branch 50 t_Table2_c27_5 t_Table2_c27_10

private theorem ok_Table2_c27_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa45000949160cd122485104108 8 t_Table2_c27_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4500094812080022085104108)
    (m2 := 0xa4400094812080022085000008)
    (m3 := 0xa4400094812080022085000008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c27_5 ok_Table2_c27_10

private def t_Table2_c27_12 : NatCert :=
  .branch 38 t_Table2_c27_4 t_Table2_c27_11

private theorem ok_Table2_c27_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa45000949160cd126485104108 8 t_Table2_c27_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4500094916088020081004108)
    (m2 := 0xa4500090816088020081004008)
    (m3 := 0xa0500090816088020081004008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c27_4 ok_Table2_c27_11

private def t_Table2_c27_13 : NatCert :=
  .branch 56 t_Table2_c27_3 t_Table2_c27_12

private theorem ok_Table2_c27_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa45000949161cd126485104108 8 t_Table2_c27_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4500090812009022485104108)
    (m2 := 0xa0400090812009022081000108)
    (m3 := 0xa0400090812009022081000108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c27_3 ok_Table2_c27_12

private def t_Table2_c27_14 : NatCert :=
  .branch 90 t_Table2_c27_2 t_Table2_c27_13

private theorem ok_Table2_c27_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa45400949161cd126485104108 8 t_Table2_c27_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa40000909161cd126485104108)
    (m2 := 0xa4000090812188022485104108)
    (m3 := 0xa4000090812188022484004008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c27_2 ok_Table2_c27_13

private def t_Table2_c27_15 : NatCert :=
  .branch 80 t_Table2_c27_1 t_Table2_c27_14

private theorem ok_Table2_c27_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa45401949161cd126485104108 8 t_Table2_c27_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa04000008021cd126485104108)
    (m2 := 0xa04000008021c9022085104108)
    (m3 := 0xa04000008021c9022085000008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c27_1 ok_Table2_c27_14

private def t_Table2_c27_16 : NatCert :=
  .branch 32 t_Table2_c27_0 t_Table2_c27_15

private theorem ok_Table2_c27_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa45401949161cd126585104108 8 t_Table2_c27_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa45401949161c8022001000108)
    (m2 := 0xa4540190812188022001000108)
    (m3 := 0xa0400190812188022001000108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c27_0 ok_Table2_c27_15

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_27`. -/
theorem Table2_104_chunk_27 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa45401949161cd126585104108 8 c = true :=
  ⟨t_Table2_c27_16, ok_Table2_c27_16⟩

end ForbiddenDifferences
