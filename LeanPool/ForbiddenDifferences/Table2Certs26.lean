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
# Branch-and-Bound Certificates for Table2 (Part 26)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c65_0 : NatCert :=
  (.leaf [0x7d4f49038305172304184c5e0343091f0f045c1402404402807c7603, 0x41076b03])

private theorem ok_Table2_c65_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9304008005000921b00000008819082a0 9 t_Table2_c65_0 = true := by
  decide

private def t_Table2_c65_1 : NatCert :=
  (.leaf [0x076b4f0341837d17046e015c6822400443491f0f043208140374804c7604, 0x230105092d03])

private theorem ok_Table2_c65_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9205049001000920b0004200c809083a0 9 t_Table2_c65_1 = true := by
  decide

private def t_Table2_c65_2 : NatCert :=
  (.leaf [0x8341022305172d04404c5e037d6b4f0343490f1f04225c3e3804807c7603])

private theorem ok_Table2_c65_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9304008005000920b4100200c80808020 9 t_Table2_c65_2 = true := by
  decide

private def t_Table2_c65_3 : NatCert :=
  (.leaf [0x052d0f090443074f6b047d170283231f038001320e0214381a26045a7602, 0x4901])

private theorem ok_Table2_c65_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x92040080004008208010420488490c2a0 9 t_Table2_c65_3 = true := by
  decide

private def t_Table2_c65_4 : NatCert :=
  (.leaf [0x4183020523172d047d6b4f0343090f1f043001367c1803264402767402, 0x074902])

private theorem ok_Table2_c65_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8305008000000821a00412048818082a0 9 t_Table2_c65_4 = true := by
  decide

private def t_Table2_c65_5 : NatCert :=
  (.leaf [0x8341020517232d047d6b4f0343091f0f04185e024c4a02681a027c7602, 0x074902])

private theorem ok_Table2_c65_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8304009004000960a00002008858082a0 9 t_Table2_c65_5 = true := by
  decide

private def t_Table2_c65_6 : NatCert :=
  (.leaf [
    0x5e367c18044468266e04434f7d6b0405090f2d045a30760349831f03,
    0x74504c220423411707044a380e5604141a803e04])

private theorem ok_Table2_c65_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9305049004441961a4141204c8590c2a0 10 t_Table2_c65_6 = true := by
  decide

private def t_Table2_c65_7 : NatCert :=
  .branch 50 t_Table2_c65_5 t_Table2_c65_6

private theorem ok_Table2_c65_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9305049004441961a4145204c8590c2a0 10 t_Table2_c65_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9305049004441960a000020088590c2a0)
    (m2 := 0x9305049004000960a00002008858082a0)
    (m3 := 0x8304009004000960a00002008858082a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c65_5 ok_Table2_c65_6

private def t_Table2_c65_8 : NatCert :=
  .branch 92 t_Table2_c65_4 t_Table2_c65_7

private theorem ok_Table2_c65_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9305049005441961a4145204c8590c2a0 10 t_Table2_c65_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9305008000000821a4145204c8590c2a0)
    (m2 := 0x8305008000000821a0041204c8590c2a0)
    (m3 := 0x8305008000000821a00412048818082a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c65_4 ok_Table2_c65_7

private def t_Table2_c65_9 : NatCert :=
  .branch 64 t_Table2_c65_3 t_Table2_c65_8

private theorem ok_Table2_c65_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9305049005441961b4145204c8590c2a0 10 t_Table2_c65_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x930504900544082080104204c8590c2a0)
    (m2 := 0x93040080004008208010420488490c2a0)
    (m3 := 0x92040080004008208010420488490c2a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c65_3 ok_Table2_c65_8

private def t_Table2_c65_10 : NatCert :=
  .branch 8 t_Table2_c65_2 t_Table2_c65_9

private theorem ok_Table2_c65_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9305049005441961b4145204c8590c3a0 10 t_Table2_c65_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9305049005441961b4145204c80808020)
    (m2 := 0x9305049005441961b4100200c80808020)
    (m3 := 0x9305049005000920b4100200c80808020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c65_2 ok_Table2_c65_9

private def t_Table2_c65_11 : NatCert :=
  .branch 84 t_Table2_c65_1 t_Table2_c65_10

private theorem ok_Table2_c65_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9305049005451961b4145204c8590c3a0 10 t_Table2_c65_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9305049001000920b4145204c8590c3a0)
    (m2 := 0x9205049001000920b0004200c8590c3a0)
    (m3 := 0x9205049001000920b0004200c809083a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c65_1 ok_Table2_c65_10

private def t_Table2_c65_12 : NatCert :=
  .branch 44 t_Table2_c65_0 t_Table2_c65_11

private theorem ok_Table2_c65_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9305049005451961b4145304c8590c3a0 10 t_Table2_c65_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9305049005451961b000000088190c3a0)
    (m2 := 0x9305049005000921b00000008819082a0)
    (m3 := 0x9304008005000921b00000008819082a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c65_0 ok_Table2_c65_11

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_65`. -/
theorem Table2_132_chunk_65 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9305049005451961b4145304c8590c3a0 10 c = true :=
  ⟨t_Table2_c65_12, ok_Table2_c65_12⟩

private def t_Table2_c66_0 : NatCert :=
  (.leaf [0x65473b1f0430017d4f6d790454367c18046b070b0308264403767402, 0x835f4103538102])

private theorem ok_Table2_c66_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa32502820801880920841004081000980 9 t_Table2_c66_0 = true := by
  decide

private def t_Table2_c66_1 : NatCert :=
  (.leaf [0x4765531f04365e7c18046b070b03307602803802837d6d79041a6802, 0x5f41023b8102])

private theorem ok_Table2_c66_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb32402920c00800820941000085000880 9 t_Table2_c66_1 = true := by
  decide

private def t_Table2_c66_2 : NatCert :=
  (.leaf [0x6553471f047d4f6d79046b070b035e7c3618046e26023076023e01, 0x5f4102833b8103])

private theorem ok_Table2_c66_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa32406820c00880824841004081000880 9 t_Table2_c66_2 = true := by
  decide

private def t_Table2_c66_3 : NatCert :=
  (.leaf [0x53810265473b1f045a30021a3e44035436187c046b070b037d4f6d7904, 0x83415f03])

private theorem ok_Table2_c66_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa32002820841880924841000085000880 9 t_Table2_c66_3 = true := by
  decide

private def t_Table2_c66_4 : NatCert :=
  (.leaf [0x65473b1f04407c5e03834f6d79046b070b034c7602803e02180e02, 0x415f027d538103])

private theorem ok_Table2_c66_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb32402820c00890834800000081004880 9 t_Table2_c66_4 = true := by
  decide

private def t_Table2_c66_5 : NatCert :=
  (.leaf [0x1432080365473b1f040e540280381a62046b070b037d4f6d79045a7602, 0x835f02538102])

private theorem ok_Table2_c66_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb22402824841880800904000084104980 9 t_Table2_c66_5 = true := by
  decide

private def t_Table2_c66_6 : NatCert :=
  (.leaf [0x810183653b1f046e6862030814027d6d4f79043222026b470b03804c7603, 0x075f4103])

private theorem ok_Table2_c66_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb22406924800090820804000480100980 9 t_Table2_c66_6 = true := by
  decide

private def t_Table2_c66_7 : NatCert :=
  (.leaf [0x535f410383653b1f044c625e03383e22037d4f6d7904476b0b03807c7603, 0x8101])

private theorem ok_Table2_c66_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb32402824c00890824900000480000800 9 t_Table2_c66_7 = true := by
  decide

private def t_Table2_c66_8 : NatCert :=
  (.leaf [0x6553471f0418017d4f6d79046b070b032268025e5a3630044a0e02, 0x835f413b04])

private theorem ok_Table2_c66_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x822002920c40884820841000481004880 9 t_Table2_c66_8 = true := by
  decide

private def t_Table2_c66_9 : NatCert :=
  (.leaf [0x1a3814033e626844045e2218034a0e6e034c30760347651f030b0702, 0x5a323603])

private theorem ok_Table2_c66_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x404124440014904145000485104880 9 t_Table2_c66_9 = true := by
  decide

private def t_Table2_c66_10 : NatCert :=
  (.leaf [0x531f0265473b8104441a023e143203380e4a036b070b03834f6d79047601, 0x4101])

private theorem ok_Table2_c66_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa02402820000884924904000084104880 9 t_Table2_c66_10 = true := by
  decide

private def t_Table2_c66_11 : NatCert :=
  (.leaf [0x65473b810438141a030e6e02323e445a046b070b03834f6d79047c01, 0x5f4102531f02])

private theorem ok_Table2_c66_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa12006820840880924904000084104880 9 t_Table2_c66_11 = true := by
  decide

private def t_Table2_c66_12 : NatCert :=
  (.leaf [
    0x3b1f0265475381043e4a382204325a3630046b070b037c7602834f6d7904,
    0x5f41021a140e18046844626e04])

private theorem ok_Table2_c66_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa12406924840884924945000485104880 10 t_Table2_c66_12 = true := by
  decide

private def t_Table2_c66_13 : NatCert :=
  .branch 76 t_Table2_c66_11 t_Table2_c66_12

private theorem ok_Table2_c66_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa12406924840894924945000485104880 10 t_Table2_c66_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa12406924840880924945000485104880)
    (m2 := 0xa12006820840880924904000084104880)
    (m3 := 0xa12006820840880924904000084104880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c66_11 ok_Table2_c66_12

private def t_Table2_c66_14 : NatCert :=
  .branch 94 t_Table2_c66_10 t_Table2_c66_13

private theorem ok_Table2_c66_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa12406924c40894924945000485104880 10 t_Table2_c66_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa12402820000884924945000485104880)
    (m2 := 0xa02402820000884924904000485104880)
    (m3 := 0xa02402820000884924904000084104880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c66_10 ok_Table2_c66_13

private def t_Table2_c66_15 : NatCert :=
  .branch 125 t_Table2_c66_9 t_Table2_c66_14

private theorem ok_Table2_c66_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa32406924c40894924945000485104880 10 t_Table2_c66_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x404124c40894924945000485104880)
    (m2 := 0x404124440014924945000485104880)
    (m3 := 0x404124440014904145000485104880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c66_9 ok_Table2_c66_14

private def t_Table2_c66_16 : NatCert :=
  .branch 128 t_Table2_c66_8 t_Table2_c66_15

private theorem ok_Table2_c66_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb32406924c40894924945000485104880 10 t_Table2_c66_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x822002924c40894924945000485104880)
    (m2 := 0x822002920c40884924945000485104880)
    (m3 := 0x822002920c40884820841000485104880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c66_8 ok_Table2_c66_15

private def t_Table2_c66_17 : NatCert :=
  .branch 8 t_Table2_c66_7 t_Table2_c66_16

private theorem ok_Table2_c66_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb32406924c40894924945000485104980 10 t_Table2_c66_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb32406924c40894924945000480000800)
    (m2 := 0xb32406924c40894924900000480000800)
    (m3 := 0xb32406924c00890824900000480000800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c66_7 ok_Table2_c66_16

private def t_Table2_c66_18 : NatCert :=
  .branch 84 t_Table2_c66_6 t_Table2_c66_17

private theorem ok_Table2_c66_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb32406924c41894924945000485104980 10 t_Table2_c66_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb32406924800090824945000485104980)
    (m2 := 0xb22406924800090820804000485104980)
    (m3 := 0xb22406924800090820804000480100980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c66_6 ok_Table2_c66_17

private def t_Table2_c66_19 : NatCert :=
  .branch 64 t_Table2_c66_5 t_Table2_c66_18

private theorem ok_Table2_c66_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb32406924c41894934945000485104980 10 t_Table2_c66_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb32406924c41880800904000485104980)
    (m2 := 0xb32402824841880800904000084104980)
    (m3 := 0xb22402824841880800904000084104980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c66_5 ok_Table2_c66_18

private def t_Table2_c66_20 : NatCert :=
  .branch 38 t_Table2_c66_4 t_Table2_c66_19

private theorem ok_Table2_c66_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb32406924c41894934945004485104980 10 t_Table2_c66_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb32406924c41894934800000081004980)
    (m2 := 0xb32406924c00890834800000081004880)
    (m3 := 0xb32402820c00890834800000081004880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c66_4 ok_Table2_c66_19

private def t_Table2_c66_21 : NatCert :=
  .branch 116 t_Table2_c66_3 t_Table2_c66_20

private theorem ok_Table2_c66_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb32506924c41894934945004485104980 10 t_Table2_c66_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa32002820c41894934945004485104980)
    (m2 := 0xa32002820841880924945004485104980)
    (m3 := 0xa32002820841880924841000085104980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c66_3 ok_Table2_c66_20

private def t_Table2_c66_22 : NatCert :=
  .branch 86 t_Table2_c66_2 t_Table2_c66_21

private theorem ok_Table2_c66_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb32506924c45894934945004485104980 10 t_Table2_c66_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb32506820c00880834945004485104980)
    (m2 := 0xa32406820c00880824841004085104980)
    (m3 := 0xa32406820c00880824841004081000880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c66_2 ok_Table2_c66_21

private def t_Table2_c66_23 : NatCert :=
  .branch 80 t_Table2_c66_1 t_Table2_c66_22

private theorem ok_Table2_c66_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb32506924c45994934945004485104980 10 t_Table2_c66_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb32506920c00800820945004485104980)
    (m2 := 0xb32402920c00800820941000085104980)
    (m3 := 0xb32402920c00800820941000085000880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c66_1 ok_Table2_c66_22

private def t_Table2_c66_24 : NatCert :=
  .branch 92 t_Table2_c66_0 t_Table2_c66_23

private theorem ok_Table2_c66_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb32506924d45994934945004485104980 10 t_Table2_c66_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb32502820801880934945004485104980)
    (m2 := 0xa32502820801880920841004485104980)
    (m3 := 0xa32502820801880920841004081000980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c66_0 ok_Table2_c66_23

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_66`. -/
theorem Table2_132_chunk_66 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb32506924d45994934945004485104980 10 c = true :=
  ⟨t_Table2_c66_24, ok_Table2_c66_24⟩

end ForbiddenDifferences
