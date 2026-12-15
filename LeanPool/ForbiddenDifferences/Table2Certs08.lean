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
# Branch-and-Bound Certificates for Table2 (Part 8)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c28_0 : NatCert :=
  (.leaf [0x62014c404a03181a025e5f024501636702])

private theorem ok_Table2_c28_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cc00014210000000005000000 6 t_Table2_c28_0 = true := by
  decide

private def t_Table2_c28_1 : NatCert :=
  (.leaf [0x62013001361a18035e5f024501636702])

private theorem ok_Table2_c28_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cc00000200041000005000000 6 t_Table2_c28_1 = true := by
  decide

private def t_Table2_c28_2 : NatCert :=
  (.leaf [0x22404c03505a025e5f024501636702])

private theorem ok_Table2_c28_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x88c40110210000000400000000 6 t_Table2_c28_2 = true := by
  decide

private def t_Table2_c28_3 : NatCert :=
  (.leaf [0x6201224c4003380e025f014501636702])

private theorem ok_Table2_c28_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8c800010210100000400004000 6 t_Table2_c28_3 = true := by
  decide

private def t_Table2_c28_4 : NatCert :=
  (.leaf [0x2c0e0850045c623e3804362620300422404c18045e5f02444502636702])

private theorem ok_Table2_c28_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cd00110314141104501004100 7 t_Table2_c28_4 = true := by
  decide

private def t_Table2_c28_5 : NatCert :=
  .branch 90 t_Table2_c28_3 t_Table2_c28_4

private theorem ok_Table2_c28_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cd40110314141104501004100 7 t_Table2_c28_5 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8c800010314141104501004100)
    (m2 := 0x8c800010210100000501004100)
    (m3 := 0x8c800010210100000400004000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_3 ok_Table2_c28_4

private def t_Table2_c28_6 : NatCert :=
  .branch 26 t_Table2_c28_2 t_Table2_c28_5

private theorem ok_Table2_c28_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cd40110314141104505004100 7 t_Table2_c28_6 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8cd40110314141000400000000)
    (m2 := 0x8cd40110210000000400000000)
    (m3 := 0x88c40110210000000400000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_2 ok_Table2_c28_5

private def t_Table2_c28_7 : NatCert :=
  .branch 74 t_Table2_c28_1 t_Table2_c28_6

private theorem ok_Table2_c28_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cd40114314141104505004100 7 t_Table2_c28_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8cc00000200041104505004100)
    (m2 := 0x8cc00000200041000005004100)
    (m3 := 0x8cc00000200041000005000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_1 ok_Table2_c28_6

private def t_Table2_c28_8 : NatCert :=
  .branch 50 t_Table2_c28_0 t_Table2_c28_7

private theorem ok_Table2_c28_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cd40114314145104505004100 7 t_Table2_c28_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8cd40114210000000005004100)
    (m2 := 0x8cc00014210000000005000000)
    (m3 := 0x8cc00014210000000005000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_0 ok_Table2_c28_7

private def t_Table2_c28_9 : NatCert :=
  (.leaf [0x1b450b03574b672d045e1802621a024c404a0363535f03])

private theorem ok_Table2_c28_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cc0881c21000020000d000800 7 t_Table2_c28_9 = true := by
  decide

private def t_Table2_c28_10 : NatCert :=
  (.leaf [0x1b450b0357332d670462011a30025e36180363535f03])

private theorem ok_Table2_c28_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cc0880020004920000d000800 7 t_Table2_c28_10 = true := by
  decide

private def t_Table2_c28_11 : NatCert :=
  (.leaf [0x5e4c224004574b672d0445330b0363535f03505a02])

private theorem ok_Table2_c28_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x88c48918210008200400000800 7 t_Table2_c28_11 = true := by
  decide

private def t_Table2_c28_12 : NatCert :=
  (.leaf [0x330157674b03450b1b03625c025e4c180340440263535f03])

private theorem ok_Table2_c28_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cd08818310008000009000800 7 t_Table2_c28_12 = true := by
  decide

private def t_Table2_c28_13 : NatCert :=
  (.leaf [0x5e4c4018043301450b1b0357672d4b0408500263535f035a302003])

private theorem ok_Table2_c28_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x88c48918210009200109000900 7 t_Table2_c28_13 = true := by
  decide

private def t_Table2_c28_14 : NatCert :=
  (.leaf [0x5044623e043608180e044c4b02451b0b03572d33670463535f03, 0x5c5e4022045a20263004])

private theorem ok_Table2_c28_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cd48918314049204509004900 8 t_Table2_c28_14 = true := by
  decide

private def t_Table2_c28_15 : NatCert :=
  .branch 56 t_Table2_c28_13 t_Table2_c28_14

private theorem ok_Table2_c28_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cd48918314149204509004900 8 t_Table2_c28_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8cd48918210009200509004900)
    (m2 := 0x88c48918210009200109000900)
    (m3 := 0x88c48918210009200109000900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_13 ok_Table2_c28_14

private def t_Table2_c28_16 : NatCert :=
  .branch 44 t_Table2_c28_12 t_Table2_c28_15

private theorem ok_Table2_c28_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cd48918314149304509004900 8 t_Table2_c28_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8cd48918310008000009004900)
    (m2 := 0x8cd08818310008000009000800)
    (m3 := 0x8cd08818310008000009000800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_12 ok_Table2_c28_15

private def t_Table2_c28_17 : NatCert :=
  .branch 26 t_Table2_c28_11 t_Table2_c28_16

private theorem ok_Table2_c28_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cd4891831414930450d004900 8 t_Table2_c28_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8cd48918314149200400000800)
    (m2 := 0x8cd48918210008200400000800)
    (m3 := 0x88c48918210008200400000800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_11 ok_Table2_c28_16

private def t_Table2_c28_18 : NatCert :=
  .branch 74 t_Table2_c28_10 t_Table2_c28_17

private theorem ok_Table2_c28_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cd4891c31414930450d004900 8 t_Table2_c28_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8cc0880020004930450d004900)
    (m2 := 0x8cc0880020004920000d004900)
    (m3 := 0x8cc0880020004920000d000800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_10 ok_Table2_c28_17

private def t_Table2_c28_19 : NatCert :=
  .branch 50 t_Table2_c28_9 t_Table2_c28_18

private theorem ok_Table2_c28_19 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cd4891c31414d30450d004900 8 t_Table2_c28_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8cd4891c21000020000d004900)
    (m2 := 0x8cc0881c21000020000d000800)
    (m3 := 0x8cc0881c21000020000d000800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_9 ok_Table2_c28_18

private def t_Table2_c28_20 : NatCert :=
  .branch 5 t_Table2_c28_8 t_Table2_c28_19

private theorem ok_Table2_c28_20 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8cd4891c31414d30450d004920 8 t_Table2_c28_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8cd4891c31414d30450d004100)
    (m2 := 0x8cd4891c314145104505004100)
    (m3 := 0x8cd40114314145104505004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_8 ok_Table2_c28_19

private def t_Table2_c28_21 : NatCert :=
  (.leaf [0x5e4c023301156703032d1b024f075f035c403e03180e02])

private theorem ok_Table2_c28_21 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x80d00090014008200009204088 7 t_Table2_c28_21 = true := by
  decide

private def t_Table2_c28_22 : NatCert :=
  (.leaf [0x151b025e1802254f075f041a620267032d034c404a03])

private theorem ok_Table2_c28_22 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84c0009401000020200d200088 7 t_Table2_c28_22 = true := by
  decide

private def t_Table2_c28_23 : NatCert :=
  (.leaf [0x1b011503023020025e180225075f03672d33031a363803])

private theorem ok_Table2_c28_23 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x80c0000000014920210d200088 7 t_Table2_c28_23 = true := by
  decide

private def t_Table2_c28_24 : NatCert :=
  (.leaf [0x5e40224c041503024f25075f0467332d034a5a02])

private theorem ok_Table2_c28_24 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x80c40094010008202400200088 7 t_Table2_c28_24 = true := by
  decide

private def t_Table2_c28_25 : NatCert :=
  (.leaf [0x3301151b02672d03032c30024f25075f04361802084402])

private theorem ok_Table2_c28_25 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x80800080100049302009200188 7 t_Table2_c28_25 = true := by
  decide

private def t_Table2_c28_26 : NatCert :=
  (.leaf [0x0301156733034f25075f043e624403404c22035e305a032d1b02])

private theorem ok_Table2_c28_26 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84c40090114009202408200088 7 t_Table2_c28_26 = true := by
  decide

private def t_Table2_c28_27 : NatCert :=
  (.leaf [0x404c1836045a081430043e384462045e5f022d3302154f251b0467070303, 0x202c224a04])

private theorem ok_Table2_c28_27 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84c40094114149302509300188 8 t_Table2_c28_27 = true := by
  decide

private def t_Table2_c28_28 : NatCert :=
  .branch 14 t_Table2_c28_26 t_Table2_c28_27

private theorem ok_Table2_c28_28 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84c40094114149302509304188 8 t_Table2_c28_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84c40094114149302408200088)
    (m2 := 0x84c40094114009202408200088)
    (m3 := 0x84c40090114009202408200088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_26 ok_Table2_c28_27

private def t_Table2_c28_29 : NatCert :=
  .branch 92 t_Table2_c28_25 t_Table2_c28_28

private theorem ok_Table2_c28_29 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84d40094114149302509304188 8 t_Table2_c28_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x80800080114149302509304188)
    (m2 := 0x80800080100049302509304188)
    (m3 := 0x80800080100049302009200188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_25 ok_Table2_c28_28

private def t_Table2_c28_30 : NatCert :=
  .branch 26 t_Table2_c28_24 t_Table2_c28_29

private theorem ok_Table2_c28_30 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84d4009411414930250d304188 8 t_Table2_c28_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84d40094114149202400200088)
    (m2 := 0x84d40094010008202400200088)
    (m3 := 0x80c40094010008202400200088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_24 ok_Table2_c28_29

private def t_Table2_c28_31 : NatCert :=
  .branch 80 t_Table2_c28_23 t_Table2_c28_30

private theorem ok_Table2_c28_31 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84d4019411414930250d304188 8 t_Table2_c28_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x80c0000000014930250d304188)
    (m2 := 0x80c0000000014920210d304188)
    (m3 := 0x80c0000000014920210d200088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_23 ok_Table2_c28_30

private def t_Table2_c28_32 : NatCert :=
  .branch 50 t_Table2_c28_22 t_Table2_c28_31

private theorem ok_Table2_c28_32 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84d4019411414d30250d304188 8 t_Table2_c28_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84d4019401000020200d304188)
    (m2 := 0x84c0009401000020200d200088)
    (m3 := 0x84c0009401000020200d200088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_22 ok_Table2_c28_31

private def t_Table2_c28_33 : NatCert :=
  .branch 38 t_Table2_c28_21 t_Table2_c28_32

private theorem ok_Table2_c28_33 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84d4019411414d30650d304188 8 t_Table2_c28_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84d40194114008200009204188)
    (m2 := 0x84d00090014008200009204088)
    (m3 := 0x80d00090014008200009204088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_21 ok_Table2_c28_32

private def t_Table2_c28_34 : NatCert :=
  (.leaf [0x373d025e18025f075903151b02302002361a380303674b03])

private theorem ok_Table2_c28_34 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x80c200080021c100010d200088 7 t_Table2_c28_34 = true := by
  decide

private def t_Table2_c28_35 : NatCert :=
  (.leaf [0x670163150b03591f0205230703574b45031a302003185e02])

private theorem ok_Table2_c28_35 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x884280082000010009852008a0 7 t_Table2_c28_35 = true := by
  decide

private def t_Table2_c28_36 : NatCert :=
  (.leaf [0x65013020021f033d035f25025e18020d070b03361a3803])

private theorem ok_Table2_c28_36 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20c00000002141002185002888 7 t_Table2_c28_36 = true := by
  decide

private def t_Table2_c28_37 : NatCert :=
  (.leaf [0x33010b456303075f02052d4b0330015e1802361a3803])

private theorem ok_Table2_c28_37 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8c000082001492000050008a0 7 t_Table2_c28_37 = true := by
  decide

private def t_Table2_c28_38 : NatCert :=
  (.leaf [0x054b023020025e18022d333d03250123070d03361a3803])

private theorem ok_Table2_c28_38 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4000080021492029050020a0 7 t_Table2_c28_38 = true := by
  decide

private def t_Table2_c28_39 : NatCert :=
  (.leaf [0x0367070323332d031b15023b4b45033020025e1802361a3803])

private theorem ok_Table2_c28_39 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8040000820094920090d200088 7 t_Table2_c28_39 = true := by
  decide

private def t_Table2_c28_40 : NatCert :=
  (.leaf [0x5f65230d0407253b5904050b1b1504034b45033020025e1802361a3803, 0x3d67332d04])

private theorem ok_Table2_c28_40 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0c2000820294920290d2028a8 8 t_Table2_c28_40 = true := by
  decide

private def t_Table2_c28_41 : NatCert :=
  .branch 83 t_Table2_c28_39 t_Table2_c28_40

private theorem ok_Table2_c28_41 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0c2080820294920290d2028a8 8 t_Table2_c28_41 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8040000820294920290d2028a8)
    (m2 := 0x8040000820094920090d2028a8)
    (m3 := 0x8040000820094920090d200088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_39 ok_Table2_c28_40

private def t_Table2_c28_42 : NatCert :=
  .branch 99 t_Table2_c28_38 t_Table2_c28_41

private theorem ok_Table2_c28_42 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa8c2080820294920290d2028a8 8 t_Table2_c28_42 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x40000820294920290d2028a8)
    (m2 := 0x40000800214920290d2028a8)
    (m3 := 0x4000080021492029050020a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_38 ok_Table2_c28_41

private def t_Table2_c28_43 : NatCert :=
  .branch 31 t_Table2_c28_37 t_Table2_c28_42

private theorem ok_Table2_c28_43 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa8c2080820294920298d2028a8 8 t_Table2_c28_43 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa8c208082029492000050008a8)
    (m2 := 0xa8c200082001492000050008a0)
    (m3 := 0x8c000082001492000050008a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_37 ok_Table2_c28_42

private def t_Table2_c28_44 : NatCert :=
  .branch 87 t_Table2_c28_36 t_Table2_c28_43

private theorem ok_Table2_c28_44 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa8c2880820294920298d2028a8 8 t_Table2_c28_44 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x20c0000000294920298d2028a8)
    (m2 := 0x20c0000000214100218d2028a8)
    (m3 := 0x20c00000002141002185002888) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_36 ok_Table2_c28_43

private def t_Table2_c28_45 : NatCert :=
  .branch 55 t_Table2_c28_35 t_Table2_c28_44

private theorem ok_Table2_c28_45 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa8c288082029c920298d2028a8 8 t_Table2_c28_45 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa8c2880820000100098d2028a8)
    (m2 := 0x884280082000010009852008a0)
    (m3 := 0x884280082000010009852008a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_35 ok_Table2_c28_44

private def t_Table2_c28_46 : NatCert :=
  .branch 41 t_Table2_c28_34 t_Table2_c28_45

private theorem ok_Table2_c28_46 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa8c288082029c922298d2028a8 8 t_Table2_c28_46 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa8c288082021c100010d2028a8)
    (m2 := 0xa8c200080021c100010d200088)
    (m3 := 0x80c200080021c100010d200088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_34 ok_Table2_c28_45

private def t_Table2_c28_47 : NatCert :=
  (.leaf [0x65015f4f2503033d025e4c4003070d0b03180802373802])

private theorem ok_Table2_c28_47 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20c00090012180002001002988 7 t_Table2_c28_47 = true := by
  decide

private def t_Table2_c28_48 : NatCert :=
  (.leaf [0x151b020b453303032d4b030725024c5e40031808023801])

private theorem ok_Table2_c28_48 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x400018210108202009200988 7 t_Table2_c28_48 = true := by
  decide

private def t_Table2_c28_49 : NatCert :=
  (.leaf [0x332d29033d5302631b1503454b024c185e4004373802])

private theorem ok_Table2_c28_49 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8400818212188220009200000 7 t_Table2_c28_49 = true := by
  decide

private def t_Table2_c28_50 : NatCert :=
  (.leaf [0x0b014b450229052303631567034f59024c5e4003180802])

private theorem ok_Table2_c28_50 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x88420098210000020801200920 7 t_Table2_c28_50 = true := by
  decide

private def t_Table2_c28_51 : NatCert :=
  (.leaf [0x0b010523022d0367035e4c400329633b031808023801])

private theorem ok_Table2_c28_51 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x88400010010900220801000928 7 t_Table2_c28_51 = true := by
  decide

private def t_Table2_c28_52 : NatCert :=
  (.leaf [0x1b01453b02630b595304153d0367045e4c40031808023801])

private theorem ok_Table2_c28_52 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x88420810212900000009200908 7 t_Table2_c28_52 = true := by
  decide

private def t_Table2_c28_53 : NatCert :=
  (.leaf [0x630b451b0467153d3304032d054b043b290d035e4c40031808023801, 0x5f53592504])

private theorem ok_Table2_c28_53 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x88c20818212908222009202928 8 t_Table2_c28_53 = true := by
  decide

private def t_Table2_c28_54 : NatCert :=
  .branch 35 t_Table2_c28_52 t_Table2_c28_53

private theorem ok_Table2_c28_54 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x88c20818212908222809202928 8 t_Table2_c28_54 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x88c20818212900000009202928)
    (m2 := 0x88c20810212900000009200908)
    (m3 := 0x88420810212900000009200908) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_52 ok_Table2_c28_53

private def t_Table2_c28_55 : NatCert :=
  .branch 79 t_Table2_c28_51 t_Table2_c28_54

private theorem ok_Table2_c28_55 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x88c20898212908222809202928 8 t_Table2_c28_55 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x88400010010908222809202928)
    (m2 := 0x88400010010900220801202928)
    (m3 := 0x88400010010900220801000928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_51 ok_Table2_c28_54

private def t_Table2_c28_56 : NatCert :=
  .branch 55 t_Table2_c28_50 t_Table2_c28_55

private theorem ok_Table2_c28_56 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x88c20898212988222809202928 8 t_Table2_c28_56 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x88c20898210000020809202928)
    (m2 := 0x88420098210000020801200920)
    (m3 := 0x88420098210000020801200920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_50 ok_Table2_c28_55

private def t_Table2_c28_57 : NatCert :=
  .branch 7 t_Table2_c28_49 t_Table2_c28_56

private theorem ok_Table2_c28_57 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x88c208982129882228092029a8 8 t_Table2_c28_57 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x88c20898212988222809200000)
    (m2 := 0x88c20898212188220009200000)
    (m3 := 0x88400818212188220009200000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_49 ok_Table2_c28_56

private def t_Table2_c28_58 : NatCert :=
  .branch 101 t_Table2_c28_48 t_Table2_c28_57

private theorem ok_Table2_c28_58 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa8c208982129882228092029a8 8 t_Table2_c28_58 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x4000982129882228092029a8)
    (m2 := 0x4000182101082228092029a8)
    (m3 := 0x4000182101082020092009a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_48 ok_Table2_c28_57

private def t_Table2_c28_59 : NatCert :=
  .branch 87 t_Table2_c28_47 t_Table2_c28_58

private theorem ok_Table2_c28_59 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa8c288982129882228092029a8 8 t_Table2_c28_59 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x20c000900129882228092029a8)
    (m2 := 0x20c000900121800020092029a8)
    (m3 := 0x20c00090012180002001002988) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_47 ok_Table2_c28_58

private def t_Table2_c28_60 : NatCert :=
  (.leaf [0x1b570215330b03032d4b034544026214020725023e4a5c2204])

private theorem ok_Table2_c28_60 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x410800c304008202408300888 7 t_Table2_c28_60 = true := by
  decide

private def t_Table2_c28_61 : NatCert :=
  (.leaf [0x1f033d034f255f0344016214023e5c4a2204070d0b03])

private theorem ok_Table2_c28_61 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4900084106000002480102888 7 t_Table2_c28_61 = true := by
  decide

private def t_Table2_c28_62 : NatCert :=
  (.leaf [0x3d3302052d4b0322014f070d0323251f035c14023e4a4403])

private theorem ok_Table2_c28_62 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x10008c106008202c801020a0 7 t_Table2_c28_62 = true := by
  decide

private def t_Table2_c28_63 : NatCert :=
  (.leaf [0x03054b03332d3d034544026214023e4a5c22040b0d02])

private theorem ok_Table2_c28_63 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x410000c306008200400102828 7 t_Table2_c28_63 = true := by
  decide

private def t_Table2_c28_64 : NatCert :=
  (.leaf [0x4f333d031f530d29042d034b6704150b051b043b07595f045c1402232202])

private theorem ok_Table2_c28_64 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x80920888002808220c883028a8 7 t_Table2_c28_64 = true := by
  decide

private def t_Table2_c28_65 : NatCert :=
  (.leaf [0x0d073b03034b2d67040b451b034f53595f04224a023e5c146204, 0x1f3d15030529332304])

private theorem ok_Table2_c28_65 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8492088c206808220c883028a8 8 t_Table2_c28_65 = true := by
  decide

private def t_Table2_c28_66 : NatCert :=
  .branch 68 t_Table2_c28_64 t_Table2_c28_65

private theorem ok_Table2_c28_66 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8492088c306808220c883028a8 8 t_Table2_c28_66 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84920888002808220c883028a8)
    (m2 := 0x80920888002808220c883028a8)
    (m3 := 0x80920888002808220c883028a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_64 ok_Table2_c28_65

private def t_Table2_c28_67 : NatCert :=
  .branch 37 t_Table2_c28_63 t_Table2_c28_66

private theorem ok_Table2_c28_67 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8492088c306808222c883028a8 8 t_Table2_c28_67 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8492088c3068082004001028a8)
    (m2 := 0x8490000c306008200400102828)
    (m3 := 0x410000c306008200400102828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_63 ok_Table2_c28_66

private def t_Table2_c28_68 : NatCert :=
  .branch 99 t_Table2_c28_62 t_Table2_c28_67

private theorem ok_Table2_c28_68 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8c92088c306808222c883028a8 8 t_Table2_c28_68 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10008c306808222c883028a8)
    (m2 := 0x10008c106008222c883028a8)
    (m3 := 0x10008c106008202c801020a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_62 ok_Table2_c28_67

private def t_Table2_c28_69 : NatCert :=
  .branch 87 t_Table2_c28_61 t_Table2_c28_68

private theorem ok_Table2_c28_69 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8c92888c306808222c883028a8 8 t_Table2_c28_69 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x4900084106808222c883028a8)
    (m2 := 0x49000841060000024883028a8)
    (m3 := 0x4900084106000002480102888) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_61 ok_Table2_c28_68

private def t_Table2_c28_70 : NatCert :=
  .branch 101 t_Table2_c28_60 t_Table2_c28_69

private theorem ok_Table2_c28_70 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xac92888c306808222c883028a8 8 t_Table2_c28_70 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x410808c306808222c883028a8)
    (m2 := 0x410800c304008222c883028a8)
    (m3 := 0x410800c3040082024083008a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_60 ok_Table2_c28_69

private def t_Table2_c28_71 : NatCert :=
  (.leaf [0x3d014c5e024f075f5904034b6703222c024a404403371b02])

private theorem ok_Table2_c28_71 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x80c2009c112080100408000088 7 t_Table2_c28_71 = true := by
  decide

private def t_Table2_c28_72 : NatCert :=
  (.leaf [0x4f075f59043d03156704371b021a62025e1802303202])

private theorem ok_Table2_c28_72 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84c2008000208500000d200088 7 t_Table2_c28_72 = true := by
  decide

private def t_Table2_c28_73 : NatCert :=
  (.leaf [0x0759023d4f150303674b035e224c40045f37025a3202])

private theorem ok_Table2_c28_73 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x80c60098012084000400200088 7 t_Table2_c28_73 = true := by
  decide

private def t_Table2_c28_74 : NatCert :=
  (.leaf [0x5e5a3003403e2203442662033d036715044f075f59044c4b02371b02])

private theorem ok_Table2_c28_74 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84c60098116081004408200088 7 t_Table2_c28_74 = true := by
  decide

private def t_Table2_c28_75 : NatCert :=
  (.leaf [0x153d025a082c30045e4c40180438264462044f075f590403674b03371b02, 0x323e225c04])

private theorem ok_Table2_c28_75 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84d60098116185104409200188 8 t_Table2_c28_75 = true := by
  decide

private def t_Table2_c28_76 : NatCert :=
  .branch 14 t_Table2_c28_74 t_Table2_c28_75

private theorem ok_Table2_c28_76 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84d60098116185104409204188 8 t_Table2_c28_76 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84d60098116185104408200088)
    (m2 := 0x84d60098116081004408200088)
    (m3 := 0x84c60098116081004408200088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_74 ok_Table2_c28_75

private def t_Table2_c28_77 : NatCert :=
  .branch 26 t_Table2_c28_73 t_Table2_c28_76

private theorem ok_Table2_c28_77 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84d6009811618510440d204188 8 t_Table2_c28_77 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84d60098116185000400200088)
    (m2 := 0x84d60098012084000400200088)
    (m3 := 0x80c60098012084000400200088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_73 ok_Table2_c28_76

private def t_Table2_c28_78 : NatCert :=
  .branch 74 t_Table2_c28_72 t_Table2_c28_77

private theorem ok_Table2_c28_78 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84d6009c11618510440d204188 8 t_Table2_c28_78 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84c2008000208510440d204188)
    (m2 := 0x84c2008000208500000d204188)
    (m3 := 0x84c2008000208500000d200088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_72 ok_Table2_c28_77

private def t_Table2_c28_79 : NatCert :=
  .branch 20 t_Table2_c28_71 t_Table2_c28_78

private theorem ok_Table2_c28_79 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84d6009c11618510440d304188 8 t_Table2_c28_79 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84d6009c116185100408000088)
    (m2 := 0x84d6009c112080100408000088)
    (m3 := 0x80c2009c112080100408000088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_71 ok_Table2_c28_78

private def t_Table2_c28_80 : NatCert :=
  (.leaf [0x57054b03235f0d07040b63451b045e4c4018045c0e02])

private theorem ok_Table2_c28_80 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8d080182100000008090068a0 7 t_Table2_c28_80 = true := by
  decide

private def t_Table2_c28_81 : NatCert :=
  (.leaf [0x450b1b630405574b034a5c020e0d023862440323075f2504221802])

private theorem ok_Table2_c28_81 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc90800c300100002c090068a0 7 t_Table2_c28_81 = true := by
  decide

private def t_Table2_c28_82 : NatCert :=
  (.leaf [0x5c1a1462045e4c1840041b0b634504574b05030e0d0223075f2504, 0x4a085a44043238222c04])

private theorem ok_Table2_c28_82 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xcd4801c310104102c0d1069a0 8 t_Table2_c28_82 = true := by
  decide

private def t_Table2_c28_83 : NatCert :=
  .branch 48 t_Table2_c28_81 t_Table2_c28_82

private theorem ok_Table2_c28_83 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xcd4801c310105102c0d1069a0 8 t_Table2_c28_83 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xcd4801c300100002c0d1069a0)
    (m2 := 0xc90800c300100002c090068a0)
    (m3 := 0xc90800c300100002c090068a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_81 ok_Table2_c28_82

private def t_Table2_c28_84 : NatCert :=
  .branch 38 t_Table2_c28_80 t_Table2_c28_83

private theorem ok_Table2_c28_84 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xcd4801c310105106c0d1069a0 8 t_Table2_c28_84 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xcd4801c3100000008090069a0)
    (m2 := 0xcd080182100000008090068a0)
    (m3 := 0x8d080182100000008090068a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_80 ok_Table2_c28_83

private def t_Table2_c28_85 : NatCert :=
  (.leaf [0x0d4f020705022d370233320214301a0323251f03185e02])

private theorem ok_Table2_c28_85 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x40008000008d2028851020a0 7 t_Table2_c28_85 = true := by
  decide

private def t_Table2_c28_86 : NatCert :=
  (.leaf [0x0d074f034b05024c405e032d370223251f03181a02])

private theorem ok_Table2_c28_86 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4000980100802028850020a0 7 t_Table2_c28_86 = true := by
  decide

private def t_Table2_c28_87 : NatCert :=
  (.leaf [0x3733020d4f0703052d4b03225c0223251f03383e44030e1802])

private theorem ok_Table2_c28_87 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x100088104188202c810060a0 7 t_Table2_c28_87 = true := by
  decide

private def t_Table2_c28_88 : NatCert :=
  (.leaf [0x1a145c0e04382c3e220418404c5e0425074f034b05022d333703230d1f03, 0x5a44082604])

private theorem ok_Table2_c28_88 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x540098114188306c851061a0 8 t_Table2_c28_88 = true := by
  decide

private def t_Table2_c28_89 : NatCert :=
  .branch 48 t_Table2_c28_87 t_Table2_c28_88

private theorem ok_Table2_c28_89 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x540098114189306c851061a0 8 t_Table2_c28_89 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x540098104188202c851061a0)
    (m2 := 0x100088104188202c810060a0)
    (m3 := 0x100088104188202c810060a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_87 ok_Table2_c28_88

private def t_Table2_c28_90 : NatCert :=
  .branch 50 t_Table2_c28_86 t_Table2_c28_89

private theorem ok_Table2_c28_90 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x54009811418d306c851061a0 8 t_Table2_c28_90 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x5400980100802028851061a0)
    (m2 := 0x4000980100802028850020a0)
    (m3 := 0x4000980100802028850020a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_86 ok_Table2_c28_89

private def t_Table2_c28_91 : NatCert :=
  .branch 74 t_Table2_c28_85 t_Table2_c28_90

private theorem ok_Table2_c28_91 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x54009c11418d306c851061a0 8 t_Table2_c28_91 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x40008000008d306c851061a0)
    (m2 := 0x40008000008d2028851061a0)
    (m3 := 0x40008000008d2028851020a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_85 ok_Table2_c28_90

private def t_Table2_c28_92 : NatCert :=
  (.leaf [0x57012d4b030305330b034544022c30020d6502081802])

private theorem ok_Table2_c28_92 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20008008300009300001002928 7 t_Table2_c28_92 = true := by
  decide

private def t_Table2_c28_93 : NatCert :=
  (.leaf [0x5701052d030333450b03303202141a18035e62020d6502])

private theorem ok_Table2_c28_93 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2440800020000d200005102828 7 t_Table2_c28_93 = true := by
  decide

private def t_Table2_c28_94 : NatCert :=
  (.leaf [0x5701054b2d030433450b0318080e034c305e030d6502])

private theorem ok_Table2_c28_94 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20408018200009200001006928 7 t_Table2_c28_94 = true := by
  decide

private def t_Table2_c28_95 : NatCert :=
  (.leaf [0x1408180e041a384462044c5e2240045701054b2d030433450b030d6502, 0x322c305a04])

private theorem ok_Table2_c28_95 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2444801831010d300405106928 8 t_Table2_c28_95 = true := by
  decide

private def t_Table2_c28_96 : NatCert :=
  .branch 62 t_Table2_c28_94 t_Table2_c28_95

private theorem ok_Table2_c28_96 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2444801831410d300405106928 8 t_Table2_c28_96 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24448018200009200405106928)
    (m2 := 0x20408018200009200001006928)
    (m3 := 0x20408018200009200001006928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_94 ok_Table2_c28_95

private def t_Table2_c28_97 : NatCert :=
  .branch 74 t_Table2_c28_93 t_Table2_c28_96

private theorem ok_Table2_c28_97 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2444801c31410d300405106928 8 t_Table2_c28_97 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2440800020000d300405106928)
    (m2 := 0x2440800020000d200005106928)
    (m3 := 0x2440800020000d200005102828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_93 ok_Table2_c28_96

private def t_Table2_c28_98 : NatCert :=
  .branch 92 t_Table2_c28_92 t_Table2_c28_97

private theorem ok_Table2_c28_98 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2454801c31410d300405106928 8 t_Table2_c28_98 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2000800831410d300405106928)
    (m2 := 0x20008008300009300405106928)
    (m3 := 0x20008008300009300001002928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_92 ok_Table2_c28_97

private def t_Table2_c28_99 : NatCert :=
  (.leaf [0x23570205070b034b4f450315671f0362014c2240031a0e02])

private theorem ok_Table2_c28_99 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84008098210000000c842048a0 7 t_Table2_c28_99 = true := by
  decide

private def t_Table2_c28_100 : NatCert :=
  (.leaf [0x57054b230407594f030b450215671f03302c02264402081802])

private theorem ok_Table2_c28_100 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x800280883000011048812009a0 7 t_Table2_c28_100 = true := by
  decide

private def t_Table2_c28_101 : NatCert :=
  (.leaf [0x574b050307594f030b4502300115671f0314080e031a446203])

private theorem ok_Table2_c28_101 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x840280883000010000843049a0 7 t_Table2_c28_101 = true := by
  decide

private def t_Table2_c28_102 : NatCert :=
  (.leaf [0x082c4a0e044c40185e044b5705230407594f030b450215671f03, 0x14322630041a443e6204])

private theorem ok_Table2_c28_102 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8442809c3140051048853049a0 8 t_Table2_c28_102 = true := by
  decide

private def t_Table2_c28_103 : NatCert :=
  .branch 34 t_Table2_c28_101 t_Table2_c28_102

private theorem ok_Table2_c28_103 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8442809c314005104c853049a0 8 t_Table2_c28_103 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8442809c3140010000843049a0)
    (m2 := 0x844280883000010000843049a0)
    (m3 := 0x840280883000010000843049a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_101 ok_Table2_c28_102

private def t_Table2_c28_104 : NatCert :=
  .branch 92 t_Table2_c28_100 t_Table2_c28_103

private theorem ok_Table2_c28_104 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8452809c314005104c853049a0 8 t_Table2_c28_104 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x80028088314005104c853049a0)
    (m2 := 0x80028088300001104c853049a0)
    (m3 := 0x800280883000011048812009a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_100 ok_Table2_c28_103

private def t_Table2_c28_105 : NatCert :=
  .branch 90 t_Table2_c28_99 t_Table2_c28_104

private theorem ok_Table2_c28_105 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8456809c314005104c853049a0 8 t_Table2_c28_105 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84008098314005104c853049a0)
    (m2 := 0x84008098210000000c853049a0)
    (m3 := 0x84008098210000000c842048a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_99 ok_Table2_c28_104

private def t_Table2_c28_106 : NatCert :=
  (.leaf [0x05574b2d0445330b035a300208140e031a4462034f075f03])

private theorem ok_Table2_c28_106 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x48480883000092000041049a0 7 t_Table2_c28_106 = true := by
  decide

private def t_Table2_c28_107 : NatCert :=
  (.leaf [0x0b3345034f65535f0467034b2d040d0e0208145a30041a446203, 0x593b070357051b1504])

private theorem ok_Table2_c28_107 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa486888830080920000c3069a8 8 t_Table2_c28_107 = true := by
  decide

private def t_Table2_c28_108 : NatCert :=
  .branch 31 t_Table2_c28_106 t_Table2_c28_107

private theorem ok_Table2_c28_108 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa486888830080920008c3069a8 8 t_Table2_c28_108 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa48688883008092000041049a8)
    (m2 := 0xa48680883000092000041049a0)
    (m3 := 0x48480883000092000041049a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_106 ok_Table2_c28_107

private def t_Table2_c28_109 : NatCert :=
  (.leaf [0x330b45031f1503670457052d1b04653b5f59044c5e40035c623e3804, 0x0d4f53034b2302])

private theorem ok_Table2_c28_109 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4d28898214908200888202828 8 t_Table2_c28_109 = true := by
  decide

private def t_Table2_c28_110 : NatCert :=
  (.leaf [0x5965535f044b3b45032c2d02441a3e62045a263230044c405e1804, 0x0d2307035c380e4a04])

private theorem ok_Table2_c28_110 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d6081c314905304805006080 8 t_Table2_c28_110 = true := by
  decide

private def t_Table2_c28_111 : NatCert :=
  (.leaf [0x44623e032c5a30260438145c0e0440185e034c4a4b03323302536502])

private theorem ok_Table2_c28_111 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2454081c11410d104001104000 7 t_Table2_c28_111 = true := by
  decide

private def t_Table2_c28_112 : NatCert :=
  (.leaf [0x1432263004384a2c0e044c40185e044b4502572d330353651f03, 0x5c5a021a3e446204])

private theorem ok_Table2_c28_112 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2454881c31410d304085104000 8 t_Table2_c28_112 = true := by
  decide

private def t_Table2_c28_113 : NatCert :=
  .branch 27 t_Table2_c28_111 t_Table2_c28_112

private theorem ok_Table2_c28_113 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2454881c31410d30408d104000 8 t_Table2_c28_113 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2454881c31410d104001104000)
    (m2 := 0x2454881c11410d104001104000)
    (m3 := 0x2454081c11410d104001104000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_111 ok_Table2_c28_112

private def t_Table2_c28_114 : NatCert :=
  (.leaf [0x3e1a4462044b57052d0426143230044f5f024c405e180433450b03, 0x5a5c02382c0e4a04])

private theorem ok_Table2_c28_114 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4d4809c31410d304005104820 8 t_Table2_c28_114 = true := by
  decide

private def t_Table2_c28_115 : NatCert :=
  (.leaf [0x5705332304653b5f5904450b1b032d4b0367042c30022644021801, 0x4f0d5303])

private theorem ok_Table2_c28_115 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0828888300809304809002828 8 t_Table2_c28_115 = true := by
  decide

private def t_Table2_c28_116 : NatCert :=
  (.leaf [0x4f451b0305530b034b2d036704653b5f030d0e021a6238034c4002, 0x57332303])

private theorem ok_Table2_c28_116 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa480889821090820080c006828 8 t_Table2_c28_116 = true := by
  decide

private def t_Table2_c28_117 : NatCert :=
  (.leaf [
    0x0d4f53031a3e4462044c405e1804450b1b03655f593b042d4b036704,
    0x382c0e4a0414263230045705332304])

private theorem ok_Table2_c28_117 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4c2889c31490d30480d106828 9 t_Table2_c28_117 = true := by
  decide

private def t_Table2_c28_118 : NatCert :=
  .branch 90 t_Table2_c28_116 t_Table2_c28_117

private theorem ok_Table2_c28_118 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4c6889c31490d30480d106828 9 t_Table2_c28_118 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa480889831490d30480d106828)
    (m2 := 0xa480889821090820080d106828)
    (m3 := 0xa480889821090820080c006828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_116 ok_Table2_c28_117

private def t_Table2_c28_119 : NatCert :=
  .branch 92 t_Table2_c28_115 t_Table2_c28_118

private theorem ok_Table2_c28_119 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4d6889c31490d30480d106828 9 t_Table2_c28_119 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa082888831490d30480d106828)
    (m2 := 0xa082888830080930480d106828)
    (m3 := 0xa0828888300809304809002828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_115 ok_Table2_c28_118

private def t_Table2_c28_120 : NatCert :=
  .branch 31 t_Table2_c28_114 t_Table2_c28_119

private theorem ok_Table2_c28_120 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4d6889c31490d30488d106828 9 t_Table2_c28_120 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4d6889c31490d304005104828)
    (m2 := 0xa4d6809c31410d304005104820)
    (m3 := 0x4d4809c31410d304005104820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_114 ok_Table2_c28_119

private def t_Table2_c28_121 : NatCert :=
  .branch 7 t_Table2_c28_113 t_Table2_c28_120

private theorem ok_Table2_c28_121 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4d6889c31490d30488d1068a8 9 t_Table2_c28_121 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4d6889c31490d30488d104000)
    (m2 := 0xa4d6889c31410d30408d104000)
    (m3 := 0xa454881c31410d30408d104000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_113 ok_Table2_c28_120

private def t_Table2_c28_122 : NatCert :=
  .branch 21 t_Table2_c28_110 t_Table2_c28_121

private theorem ok_Table2_c28_122 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4d6889c31490d30488d3068a8 9 t_Table2_c28_122 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4d6889c31490d304805006080)
    (m2 := 0xa4d6889c314905304805006080)
    (m3 := 0x24d6081c314905304805006080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_110 ok_Table2_c28_121

private def t_Table2_c28_123 : NatCert :=
  .branch 8 t_Table2_c28_109 t_Table2_c28_122

private theorem ok_Table2_c28_123 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4d6889c31490d30488d3069a8 9 t_Table2_c28_123 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4d6889c31490d304888202828)
    (m2 := 0xa4d6889c314908200888202828)
    (m3 := 0xa4d28898214908200888202828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_109 ok_Table2_c28_122

private def t_Table2_c28_124 : NatCert :=
  .branch 34 t_Table2_c28_108 t_Table2_c28_123

private theorem ok_Table2_c28_124 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4d6889c31490d304c8d3069a8 9 t_Table2_c28_124 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4d6889c31490920008c3069a8)
    (m2 := 0xa4d6888830080920008c3069a8)
    (m3 := 0xa486888830080920008c3069a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_108 ok_Table2_c28_123

private def t_Table2_c28_125 : NatCert :=
  .branch 55 t_Table2_c28_105 t_Table2_c28_124

private theorem ok_Table2_c28_125 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4d6889c31498d304c8d3069a8 9 t_Table2_c28_125 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4d6889c314005104c8d3069a8)
    (m2 := 0x8456809c314005104c853049a0)
    (m3 := 0x8456809c314005104c853049a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_105 ok_Table2_c28_124

private def t_Table2_c28_126 : NatCert :=
  .branch 37 t_Table2_c28_98 t_Table2_c28_125

private theorem ok_Table2_c28_126 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4d6889c31498d306c8d3069a8 9 t_Table2_c28_126 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4d6889c31490d3004051069a8)
    (m2 := 0xa4d4801c31410d300405106928)
    (m3 := 0x2454801c31410d300405106928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_98 ok_Table2_c28_125

private def t_Table2_c28_127 : NatCert :=
  .branch 99 t_Table2_c28_91 t_Table2_c28_126

private theorem ok_Table2_c28_127 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xacd6889c31498d306c8d3069a8 9 t_Table2_c28_127 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x54009c31498d306c8d3069a8)
    (m2 := 0x54009c11418d306c8d3069a8)
    (m3 := 0x54009c11418d306c851061a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_91 ok_Table2_c28_126

private def t_Table2_c28_128 : NatCert :=
  .branch 61 t_Table2_c28_84 t_Table2_c28_127

private theorem ok_Table2_c28_128 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xacd6889c31698d306c8d3069a8 9 t_Table2_c28_128 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xacd6881c310105106c8d3069a8)
    (m2 := 0xcd4801c310105106c0d1069a8)
    (m3 := 0xcd4801c310105106c0d1069a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_84 ok_Table2_c28_127

private def t_Table2_c28_129 : NatCert :=
  .branch 41 t_Table2_c28_79 t_Table2_c28_128

private theorem ok_Table2_c28_129 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xacd6889c31698d326c8d3069a8 9 t_Table2_c28_129 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xacd6889c31618510440d3069a8)
    (m2 := 0xacd6009c11618510440d304188)
    (m3 := 0x84d6009c11618510440d304188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_79 ok_Table2_c28_128

private def t_Table2_c28_130 : NatCert :=
  .branch 54 t_Table2_c28_70 t_Table2_c28_129

private theorem ok_Table2_c28_130 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xacd6889c3169cd326c8d3069a8 9 t_Table2_c28_130 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xacd6889c306808222c8d3069a8)
    (m2 := 0xac92888c306808222c883028a8)
    (m3 := 0xac92888c306808222c883028a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_70 ok_Table2_c28_129

private def t_Table2_c28_131 : NatCert :=
  .branch 32 t_Table2_c28_59 t_Table2_c28_130

private theorem ok_Table2_c28_131 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xacd6889c3169cd326d8d3069a8 9 t_Table2_c28_131 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xacd6889c3169c82228092029a8)
    (m2 := 0xacd688982129882228092029a8)
    (m3 := 0xa8c288982129882228092029a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_59 ok_Table2_c28_130

private def t_Table2_c28_132 : NatCert :=
  .branch 80 t_Table2_c28_46 t_Table2_c28_131

private theorem ok_Table2_c28_132 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xacd6899c3169cd326d8d3069a8 9 t_Table2_c28_132 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa8c288082029cd326d8d3069a8)
    (m2 := 0xa8c288082029c922298d3069a8)
    (m3 := 0xa8c288082029c922298d2028a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_46 ok_Table2_c28_131

private def t_Table2_c28_133 : NatCert :=
  .branch 71 t_Table2_c28_33 t_Table2_c28_132

private theorem ok_Table2_c28_133 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xacd6899cb169cd326d8d3069a8 9 t_Table2_c28_133 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xacd4019411414d326d8d3069a8)
    (m2 := 0x84d4019411414d30650d3069a8)
    (m3 := 0x84d4019411414d30650d304188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_33 ok_Table2_c28_132

private def t_Table2_c28_134 : NatCert :=
  .branch 19 t_Table2_c28_20 t_Table2_c28_133

private theorem ok_Table2_c28_134 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xacd6899cb169cd326d8d3869a8 9 t_Table2_c28_134 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xacd6899cb169cd32450d004920)
    (m2 := 0xacd6899c31414d30450d004920)
    (m3 := 0x8cd4891c31414d30450d004920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c28_20 ok_Table2_c28_133

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_28`. -/
theorem Table2_104_chunk_28 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xacd6899cb169cd326d8d3869a8 9 c = true :=
  ⟨t_Table2_c28_134, ok_Table2_c28_134⟩

end ForbiddenDifferences
