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
# Branch-and-Bound Certificates for Table2 (Part 11)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c32_0 : NatCert :=
  (.leaf [
    0x094f1513040f210305046b75651d047f81800356381a2c04224c405e04,
    0x732d1b5704615b3d2704676d434904])

private theorem ok_Table2_c32_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3802828a248c09209210030862c288228 9 t_Table2_c32_0 = true := by
  decide

private def t_Table2_c32_1 : NatCert :=
  (.leaf [0x307602722068031a8038031d656b0361732d037c5e1803])

private theorem ok_Table2_c32_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1104c0922400000000101200125000000 8 t_Table2_c32_1 = true := by
  decide

private def t_Table2_c32_2 : NatCert :=
  (.leaf [0x307602722068037c5e180381016b6513031a803803796d02])

private theorem ok_Table2_c32_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x312442920400000000101000105080000 8 t_Table2_c32_2 = true := by
  decide

private def t_Table2_c32_3 : NatCert :=
  (.leaf [0x307602722068036b1d8165045b276d031a8038037c5e1803])

private theorem ok_Table2_c32_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x310442920480000000101008125000000 8 t_Table2_c32_3 = true := by
  decide

private def t_Table2_c32_4 : NatCert :=
  (.leaf [0x307602206802811d027273027c5e18031a8038037505021b4302])

private theorem ok_Table2_c32_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3106c010040000008010100012d000020 8 t_Table2_c32_4 = true := by
  decide

private def t_Table2_c32_5 : NatCert :=
  (.leaf [0x676b6503757902763002722068033d1303038038027c5e1803])

private theorem ok_Table2_c32_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1126409a0400000002101000101080008 8 t_Table2_c32_5 = true := by
  decide

private def t_Table2_c32_6 : NatCert :=
  (.leaf [0x763002722068037c5e18030501811d021a80380321034903757902])

private theorem ok_Table2_c32_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x312640100400002000101000325000028 8 t_Table2_c32_6 = true := by
  decide

private def t_Table2_c32_7 : NatCert :=
  (.leaf [
    0x6b65811d04676d4943047509570504206802723076037c5e1803801a3803,
    0x3d21032704737f791304])

private theorem ok_Table2_c32_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926c29a0408002082101008325080228 9 t_Table2_c32_7 = true := by
  decide

private def t_Table2_c32_8 : NatCert :=
  .branch 97 t_Table2_c32_6 t_Table2_c32_7

private theorem ok_Table2_c32_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926c29a2408002082101008325080228 9 t_Table2_c32_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x392640100400002082101008325080228)
    (m2 := 0x312640100400002000101008325080228)
    (m3 := 0x312640100400002000101000325000028) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_6 ok_Table2_c32_7

private def t_Table2_c32_9 : NatCert :=
  .branch 27 t_Table2_c32_5 t_Table2_c32_8

private theorem ok_Table2_c32_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926c29a240800208210100832d080228 9 t_Table2_c32_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3926c29a2408002082101000101080028)
    (m2 := 0x3926c29a2408000002101000101080008)
    (m3 := 0x3926409a0400000002101000101080008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_5 ok_Table2_c32_8

private def t_Table2_c32_10 : NatCert :=
  .branch 91 t_Table2_c32_4 t_Table2_c32_9

private theorem ok_Table2_c32_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926c29a248800208210100832d080228 9 t_Table2_c32_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3926c010040000008210100832d080228)
    (m2 := 0x3106c010040000008010100032d080228)
    (m3 := 0x3106c010040000008010100012d000020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_4 ok_Table2_c32_9

private def t_Table2_c32_11 : NatCert :=
  .branch 15 t_Table2_c32_3 t_Table2_c32_10

private theorem ok_Table2_c32_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926c29a248800208210100832d088228 9 t_Table2_c32_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3926c29a2488002082101008125000000)
    (m2 := 0x3926c29a2488002000101008125000000)
    (m3 := 0x3926c2920480000000101008125000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_3 ok_Table2_c32_10

private def t_Table2_c32_12 : NatCert :=
  .branch 45 t_Table2_c32_2 t_Table2_c32_11

private theorem ok_Table2_c32_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926c29a248800208210120832d088228 9 t_Table2_c32_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3926c29a2488002080101000105088228)
    (m2 := 0x3926c29a0400000000101000105080000)
    (m3 := 0x312442920400000000101000105080000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_2 ok_Table2_c32_11

private def t_Table2_c32_13 : NatCert :=
  .branch 21 t_Table2_c32_1 t_Table2_c32_12

private theorem ok_Table2_c32_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926c29a248800208210120832d288228 9 t_Table2_c32_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3926c29a2488002082101200125000000)
    (m2 := 0x3926c29a2488000000101200125000000)
    (m3 := 0x3926c0922400000000101200125000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_1 ok_Table2_c32_12

private def t_Table2_c32_14 : NatCert :=
  (.leaf [0x3e014443021a2030030f05021b811d0354187c03])

private theorem ok_Table2_c32_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x21000000000100018400100012d008020 8 t_Table2_c32_14 = true := by
  decide

private def t_Table2_c32_15 : NatCert :=
  (.leaf [0x44011a3002205a3e5c04616b65031d2d0254187c03])

private theorem ok_Table2_c32_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10000822141000104001200125000000 8 t_Table2_c32_15 = true := by
  decide

private def t_Table2_c32_16 : NatCert :=
  (.leaf [0x44011a30021d8102205a5c036d011b57050354187c03])

private theorem ok_Table2_c32_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x21000200014900010000100012d000020 8 t_Table2_c32_16 = true := by
  decide

private def t_Table2_c32_17 : NatCert :=
  (.leaf [0x44016b65023e5c025a20300367030213790254187c03])

private theorem ok_Table2_c32_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x120008a0141000104001000101080008 8 t_Table2_c32_17 = true := by
  decide

private def t_Table2_c32_18 : NatCert :=
  (.leaf [
    0x0f7f1361042d095705046b651d81044344021a3e5c03205a300354187c03,
    0x7921274f046d67034904])

private theorem ok_Table2_c32_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2920028a2149082184001208325088228 9 t_Table2_c32_18 = true := by
  decide

private def t_Table2_c32_19 : NatCert :=
  .branch 27 t_Table2_c32_17 t_Table2_c32_18

private theorem ok_Table2_c32_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2920028a214908218400120832d088228 9 t_Table2_c32_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2920028a2149082184001000101080028)
    (m2 := 0x2920028a2149000104001000101080008)
    (m3 := 0x2920008a0141000104001000101080008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_17 ok_Table2_c32_18

private def t_Table2_c32_20 : NatCert :=
  .branch 61 t_Table2_c32_16 t_Table2_c32_19

private theorem ok_Table2_c32_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2920028a214908218600120832d088228 9 t_Table2_c32_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2920028a214900010000100832d088228)
    (m2 := 0x29200200014900010000100012d000028)
    (m3 := 0x21000200014900010000100012d000020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_16 ok_Table2_c32_19

private def t_Table2_c32_21 : NatCert :=
  .branch 21 t_Table2_c32_15 t_Table2_c32_20

private theorem ok_Table2_c32_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2920028a214908218600120832d288228 9 t_Table2_c32_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2920028a2149082186001200125000000)
    (m2 := 0x2920028a2149080104001200125000000)
    (m3 := 0x292000822141000104001200125000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_15 ok_Table2_c32_20

private def t_Table2_c32_22 : NatCert :=
  .branch 91 t_Table2_c32_14 t_Table2_c32_21

private theorem ok_Table2_c32_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2920028a21c908218600120832d288228 9 t_Table2_c32_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x29200000000100018600120832d288228)
    (m2 := 0x21000000000100018400100032d288228)
    (m3 := 0x21000000000100018400100012d008020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_14 ok_Table2_c32_21

private def t_Table2_c32_23 : NatCert :=
  (.leaf [0x225e184004616b65037a4c8003325a26031d2d02])

private theorem ok_Table2_c32_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x104000822440010010004204421000000 8 t_Table2_c32_23 = true := by
  decide

private def t_Table2_c32_24 : NatCert :=
  (.leaf [0x7a01185e4c40042221021d6b0232145a26046567490380817f03])

private theorem ok_Table2_c32_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3840008a0440012010004004621100000 8 t_Table2_c32_24 = true := by
  decide

private def t_Table2_c32_25 : NatCert :=
  (.leaf [
    0x4f3d6549042d210305045775811d047a4c800314325a2604225e184004,
    0x5b676d6b04431b2761040f7f137904])

private theorem ok_Table2_c32_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3862028a24c809209200420c629188028 9 t_Table2_c32_25 = true := by
  decide

private def t_Table2_c32_26 : NatCert :=
  .branch 9 t_Table2_c32_24 t_Table2_c32_25

private theorem ok_Table2_c32_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3862028a24c809209200420c629188228 9 t_Table2_c32_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3862028a24c809209200420c621100000)
    (m2 := 0x3862028a24c8092090004004621100000)
    (m3 := 0x3862028a0440012010004004621100000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_24 ok_Table2_c32_25

private def t_Table2_c32_27 : NatCert :=
  .branch 21 t_Table2_c32_23 t_Table2_c32_26

private theorem ok_Table2_c32_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3862028a24c809209200420c629388228 9 t_Table2_c32_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3862028a24c8092092004204421000000)
    (m2 := 0x3862028a24c8090010004204421000000)
    (m3 := 0x386200822440010010004204421000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_23 ok_Table2_c32_26

private def t_Table2_c32_28 : NatCert :=
  (.leaf [0x6b651d036e2602612d73033076025e7c1803203e02])

private theorem ok_Table2_c32_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10484822400000004001204121000000 8 t_Table2_c32_28 = true := by
  decide

private def t_Table2_c32_29 : NatCert :=
  (.leaf [0x05011d81027573026e26023076025e7c18031b0f4303203e02])

private theorem ok_Table2_c32_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x210684000400000084001004129008020 8 t_Table2_c32_29 = true := by
  decide

private def t_Table2_c32_30 : NatCert :=
  (.leaf [0x736d021b1d81036e2026033076027505025e7c1803])

private theorem ok_Table2_c32_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x210686000400000000001004129000020 8 t_Table2_c32_30 = true := by
  decide

private def t_Table2_c32_31 : NatCert :=
  (.leaf [0x6d014f1379036e26026b6581033076025e7c1803203e02])

private theorem ok_Table2_c32_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x212406820400080004001004101080000 8 t_Table2_c32_31 = true := by
  decide

private def t_Table2_c32_32 : NatCert :=
  (.leaf [0x756b65031379026e26023076026703025e7c1803203e02])

private theorem ok_Table2_c32_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x126048a0400000004001004101080008 8 t_Table2_c32_32 = true := by
  decide

private def t_Table2_c32_33 : NatCert :=
  (.leaf [0x1d8102266e022743026b6505033076025e7c1803203e02])

private theorem ok_Table2_c32_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x21040482040000008400100c121000020 8 t_Table2_c32_33 = true := by
  decide

private def t_Table2_c32_34 : NatCert :=
  (.leaf [0x6d674349040f210305046b651d81046e26023076025e7c1803203e02, 0x27797f75040913614f04])

private theorem ok_Table2_c32_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926068a240008208400100c321088228 9 t_Table2_c32_34 = true := by
  decide

private def t_Table2_c32_35 : NatCert :=
  .branch 115 t_Table2_c32_33 t_Table2_c32_34

private theorem ok_Table2_c32_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926868a240008208400100c321088228 9 t_Table2_c32_35 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x21040482040008208400100c321088228)
    (m2 := 0x21040482040000008400100c321088228)
    (m3 := 0x21040482040000008400100c121088228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_33 ok_Table2_c32_34

private def t_Table2_c32_36 : NatCert :=
  .branch 27 t_Table2_c32_32 t_Table2_c32_35

private theorem ok_Table2_c32_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926868a240008208400100c329088228 9 t_Table2_c32_36 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2926868a2400082084001004101080028)
    (m2 := 0x2926868a2400000004001004101080008)
    (m3 := 0x2926048a0400000004001004101080008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_32 ok_Table2_c32_35

private def t_Table2_c32_37 : NatCert :=
  .branch 45 t_Table2_c32_31 t_Table2_c32_36

private theorem ok_Table2_c32_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926868a240008208400120c329088228 9 t_Table2_c32_37 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2926868a2400082084001004101088228)
    (m2 := 0x2926868a0400080004001004101080000)
    (m3 := 0x212406820400080004001004101080000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_31 ok_Table2_c32_36

private def t_Table2_c32_38 : NatCert :=
  .branch 61 t_Table2_c32_30 t_Table2_c32_37

private theorem ok_Table2_c32_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926868a240008208600120c329088228 9 t_Table2_c32_38 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2926868a240000000000100c329088228)
    (m2 := 0x292686000400000000001004129000028)
    (m3 := 0x210686000400000000001004129000020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_30 ok_Table2_c32_37

private def t_Table2_c32_39 : NatCert :=
  .branch 91 t_Table2_c32_29 t_Table2_c32_38

private theorem ok_Table2_c32_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926868a248008208600120c329088228 9 t_Table2_c32_39 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x29268400040000008600120c329088228)
    (m2 := 0x210684000400000084001004329088228)
    (m3 := 0x210684000400000084001004129008020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_29 ok_Table2_c32_38

private def t_Table2_c32_40 : NatCert :=
  .branch 21 t_Table2_c32_28 t_Table2_c32_39

private theorem ok_Table2_c32_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926868a248008208600120c329288228 9 t_Table2_c32_40 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2926868a2480082086001204121000000)
    (m2 := 0x2926868a2480080004001204121000000)
    (m3 := 0x292684822400000004001204121000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_28 ok_Table2_c32_39

private def t_Table2_c32_41 : NatCert :=
  (.leaf [
    0x44263862045e404c30041a080e18047a807c76046b651d03612d7303,
    0x5c686e03202c3222043e4a5a5404])

private theorem ok_Table2_c32_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114484926541014114105304525004100 9 t_Table2_c32_41 = true := by
  decide

private def t_Table2_c32_42 : NatCert :=
  (.leaf [
    0x4a2c3854045e40304c045a140818047a807c76045b4f276d046b65811d04,
    0x5c3e1a03202632220468446e6204])

private theorem ok_Table2_c32_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3144069245c109411410510c525100100 9 t_Table2_c32_42 = true := by
  decide

private def t_Table2_c32_43 : NatCert :=
  (.leaf [0x0501656b130367734903180154302c035781027c7602084402])

private theorem ok_Table2_c32_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2104808a0009002100001100001080120 8 t_Table2_c32_43 = true := by
  decide

private def t_Table2_c32_44 : NatCert :=
  (.leaf [0x5e404c036b0502656749037313027c76025781021808027a3802])

private theorem ok_Table2_c32_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2144808a0408012010100000001080120 8 t_Table2_c32_44 = true := by
  decide

private def t_Table2_c32_45 : NatCert :=
  (.leaf [0x67014a49020830025a541803656b0503731302578102446202])

private theorem ok_Table2_c32_45 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2000808a4049006100001000001080120 8 t_Table2_c32_45 = true := by
  decide

private def t_Table2_c32_46 : NatCert :=
  (.leaf [0x18015e4c30037c7602080e6e031301656b050367734903578102])

private theorem ok_Table2_c32_46 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2104848a0408012000001000001084120 8 t_Table2_c32_46 = true := by
  decide

private def t_Table2_c32_47 : NatCert :=
  (.leaf [0x13011a6202185e026b65810314303203807c7603677302570502])

private theorem ok_Table2_c32_47 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3104808a4408000000005000005180020 8 t_Table2_c32_47 = true := by
  decide

private def t_Table2_c32_48 : NatCert :=
  (.leaf [0x4c22028101656b1303677349035e407c03765a026e3202570502])

private theorem ok_Table2_c32_48 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2104848a0448012010004000400080020 8 t_Table2_c32_48 = true := by
  decide

private def t_Table2_c32_49 : NatCert :=
  (.leaf [0x38440232080e2c04141302656b810357050267734903807602])

private theorem ok_Table2_c32_49 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3004808a0008002100104100000184120 8 t_Table2_c32_49 = true := by
  decide

private def t_Table2_c32_50 : NatCert :=
  (.leaf [0x2c54380e04184c402204807c7603141302656b810373674903570502, 0x3208305a04686e446204])

private theorem ok_Table2_c32_50 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3104849a4049012110105100401184120 9 t_Table2_c32_50 = true := by
  decide

private def t_Table2_c32_51 : NatCert :=
  .branch 94 t_Table2_c32_49 t_Table2_c32_50

private theorem ok_Table2_c32_51 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3104849a4449012110105100401184120 9 t_Table2_c32_51 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3104808a0008002110105100401184120)
    (m2 := 0x3004808a0008002100104100401184120)
    (m3 := 0x3004808a0008002100104100000184120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_49 ok_Table2_c32_50

private def t_Table2_c32_52 : NatCert :=
  .branch 26 t_Table2_c32_48 t_Table2_c32_51

private theorem ok_Table2_c32_52 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3104849a4449012110105100405184120 9 t_Table2_c32_52 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3104849a4449012110105000400080020)
    (m2 := 0x3104849a4449012010004000400080020)
    (m3 := 0x3104848a0448012010004000400080020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_48 ok_Table2_c32_51

private def t_Table2_c32_53 : NatCert :=
  .branch 74 t_Table2_c32_47 t_Table2_c32_52

private theorem ok_Table2_c32_53 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3104849a4449016110105100405184120 9 t_Table2_c32_53 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3104849a4408000000005100405184120)
    (m2 := 0x3104808a4408000000005000005184120)
    (m3 := 0x3104808a4408000000005000005180020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_47 ok_Table2_c32_52

private def t_Table2_c32_54 : NatCert :=
  .branch 62 t_Table2_c32_46 t_Table2_c32_53

private theorem ok_Table2_c32_54 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3104849a4449016114105100405184120 9 t_Table2_c32_54 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3104849a4449012000001000405184120)
    (m2 := 0x3104848a0408012000001000001084120)
    (m3 := 0x2104848a0408012000001000001084120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_46 ok_Table2_c32_53

private def t_Table2_c32_55 : NatCert :=
  .branch 122 t_Table2_c32_45 t_Table2_c32_54

private theorem ok_Table2_c32_55 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3144849a4449016114105100405184120 9 t_Table2_c32_55 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2000808a4449016114105100405184120)
    (m2 := 0x2000808a4049006114105100405184120)
    (m3 := 0x2000808a4049006100001000005184120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_45 ok_Table2_c32_54

private def t_Table2_c32_56 : NatCert :=
  .branch 32 t_Table2_c32_44 t_Table2_c32_55

private theorem ok_Table2_c32_56 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3144849a4449016114105100505184120 9 t_Table2_c32_56 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3144849a4449016114100000001080120)
    (m2 := 0x3144849a4448012010100000001080120)
    (m3 := 0x3144808a0408012010100000001080120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_44 ok_Table2_c32_55

private def t_Table2_c32_57 : NatCert :=
  .branch 92 t_Table2_c32_43 t_Table2_c32_56

private theorem ok_Table2_c32_57 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3144849a4549016114105100505184120 9 t_Table2_c32_57 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3144808a0009002114105100505184120)
    (m2 := 0x2104808a0009002100001100505184120)
    (m3 := 0x2104808a0009002100001100001080120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_43 ok_Table2_c32_56

private def t_Table2_c32_58 : NatCert :=
  (.leaf [0x7c5e4018046b1d024c760265674903817f027a3802])

private theorem ok_Table2_c32_58 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2944008a0400012010100000021000000 8 t_Table2_c32_58 = true := by
  decide

private def t_Table2_c32_59 : NatCert :=
  (.leaf [0x7c5e40034c7602811d0273017505021b43027a3802180802])

private theorem ok_Table2_c32_59 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x214680000400010090100000029000120 8 t_Table2_c32_59 = true := by
  decide

private def t_Table2_c32_60 : NatCert :=
  (.leaf [0x7c5e40034c76027901811d027505020349021808027a3802])

private theorem ok_Table2_c32_60 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x216600000400012010100000021000128 8 t_Table2_c32_60 = true := by
  decide

private def t_Table2_c32_61 : NatCert :=
  (.leaf [0x3d7f1379046b65811d04736d0367047c5e40034c76021808027a3802, 0x2d057557044f1b434904])

private theorem ok_Table2_c32_61 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2966828a0408092092100200029080128 9 t_Table2_c32_61 = true := by
  decide

private def t_Table2_c32_62 : NatCert :=
  .branch 97 t_Table2_c32_60 t_Table2_c32_61

private theorem ok_Table2_c32_62 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2966828a2408092092100200029080128 9 t_Table2_c32_62 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x296600000400012092100200029080128)
    (m2 := 0x216600000400012010100000029080128)
    (m3 := 0x216600000400012010100000021000128) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_60 ok_Table2_c32_61

private def t_Table2_c32_63 : NatCert :=
  .branch 91 t_Table2_c32_59 t_Table2_c32_62

private theorem ok_Table2_c32_63 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2966828a2488092092100200029080128 9 t_Table2_c32_63 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x296680000400010092100200029080128)
    (m2 := 0x214680000400010090100000029080128)
    (m3 := 0x214680000400010090100000029000120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_59 ok_Table2_c32_62

private def t_Table2_c32_64 : NatCert :=
  .branch 9 t_Table2_c32_58 t_Table2_c32_63

private theorem ok_Table2_c32_64 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2966828a2488092092100200029080328 9 t_Table2_c32_64 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2966828a2488092092100200021000000)
    (m2 := 0x2966828a2488092090100000021000000)
    (m3 := 0x2966828a0400012010100000021000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_58 ok_Table2_c32_63

private def t_Table2_c32_65 : NatCert :=
  (.leaf [0x130130014f6d7903542644030818026b6581037c7602])

private theorem ok_Table2_c32_65 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x212402820001080100001004001080100 8 t_Table2_c32_65 = true := by
  decide

private def t_Table2_c32_66 : NatCert :=
  (.leaf [0x656b1d03672149032c01264402307602547c1803817f02])

private theorem ok_Table2_c32_66 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2904008a0001002100001104221000000 8 t_Table2_c32_66 = true := by
  decide

private def t_Table2_c32_67 : NatCert :=
  (.leaf [0x3d6749650473137f79041b57811d042103050343440254262c03081802, 0x614f6d6b04])

private theorem ok_Table2_c32_67 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2820828a2009082182000104229080128 8 t_Table2_c32_67 = true := by
  decide

private def t_Table2_c32_68 : NatCert :=
  (.leaf [0x73672179043d1303036b65811d0457750503302c020826440354187c03, 0x611b7f034f6d494304])

private theorem ok_Table2_c32_68 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2922828a2009082182001104229080128 9 t_Table2_c32_68 = true := by
  decide

private def t_Table2_c32_69 : NatCert :=
  .branch 118 t_Table2_c32_67 t_Table2_c32_68

private theorem ok_Table2_c32_69 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926828a2009082182001104229080128 9 t_Table2_c32_69 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2820828a2009082182001104229080128)
    (m2 := 0x2820828a2009082182001104229080128)
    (m3 := 0x2820828a2009082182000104229080128) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_67 ok_Table2_c32_68

private def t_Table2_c32_70 : NatCert :=
  .branch 9 t_Table2_c32_66 t_Table2_c32_69

private theorem ok_Table2_c32_70 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926828a2009082182001104229080328 9 t_Table2_c32_70 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2926828a2009082182001104221000000)
    (m2 := 0x2926828a2009082180001104221000000)
    (m3 := 0x2926828a0001002100001104221000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_66 ok_Table2_c32_69

private def t_Table2_c32_71 : NatCert :=
  .branch 45 t_Table2_c32_65 t_Table2_c32_70

private theorem ok_Table2_c32_71 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926828a2009082182001304229080328 9 t_Table2_c32_71 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2926828a2009082180001004001080328)
    (m2 := 0x2926828a0001080100001004001080100)
    (m3 := 0x212402820001080100001004001080100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_65 ok_Table2_c32_70

private def t_Table2_c32_72 : NatCert :=
  (.leaf [
    0x5e54305a044f1379030814180e042668621a046b658103807a767c04,
    0x6e6d023e323844044a4c402204])

private theorem ok_Table2_c32_72 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x316406924441094114105004405184100 9 t_Table2_c32_72 = true := by
  decide

private def t_Table2_c32_73 : NatCert :=
  (.leaf [0x4a01811d0208300273011b430275050244266203541802])

private theorem ok_Table2_c32_73 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x200280004001004180001004029000120 8 t_Table2_c32_73 = true := by
  decide

private def t_Table2_c32_74 : NatCert :=
  (.leaf [0x7361137f041b57811d046b65750504494a02083002264462035a541803, 0x096d434f043d21036704])

private theorem ok_Table2_c32_74 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2802828a6049086182001004229080328 9 t_Table2_c32_74 = true := by
  decide

private def t_Table2_c32_75 : NatCert :=
  .branch 91 t_Table2_c32_73 t_Table2_c32_74

private theorem ok_Table2_c32_75 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2802828a60c9086182001004229080328 9 t_Table2_c32_75 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x280280004001004182001004229080328)
    (m2 := 0x200280004001004180001004229080328)
    (m3 := 0x200280004001004180001004029000120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_73 ok_Table2_c32_74

private def t_Table2_c32_76 : NatCert :=
  (.leaf [0x2c6e320e04381a6214042240185e0421674903656b1d03817f02, 0x2668024a3e445404])

private theorem ok_Table2_c32_76 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2800049a4401006114104104625104000 8 t_Table2_c32_76 = true := by
  decide

private def t_Table2_c32_77 : NatCert :=
  (.leaf [
    0x40304c03381a140e04545e187c0421674903656b1d0380817f03,
    0x264a22033e2c325a0468446e6204])

private theorem ok_Table2_c32_77 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3900049a4441016114105104625104000 9 t_Table2_c32_77 = true := by
  decide

private def t_Table2_c32_78 : NatCert :=
  .branch 118 t_Table2_c32_76 t_Table2_c32_77

private theorem ok_Table2_c32_78 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3904049a4441016114105104625104000 9 t_Table2_c32_78 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2800049a4441016114105104625104000)
    (m2 := 0x2800049a4401006114105104625104000)
    (m3 := 0x2800049a4401006114104104625104000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_76 ok_Table2_c32_77

private def t_Table2_c32_79 : NatCert :=
  (.leaf [0x5e0140224c4a04767c02811d026e320273017505024301])

private theorem ok_Table2_c32_79 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x210684000400014090004000420000020 8 t_Table2_c32_79 = true := by
  decide

private def t_Table2_c32_80 : NatCert :=
  (.leaf [0x737f1379043d4f6143046b65811d0457750503224c026d6e02407c02, 0x6721490304])

private theorem ok_Table2_c32_80 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2922868a2008092092000000620080028 8 t_Table2_c32_80 = true := by
  decide

private def t_Table2_c32_81 : NatCert :=
  (.leaf [0x6d617f43047557811d0421030503494a0222405e4c04767c026e3202, 0x3d676b6504734f137904])

private theorem ok_Table2_c32_81 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926868a2408096092004000620080028 9 t_Table2_c32_81 = true := by
  decide

private def t_Table2_c32_82 : NatCert :=
  .branch 90 t_Table2_c32_80 t_Table2_c32_81

private theorem ok_Table2_c32_82 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926868a2448096092004000620080028 9 t_Table2_c32_82 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2926868a2008092092004000620080028)
    (m2 := 0x2922868a2008092092000000620080028)
    (m3 := 0x2922868a2008092092000000620080028) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_80 ok_Table2_c32_81

private def t_Table2_c32_83 : NatCert :=
  .branch 91 t_Table2_c32_79 t_Table2_c32_82

private theorem ok_Table2_c32_83 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926868a24c8096092004000620080028 9 t_Table2_c32_83 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x292684000400014092004000620080028)
    (m2 := 0x210684000400014090004000620080028)
    (m3 := 0x210684000400014090004000420000020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_79 ok_Table2_c32_82

private def t_Table2_c32_84 : NatCert :=
  (.leaf [0x73137f7904811d023d4f494304145a0230764c033e22380318547c03, 0x5b676103])

private theorem ok_Table2_c32_84 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2924800820c1092086101000421180000 8 t_Table2_c32_84 = true := by
  decide

private def t_Table2_c32_85 : NatCert :=
  (.leaf [
    0x67732103047581571d044f491b4304145a0230764c033e22380318547c03,
    0x5b616b65043d137f7904])

private theorem ok_Table2_c32_85 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926808a20c9092086101000629180008 9 t_Table2_c32_85 = true := by
  decide

private def t_Table2_c32_86 : NatCert :=
  .branch 5 t_Table2_c32_84 t_Table2_c32_85

private theorem ok_Table2_c32_86 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926808a20c9092086101000629180028 9 t_Table2_c32_86 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2926808a20c9092086101000629180000)
    (m2 := 0x2926808a20c9092086101000421180000)
    (m3 := 0x2926808a20c1092086101000421180000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_84 ok_Table2_c32_85

private def t_Table2_c32_87 : NatCert :=
  (.leaf [0x4a2240030814180e04685e4c620480767c0375811d03736d02571b0503, 0x5a30322c042638544404])

private theorem ok_Table2_c32_87 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x310682104449014110105104429104120 9 t_Table2_c32_87 = true := by
  decide

private def t_Table2_c32_88 : NatCert :=
  (.leaf [0x7630026162026d676b43045b4f1379046575811d04210305035e187c03, 0x737f1b570414803203])

private theorem ok_Table2_c32_88 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926828a6488080080005000229180028 9 t_Table2_c32_88 = true := by
  decide

private def t_Table2_c32_89 : NatCert :=
  (.leaf [0x443e3862044c1822400421811d032c32080e0465750503807c7603, 0x2668021413025e5a305404])

private theorem ok_Table2_c32_89 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x310600124441010114105104621184120 9 t_Table2_c32_89 = true := by
  decide

private def t_Table2_c32_90 : NatCert :=
  (.leaf [0x2638446204685e404c041408180e04807c76031b570221490303737f7903, 0x3e3222035a2c305404])

private theorem ok_Table2_c32_90 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x192480104449012114105104609104108 9 t_Table2_c32_90 = true := by
  decide

private def t_Table2_c32_91 : NatCert :=
  (.leaf [0x6840224c04737f1379041b4f4943047565811d04380e02807c0221030503, 0x675702626102])

private theorem ok_Table2_c32_91 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3922801a6008092090100000628084028 9 t_Table2_c32_91 = true := by
  decide

private def t_Table2_c32_92 : NatCert :=
  (.leaf [0x6575811d041b4f4943042103050340016862024c76025e187c5404, 0x73616757045b7f137904])

private theorem ok_Table2_c32_92 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926801a6489092090000000229080028 9 t_Table2_c32_92 = true := by
  decide

private def t_Table2_c32_93 : NatCert :=
  (.leaf [0x6575811d04210305031b4f494304305402184022032c080e037c7602, 0x736757035b7f137904])

private theorem ok_Table2_c32_93 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2926800a0089082090001100629084128 9 t_Table2_c32_93 = true := by
  decide

private def t_Table2_c32_94 : NatCert :=
  (.leaf [
    0x5b7f1379041b4f4943046575811d041418080e0421030503807c7603,
    0x73675761043854443e0468222c2604304c5e4004])

private theorem ok_Table2_c32_94 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926801a2489092194101104629184128 10 t_Table2_c32_94 = true := by
  decide

private def t_Table2_c32_95 : NatCert :=
  .branch 98 t_Table2_c32_93 t_Table2_c32_94

private theorem ok_Table2_c32_95 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926801a6489092194101104629184128 10 t_Table2_c32_95 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3926800a0089092194101104629184128)
    (m2 := 0x2926800a0089082090001104629184128)
    (m3 := 0x2926800a0089082090001100629084128) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_93 ok_Table2_c32_94

private def t_Table2_c32_96 : NatCert :=
  .branch 50 t_Table2_c32_92 t_Table2_c32_95

private theorem ok_Table2_c32_96 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926801a6489092194105104629184128 10 t_Table2_c32_96 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3926801a6489092090000000229184128)
    (m2 := 0x3926801a6489092090000000229080028)
    (m3 := 0x2926801a6489092090000000229080028) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_92 ok_Table2_c32_95

private def t_Table2_c32_97 : NatCert :=
  .branch 90 t_Table2_c32_91 t_Table2_c32_96

private theorem ok_Table2_c32_97 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926801a64c9092194105104629184128 10 t_Table2_c32_97 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3926801a6008092194105104629184128)
    (m2 := 0x3922801a6008092090100000629184128)
    (m3 := 0x3922801a6008092090100000628084028) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_91 ok_Table2_c32_96

private def t_Table2_c32_98 : NatCert :=
  .branch 107 t_Table2_c32_90 t_Table2_c32_97

private theorem ok_Table2_c32_98 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926809a64c9092194105104629184128 10 t_Table2_c32_98 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x392480104449092194105104629184128)
    (m2 := 0x192480104449012114105104629184128)
    (m3 := 0x192480104449012114105104609104128) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_90 ok_Table2_c32_97

private def t_Table2_c32_99 : NatCert :=
  .branch 109 t_Table2_c32_89 t_Table2_c32_98

private theorem ok_Table2_c32_99 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926829a64c9092194105104629184128 10 t_Table2_c32_99 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x310600124449092194105104629184128)
    (m2 := 0x310600124441010114105104629184128)
    (m3 := 0x310600124441010114105104621184128) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_89 ok_Table2_c32_98

private def t_Table2_c32_100 : NatCert :=
  .branch 74 t_Table2_c32_88 t_Table2_c32_99

private theorem ok_Table2_c32_100 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926829a64c9096194105104629184128 10 t_Table2_c32_100 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3926829a6488080080005104629184128)
    (m2 := 0x3926828a6488080080005000229184128)
    (m3 := 0x3926828a6488080080005000229180028) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_88 ok_Table2_c32_99

private def t_Table2_c32_101 : NatCert :=
  .branch 61 t_Table2_c32_87 t_Table2_c32_100

private theorem ok_Table2_c32_101 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926829a64c9096196105104629184128 10 t_Table2_c32_101 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3926829a64c9014110105104629184128)
    (m2 := 0x392682104449014110105104429104128)
    (m3 := 0x310682104449014110105104429104120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_87 ok_Table2_c32_100

private def t_Table2_c32_102 : NatCert :=
  .branch 110 t_Table2_c32_86 t_Table2_c32_101

private theorem ok_Table2_c32_102 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926869a64c9096196105104629184128 10 t_Table2_c32_102 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2926808a20c9096196105104629184128)
    (m2 := 0x2926808a20c9092086105104629184128)
    (m3 := 0x2926808a20c9092086101000629184128) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_86 ok_Table2_c32_101

private def t_Table2_c32_103 : NatCert :=
  .branch 26 t_Table2_c32_83 t_Table2_c32_102

private theorem ok_Table2_c32_103 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926869a64c909619610510462d184128 10 t_Table2_c32_103 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3926869a64c9096196105000620080028)
    (m2 := 0x3926869a64c9096092004000620080028)
    (m3 := 0x3926868a24c8096092004000620080028) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_83 ok_Table2_c32_102

private def t_Table2_c32_104 : NatCert :=
  .branch 9 t_Table2_c32_78 t_Table2_c32_103

private theorem ok_Table2_c32_104 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3926869a64c909619610510462d184328 10 t_Table2_c32_104 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3926869a64c9096196105104625104000)
    (m2 := 0x3926869a64c9096194105104625104000)
    (m3 := 0x3926869a4441016114105104625104000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_78 ok_Table2_c32_103

private def t_Table2_c32_105 : NatCert :=
  .branch 122 t_Table2_c32_75 t_Table2_c32_104

private theorem ok_Table2_c32_105 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3966869a64c909619610510462d184328 10 t_Table2_c32_105 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2802828a64c909619610510462d184328)
    (m2 := 0x2802828a60c908619610510462d184328)
    (m3 := 0x2802828a60c908618200100422d184328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_75 ok_Table2_c32_104

private def t_Table2_c32_106 : NatCert :=
  .branch 45 t_Table2_c32_72 t_Table2_c32_105

private theorem ok_Table2_c32_106 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3966869a64c909619610530462d184328 10 t_Table2_c32_106 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3966869a64c9096194105004405184328)
    (m2 := 0x3966869a4441094114105004405184100)
    (m3 := 0x316406924441094114105004405184100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_72 ok_Table2_c32_105

private def t_Table2_c32_107 : NatCert :=
  .branch 92 t_Table2_c32_71 t_Table2_c32_106

private theorem ok_Table2_c32_107 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3966869a65c909619610530462d184328 10 t_Table2_c32_107 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3966828a200908219610530462d184328)
    (m2 := 0x2926828a200908218200130462d184328)
    (m3 := 0x2926828a2009082182001304229080328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_71 ok_Table2_c32_106

private def t_Table2_c32_108 : NatCert :=
  .branch 32 t_Table2_c32_64 t_Table2_c32_107

private theorem ok_Table2_c32_108 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3966869a65c909619610530472d184328 10 t_Table2_c32_108 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3966869a65c9096196100200029080328)
    (m2 := 0x3966869a65c8092092100200029080328)
    (m3 := 0x3966828a2488092092100200029080328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_64 ok_Table2_c32_107

private def t_Table2_c32_109 : NatCert :=
  .branch 39 t_Table2_c32_57 t_Table2_c32_108

private theorem ok_Table2_c32_109 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3966869a65c909619610530c72d184328 10 t_Table2_c32_109 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3966869a65c9096196105100505184328)
    (m2 := 0x3966869a6549016114105100505184120)
    (m3 := 0x3144849a4549016114105100505184120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_57 ok_Table2_c32_108

private def t_Table2_c32_110 : NatCert :=
  .branch 15 t_Table2_c32_42 t_Table2_c32_109

private theorem ok_Table2_c32_110 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3966869a65c909619610530c72d18c328 10 t_Table2_c32_110 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3966869a65c909619610530c525100100)
    (m2 := 0x3966869a65c909611410510c525100100)
    (m3 := 0x3966869245c109411410510c525100100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_42 ok_Table2_c32_109

private def t_Table2_c32_111 : NatCert :=
  .branch 21 t_Table2_c32_41 t_Table2_c32_110

private theorem ok_Table2_c32_111 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3966869a65c909619610530c72d38c328 10 t_Table2_c32_111 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3966869a65c9096196105304525004100)
    (m2 := 0x3966869a65c9094114105304525004100)
    (m3 := 0x396684926541014114105304525004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_41 ok_Table2_c32_110

private def t_Table2_c32_112 : NatCert :=
  .branch 86 t_Table2_c32_40 t_Table2_c32_111

private theorem ok_Table2_c32_112 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3966869a65cd09619610530c72d38c328 10 t_Table2_c32_112 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3966868a248008209610530c72d38c328)
    (m2 := 0x2926868a248008208600120c32d38c328)
    (m3 := 0x2926868a248008208600120c329288228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_40 ok_Table2_c32_111

private def t_Table2_c32_113 : NatCert :=
  .branch 114 t_Table2_c32_27 t_Table2_c32_112

private theorem ok_Table2_c32_113 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3966c69a65cd09619610530c72d38c328 10 t_Table2_c32_113 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3862028a25cd09619610530c72d38c328)
    (m2 := 0x3862028a24c809209210530c72d38c328)
    (m3 := 0x3862028a24c809209200420c62938c328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_27 ok_Table2_c32_112

private def t_Table2_c32_114 : NatCert :=
  .branch 116 t_Table2_c32_22 t_Table2_c32_113

private theorem ok_Table2_c32_114 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3967c69a65cd09619610530c72d38c328 10 t_Table2_c32_114 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2920028a25cd09619610530c72d38c328)
    (m2 := 0x2920028a21c908218610530c72d38c328)
    (m3 := 0x2920028a21c908218600120832d38c328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_22 ok_Table2_c32_113

private def t_Table2_c32_115 : NatCert :=
  .branch 80 t_Table2_c32_13 t_Table2_c32_114

private theorem ok_Table2_c32_115 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3967c69a65cd19619610530c72d38c328 10 t_Table2_c32_115 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3967c69a248800208210530c72d38c328)
    (m2 := 0x3926c29a248800208210120832d38c328)
    (m3 := 0x3926c29a248800208210120832d288228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_13 ok_Table2_c32_114

private def t_Table2_c32_116 : NatCert :=
  .branch 120 t_Table2_c32_0 t_Table2_c32_115

private theorem ok_Table2_c32_116 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3977c69a65cd19619610530c72d38c328 10 t_Table2_c32_116 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3802828a65cd19619610530c72d38c328)
    (m2 := 0x3802828a248c09209610530c72d38c328)
    (m3 := 0x3802828a248c09209210030862d38c328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c32_0 ok_Table2_c32_115

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_32`. -/
theorem Table2_132_chunk_32 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3977c69a65cd19619610530c72d38c328 10 c = true :=
  ⟨t_Table2_c32_116, ok_Table2_c32_116⟩

end ForbiddenDifferences
