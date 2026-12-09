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

import LeanPool.ForbiddenDifferences.Table2HalfCertDefs

/-!
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 2)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c9 : NatCert :=
  (.branch 102
    (.leaf [
      0x948b025c4702377c76032f503e034d263b8504])
    (.branch 27
      (.leaf [
        0x5d01614c02943b896b047c375b58048b68857604])
      (.branch 124
        (.leaf [
          0x6c01940702185c6b032f4d3e61045d0c898f04])
        (.branch 107
          (.leaf [
            0x50018b4c0284611303377b0704043e2f5b5804])
          (.leaf [
            0x6c135861046885768b043b18265c04840c7b5d04504d3e2f04,
            0x5b4c02948f897a04043707036e654703])))))

private theorem ok_Table2Half_c9 :
    checkPm1HalfCert 149
      0x108a301c405962390130804880804009081090 9
      t_Table2Half_c9 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_149_chunk_9`. -/
theorem Table2Half_149_chunk_9 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x108a301c405962390130804880804009081090 9 c = true :=
  ⟨t_Table2Half_c9, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c9⟩

private def t_Table2Half_c10 : NatCert :=
  (.branch 93
    (.leaf [
      0x910176011b018522940379106a7f046e50474d04])
    (.branch 107
      (.leaf [
        0x91015510022d1b5003847b5831041304252204])
      (.branch 27
        (.leaf [
          0x8901790131016a68910325225855048594767f04])
        (.branch 132
          (.leaf [
            0x680155012d6c025c947a03504d1803916e654704])
          (.branch 110
            (.leaf [
              0x94016a107f037b897a03135831030455222504])
            (.branch 127
              (.leaf [
                0x5501892a02130422038f503918046c0c7b2d04])
              (.branch 34
                (.leaf [
                  0x76016a68020c504d03187a898f046547795c04])
                (.leaf [
                  0x105531030476132504188f7a5c046c0c2d7b046a474d5004,
                  0x948502795802392a029189686504]))))))))

private theorem ok_Table2Half_c10 :
    checkPm1HalfCert 149
      0x1282308e405d20312120800202242409091010 9
      t_Table2Half_c10 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_149_chunk_10`. -/
theorem Table2Half_149_chunk_10 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x1282308e405d20312120800202242409091010 9 c = true :=
  ⟨t_Table2Half_c10, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c10⟩

private def t_Table2Half_c11 : NatCert :=
  (.branch 57
    (.leaf [
      0x914c022d0c0285644003896854037082941104])
    (.branch 107
      (.leaf [
        0x64019391024c7e023c04021c402e032d101b1604])
      (.branch 27
        (.leaf [
          0x4c01896854038564110348402e039482709104])
        (.branch 145
          (.leaf [
            0x54018564027e481c03423c0c2d042a18101604])
          (.branch 72
            (.leaf [
              0x544c0294856411048f3c2d0c048270686e04])
            (.branch 45
              (.leaf [
                0x6401897a6803931c40034c8270035c11948504])
              (.branch 112
                (.leaf [
                  0x64015401422e022a1c028f7a188904040c3c03])
                (.branch 17
                (.leaf [
                  0x8f0104017e4c0265680293424054042a186e3c04])
                (.leaf [
                  0x93851c1604827a68940465475c64042a0c3c6e045440104204,
                  0x7e0104012e4c028f891803])
                ))))))))

private theorem ok_Table2Half_c11 :
    checkPm1HalfCert 149
      0x1a822444014930101011851200640019431010 9
      t_Table2Half_c11 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_149_chunk_11`. -/
theorem Table2Half_149_chunk_11 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x1a822444014930101011851200640019431010 9 c = true :=
  ⟨t_Table2Half_c11, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c11⟩

private def t_Table2Half_c12 : NatCert :=
  (.branch 19
    (.leaf [0x7b4f02423902266b0c0355817e7904])
    (.branch 123
      (.leaf [0x550142390285266b03100d163404])
      (.branch 22
        (.leaf [
          0x7e0166013c8102266b0c03544f845d04])
        (.branch 93
          (.leaf [0x750185260279647603421b100d04])
          (.branch 16
            (.leaf [
              0x6c6402266b021c768503570c757e04])
            (.branch 126
              (.leaf [
                0x854f023c2a026654420326186b03])
              (.leaf [
                0x7964760318266b0348391c2504554f816c04840c1b2a043442576604,
                0x755402850d023c2d02])))))))

private theorem ok_Table2Half_c12 :
    checkPm1HalfCert 149
      0x324a60185020b081041210246019493000 9
      t_Table2Half_c12 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_149_chunk_12`. -/
theorem Table2Half_149_chunk_12 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x324a60185020b081041210246019493000 9 c = true :=
  ⟨t_Table2Half_c12, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c12⟩

private def t_Table2Half_c13 : NatCert :=
  (.branch 107
    (.leaf [
      0x75018b64023e502f03287b04037e7c1c4c04])
    (.branch 110
      (.leaf [
        0x64012601754c02280402948e7a89041c7e5d7b04])
      (.branch 137
        (.leaf [
          0x85012804024750024c1c6d7c045c4d647604])
        (.branch 100
          (.leaf [
            0x8e0175013e01282602687a024c1c7c035d570c8f04])
          (.branch 122
            (.leaf [
              0x8b0126017e4c1c03503e4d0c046d04287604])
            (.leaf [
              0x503e4765046c5d7b2804853b4d5c042f208f0c041c8b7c6d04,
              0x26018e0402946876037e4c577504]))))))

private theorem ok_Table2Half_c13 :
    checkPm1HalfCert 149
      0x10ca205c607930308130804800814110001010 9
      t_Table2Half_c13 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_149_chunk_13`. -/
theorem Table2Half_149_chunk_13 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x10ca205c607930308130804800814110001010 9 c = true :=
  ⟨t_Table2Half_c13, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c13⟩

private def t_Table2Half_c14 : NatCert :=
  (.branch 112
    (.leaf [0x7c0188648b03421b500320372e03])
    (.branch 127
      (.leaf [0x8b0175013722026e1b42036411502f04])
      (.branch 133
        (.leaf [0x796a026d2e02421b75034c3e472004])
        (.branch 32
          (.leaf [
            0x75014d018b88020d4216037c6d3b8e04])
          (.leaf [
            0x421b160d042f2e8e11046e8b7c6d044d3e614c045064798804,
            0x943b027576026a47260337822203])))))

private theorem ok_Table2Half_c14 :
    checkPm1HalfCert 149
      0x10492492616412000130844880c04508422000 9
      t_Table2Half_c14 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_149_chunk_14`. -/
theorem Table2Half_149_chunk_14 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x10492492616412000130844880c04508422000 9 c = true :=
  ⟨t_Table2Half_c14, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c14⟩

private def t_Table2Half_c15 : NatCert :=
  (.branch 42
    (.leaf [
      0x8e7002574202268f0237544c037f7c687a04])
    (.branch 57
      (.leaf [
        0x8e0168014c7c02750c89032d285403707f2603])
      (.branch 12
        (.leaf [
          0x8e0168700248187a0354372822044c1c7f7c04])
        (.branch 27
          (.leaf [
            0x8e014801687002372822034c7f7c03896b575404])
          (.branch 84
            (.leaf [
              0x48013e3c028e7c7a0326188f030d07707f04])
            (.branch 112
              (.leaf [
                0x89017c3702481c022d3c2842047a578f1804])
              (.branch 143
                (.leaf [
                  0x7c4c0248429303222837037f0d1c0704])
                (.branch 124
                (.leaf [
                  0x75013e012d0118890207283c036b48574204])
                (.leaf [
                  0x4c3728039384752204687a89036e182d3c041c0d077f04486b574204,
                  0x8e013e012601])
                ))))))))

private theorem ok_Table2Half_c15 :
    checkPm1HalfCert 149
      0x8c21094214900009011045280254419003080 9
      t_Table2Half_c15 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_149_chunk_15`. -/
theorem Table2Half_149_chunk_15 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x8c21094214900009011045280254419003080 9 c = true :=
  ⟨t_Table2Half_c15, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c15⟩

private def t_Table2Half_c16 : NatCert :=
  (.branch 127
    (.branch 123
      (.leaf [0x2f018b550213110242396e5004])
      (.branch 19
        (.leaf [0x55018f89024239022f0c6e5004])
        (.leaf [
          0x43115546046e1b0c2f0475665742042d191804043c37226c04,
          0x908b0250398f0354280a03482a8903])))
    (.branch 123
      (.branch 133
        (.leaf [0x65015b4c0242392e03206a3e4704])
        (.branch 71
          (.leaf [
            0x1601948202403b022f2e8e0313930d3404])
          (.branch 106
            (.leaf [
              0x9401161302403b026e2f8203392e420d04])
            (.branch 130
              (.leaf [
                0x8e01550139931603265c3b03420d2e4004])
              (.branch 142
                (.leaf [
                  0x4c01260113016e680242390d0355503e2004])
                (.leaf [
                  0x2011940339422e034d5b4c550488265c6b0416930d34042f6e503e04,
                  0x686502403b02138b02]))))))
      (.branch 19
        (.branch 62
          (.leaf [
            0x6801817e02264f02427a6b038e072e7904])
          (.branch 107
            (.leaf [
              0x814002077e02502f5b034f2e4c5504])
            (.branch 121
              (.leaf [
                0x4c0139010c42029468898f04404f3b03])
              (.branch 71
                (.leaf [
                  0x9401817e02403b022e078e030c2f8f8904])
                (.leaf [
                  0x7e4c076a043b397a5c04812e4f5504650c2f20045b4d8e7004,
                  0x88014026026e5042039489688f04])))))
        (.branch 85
          (.branch 27
            (.leaf [
              0x6101908e02488902288202706d686b04])
            (.branch 101
              (.leaf [
                0x2819028475610390188f032a0d931c04])
              (.branch 107
                (.leaf [
                  0x2f01847561033c28192d04900d931c04])
                (.leaf [
                  0x6d0d901c0482612f70045c4839420475840c2a042d6e188f04,
                  0x2601938e023c19280368667a8904]))))
          (.branch 106
            (.branch 13
              (.leaf [
                0x82014801544f28038f892f7a043b3c6e2d04])
              (.branch 24
                (.leaf [
                  0x760154010c4202825e9403228540032e28314f04])
                (.branch 45
                (.leaf [
                  0x8901390185825e94046657487a044076314f04])
                (.branch 87
                (.leaf [
                  0x3c019076022f2a1b03943b5e850428823103])
                (.leaf [
                  0x483916040494828522042f8f897a043c0c1b6e04284f2e3104,
                  0x2a01907602665442035e3b4003])
                )
                )))
            (.branch 46
              (.branch 110
                (.leaf [
                  0x7e0104017a890246229403165b937504])
                (.branch 107
                (.leaf [
                  0x503e028b220403937e751b0416465b03])
                (.branch 27
                (.leaf [
                  0x76015401825b023b8902228b46036870859404])
                (.branch 112
                (.leaf [
                  0x8b017a0150012a015446020418020c6c8f8904])
                (.branch 62
                (.leaf [
                  0x7e0154011801857a6803048b220316936c7504])
                (.branch 117
                (.leaf [
                  0x8b8268035c184d0350654703463b948504])
                (.branch 133
                (.leaf [
                  0x8f0165015b0154012a47020418027e6c0c8904])
                (.branch 137
                (.leaf [
                  0x930182015c0146220204167603504d475b04])
                (.leaf [
                  0x76160403825b500347657a6804937e6c0c0446228b94042a184d5c04,
                  0x8f0154013b01])
                )
                )
                )
                )
                )
                )
                ))
              (.branch 112
                (.branch 4
                (.leaf [
                  0x88016c0146012a014250021c5402208f7a8904])
                (.branch 66
                (.leaf [
                  0x88016c0146012a011c7c8b038f20188904])
                (.branch 108
                (.leaf [
                  0x88012a01544602502018038b7c1c03])
                (.branch 24
                (.leaf [
                  0x88010c013443028b7c1c035428374604])
                (.leaf [
                  0x433420032a483903544628370466577a89047c190a1c041b0c2d3c04,
                  0x8b015088028f819003])
                )
                )
                )
                )
                (.branch 118
                (.branch 24
                (.leaf [
                  0x8e016c015422024c475e030c654203825b113404])
                (.branch 101
                (.leaf [
                  0x8f015e3b02544c022a220234115b030a6c1903])
                (.branch 108
                (.leaf [
                  0x820142012a018e3b02544c0226470250115b2f04])
                (.leaf [
                  0x824c195e0448473950047a665789042d3c1b4204345b112f04,
                  0x8e3b02540a022a22028f260c03])
                )
                )
                )
                (.branch 130
                (.branch 27
                (.leaf [
                  0x8e01548902254857033b464003])
                (.branch 57
                (.leaf [
                  0x8e0146012d0c022640028966755404])
                (.branch 72
                (.leaf [
                  0x8e010d01755402263b023c2d8f0c04])
                (.branch 12
                (.leaf [
                  0x54014701185c028e251c16043b404603])
                (.leaf [
                  0x47425c032a1c2503263b400304183c2d04897566570407930d1604,
                  0x8f8e027e6c02544602])
                )
                )
                )
                )
                (.branch 57
                (.branch 76
                (.leaf [
                  0x8879029468022d0a02408e85030c26891104])
                (.branch 40
                (.leaf [
                  0x94016668022f0c89034075614304907c8e8504])
                (.branch 142
                (.leaf [
                  0x810146011901756102262002686654032d0a0c03])
                (.branch 38
                (.leaf [
                  0x9401810175610268546603192d0a0390468b6d04])
                (.leaf [
                  0x88792f430461755e5b0420110c890419404f0a047c8b854604,
                  0x94012d0190816d0366546803])
                )
                )
                )
                )
                (.branch 91
                (.branch 107
                (.leaf [
                  0x2d010701814f0243314022041b3c190404])
                (.branch 60
                (.leaf [
                  0x888502544f029420897a044843405704])
                (.branch 87
                (.leaf [
                  0x880181016801310120012d2a0219071b033b859403])
                (.branch 110
                (.leaf [
                  0x9401814f02487a8903224340310407190403])
                (.branch 137
                (.leaf [
                  0x854f02422d024331224004071b041904])
                (.branch 27
                (.leaf [
                  0x88018101480168540294853b4f044331224004])
                (.branch 34
                (.leaf [
                  0x880168014f010701183b020c8f024842657a04])
                (.branch 122
                (.leaf [
                  0x810143012d2a0c03544f31400407190403])
                (.branch 45
                (.leaf [
                  0x88012001480702688502814f400343319403])
                (.branch 64
                (.leaf [
                  0x940188012a01686502188f200304070c03])
                (.branch 67
                (.leaf [
                  0x850165018f811803546802194f022a070c03])
                (.branch 79
                (.leaf [
                  0x880168014201188f02072a480365200c03])
                (.branch 12
                (.leaf [
                  0x880181016854024831023b948503191802])
                (.leaf [
                  0x88013b013101206502816c8f035442022a0748038568940319041803])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 108
                (.branch 71
                (.leaf [
                  0x2f01943b8503041802845431031c07258e04])
                (.branch 133
                (.leaf [
                  0x31017965022a18025442020407024c3e2003])
                (.branch 47
                (.leaf [
                  0x3b018b68025c42540384047c0325071c9404])
                (.branch 37
                (.leaf [
                  0x7901685402318b7c033e5c6503184d3b5004])
                (.branch 92
                (.leaf [
                  0x6801502002840402464c0703311c8b7c04])
                (.branch 124
                (.leaf [
                  0x7015442028811024d182a0394203e03])
                (.branch 148
                (.leaf [
                  0x42012a01040188796503544c840326184d03])
                (.branch 121
                (.leaf [
                  0x68014c0142013b0111012a3e0204180231541c03])
                (.leaf [
                  0x40188118e03844c540326183b4d0431468b032a071c032065503e04,
                  0x68014201])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 133
                (.branch 12
                (.leaf [
                  0x540179470218190243314803816d4c2804])
                (.branch 27
                (.leaf [
                  0x890179014c575403314843036d810a2804])
                (.branch 40
                (.leaf [
                  0x8f750248430265473e031889665704])
                (.branch 60
                (.leaf [
                  0x6d015401794320037e4889036657754c04])
                (.branch 102
                (.leaf [
                  0x6d0119013e20022d2a4703817e790a04])
                (.leaf [
                  0x422d5403797e81032a0748033e204765044357754c041918040a04,
                  0x6d0131018f8902])
                )
                )
                )
                )
                )
                (.branch 66
                (.branch 148
                (.leaf [
                  0x2a010418027e4c7c84048879262f04])
                (.branch 124
                (.leaf [
                  0x4f0118011101072a02883e61038f20892f04])
                (.branch 47
                (.leaf [
                  0x8b68025e4f3b037e071c038422046d04])
                (.branch 137
                (.leaf [
                  0x5e040261312203794607031c6d4c4f04])
                (.branch 28
                (.leaf [
                  0x880168018479025e0402463e3b038f20182604])
                (.branch 70
                (.leaf [
                  0x880168012a018461028e5e04032620188f04])
                (.branch 132
                (.leaf [
                  0x18018b68023e88028e5e3b0320112603])
                (.leaf [
                  0x5e3b021188022a3e0231228b037e074c61048f182620044f6d048e04,
                  0x79016801])
                )
                )
                )
                )
                )
                )
                )
                (.branch 4
                (.branch 47
                (.leaf [
                  0x7e01684702943b5c6b0493401c5404])
                (.branch 71
                (.leaf [
                  0x8f017e0154013b9489034031931c04])
                (.branch 107
                (.leaf [
                  0x50017e4c0240463e0331931c6104])
                (.branch 62
                (.leaf [
                  0x7e016801117a022679025431931c04])
                (.leaf [
                  0x544c023b4046033193611c0488658926047a201194042a4d6e5c04,
                  0x7e018f6802795002])
                )
                )
                )
                )
                (.branch 76
                (.leaf [
                  0x887965033b1850033431229304110c8926041b6e2d3c048e7a5c6b04,
                  0x482a020a40028f689403])
                (.branch 121
                (.branch 102
                (.leaf [
                  0x6d012d2a021194024037023c3e3b03])
                (.branch 28
                (.leaf [
                  0x680157013e015e37023b1889032d0c8f3c04])
                (.branch 34
                (.leaf [
                  0x6801480111015e4f3b031b18023e0c8f8904])
                (.branch 137
                (.leaf [
                  0x2d1b026d5e0d033c253703614f403104])
                (.leaf [
                  0x617502482557030d2a0c033b4f5e940437543140041b182d3c04,
                  0x11018f3e026d6802])
                )
                )
                )
                )
                (.branch 148
                (.branch 27
                (.leaf [
                  0x880154280248574003907c813704])
                (.leaf [
                  0x3c47024057480384817c7e042f26650c0416281937046e2d2a1804,
                  0x4d0190880275665403])
                )
                (.branch 27
                (.branch 70
                (.leaf [
                  0x68015701810a02615e028e886b8904])
                (.leaf [
                  0x90814f0a04433448570428251188045e6d3b8e043722314004,
                  0x61018b7c026b54896804])
                )
                (.branch 34
                (.branch 107
                (.leaf [
                  0x1601905e4f033e2f5003077e0a03])
                (.leaf [
                  0x77e0a033b5e4f0316481803110c892604887a5c8e042f3e6e5004,
                  0x4d01908f0268654703])
                )
                (.branch 137
                (.branch 28
                (.leaf [
                  0x5e014634024d5c023c2837032d6e504704])
                (.leaf [
                  0x464325340450472d3c040d905e7c041607283704614f403104,
                  0x93016d01190a025c4d6e03])
                )
                (.branch 28
                (.branch 110
                (.leaf [
                  0x84017a014601263402815e372804])
                (.branch 143
                (.leaf [
                  0x5e0134014d3b028865470346283703])
                (.branch 71
                (.leaf [
                  0x84013b013401570c02812837032f1802])
                (.branch 47
                (.leaf [
                  0x84016801576b0281283c035e5c3b03])
                (.branch 101
                (.leaf [
                  0x84014634024d183b03815e283704])
                (.leaf [
                  0x6801463402203e02575c7a6b04815e2837042d500c3c04264d3b1804,
                  0x88018401])
                )
                )
                )
                )
                )
                (.branch 110
                (.branch 64
                (.leaf [
                  0x90017a013401077e022811162504])
                (.branch 49
                (.leaf [
                  0x7e017a015e81021907022516118e04])
                (.leaf [
                  0x37281903846175030d0a817e04261143340493904f5e044625160704,
                  0x8e01487a02])
                )
                )
                (.branch 142
                (.branch 12
                (.leaf [
                  0x810161016854024847021918024631372804])
                (.branch 24
                (.leaf [
                  0x6801463e4703847e7561043728543104])
                (.branch 40
                (.leaf [
                  0x6801480184756103503e47030d576603])
                (.branch 49
                (.leaf [
                  0x810168012a01577e02192d0250203e4704])
                (.leaf [
                  0x846102463702482a022d193c0357756654040a810d7e0450203e4704,
                  0x68012601])
                )
                )
                )
                )
                (.branch 12
                (.leaf [
                  0x4334250316481803688b7c6d04615c47880419404f5e045437314604,
                  0x90017a3b02288102])
                (.branch 24
                (.leaf [
                  0x547502431125340465687c6d04613e88470484403193040737284604,
                  0x8b017e015e4f02])
                (.branch 40
                (.leaf [
                  0x342f0293900d7c046b688f7a0461844043045c474d3e046566574804,
                  0x7501503b02])
                (.branch 71
                (.leaf [
                  0x7e2502312f43036d81900a04346657750419071637044093840d04,
                  0x8f0154013b01])
                (.branch 49
                (.leaf [
                  0x2d8f026d5e3b0388111903072a25160465203e5004577a5c6b04,
                  0x68014d01817e02])
                (.branch 64
                (.leaf [
                  0x7e2d023c2a07036d7c9003208f2f500434111625045c6b7a6504,
                  0x88014d01686602])
                (.branch 124
                (.leaf [
                  0x8f7566033c2d2a032011340354575c6b0443613e2f040748162504,
                  0x88014f4d02])
                (.branch 37
                (.leaf [
                  0x6568020a5402504d3e2f04810d9093045c6b7a8f043b4f5e6d04,
                  0x7561028b1902])
                (.branch 47
                (.leaf [
                  0x688b024816023c0a1907046b576654043b6d5e4f04817e0d9304,
                  0x90015c01847502])
                (.branch 79
                (.leaf [
                  0x8b6802487e023788022d8f3c0320114334045c7a6b65040d072a1604,
                  0x75013e01])
                (.branch 107
                (.leaf [
                  0x34013e5002908b46030a2d3c0384756143041607371904810d937e04,
                  0x5e01])
                (.branch 147
                (.leaf [
                  0x6866023719020a6d02262011035c578f7a0446433e3b042d3c506504,
                  0x4d01])
                (.branch 67
                (.branch 45
                (.leaf [
                  0x8b0107017a68024d5c02815e376d04])
                (.leaf [
                  0x8b014d5002162a027e9002546802657a5c0381375e6d040a19073c04,
                  0x8f01])
                )
                (.branch 92
                (.leaf [
                  0x7e75028b6802502002193c2d03461637340466840d07040a81906d04])
                (.branch 22
                (.leaf [
                  0x7e015e013c015484024d263b037a656866040a90816d04503e208f04,
                  0x8b01])
                (.branch 60
                (.leaf [
                  0x8b0184017a88024d61027e464803262011035e0d6d90045754756604])
                (.branch 102
                (.leaf [
                  0x2a018b8802817e0220261103466d37034d3b503e04192d0a9004])
                (.branch 109
                (.leaf [
                  0x88017e0154018f7a57034d613e03192d022a0748033426112004])
                (.branch 126
                (.leaf [
                  0x8b015e012a015437028f7a6803118819034d3b260365203e5004])
                (.branch 143
                (.leaf [
                  0x8b016501610154013b5e02482a4d0337198803113446030d0a0703])
                (.leaf [
                  0x2a847503074637034d3e503b047a655748040a90810d0419118803,
                  0x8b6802615e022d540234262003])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c16 :
    checkPm1HalfCert 149
      0x19cb36de617d6258b1b1cd5a92e5651b4a3490 10
      t_Table2Half_c16 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_149_chunk_16`. -/
theorem Table2Half_149_chunk_16 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x19cb36de617d6258b1b1cd5a92e5651b4a3490 10 c = true :=
  ⟨t_Table2Half_c16, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c16⟩

private def t_Table2Half_c17 : NatCert :=
  (.branch 144
    (.leaf [0xa1019401d0cb022a28022516d3cd04])
    (.branch 162
      (.leaf [0x8f010a01cd46023a37d30319ea28d004])
      (.branch 211
        (.leaf [
          0xe3018b010a012ada025e9f28031018c08104])
        (.branch 159
          (.leaf [
            0xe1cd02da8f023a37020ad0022a25161004])
          (.branch 208
            (.leaf [
              0xe101a101943a02dae302252a02181081c004])
            (.branch 129
              (.leaf [
                0xbc019401198b3a03a1a72a03cd46251604])
              (.branch 16
                (.leaf [
                  0xe301cb01a101948f0228ea8b3a04b9a7bcda04])
                (.branch 40
                (.leaf [
                  0xbc01a1019401188f02e3e1c003b9a7cbda04])
                (.branch 58
                (.leaf [
                  0xe301cb01a18f022a1802e146cd03b9a7bcda04])
                (.leaf [
                  0xcdcb028fa1022a18025e94c0033746162504b9a7bcda040a19eae104,
                  0xe3018b01])
                )
                ))))))))

private theorem ok_Table2Half_c17 :
    checkPm1HalfCert 244
      0x40a04092801120000868011880200000000400000400480052003410400 9
      t_Table2Half_c17 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_17`. -/
theorem Table2Half_244_chunk_17 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x40a04092801120000868011880200000000400000400480052003410400 9 c = true :=
  ⟨t_Table2Half_c17, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c17⟩

private def t_Table2Half_c18 : NatCert :=
  (.leaf [
    0x948b9fc0040a19423a042aa7bcda040c1b2d3c04a2d4819004,
    0x3701f2ece30348183903e8e5688f04])

private theorem ok_Table2Half_c18 :
    checkPm1HalfCert 244
      0x411280410000110000084801188020000010000000104168024000b001400 9
      t_Table2Half_c18 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_18`. -/
theorem Table2Half_244_chunk_18 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x411280410000110000084801188020000010000000104168024000b001400 9 c = true :=
  ⟨t_Table2Half_c18, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c18⟩

private def t_Table2Half_c19 : NatCert :=
  (.branch 162
    (.leaf [0xbe463703d60a7caf043a28ea1904])
    (.branch 190
      (.leaf [
        0xece302d6cb022a48027c6a9f0342283a0a04])
      (.branch 225
        (.leaf [
          0x7c01cbbc02423a022825163704b9aaa79f04])
        (.branch 40
          (.leaf [
            0xe3017c01cbb9ec03107f6ac004aaa7bc4804])
          (.branch 58
            (.leaf [
              0xe3012a1002af7c4603cbb9ec03aaa7bc9f04])
            (.branch 159
              (.leaf [
                0xec017f013701482a02d60aaf034225161004])
              (.branch 16
                (.leaf [
                  0xea01e301af01cbec027c6d8b03bcb9aaa704])
                (.leaf [
                  0x42372516047f5e6dc0040ad619ea04aaa7bc4804466a7caf04,
                  0xe3018b012a01cbb9ec03]))))))))

private theorem ok_Table2Half_c19 :
    checkPm1HalfCert 244
      0x140a00400801520084848000080090002400400001440480052002410400 9
      t_Table2Half_c19 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_19`. -/
theorem Table2Half_244_chunk_19 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x140a00400801520084848000080090002400400001440480052002410400 9 c = true :=
  ⟨t_Table2Half_c19, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c19⟩

private def t_Table2Half_c20 : NatCert :=
  (.branch 66
    (.leaf [
      0xd601ec2a0294a6026a7c02e8e3da03cb189f03])
    (.branch 203
      (.leaf [
        0xa69402e390026a7c022a6e023c283a0a04])
      (.branch 162
        (.leaf [
          0xf201e801a698027cd6026e2d0c033c3a280a04])
        (.branch 60
          (.leaf [
            0xe8d60294a602f29098036a7c0248c5e3d404])
          (.branch 227
            (.leaf [
              0x3901a694027c6a022d2a186e04d6283a0a04])
            (.branch 24
              (.leaf [
                0xa694027c6a02f2ec0c03283a02d4cee8d604])
              (.branch 212
                (.leaf [
                  0xec0198017c6a0294a6026e2d2a1b04283a0a03])
                (.branch 10
                (.leaf [
                  0x9f016e01e8da0298f20248c5ce0339ec2a1b04])
                (.branch 42
                (.leaf [
                  0xce01a694029098026a9f7c8104e8d63a03])
                (.branch 206
                (.leaf [
                  0x3901a69402da902d03283a026a7c819f04])
                (.leaf [
                  0xf2ec02a6940239980248dac50328d63a036e2d0c1b047c9f908104,
                  0xe8016a01])
                )
                )
                ))))))))

private theorem ok_Table2Half_c20 :
    checkPm1HalfCert 244
      0x4110804504820000000448111000210004400000001041600250009001400 9
      t_Table2Half_c20 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_20`. -/
theorem Table2Half_244_chunk_20 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4110804504820000000448111000210004400000001041600250009001400 9 c = true :=
  ⟨t_Table2Half_c20, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c20⟩

end ForbiddenDifferences
