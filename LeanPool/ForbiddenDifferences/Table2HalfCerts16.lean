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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 16)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c75 : NatCert :=
  (.branch 147
    (.branch 4
      (.leaf [
        0x6801e2d3023b9a02ee3ee3da04ce11b96b04])
      (.leaf [
        0xeee33e3b04b9e2d311049f182d3c046ddfd028045766da6b04,
        0xce019a6802d5b2256404]))
    (.branch 4
      (.branch 107
        (.leaf [0xd301957e02ec3e029a31104004])
        (.branch 182
          (.leaf [0xaa01311002f2e3ce039a403b03])
          (.branch 203
            (.leaf [
              0x7e0142012a01e33b029a31401004])
            (.branch 197
              (.leaf [
                0x7e0168f202b911aa039a40311004])
              (.leaf [
                0x9a68023e2aec035431401004e33bd4f204aab911ce04bc95daee04,
                0x4201e2d3027e6c02])))))
      (.branch 93
        (.branch 237
          (.leaf [
            0xc54202e12202116402b23e3b03cbb9aa9604])
          (.branch 203
            (.leaf [
              0xe10142013b0116b264039a2210038e7c8b6d04])
            (.branch 238
              (.leaf [
                0xf24202e2d3b2039a9f0275966d031be11003])
              (.branch 150
                (.leaf [
                  0xc5019adf02f21b4203b23e3b0311d3e2d004])
                (.branch 208
                (.leaf [
                  0xec016401aa9f0210e1028e7c3b03f275421b04])
                (.branch 109
                (.leaf [
                  0xf201b9019a01c53eec031610421b04aad3e21104])
                (.leaf [
                  0x104202aadfe2039f8b9a22048e7cb23b04b975ec1b0464d3111604,
                  0xf201e101c53e02])
                )
                )))))
        (.branch 102
          (.branch 40
            (.leaf [
              0xe10195013e01ced3027c9002403b8e0339b6cbd404])
            (.branch 182
              (.leaf [
                0xb201e19002ce3c02162d029a403b038b7c6d8e04])
              (.branch 203
                (.leaf [
                  0x907e02b216023c2ae1039a403b038b7c6d8e04])
                (.branch 59
                (.leaf [
                  0xdf01ce019f8b022a1602d311e2d004817e90e104])
                (.branch 142
                (.leaf [
                  0x9a012d9f02e2ced00395817ed4043e392a3c04])
                (.leaf [
                  0x6ddf027e95d4033e40ee033c2a39e1047c90819f04d316b2d004,
                  0x2d019a8b02e2ce1103])
                )
                ))))
          (.branch 203
            (.branch 58
              (.leaf [
                0xe301e1018e017c0164012a0122011001])
              (.branch 40
                (.leaf [
                  0xe3018e7c3b0364e190038410ed4004])
                (.leaf [
                  0x8b6490e104ed847e7c04d5b21625045e4f6d8e044031221004,
                  0xe30142012a073c039a493b03])))
            (.branch 108
              (.branch 238
                (.leaf [
                  0xb2019a0196011801544202e2d3e1032a84251004])
                (.branch 223
                (.leaf [
                  0x1801968b02544202d311b9033e3bb2032a841003])
                (.branch 16
                (.leaf [
                  0xd401d001688b023eda02d3aabcb9048e7c3bb204])
                (.branch 211
                (.leaf [
                  0x68019684023e3b02425402182ada03319a8b7c04])
                (.branch 218
                (.leaf [
                  0xe1014201d011023bb2029a7c318b04ed07258e04])
                (.leaf [
                  0x182a025431e1033eb23b039a687c8b04e211b9aa0484ed072504,
                  0xd0bc02968e02d44202])
                )
                )
                )
                ))
              (.branch 213
                (.branch 107
                (.leaf [
                  0xe1013e01ed070295817e03319a401004])
                (.branch 182
                (.leaf [
                  0xe101ed0702ceaa0c033b6d8e039a40311004])
                (.branch 170
                (.leaf [
                  0x68014201ed07023ec502e18e6d03319a401004])
                (.branch 238
                (.leaf [
                  0xe2019a017e0154016d8102ce0c5742042a10e103])
                (.branch 16
                (.leaf [
                  0xbc018e017e95023ec53b03686ddf03ceb9570c04])
                (.branch 223
                (.leaf [
                  0x54012a01817e02ce11023e3b4003b942570c04])
                (.branch 12
                (.leaf [
                  0x6801ede20281e102c59554033b8e6d03319a4003])
                (.branch 64
                (.leaf [
                  0xe1019501686d02077e02c5bc2a03e211ceb904])
                (.branch 197
                (.leaf [
                  0x68015701319a0211b902ed077e03e16d8e03])
                (.leaf [
                  0x9a68023e2a028e6d3b037e07ed03428195033154e103e211ceb904,
                  0xbc015701])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 238
                (.branch 16
                (.leaf [
                  0xd3ce029f7e026db23a03f2750c5704])
                (.branch 58
                (.leaf [
                  0xe101f2ce022d9602189f8103750c2a1b04])
                (.branch 225
                (.leaf [
                  0xf201b2019a018425022d189f03ce75420c04])
                (.branch 66
                (.leaf [
                  0x9a0196017e01e2d3b2032a8402189f025e4f6d03])
                (.branch 150
                (.leaf [
                  0x9a01f27e02e2d3b203544f0239182a1b04])
                (.branch 126
                (.leaf [
                  0xce019a015401b2e2d3032a183c035e6d4f03])
                (.leaf [
                  0x3c182d03e2d3ce03846d4f0357483925045e90819f04750c1b2a04,
                  0xb2019a01f25402])
                )
                )
                )
                )
                )
                )
                (.branch 58
                (.branch 218
                (.leaf [
                  0xd0019f0164018e7c02f2750cce04e1102203])
                (.branch 42
                (.leaf [
                  0x8e0168016401e3d49503d0ceb9037c9f968104])
                (.branch 129
                (.leaf [
                  0x8e0168012d01d03e02cebc6b03751bec0c04])
                (.branch 150
                (.leaf [
                  0xd401bc0168013ed0021bf2e303186bc5b604])
                (.branch 182
                (.leaf [
                  0xaa01e164027c8e022d102203f2e3ce0c04])
                (.branch 12
                (.leaf [
                  0xd0019f018e016401687c02c5951803e1102203])
                (.branch 185
                (.leaf [
                  0x64011801f2d4028e7c023ee3c5032210e103])
                (.leaf [
                  0x8e7c02d03e02686b02e11022039f2daa1804f275ec1b04cec5bce304,
                  0x6401d49502])
                )
                )
                )
                )
                )
                )
                )
                (.branch 129
                (.branch 22
                (.leaf [
                  0xec01df015468023b3e028b319a03ce0cbc6b04])
                (.branch 107
                (.leaf [
                  0x7501d0b23e03319a8b032dec1b03d32507ed04])
                (.branch 237
                (.leaf [
                  0xbc0157013101b2680211ce023e3b39032d2a0c03])
                (.branch 37
                (.leaf [
                  0x6854023e3b02cebcd003318b9a03751bec0c04])
                (.branch 12
                (.leaf [
                  0x5401e2d3023b8e029adfd00348393103688bb203])
                (.branch 57
                (.leaf [
                  0xdf01ce7502b28e022d54029a8b680311d3e2d004])
                (.leaf [
                  0x5748023e3bb203755431038e07df032dec1b2a04d3d011ce04,
                  0xe201bc019a8b6803])
                )
                )
                )
                )
                )
                )
                (.branch 150
                (.branch 182
                (.leaf [
                  0xf2e30207ed02b2493b0331289a4f04])
                (.branch 107
                (.leaf [
                  0xd30131013ed0b2037e1b07ed049a4f492804])
                (.branch 40
                (.leaf [
                  0xed01d40168013e01bcd3021be3f203183b39c504])
                (.branch 197
                (.leaf [
                  0xf20131011101b268029a4f4903077e1bed04])
                (.branch 57
                (.leaf [
                  0xdf01b201e31102ed9a4f03f2546803e2d3d04904])
                (.branch 73
                (.leaf [
                  0x680131011801e3bc0242d402ed07df032a1bf203])
                (.branch 237
                (.leaf [
                  0xbc0168013101d44202182a0211e302b23e3b03])
                (.branch 242
                (.leaf [
                  0x1801b23e02df07024f9a310311d3e2d004])
                (.leaf [
                  0xe3bc029a68df0342d4024f315403b23e3b03072a1b0311e2d3d004,
                  0x7e011801])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 57
                (.branch 73
                (.leaf [
                  0xed012d0168df02648b02ce0cf203e395da9004])
                (.branch 109
                (.leaf [
                  0xf2019501e2d302409a022dda5403110ccee304])
                (.branch 237
                (.leaf [
                  0xb268025e64022d2802ce0c1103e395da9004])
                (.leaf [
                  0x75f20cce04688bb2032dda54039a644f40045e7c9f900411e2d02804,
                  0xe301df9502d38e02])
                )
                )
                )
                (.branch 182
                (.branch 16
                (.leaf [
                  0xaa01640128018e7c8b03f2e3ce0c04496db23b04])
                (.leaf [
                  0xf2e3ce0c0448071625045e7c6d8e048b31222804404f493b04,
                  0xb2aa02ed9a023c2d02e1906403])
                )
                (.branch 73
                (.leaf [
                  0x18aa6b038407102a04b9954290042d0c3c1b04e3c5bcda04,
                  0xedec0268df02d4cef203e164318b04])
                (.branch 144
                (.branch 37
                (.leaf [
                  0xce019ad0026b5468033e403b0375ec1b0c04])
                (.branch 237
                (.leaf [
                  0x68013b0157220228b20211ce6b033e0c2a3c04])
                (.leaf [
                  0x8407023e3bb2035748ce6b04755422400416e228d0043c1b0c2a04,
                  0xec01df9a6803d31102])
                )
                )
                (.branch 237
                (.branch 60
                (.leaf [
                  0xc5015e01b2aa0211640257d4e36b04])
                (.branch 107
                (.leaf [
                  0x95015e013eb20231e164032d222803])
                (.branch 170
                (.leaf [
                  0x68016401e33e02285e0242d4c5032231e103])
                (.branch 218
                (.leaf [
                  0xe101b201420111ce0c035e3b640331222803])
                (.branch 12
                (.leaf [
                  0xb26802e15e640331222803c518953b04])
                (.branch 59
                (.leaf [
                  0xbc0168011101e131022a2822035742ceb904])
                (.branch 197
                (.leaf [
                  0x5e015701b2680211b90231e164032d222803])
                (.branch 40
                (.leaf [
                  0x68013e011801e16402bcb99503d4ce57e304])
                (.branch 87
                (.leaf [
                  0x68015e013101bc95023eb2022d2a02116402])
                (.branch 149
                (.leaf [
                  0xce0168015e013e0131012d011164022a22e103])
                (.leaf [
                  0xbc015e011801b26802d442023ee30231e1640311b9ce032d222a03])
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
                (.branch 42
                (.branch 64
                (.leaf [
                  0xe301d3d0027e95d4037c686ddf04b911cee204])
                (.branch 109
                (.leaf [
                  0xe301d3019a31027e9502b9e2ce1104544257d404])
                (.leaf [
                  0x8ed3b20357425403645e4f03d011ceb904319a8b7c04e33b95d404,
                  0xe2019f7e0268df02])
                )
                )
                (.branch 60
                (.branch 107
                (.leaf [
                  0x847e7503d3d0b216049a8b7c035e4f406404])
                (.leaf [
                  0x5484c5037e48aa038b8e6d7c0416d3e2d00475f257d4045e644f4004,
                  0xb201df9a02e31102])
                )
                (.branch 107
                (.branch 34
                (.leaf [
                  0x95015e4f02ec3e027e071b03d316b26404])
                (.leaf [
                  0x5e64e1033ed0b2039f7c9a8b0484751b7e04104f3140040725162804,
                  0xd3019501ec2d02])
                )
                (.branch 40
                (.branch 227
                (.leaf [
                  0x8e01180164d302687c0275b9aa03104002])
                (.branch 185
                (.leaf [
                  0x6401f2d4028e7c0218c50210e1023e403b03])
                (.branch 206
                (.leaf [
                  0x8e016401687c0210e102da9518033e403b03])
                (.branch 218
                (.leaf [
                  0x7c011001f2750c03e1d38e0364403b03])
                (.leaf [
                  0xec3e02687c0264d3e10384bcc503481040031bf2750c04aa18953b04,
                  0x8e01d45702])
                )
                )
                )
                )
                (.branch 87
                (.branch 109
                (.leaf [
                  0x3e019a31022dec02e2d3110395bcc5031b071003])
                (.branch 124
                (.leaf [
                  0xe20195013e012dec026411021b071003d3d0bcc504])
                (.branch 208
                (.leaf [
                  0xec019f0195018e0168016431022d3b0284071b1004])
                (.branch 16
                (.leaf [
                  0xec019f016801d38e02648b02df95c5bc043e3bb203])
                (.leaf [
                  0x9f5e02e21102ec2d1b038ed307039a8b316404c5bc95df043eb23b03,
                  0x84016801])
                )
                )
                )
                )
                (.branch 132
                (.branch 59
                (.leaf [
                  0xec019f01484202688b02e2dfe103d3d0111604])
                (.branch 22
                (.leaf [
                  0xd401e15e0268f2023eec02aa95df039a8b9f03])
                (.leaf [
                  0x8e5ee10348d44203d011e2d304689adf03648bb2039f2d18aa04,
                  0xf20195013eec02])
                )
                )
                (.branch 170
                (.leaf [
                  0xe1644f5e048e072516043eece31b047c228b6d049a31401004,
                  0xd001f26802c5d44203])
                (.branch 16
                (.branch 188
                (.leaf [
                  0x8e0168016401d4757e033e3b028b7cb26d04])
                (.leaf [
                  0x3b8e02ecda3e039f7ef203750cceb904b28b7c6d0495c5e3d404,
                  0x6401df6802d3d002])
                )
                (.branch 59
                (.leaf [
                  0xe211d003751b7e0368dfda03542231e104d307251604ec0cceb904,
                  0xbc018b9f02424802])
                (.branch 185
                (.branch 100
                (.leaf [
                  0xf20118018e07023ee302227cdf0354d4c503])
                (.branch 142
                (.leaf [
                  0x1801f27e023ee3029a312203c5d45403])
                (.leaf [
                  0x1816025e4fe10325077e03c5d454037c6ddf033e40b2039a8b312204,
                  0xf2e302])
                )
                )
                (.branch 223
                (.branch 27
                (.leaf [
                  0xb2015401480111d3029f8b025e644f4004])
                (.leaf [
                  0xd311021848023eb20254f29f032d421603e3ceec0c045e644f4004,
                  0x8b017e7502])
                )
                (.branch 225
                (.branch 66
                (.leaf [
                  0xbc0168011101070118da029a7c9f03b23ed003])
                (.branch 12
                (.leaf [
                  0xd0019f4002dac5951804687c9a032516b203])
                (.leaf [
                  0x11017c6802d03eb203d475f2ce041895dac504409a9f0307251603,
                  0xbc012d01])
                )
                )
                (.branch 22
                (.leaf [
                  0x6d6802f27e0c039a314f4004c595d45404ceecbce3047c8b229f04,
                  0x5e01da3e02])
                (.branch 64
                (.leaf [
                  0xd0bc027c6d68032511e2d304071b7e031895c5da04ec0ce3ce04,
                  0x2d01f2d402])
                (.branch 197
                (.leaf [
                  0xf268022d9f028e4f5e0331229a0364112503751b0c7e04b28b7c6d04,
                  0x701])
                (.branch 12
                (.leaf [
                  0xe2d0026854028e25d303644f5e034818da0331229a037c8b6db204,
                  0x9f019501])
                (.branch 159
                (.leaf [
                  0x68014f01078e02754202483102da3eec1b04e2d011ce046425d3b204,
                  0x9501])
                (.branch 178
                (.branch 27
                (.leaf [
                  0xd4019a015e011101bc480254223103])
                (.leaf [
                  0x9a015e0111012d1802077e02dabce3ec04312254750442ced44804,
                  0xf201])
                )
                (.branch 206
                (.leaf [
                  0x8e013e019a68021895027e2507032d54da03646d5e4f0431228b7c04])
                (.branch 218
                (.leaf [
                  0x7e015e0111d00242f275037c8b226d0407d3258e049a314f6404])
                (.branch 37
                (.leaf [
                  0x68011801e3bc02d03e024f5e6d0354d49503317c8b9a04ec1bf27504])
                (.branch 117
                (.leaf [
                  0x95013e018e0702644f022d1802e3bc4803e2d011d3047c688b9a04])
                (.branch 208
                (.leaf [
                  0x8e014801687c022d1802f2ece303644f310395d4425404071b7e03])
                (.branch 227
                (.leaf [
                  0x7e0118019a6802d38e070354422d03646d5e4f0431228b7c04])
                (.branch 84
                (.leaf [
                  0xe201bc013eec029a8b7c031848028ed311031b7e07035e6d6403])
                (.branch 100
                (.leaf [
                  0xe201950168013e018e0702f2ecbc03227c024842d403182d1b03])
                (.leaf [
                  0xe2d30703f2ecbc036d5e4f8e044842d403182d1b0331228b7c04,
                  0x3e0111019a68027e9502])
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

private theorem ok_Table2Half_c75 :
    checkPm1HalfCert 244
      0x4700e84394820124404008469481250203950609083055e02252409431090 10
      t_Table2Half_c75 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_75`. -/
theorem Table2Half_244_chunk_75 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4700e84394820124404008469481250203950609083055e02252409431090 10 c = true :=
  ⟨t_Table2Half_c75, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c75⟩

private def t_Table2Half_c76 : NatCert :=
  (.leaf [
    0x8576df4d04bccbb9ec044c1c7e9f046c57ce0c04c5b6d46b04,
    0xee01654702f275a1035ddae303])

private theorem ok_Table2Half_c76 :
    checkPm1HalfCert 244
      0x4500884104820124000028000002040601820208030800000000010001000 9
      t_Table2Half_c76 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_76`. -/
theorem Table2Half_244_chunk_76 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4500884104820124000028000002040601820208030800000000010001000 9 c = true :=
  ⟨t_Table2Half_c76, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c76⟩

private def t_Table2Half_c77 : NatCert :=
  (.leaf [
    0xeedcdfca043c2d18da0446374c97045755f02e0411ceb96b04,
    0x9f01eb4d0247659a03ab66e303])

private theorem ok_Table2Half_c77 :
    checkPm1HalfCert 244
      0x148089400440002000800848000000000086000a030c01080600001020000 9
      t_Table2Half_c77 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_77`. -/
theorem Table2Half_244_chunk_77 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x148089400440002000800848000000000086000a030c01080600001020000 9 c = true :=
  ⟨t_Table2Half_c77, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c77⟩

private def t_Table2Half_c78 : NatCert :=
  (.branch 31
    (.leaf [0xecc302ed07841b045b9a374c04])
    (.branch 46
      (.leaf [0xec96029a5b024622027ec31b7504])
      (.branch 126
        (.leaf [0x9a015e01ecab96033c31223704])
        (.leaf [
          0x8475ab031c07ed03c33cec1b04909f5b4c0437342231045e55819604,
          0x2d01f09a0246e102]))))

private theorem ok_Table2Half_c78 :
    checkPm1HalfCert 244
      0x1300200000008000008008441001240200000482010401092600498000080 9
      t_Table2Half_c78 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_78`. -/
theorem Table2Half_244_chunk_78 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x1300200000008000008008441001240200000482010401092600498000080 9 c = true :=
  ⟨t_Table2Half_c78, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c78⟩

private def t_Table2Half_c79 : NatCert :=
  (.branch 57
    (.leaf [0xda01ebce0270110266750c03dfcaeedc04])
    (.branch 72
      (.leaf [
        0x3701eceb0270110284751b0c04dfcadcee04])
      (.branch 102
        (.leaf [
          0xee3702e12a02471102ceebdc034d70dfca04])
        (.branch 206
          (.leaf [
            0xe1010701ee373403da4d2a0370ca31df04])
          (.branch 236
            (.leaf [
              0xdc0157014d0184075d0342373403dfca703104])
            (.branch 52
              (.leaf [
                0xda01654702cadfc503840770030c1b2a4d04])
              (.branch 12
                (.leaf [
                  0xeb01e101470137ab02dac5eedc047031dfca04])
                (.branch 112
                (.leaf [
                  0xeb015d5702c5eedc03ab4237031b2ada03])
                (.leaf [
                  0x110137ab02655d57034d474203eeebca310407842a1b04dcdfdac504,
                  0xe1017501])
                ))))))))

private theorem ok_Table2Half_c79 :
    checkPm1HalfCert 244
      0x580294004420000008000000001000210060208021840292040008021080 9
      t_Table2Half_c79 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_79`. -/
theorem Table2Half_244_chunk_79 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x580294004420000008000000001000210060208021840292040008021080 9 c = true :=
  ⟨t_Table2Half_c79, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c79⟩

private def t_Table2Half_c80 : NatCert :=
  (.branch 85
    (.leaf [
      0xebce022da102da90e3039770edca04660c75f204])
    (.branch 117
      (.leaf [
        0x2d01eb9a8803dfeedcca04e38190da049711468504])
      (.branch 144
        (.leaf [
          0x7001eba102665402dfeedc03ce0c1103979aedca04])
        (.leaf [
          0x11e3ce0c04dfdceeda049aedcaeb045b5e4c66048876859704,
          0x7001f28102465402a1962d03]))))

private theorem ok_Table2Half_c80 :
    checkPm1HalfCert 244
      0x46808940044000000000204c1012200610040483010400000200000021000 9
      t_Table2Half_c80 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_80`. -/
theorem Table2Half_244_chunk_80 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x46808940044000000000204c1012200610040483010400000200000021000 9 c = true :=
  ⟨t_Table2Half_c80, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c80⟩

end ForbiddenDifferences
