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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 50)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c230 : NatCert :=
  (.branch 149
    (.leaf [
      0xecab027a68020a3102b5a13e034322c00384ce0c8904e5f0ea7304,
      0x8b015e014d01])
    (.branch 197
      (.leaf [
        0xb85e02503cb903433126037eaa890c0468f48b9a04ea0af07304,
        0x2201e5b502])
      (.branch 137
        (.leaf [
          0x9af40243c0024db602735e50033c312203a1a4f7e504ea0af0b804,
          0xcb01c701ab01])
        (.branch 182
          (.leaf [
            0x7aaa023c312203ce0ce32604eac70af004f48b9ae504735e503b04,
            0xf80143c002])
          (.branch 229
            (.leaf [
              0xcab80281c00254a7023e3cec034d0cd4034331228404f8503baa04,
              0xab017e017a01])
            (.branch 170
              (.leaf [
                0x4d019a680243c0028f3c3e030aeaf07304f7e3d426048bca223104,
                0xec0184015e01])
              (.branch 184
                (.leaf [
                  0x4d01f48b0254cb680343842203503e3cec04f8e381d404cebca70c04,
                  0xab017e017a01])
                (.branch 212
                (.leaf [
                  0x43b502f49a6803ec3e3c500484a7bcb9040aeaf073048bca312204,
                  0xc75e02])
                (.branch 236
                (.leaf [
                  0xdf4d02b54302546802f88f84035ec73b030a73f081049aca312204,
                  0xa4018b017e01])
                (.branch 12
                (.leaf [
                  0x5401a17af703b543c003c7a43b038bf4680381735eea049aca312204,
                  0xf801df01ab01])
                (.branch 129
                (.leaf [
                  0x5401b5c702df4331034d503b03ce65f726048bf4689a04a13ea7ca04,
                  0xbc01ab017a01])
                (.branch 167
                (.leaf [
                  0xe3abc0033c8f50037a65f703319a8b2204433b26030aeaf07304,
                  0xf401c75e02])
                (.branch 199
                (.branch 132
                (.leaf [
                  0x7a0173014d01c08b02269a023c3e02f4dfcb03])
                (.leaf [
                  0xa17a02df4d02ab3c027e73028bf49a03cec0cb03f8e33e0343312603,
                  0x5401])
                )
                (.branch 60
                (.branch 203
                (.leaf [
                  0xb5015e014d01f8e3029a8b02a17e84034373f003])
                (.leaf [
                  0x7a0154014ddf02735ef003847ea103ca8b9a03f826e3f704c0b54303,
                  0xf401a401])
                )
                (.branch 115
                (.branch 203
                (.leaf [
                  0xf801e301b501a1018f018b0184014d013101])
                (.leaf [
                  0xa40154014ddf02c0b5028b31ca037a8fa103f826e3f704b9bcce8404,
                  0xf401])
                )
                (.branch 203
                (.branch 132
                (.leaf [
                  0xb5018b015e01659a020af0ea034d3b5003])
                (.leaf [
                  0x5e01f88f02b54302abe3027ea1028b31229a044d3b50030aeaf003,
                  0x6501])
                )
                (.branch 132
                (.leaf [
                  0x7a015e01f4df02c0b5020af0ea032665f703503e4d3b04ca8b689a04,
                  0xa401])
                (.branch 154
                (.leaf [
                  0x7e01bc4d025eea02a4b902540a02b5433e037af7a103c0abcee304,
                  0xf801])
                (.branch 38
                (.leaf [
                  0x7e015001eaab02f4bcdf03540af0037a68b903c08b2203cab53ea104,
                  0xa401])
                (.branch 62
                (.leaf [
                  0x7e01f7a402ea8b027a6802c05e0222dff403abceb90354310af004,
                  0xbc01])
                (.branch 192
                (.leaf [
                  0xb9017e01f7f4023ba40254310a03ca4dbcdf04508fa103657a6803,
                  0xea01])
                (.branch 202
                (.leaf [
                  0x8f017e015e01540165a402b9abce033bf850030aeaf0037ae3f703,
                  0xf401])
                (.branch 247
                (.leaf [
                  0x7e01dfbc02abb902b543028f6802503b4d03540af0038b22ea03])
                (.branch 234
                (.leaf [
                  0xf401e3017e015401433102b9cebc03a48fa103504d3b0365687a03])
                (.leaf [
                  0xb54302a48fa103abceb9038b22f40354310af004657a68034d503b03,
                  0x7e015e01f8e302dfbc02])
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

private theorem ok_Table2Half_c230 :
    checkPm1HalfCert 250
      0x191142880104ca113600c9204208a1244080120401120085802004400001400 11
      t_Table2Half_c230 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_230`. -/
theorem Table2Half_250_chunk_230 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x191142880104ca113600c9204208a1244080120401120085802004400001400 11 c = true :=
  ⟨t_Table2Half_c230, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c230⟩

private def t_Table2Half_c231 : NatCert :=
  (.branch 101
    (.leaf [
      0x4ddf025e493b03ca8b1c03cb18b1c0041f3411460437a0ea1904,
      0xf4b502f00a02])
    (.branch 25
      (.leaf [
        0xaaa4b803687a02504d3e0357c0b134049a269d3b0495f7d4cb04,
        0xec01ca018e01e24602])
      (.branch 59
        (.leaf [
          0x34c0028bca1c03b157421f04df68f4cb048811e2f10437a0eae504,
          0xb501f7ec02f00a02])
        (.branch 136
          (.leaf [
            0x46f4024dd402345702ca1cb503a0e568df043c2d0a420418aa95cb04,
            0xec01a401f05e02])
          (.branch 203
            (.leaf [
              0x1cb502735eeab8043c42500346493437048e9d8ba0041f0af06404,
              0xf101c7019a014d01])
            (.branch 184
              (.leaf [
                0x4d3e0237e5f403182d3c50049d688ba0047a57d44204643411f104,
                0xec01e201b18e02])
              (.branch 229
                (.leaf [
                  0xaa95024d3eca03c0b19d8e04d442577a043c2d5018044664341104,
                  0x1c01f1ec02])
                (.branch 241
                (.branch 24
                (.leaf [
                  0xc70146014201735e021cb5029d8b9a6804])
                (.leaf [
                  0x1c014d2602eac7b5032da4aa039a688b03c0b19d5e04423c955004,
                  0x730157014601])
                )
                (.branch 142
                (.leaf [
                  0x57aa029a68ca034637f40364ea0a7304d442a49504182d3c5004,
                  0xe201c7013e0126ec02])
                (.branch 234
                (.leaf [
                  0xaaa4021cf4029d687a03ca4d3e031f34b15704509a95034926f71104,
                  0x4601d4c002])
                (.branch 80
                (.leaf [
                  0x490a027a6802f01f5703ca8b1c0326d4f703a0df37460434b1c09d04,
                  0xa401f4b502])
                (.branch 157
                (.leaf [
                  0x4901ca1c0264c7b503d4424d03f4df3746045718aa033c2d1f0a04,
                  0xec01a4017301])
                (.branch 31
                (.leaf [
                  0xc0b50249370226ec02e2dfd4034dca3e03a418aa9504a08b689a04,
                  0xf4017a017301])
                (.branch 149
                (.leaf [
                  0xec2d027a68024d3e02e20a1c03b157c00373645ef0041146493404,
                  0xb5018b013701])
                (.branch 52
                (.leaf [
                  0xf05e021c0a023e4dca03d47af703aaa42d18048b9a68f404a0b5c703,
                  0xec01df01])
                (.branch 154
                (.leaf [
                  0x4d015ec002aaa4c703463eb5037a5742d404e21c11f7043c0a2d1804,
                  0xec01])
                (.branch 24
                (.leaf [
                  0x4901d44202f48b680373645e03cab53e031c11e2f704df37a04604,
                  0xec01c701])
                (.branch 226
                (.leaf [
                  0x7a01370126ec02ca8b6803b157c003c7645e034d3ea0033c2d4203,
                  0xb501a401])
                (.leaf [
                  0xb15ec0034926f71104a04d3e03df3746f4040af064c7047a57d44204,
                  0xb501736802a4aa028b1cca03ec3c2d03])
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

private theorem ok_Table2Half_c231 :
    checkPm1HalfCert 250
      0x93142480100c81012204112420490004080130408122445890204093020400 11
      t_Table2Half_c231 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_231`. -/
theorem Table2Half_250_chunk_231 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x93142480100c81012204112420490004080130408122445890204093020400 11 c = true :=
  ⟨t_Table2Half_c231, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c231⟩

private def t_Table2Half_c232 : NatCert :=
  (.branch 150
    (.leaf [
      0xe37a022ac30250654203f7115b1c049dc0b103493b3e03268f181b04,
      0x7e015401c7b502])
    (.branch 27
      (.leaf [
        0x3ba4c703574c02b1ab9d8804345b114904540af01f04815e736404,
        0xf701b5018b016101])
      (.branch 177
        (.branch 62
          (.leaf [
            0x7a012601c7a4028b6402542d0a031c11f703])
          (.branch 80
            (.leaf [
              0xb501a4018b017a0161010a014926f703544c1c03])
            (.leaf [
              0x6101c7a43b037aa18f03544c1c030a736403ec653c2d04492611f704,
              0xf801b5018b01])))
        (.branch 60
          (.leaf [
            0xc7a402a17a57039d8b88c00473645ef004615b1c4c04492611f704,
            0xb5017e015401f8e302])
          (.branch 100
            (.leaf [
              0xa13e2a039d7af703c0ab494c04a42d188f0426cee3ec040cb9425704,
              0xf801541c02])
            (.branch 192
              (.leaf [
                0x2601c7a465037e5b0a037aa18f033b733e031f1c11f704500c422d04,
                0xb90154012a01])
              (.branch 12
                (.branch 76
                (.leaf [
                  0x3401f8d502a4a1027a3b1803c71f88f704])
                (.leaf [
                  0xa481029d8bd503541c02ab887361047a3b18035b344903c71f5ef704,
                  0xf801b5a102])
                )
                (.branch 247
                (.branch 115
                (.leaf [
                  0xb901b5018f018bc302544257032a182d03])
                (.leaf [
                  0xd58b028f81023457022a3e02540af042047e61c34c043b50182d04,
                  0xb501b9ab02])
                )
                (.branch 62
                (.leaf [
                  0x815e02541c0234261103d58bc3037a1857032da4b903420af01f04,
                  0xc7017e01ceab02])
                (.branch 17
                (.branch 45
                (.leaf [
                  0xc701ab018b018101c3b50257f0025e614c03])
                (.branch 240
                (.leaf [
                  0xb50165013b01d58b02a18fa403614cc303])
                (.leaf [
                  0x65010a01d58b022aa1023b5ec70354574203a48f8118047e61c34c04,
                  0xb501ab01])
                )
                )
                (.branch 45
                (.leaf [
                  0xc7b50257cee3038bc3027a9d880381735ef00434492603611c5b4c04,
                  0xf801ab01])
                (.branch 87
                (.leaf [
                  0x8b01c7b5022aec02a48102269d88030a5b1c0361d5c30373503b5e04,
                  0xf801ab01])
                (.branch 129
                (.leaf [
                  0xab34022aa102c73b5003d58bc303615b1c037a9d8803ce2665ec04,
                  0xb5015401])
                (.branch 38
                (.leaf [
                  0x7a015401ab7302d58bc30350c7b9032aa1027e611c4c040af01f4204,
                  0xb501a401])
                (.branch 80
                (.branch 76
                (.leaf [
                  0xd501ce01a40134012a017ae3020af01f03])
                (.leaf [
                  0xb501a401f02a027ae302d58b9d037e61c3034934ab03540a1f1c04,
                  0xce01])
                )
                (.branch 171
                (.leaf [
                  0x5e015401f88f022aa10265a4c7038bd5c3037e0a5b1c047a3b1803,
                  0xb501])
                (.branch 76
                (.leaf [
                  0x34012a01f8d5e303c7b902a18f02183ba40365ec7a03f00a1f4204,
                  0xce018801])
                (.branch 199
                (.leaf [
                  0x54019d8b02f81802cee3024934022aecc30342a17a03611c5b7e04,
                  0x7301])
                (.branch 66
                (.leaf [
                  0xb5018f0149019d8b88037e1c5b0318f83b03ec2ac30373615ed504,
                  0xe301])
                (.branch 126
                (.leaf [
                  0xb5018b0154012a018fa4025ed502b9ceec033bf8180388659d7a04,
                  0xe301])
                (.branch 213
                (.leaf [
                  0xb5013b01ceb902f02a02345b02a48fa10388657a031c540a1f04])
                (.branch 122
                (.leaf [
                  0xf801ce01b501a4018b01493402f0541f0361735e032ac3020a5b1c03])
                (.leaf [
                  0x349d0273886503611c5b03a4188f032aecc303495e3b03541f0af004,
                  0x8b01f8e302b5a102ceb902])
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

private theorem ok_Table2Half_c232 :
    checkPm1HalfCert 250
      0x181100800204089022208122040890244080032489112045810244099021400 11
      t_Table2Half_c232 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_232`. -/
theorem Table2Half_250_chunk_232 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x181100800204089022208122040890244080032489112045810244099021400 11 c = true :=
  ⟨t_Table2Half_c232, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c232⟩

private def t_Table2Half_c233 : NatCert :=
  (.branch 62
    (.leaf [
      0x8b6802a42d0295f7d4260437c3d504047a11aab904221cf48504,
      0x3401cebc02])
    (.branch 236
      (.leaf [
        0x8f6802342204034c4d6103aa3ba495044937465b041c8b768504,
        0xd401ca018801a0b502])
      (.branch 133
        (.leaf [
          0xcbb9bc03d5a0c303a18fd403a7aa89ce04c5b6a49504043c2d1b04,
          0xe30165015b4c4903])
        (.branch 149
          (.leaf [
            0xb5c302611c2203a12d1b03897a88110437464c5b04d504768b04,
            0xce0168014d01493402])
          (.branch 27
            (.leaf [
              0xf7881103ca2261033bd4a4c504b5f4aa03a0688b890449375b4604,
              0xbc0176014c013401])
            (.branch 137
              (.leaf [
                0x504d02c5c3cb03223cd504045b4c1c6104b6a4a1f7043449463704,
                0xf40176012d01])
              (.branch 203
                (.leaf [
                  0xe3d502886502b5a1a003468b76033b3c5003611c4c5b040422493704,
                  0x8f014d013401])
                (.branch 91
                (.leaf [
                  0xa18f0276d502656802b9a7bcce043baa7a0322042d3c04b6a4d4c504,
                  0xe301c3018801])
                (.branch 197
                (.leaf [
                  0x68a002611c76033cb92d5004f44c468b04342649110437d5042204,
                  0x8801b5aa02])
                (.branch 60
                (.leaf [
                  0xa04602e3d47a0376614d03f44c1c8b04b6a7a1b504492611f704,
                  0xca018801aaa402])
                (.branch 247
                (.leaf [
                  0x3401b5a002d5612203768b68033baa502d04bc4da7ca044cc3374604,
                  0xb9018f01])
                (.branch 170
                (.leaf [
                  0xc3a002761c02e3d426038fb668034c614d03344946370422d5048b04,
                  0xca018801])
                (.leaf [
                  0x8849261104d504768b04e33bd47a044dcaa7b6043422374604,
                  0xa401686502c361a003cebcb903f4b51c4c04508f2da104])
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c233 :
    checkPm1HalfCert 250
      0x90100800304c281260049300208b2004400122080132405890204418020010 11
      t_Table2Half_c233 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_233`. -/
theorem Table2Half_250_chunk_233 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x90100800304c281260049300208b2004400122080132405890204418020010 11 c = true :=
  ⟨t_Table2Half_c233, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c233⟩

private def t_Table2Half_c234 : NatCert :=
  (.branch 31
    (.leaf [
      0x7ab90207ede203d5c337040426d4ce03aaa495180485689a8b04,
      0xea01c001f4bc02])
    (.branch 4
      (.branch 170
        (.leaf [
          0xc001680142d402311cde0326e59a8504])
        (.leaf [
          0xbcf402261102de54311c0442abced40468e59a8504a495c7b904,
          0xe2017e017a01c0b802]))
      (.branch 133
        (.leaf [
          0xabce02ed077e038118c003575442d4042d19ea0a04a496b9aa04,
          0xe201d50131c302bc95c703])
        (.branch 150
          (.leaf [
            0xbcc702d45442039a68f4e50418c0b103b83126f7047e07ed1c04,
            0xe201de01c3ea027a1102])
          (.branch 234
            (.leaf [
              0xf49a6803343126038e7a11f7047e07de1c04a4b9aa9504cec0b15704,
              0xbc01d45402])
            (.branch 170
              (.leaf [
                0x342202420a02d4f72603edde1c03071937038eb1c05e0464319a8b04,
                0xd5c302e56802])
              (.branch 177
                (.leaf [
                  0x7a680237f402261102deed07032d0a5403c7a4f7e5048b22191c04,
                  0xe2016401b89502])
                (.branch 229
                (.leaf [
                  0xc3b802819502078e027a57d44204311c22540434647e03de18d5c004,
                  0xab012d011101])
                (.branch 28
                (.leaf [
                  0x2d1802ab34370395269a03c7645ed504d4ce57c00481a4b94204,
                  0xc301bc017a6802])
                (.branch 66
                (.leaf [
                  0xc37e0226110218c002f7e2f403ed078e03d5c75eb80464319a8b04,
                  0xbc0168012201])
                (.branch 192
                (.leaf [
                  0x7a68026411022d5402f7e2f40326319a0319070a03b9a4c79504,
                  0xbc013701ed7e02])
                (.branch 149
                (.leaf [
                  0x7a68020ae202225702d55ede038e113403c364318b0407371903,
                  0xed012d01ceab02])
                (.branch 25
                (.branch 212
                (.leaf [
                  0xbc01edde0268b902348e02c3b8319a04])
                (.leaf [
                  0xa48102e23402685402f77a8e03edde7e0357ceb9039a2631b804,
                  0xbc01d5c302])
                )
                (.branch 49
                (.leaf [
                  0xab8e0268f4022da41803ed077e03d55ec7037a57d403e211ceb904,
                  0xbc018101])
                (.branch 185
                (.leaf [
                  0xd454028e3402180a025ef72603c38bd56404edde077e04f49a223704])
                (.branch 212
                (.leaf [
                  0xb801680137c3021134022d180a038eed0703645ec70322f48b9a04,
                  0xde01bc01])
                (.branch 222
                (.leaf [
                  0xbc01c3b8027a68022da402348e023722f40381640a0326ce11f704,
                  0xe201])
                (.branch 34
                (.leaf [
                  0xab016801ede202c36402187a02a4b8025e8e027e070a0326ce11f704,
                  0xbc01])
                (.branch 100
                (.branch 247
                (.leaf [
                  0xed01bc01ab0168015718023707022d5402])
                (.leaf [
                  0xe201bc01b801ab017a680257540237f4028e07ed0326ce02a42d1803])
                )
                (.leaf [
                  0xd5c7b85e04f4689a8b04a42d1803077e0a0354c3370326ce11f704,
                  0xbc018101ede2027a5702ab8e3403])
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

private theorem ok_Table2Half_c234 :
    checkPm1HalfCert 250
      0x9024244030408913020c100460482244000110409000040092204493020490 11
      t_Table2Half_c234 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_234`. -/
theorem Table2Half_250_chunk_234 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x9024244030408913020c100460482244000110409000040092204493020490 11 c = true :=
  ⟨t_Table2Half_c234, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c234⟩

private def t_Table2Half_c235 : NatCert :=
  (.branch 60
    (.leaf [
      0xb15702b546a003edca8b9a0454aaa789046461767e0443c0de4c04,
      0x73014d01])
    (.branch 76
      (.branch 12
        (.leaf [
          0xed01a0013b1802766802346402ca22d503])
        (.branch 45
          (.leaf [
            0xa001bcb102ed7602643402caa7896804])
          (.branch 137
            (.leaf [
              0xed01b1010a01223402d5766403501b4203])
            (.leaf [
              0xa0013b017668020a640234b14203ca22d5032aaabca7048f501b1804,
              0xed01b901]))))
      (.branch 12
        (.leaf [
          0xedca61031918ea03c043b503a0689a8b043446372204d573647604,
          0xab01810154013b01])
        (.branch 100
          (.leaf [
            0x22ca02a0370703b9b1ab03de544257042a182d1b04bcaaa78904,
            0xed01c0018f6802])
          (.branch 34
            (.leaf [
              0xa018f6802c3b5a003b1ab4203b9aaa7890476ed077e044d18501b04,
              0xde01bc013b01])
            (.branch 24
              (.leaf [
                0xab423403cab5ed03b9bca703a09a8b680496734361043746077604,
                0x7e0154c302])
              (.branch 118
                (.branch 45
                (.leaf [
                  0xde01c3a002b1345703cabca78904])
                (.leaf [
                  0xa0013b0154de022ac30296190a038f501b0334b1574204bca7aa8904,
                  0xca01b901])
                )
                (.branch 66
                (.leaf [
                  0x8f01c0b5023b73027e46070368ca9a8b04a0c3d561042aaaa78904,
                  0xed01bc019601])
                (.branch 126
                (.leaf [
                  0x5401b9ab96033b5002bc2a4d03b5c043039a688bca043719eaa004,
                  0xd5018f01])
                (.branch 137
                (.leaf [
                  0x46019a73024d1b5003de6107ed043734ab03962d0a190443c0c3d504,
                  0xea01b101])
                (.branch 150
                (.leaf [
                  0xcabc02503b0254deed03c0b1c303a74d2a1b04a04607b5048f689a03,
                  0xea01])
                (.branch 195
                (.leaf [
                  0x68013b01ab3402578f02ed07de03bc4da7ca04190a7303502db9aa04,
                  0x8101])
                (.branch 115
                (.leaf [
                  0x37018f2d02bcb9b103edcade8b04aa545703a04607b504a74d2a1b04,
                  0xc001])
                (.branch 160
                (.leaf [
                  0x8f013b01b1bc020a8102edde54031b2aa7034334c05704502db9aa04,
                  0xca01])
                (.branch 222
                (.leaf [
                  0x68013b010a01463402ea193703a74dbc2a04aab981038f501b2d04,
                  0xb101])
                (.leaf [
                  0xb5074603eaab1937042abca7aa04d54361ca048f502d1b04,
                  0xed01b981024d3b02540a029a8b6803c03457b104])
                )
                )
                )
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c235 :
    checkPm1HalfCert 250
      0x24004020040912220c8104408a02404801120091304c189024040b001480 11
      t_Table2Half_c235 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_235`. -/
theorem Table2Half_250_chunk_235 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x24004020040912220c8104408a02404801120091304c189024040b001480 11 c = true :=
  ⟨t_Table2Half_c235, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c235⟩

private def t_Table2Half_c236 : NatCert :=
  (.branch 154
    (.leaf [
      0xf1bca7034611e203c0181b031c07b5037ae3d489042a4db6c504,
      0xeac7027e7002544202])
    (.branch 181
      (.leaf [
        0x3154023b4902654250032abcb10311e29d034d181b2604f17ad4c504,
        0xe3017e018f6802])
      (.branch 197
        (.leaf [
          0x899d024631a0031bed1c03e568f485047e077076042649115b04,
          0xde015001eab802])
        (.branch 226
          (.leaf [
            0x7a3b0242de02bc2ab103b8cac7037668850354c3310326181b4d04,
            0xc001a001a77e02])
          (.branch 27
            (.leaf [
              0xcaf1bc03eae5a003d45489033bb8c7035b114946047668708504,
              0xf401de9d02b13102])
            (.branch 112
              (.leaf [
                0x50420246f402c0e3d403eac7b8031c54de03b62aa7bc0418897a8f04,
                0xf101e5019d01])
              (.branch 137
                (.leaf [
                  0xf4f102dec702b18502504d420349e55b03c33146b804ed071c7604,
                  0xea01c001b601])
                (.branch 133
                (.leaf [
                  0x8fc702659d02495b7e032a1802a7bcf10331c3a0035442d4b604,
                  0xea01e3c00207ed02])
                (.branch 182
                (.leaf [
                  0xdec0e30350c7029d7a3b034631c3a004ed1c0776044926e55b04,
                  0xea01f4f102])
                (.branch 91
                (.branch 122
                (.leaf [
                  0xc00154010701bca72a03eac7760331b8c303])
                (.leaf [
                  0xea42028f18025431c303bca72a03689d760365f1d4033bc7b803,
                  0x701e3c002])
                )
                (.branch 184
                (.leaf [
                  0xa09d0250180254d442037e07de0376e56803f1e3117a04bca72a4d04,
                  0xf401b101])
                (.branch 118
                (.branch 241
                (.leaf [
                  0x5001c3b12a03de544203263b1803])
                (.leaf [
                  0x1101deca02a0c302495402a72abc0365504203268f1803e33b7ad404,
                  0xf401b101])
                )
                (.branch 212
                (.leaf [
                  0xeae502501802491102a72abc03cac76803edde071c04c33146a004,
                  0xf4019d01])
                (.branch 222
                (.leaf [
                  0xb1017a01508f0246a0c303263b02bca72a4d044911f1036568e503,
                  0xf401ea01])
                (.branch 229
                (.leaf [
                  0x4201f1caa70346077e0354311c033b18504d049d7a11032ac3b103,
                  0xc001])
                (.branch 241
                (.leaf [
                  0xc00142ea02689d0250c702467e0703311c54032ab1c303263b4d1804,
                  0xed01])
                (.branch 24
                (.leaf [
                  0xe3014201a09d02491102caa7bc037e07ed1c0465c768035431c34604,
                  0xf401])
                (.branch 70
                (.leaf [
                  0x2601ea4202ca1ced03e3c0b1038f50c7039d7a6865042abca74d04])
                (.branch 104
                (.leaf [
                  0xea01c001bc01310111e302504d4203ed7e071c04493b26032ac3b103])
                (.branch 28
                (.leaf [
                  0xe3018f01a7bc02eaa0c703c3c0b103657a9d034d50420349263b03])
                (.branch 38
                (.leaf [
                  0xf401c0017a0154017e07ed03504202cabca703eaa0c7032ab1c303])
                (.branch 177
                (.leaf [
                  0xf4018f016501eaa002544902117a02caa74d0307ed023b50c703])
                (.branch 77
                (.leaf [
                  0xf401ea01e3018f0149c00265c702ed077e035431c303119d7a03])
                (.branch 199
                (.leaf [
                  0xf401e3014201a72a0249c002ed077e039d7a1103c3315403])
                (.leaf [
                  0xeaa002493b027e07ed03654250032aa7bc035431c303119d7a03,
                  0xf401ca018f01e3c002])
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

private theorem ok_Table2Half_c236 :
    checkPm1HalfCert 250
      0x12242c401004a9116200812400822044410120081122440802044019020080 11
      t_Table2Half_c236 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_236`. -/
theorem Table2Half_250_chunk_236 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x12242c401004a9116200812400822044410120081122440802044019020080 11 c = true :=
  ⟨t_Table2Half_c236, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c236⟩

private def t_Table2Half_c237 : NatCert :=
  (.branch 28
    (.branch 129
      (.leaf [
        0xd501a1013b01ab3402bca74d0346c3a003])
      (.branch 177
        (.leaf [
          0xea014901a74d028fa1023bf8024637a003])
        (.leaf [
          0x4d01a18f02c346a003cbb9bca7043b18f803ab3449c004ea3704d504,
          0xe3015e01])))
    (.branch 55
      (.leaf [
        0xa1b5ca031f0a7e03cbb11803b911f8032a4dbca7046143c0de04,
        0x8f01ed8b02e33b02])
      (.branch 222
        (.leaf [
          0xf422028fa102cbb9b18104bc4da72a0411344946040a19ea0404,
          0x76013b01c3a002])
        (.branch 70
          (.leaf [
            0x8ff802ed61ca03ea19ab032a4dbca7045ed5c0b1040a04811804,
            0xe301a101cbb902])
          (.branch 4
            (.leaf [
              0x54311f03abc0e30385f4b503cbb911037e615b4c044d2abca704,
              0xf83b02a18f02])
            (.branch 192
              (.branch 10
                (.leaf [
                  0xf401b901a0013b01edca028fa1021185022abca74d04])
                (.branch 77
                (.leaf [
                  0xf401ea01b9015431028fa1027e07ed031f111903])
                (.branch 161
                (.leaf [
                  0xea015b01bcb902853b0254310207ed021f191103])
                (.branch 25
                (.leaf [
                  0xb9018f017e01853b02543102ed5bca032abca703])
                (.branch 91
                (.leaf [
                  0xea01b9018f010701853b0254311f03bca72a03])
                (.leaf [
                  0xf401ca01b9018f013b01eaa002118502541f31037e07ed032abca703])
                )
                )
                )
                ))
              (.branch 76
                (.branch 177
                (.leaf [
                  0xa0018f013b0122010a01ed7602caa7a10311f802])
                (.branch 202
                (.leaf [
                  0xa0018f0176013401e33b022a1f020a1802b911f803])
                (.branch 248
                (.leaf [
                  0xa0010a01cbbc02857602a12a0234221f3104])
                (.leaf [
                  0xe3d502a1a002853b023176022a2202cbb9bca7040a18021f341103,
                  0xed018f01])
                )
                )
                )
                (.branch 177
                (.leaf [
                  0x768b028fa1023b4d02540a4903edeaf803ca61432204a01907b504,
                  0xf401a7011101])
                (.branch 34
                (.leaf [
                  0xe3ab02a18f02cbbca7035bb5a0033b184d03ed76077e04b911f803,
                  0xc3015e010a01])
                (.branch 97
                (.leaf [
                  0x2a01344902f8e33b03f4b5a103cbbcb9a7041f1911030aea188104,
                  0x8f018b015401])
                (.branch 181
                (.branch 129
                (.leaf [
                  0xab0154013b011101d58b02bc2a4d03343102])
                (.branch 31
                (.leaf [
                  0xe3018f018b014d0149d502cbb9bc033bf81803])
                (.branch 73
                (.leaf [
                  0xe3018b31028ff802cbbcb9034d2a1803])
                (.leaf [
                  0x8b01e3ab027e34025ed502540a3103cbb911034d2abc033bf81803,
                  0x8f01])
                )
                )
                )
                (.branch 73
                (.leaf [
                  0xf4a102b9cb0285ca0207ed76038f18f8032a4dbca704c3a0318b04,
                  0xea01e3011f01])
                (.branch 234
                (.leaf [
                  0xa18f0254cb02077e02853b025bf40231ca02431f3411042a4dbca704,
                  0xe301b901])
                (.branch 31
                (.leaf [
                  0xc3d5028fa102b9cb02ed0776033b18f803a05b8b03bca74dca04,
                  0xe301f48502])
                (.branch 202
                (.branch 129
                (.leaf [
                  0xf401ab0154013b012ac30211340207a01903])
                (.branch 25
                (.leaf [
                  0xb9018f01760154012ac302347e02e33bf803])
                (.branch 248
                (.leaf [
                  0xf401a00176015e0154012a0134ab020a7e0703])
                (.branch 7
                (.leaf [
                  0xf401e3018f015e01c35402b9ab02183b02341102])
                (.branch 171
                (.leaf [
                  0xf4018f017e01540111015e3b022ac3020a1802])
                (.branch 24
                (.leaf [
                  0xf401e301b901a0015e017e760254c302341102])
                (.branch 126
                (.leaf [
                  0xf401e301a0018f0154012a015e3b02b91102])
                (.leaf [
                  0xf401e301b901a0018f017601540a025e3b022ac302341102])
                )
                )
                )
                )
                )
                )
                )
                (.branch 118
                (.branch 203
                (.leaf [
                  0xa0018f0134015e19022aa102f8e33b030a5b02])
                (.leaf [
                  0xa0018f0154c302e3bc025e3b02345b02a72aa103190a1803b911f803,
                  0xf401])
                )
                (.branch 248
                (.leaf [
                  0xa1015e01cb540243343103bc4d2a03f48b85030719a0030a7e5b03,
                  0xab01])
                (.branch 91
                (.leaf [
                  0xab0185015401a12a021907023be3024331c303cbb9bca7048f811803,
                  0xd501])
                (.branch 24
                (.leaf [
                  0x5401e3ab0207ed025e8502b9bc02a17ea70343341103a08bc33104,
                  0xf401])
                (.branch 160
                (.leaf [
                  0xf401e3018f012a01ed5402855e3b03cbb9a7bc04433411037e0a8103])
                (.branch 126
                (.leaf [
                  0x8f015e01e3ab025431022abc0243d502f48b19034d853b03cbb91103])
                (.branch 203
                (.leaf [
                  0x8f015e01e3ab02ed8b022aa10234310243d5024d853b030a071903])
                (.branch 25
                (.leaf [
                  0xed01b901a101e3d502c35402853b028f810234314303bc4d2aa704])
                (.branch 133
                (.leaf [
                  0xbc018f01ed0702abb902d5c3430381e30254310a03a1a72a03])
                (.branch 42
                (.leaf [
                  0xf401ed01b9ab028f8102d58b023b5e0234430211e302540a3103])
                (.branch 49
                (.leaf [
                  0xd501b9ab02f4a102ed07028f81023b5e024dbca70311e302])
                (.leaf [
                  0x5e3b0234ab028fa10207ed020a8102d5c343034dbca70311e302,
                  0xb9015401f48b02])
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

private theorem ok_Table2Half_c237 :
    checkPm1HalfCert 250
      0x110240840200c09122208830000882240400002481032480892040493020490 11
      t_Table2Half_c237 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_237`. -/
theorem Table2Half_250_chunk_237 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x110240840200c09122208830000882240400002481032480892040493020490 11 c = true :=
  ⟨t_Table2Half_c237, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c237⟩

private def t_Table2Half_c238 : NatCert :=
  (.branch 25
    (.leaf [
      0x764602432602b8a4a18f04ca61deed0454a76889045095aa3b04,
      0xf801e2014d01ec7a02])
    (.branch 181
      (.leaf [
        0x7311028f7a6803543722033b95f826040ae2f149043c2d1b5004,
        0xec01a4018b01614d02])
      (.branch 59
        (.branch 28
          (.leaf [0xf101688f02a1eca703ea37e5a004])
          (.leaf [
            0xf4372203546802eca71ba1044cde6107040ae2f103768beae504,
            0xa0018f011101edca02]))
        (.branch 229
          (.leaf [
            0xf1ec7a0307de0254aa89a70422611cca043c2d501b044664431104,
            0xf8014d01b89502])
          (.branch 28
            (.leaf [
              0x7a680249260273ea6403a12dec03f8aa89a7044637a0033c95508f04,
              0xf1014d01c7a402])
            (.branch 234
              (.leaf [
                0x7af102de6107035495aa03501ba18f0426494311048968caa704,
                0xa4014d01f44602])
              (.branch 143
                (.leaf [
                  0x11ec02764d020a0702aaa75403eddeca8b046473436104494c374604,
                  0xa001f42202])
                (.branch 70
                (.leaf [
                  0xa17a024d26023c0a02edde6103c7a4aa9504ec2d1b50048968caa704,
                  0xf801f1017301])
                (.branch 170
                (.leaf [
                  0x2201766802261b4d030af14903eddeca8b043c3707036473436104,
                  0xec01a0014c01])
                (.branch 202
                (.branch 17
                (.leaf [
                  0xa401a00176011b01f44c02540a2d033c370703])
                (.leaf [
                  0xa0017a01f826024cf4027664730354490a03ec2d1b50043c370703,
                  0xe201a401])
                )
                (.branch 236
                (.leaf [
                  0x2201a04d0276688b03540a49034c073703b8a495c7046461437304,
                  0xf801e201])
                (.branch 76
                (.leaf [
                  0xede202640a027aa102766802f826118904b8a495c7043c2d1b5004,
                  0xa701a0012201])
                (.branch 80
                (.leaf [
                  0xb8017a01a7a4024326020af10276ed610704a08b8968043722495404,
                  0xf401de01])
                (.branch 10
                (.leaf [
                  0xa495027637027aa1021126f803226143034da71b03a08b688904,
                  0xf401edde02])
                (.branch 34
                (.leaf [
                  0xde01a095027a680264f102b8a4a10376ed0703f8268911044d1ba703,
                  0xe201])
                (.branch 104
                (.leaf [
                  0xf801e201644d0237f102b8a495031b2da103de6107ed044943112604])
                (.branch 17
                (.leaf [
                  0x5401f4a102de8b024da70237a0023c2d1b03c7b8a4950476ed610704])
                (.branch 27
                (.leaf [
                  0x7601f4e202de5402a0898b03b8a4c7950449f137037364614304])
                (.branch 118
                (.leaf [
                  0xf401de01b801a0017a013c0149e2f103f82689032da4a10354a79503])
                (.leaf [
                  0x73436403f4e2a10354a78903edde0761044937f103c7b8a49504,
                  0xf8017a01a08b023c2d024d2602])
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

private theorem ok_Table2Half_c238 :
    checkPm1HalfCert 250
      0x1123424400004800120049300208a000448011200113248188020441a020480 11
      t_Table2Half_c238 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_238`. -/
theorem Table2Half_250_chunk_238 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1123424400004800120049300208a000448011200113248188020441a020480 11 c = true :=
  ⟨t_Table2Half_c238, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c238⟩

end ForbiddenDifferences
