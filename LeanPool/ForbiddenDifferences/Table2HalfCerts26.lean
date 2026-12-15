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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 26)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c106 : NatCert :=
  (.branch 213
    (.branch 240
      (.leaf [0x68011c01cec55c03aaa4953b04])
      (.branch 66
        (.leaf [0xc4aa029a3b026d68e5037e071ced04])
        (.branch 10
          (.leaf [
            0xed01c5ab02689a02575cce03a4953baa04])
          (.branch 31
            (.leaf [
              0x9a6802cec55c03ed07c903aaa4953b04])
            (.leaf [
              0x5401cec95703ab1910036d68e5033b5cc503c4071ced047e8195aa04,
              0xa4019a01])))))
    (.branch 240
      (.branch 132
        (.leaf [
          0x5c011c016c3c02a98b68033baaa49504])
        (.leaf [
          0xaaa4da03ce75c3035c3be3c5040d1c7603956c3c5d04b48b04a904,
          0x68014f01252202]))
      (.branch 4
        (.branch 197
          (.leaf [
            0xaa01f2c902e56802b8109a03de7e1c1f04])
          (.branch 222
            (.leaf [
              0xce5c02b81002da68e503a4953baa04])
            (.branch 149
              (.leaf [
                0xf2015c011001e568021cc41f03abcec0c904])
              (.leaf [
                0x7e1c02f26ce3039a68e5035442101f04c0abcec904b8a43baa04,
                0xda015c01c7c402]))))
        (.branch 31
          (.branch 227
            (.leaf [
              0xaa019d6802ed0702eac3b403767c9a8b04])
            (.leaf [
              0x5cc502f2eaedc904aaa4953b0468da5d03b4c384ce049a8b7c7604,
              0x6c010701c09d02]))
          (.branch 192
            (.branch 10
              (.leaf [
                0xed015c01b48402689a02aaa4953b04])
              (.leaf [
                0x9a68025c425403c4d6c7e5047e071ced043baaa49504b43c192804,
                0xea016c01968402]))
            (.branch 109
              (.leaf [
                0xe3cef203545caa031907c9b404c5daa49504395d485704103cab4204,
                0xc401a99a027e2502])
              (.branch 129
                (.leaf [
                  0xceab75035c3b9d03e519d6c70425394857048ba99ac304c4ed1cde04,
                  0xb801685402c90702])
                (.branch 171
                (.leaf [
                  0x225702a495da0307ed7e039a8b7ce5040a1c4f5404b83bc7d604,
                  0xc4c302f268025e5c02])
                (.branch 126
                (.leaf [
                  0xc4e502545c42039d9a8b68043be3c5a4043c192210044f5ed6c704,
                  0xda01eab8a903ce9602])
                (.branch 16
                (.branch 227
                (.leaf [
                  0xc401680175aa02eab428031c7c8b7604])
                (.leaf [
                  0xb17cb403da685d03c9c4de1c04a4953baa0428e58b7604f26c57ce04,
                  0xea017501c55c02])
                )
                (.branch 222
                (.leaf [
                  0x22ea1903b8a43b0368e57603b4ceb1c30495daaa96040a285d3c04,
                  0x4f012501c55c4803])
                (.branch 79
                (.leaf [
                  0x220d02c5a4e3038b687ce504250748390495daaa96043cb4ce4204,
                  0x5c01f27502c4c902])
                (.branch 66
                (.branch 124
                (.leaf [
                  0xda010701c4c302b8a9aa036ce35d03])
                (.branch 118
                (.leaf [
                  0xc301aa96026c2202e35dda03b83b5e03])
                (.branch 139
                (.leaf [
                  0xaa016c0107c4025eb83bc704e3da845d04])
                (.branch 94
                (.leaf [
                  0xe301aa016801229a02edc4071c04c3da8403])
                (.leaf [
                  0x3b019d68026c2202ed071c03e3da845d04aac7d6c404c3b8a99a04,
                  0xe5019601])
                )
                )
                )
                )
                (.branch 93
                (.leaf [
                  0x9dc90296227503b1a9c3b4040de5c4ed04aa3ba4c704768b9a7c04,
                  0xf201c501d6b802])
                (.branch 118
                (.leaf [
                  0xb45e02f2e3ce03da54c5c304aa95a43b042219963c045748b16c04,
                  0x3901b80a02])
                (.branch 34
                (.leaf [
                  0xaace029d5e5c0368dae5030a07c9c404953bb8d604b148c5e304,
                  0xed01c301a4f202])
                (.branch 180
                (.leaf [
                  0x68f202e50ded03c5e3da031c0ad6c4045c57394804c73b95a404,
                  0x6c012501b8aa02])
                (.branch 237
                (.leaf [
                  0x28c302a496da03b19d5e03395c57aa04953be3c504190a3c6c04,
                  0xce01c76802])
                (.branch 195
                (.leaf [
                  0x5c01e50d029d6802aaa4953b041c07190a044857e36c04d6c75e7c04,
                  0xf2019601])
                (.branch 199
                (.leaf [
                  0xf2e3023cda025c54029a8b28031c39072504ce759684046cb1485704,
                  0x9d01])
                (.branch 108
                (.leaf [
                  0x54da02c907c403b8a9ea03259684039d9a68035c3baa038b7cd61c04,
                  0xe501])
                (.branch 150
                (.leaf [
                  0xeab8029db102071c026854f203e5d6c428040da99a0339c55c3b04,
                  0xe301])
                (.branch 28
                (.leaf [
                  0x8401aaa402683c029a28e503f2b157ce049d5e5c3b0495dac5e304,
                  0xea01])
                (.branch 229
                (.leaf [
                  0xf201a901c55c023c07c9039db10284755403b8aa953b042557483904])
                (.branch 59
                (.leaf [
                  0xda01cec902a968022819ea8b047584540325b14857040dc40a0704])
                (.branch 87
                (.leaf [
                  0xc401a401ea5e0284c5023c07028b689d7c049a95b8a90428190ad604])
                (.branch 170
                (.leaf [
                  0x8b015e01f2c902253c02c5e3b1030d0784030a2819ea04689d9a7c04])
                (.branch 177
                (.leaf [
                  0xea017501c4c902688b025c54020d078403a495b8d6043c19280a04])
                (.leaf [
                  0x5c48e3ce04ea5ea90d048b687c9d0454dac584043c28190a04,
                  0x9a01f27502c4c902d6a4b8950439250703])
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

private theorem ok_Table2Half_c106 :
    checkPm1HalfCert 244
      0x52428446042b901120e102460081250603100709081041a00012492012490 10
      t_Table2Half_c106 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_106`. -/
theorem Table2Half_244_chunk_106 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x52428446042b901120e102460081250603100709081041a00012492012490 10 c = true :=
  ⟨t_Table2Half_c106, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c106⟩

private def t_Table2Half_c107 : NatCert :=
  (.branch 163
    (.branch 40
      (.leaf [0xe3c902619602dca768da0475f20cce04])
      (.leaf [
        0x464f02e5e3ce0375615b4c04da68a75404888bea7604c90c96b404,
        0x2d01dfdc02f28102]))
    (.branch 229
      (.branch 67
        (.leaf [
          0x70019581022d0c02b8a94f03f289a75404])
        (.leaf [
          0x75617003cab89503f120f2a70464a9464f042d0c96b404898e118804,
          0x81015401c99d02]))
      (.branch 160
        (.branch 150
          (.leaf [
            0x7601e3e202a7dc0285b8ca03f254ed0349112603])
          (.branch 73
            (.leaf [
              0x2d01edca0285647603f2e3ce0c04daa4dca704])
            (.branch 38
              (.leaf [
                0xe201ca012d0176ed0281640a03daa4a7dc044c755403])
              (.leaf [
                0xdccee203542d0a0385cab803e3daa4810411884364040ca7f27504,
                0xed76025e4c02]))))
        (.branch 73
          (.leaf [
            0xf2ce0ce30461edca039d8bb403a1a42d9604c48564760468dc89a704,
            0xeac7b503dfda9503])
          (.branch 118
            (.branch 137
              (.leaf [
                0xf101b401a10195b8a4034c5b5e030a2d199604])
              (.leaf [
                0xcab8a1034c5402265b5e03a7daa4950411e2cef1040c0a2d9604,
                0xf2e302dc8e02b41902]))
            (.branch 76
              (.branch 169
                (.leaf [
                  0xf201da2d028e11020ae2020ccee38904])
                (.branch 137
                (.leaf [
                  0xed01b401a1018564020a2d02c795a4b804])
                (.branch 220
                (.leaf [
                  0xb4019501f2ed02858802a12d02e30c112604])
                (.branch 184
                (.leaf [
                  0xf201e2018e016401b42d02a768da0311e3ce0c04])
                (.branch 167
                (.leaf [
                  0xed8e02b42d02e3e202c7640a032685118804])
                (.leaf [
                  0xe2a1028eed020a2d02c7648803e3da95a4048568cadf04ce0c261104,
                  0xf201b401])
                )
                )
                )
                ))
              (.branch 100
                (.branch 137
                (.leaf [
                  0xa1017c01c970ed0395a4b80328b42d03])
                (.branch 167
                (.leaf [
                  0xe201b801c9e302b42d28038eed70039d7c2603])
                (.branch 223
                (.leaf [
                  0xc901a40175a102269d0254b42d03e3ce0cf204])
                (.branch 242
                (.leaf [
                  0xda0170e202cab89503b42d28038e7c9d03])
                (.branch 180
                (.leaf [
                  0xe201680126018eed02a1cab803e3daa49504])
                (.leaf [
                  0xe2da027c6802b8a4a1030ccee30328542d03cac970ed049d952603,
                  0x8e017501])
                )
                )
                )
                )
                )
                (.branch 223
                (.branch 180
                (.leaf [
                  0xe301c74f0a03a1f2a403c4112603])
                (.leaf [
                  0xc4b5c703a12da4035e615b0354f27503889d1126040ac90c9604,
                  0x8b01e3ce024f8102])
                )
                (.branch 38
                (.branch 150
                (.leaf [
                  0xf101ed540246e202c7eab50368a7cadc04])
                (.branch 220
                (.leaf [
                  0xa10181016101460154ed7503c9192db404])
                (.leaf [
                  0x81a4027561b403542dda03ed8e8b6d04cab5a1a704c9190aea04,
                  0xf101c7680246e202])
                )
                )
                (.branch 180
                (.leaf [
                  0xac402da95e3a404ed8e6d4f0420f111e2048968caa704d6b8c7dc04,
                  0xf2a102854602])
                (.branch 220
                (.leaf [
                  0x9a888503e3819503200cf203755e7061042dc9199604465b112804,
                  0xed5402a1c402])
                (.branch 202
                (.leaf [
                  0xd6881903f2ce0c03dae381a4049d20e21104756d5e96044f0aea2804,
                  0x8e0146012d5402])
                (.branch 40
                (.leaf [
                  0xf1e3f2039d438e03b8a995a4048570c903daa7896804ce0c759604,
                  0xa101ed6102c77c02])
                (.branch 150
                (.leaf [
                  0x9d9a02465b02f2a754680485d6c4b5048920e21104a9b84fed04,
                  0x7001f1e302eac702])
                (.branch 237
                (.branch 17
                (.leaf [
                  0x5e01a768022da1020ac70281da95a404])
                (.leaf [
                  0xf1e3ce035ec7024685029d4388032d0a1903da8195a4040ca7208904,
                  0xa1016801])
                )
                (.branch 79
                (.branch 137
                (.leaf [
                  0xf101c40195017c5b02c94302a4a12d03])
                (.leaf [
                  0xe395da03a42da1038b7c5b038843c90320f111e2040ccef2a704,
                  0x75016801c4b502])
                )
                (.branch 136
                (.branch 167
                (.leaf [
                  0x46012d01e38102705e020a7c5b6d04])
                (.leaf [
                  0x4601c4b5a1030a7c02e3a49581042dda5403705e6d5b0420ce0cf204,
                  0x75016801])
                )
                (.branch 137
                (.branch 184
                (.leaf [
                  0xc4017c01f1430270615b032d19c903])
                (.leaf [
                  0xc4c902614302a4a12d039a95a9037c468503706d5e5b04190ad6c704,
                  0xf101ea01])
                )
                (.branch 10
                (.leaf [
                  0xa94602e3daa49504614320038b689a9d04a175f2a704118e708504,
                  0xce01b5015e01])
                (.branch 94
                (.leaf [
                  0x54019a8b68030c2d02c4e21103c9b5434604a495e3da04ce20f2a704,
                  0xf101a101])
                (.branch 17
                (.leaf [
                  0x6101da8102a12d02f275a75404c7b5c9ea048b6d7c6804b8a995a404,
                  0xd6019a01])
                (.branch 167
                (.leaf [
                  0xd6c70281e3026170028e439d0346b885032dea19c9045b8b7c6d04,
                  0xe2019a01])
                (.branch 201
                (.leaf [
                  0x81016101d6a1029a6802547502f1e220da04a9b8a495046d7c8b5b04,
                  0x8e01])
                (.branch 109
                (.leaf [
                  0x4301f2540219b502a9a1020c2d0261c48503e3da95a404e2cef12004,
                  0x9a01])
                (.branch 133
                (.branch 242
                (.leaf [
                  0xda01c70143015be2022d19029d9502])
                (.leaf [
                  0x5b0154019d4302a1a4020c7502ea192d03f1ce20e2049581e3da04,
                  0xc701])
                )
                (.branch 91
                (.leaf [
                  0xa101810168019d432003ead619032d54da03c7b8a495040ccee3f204,
                  0xf101])
                (.branch 214
                (.leaf [
                  0x81012d018e70025446020ce3f203436175039d9a6803e2daf12004,
                  0xa901])
                (.branch 242
                (.leaf [
                  0xc4019a950270e2022dda02436102b8a9460319c7b5038b7c8e9d04])
                (.branch 226
                (.leaf [
                  0xb8018e018101540119b5020c2d02756143039a688b7c04a495a9c704])
                (.branch 149
                (.branch 181
                (.leaf [
                  0xf1012d017561028b7c680320ce0c03])
                (.branch 67
                (.leaf [
                  0xea01ce01c4a1027068020c2d027c8b1903])
                (.branch 139
                (.leaf [
                  0xf101c40170012da102206102ce0c7503])
                (.leaf [
                  0xf1016801c4a102467c02612002708e02ea2d1903ce0c7503])
                )
                )
                )
                (.branch 181
                (.leaf [
                  0xf101a9019d017561022d54020cce20037c9a8b6804e381a4da04])
                (.branch 104
                (.leaf [
                  0xf101810175014601c48e02b8a4a1030ccee303ea192d0361204303])
                (.leaf [
                  0xe381da03ce0c7503ea192d0343f12003b8a9a1a4048e9d8b7c04,
                  0x9a01c7c402544602706102])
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

private theorem ok_Table2Half_c107 :
    checkPm1HalfCert 244
      0x6242c944046900130029b24604b2210612112481092480000214102021400 10
      t_Table2Half_c107 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_107`. -/
theorem Table2Half_244_chunk_107 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6242c944046900130029b24604b2210612112481092480000214102021400 10 c = true :=
  ⟨t_Table2Half_c107, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c107⟩

private def t_Table2Half_c108 : NatCert :=
  (.branch 196
    (.leaf [
      0x42a40220f1df033b706d038810a9b804cb751bf2047c8b22b404,
      0xdc01b19a02ec9602])
    (.branch 109
      (.branch 152
        (.leaf [0xc5a402c9b4ec0385a90210618803])
        (.leaf [
          0x10b502b9a44203614d3eca0411e2f120049a26858804b41beccb04,
          0xc501f2c902aaa902]))
      (.branch 154
        (.leaf [
          0x617502dcd6b5c7044d421bf20420f13ec504708e111f0496cbaab904,
          0xe201a401ecc902])
        (.branch 112
          (.leaf [
            0x1bf2420398cbaa96045064a98804c5ecf12004b9d6c7dc04,
            0xe53702b8a402de9d8b7c04])
          (.branch 220
            (.branch 27
              (.leaf [
                0xb101a0013b01964c0211a3027661888504])
              (.leaf [
                0xf242b103760ded03c34c617504a3112620043b856e4d04cb96b4c904,
                0xec01a0018801]))
            (.branch 133
              (.branch 32
                (.leaf [
                  0xed01c301c7a40296cbb4750442f01003])
                (.leaf [
                  0x4cf102c7a4c5039d3ea003421f10f00496aab99804eccb1b7504,
                  0xf201c3b402e2ed02]))
              (.branch 199
                (.leaf [
                  0xede2df03968b8e03f226eccb04614c3e4d041b75c3b4041198f12004,
                  0xb19d02374202])
                (.branch 32
                (.branch 237
                (.leaf [
                  0x9688024d42023ba402cbc3b1b404])
                (.leaf [
                  0xd6a43b03ca0db50375c3b4cb04f0c9de420488a9b810048e968b7c04,
                  0xe501b1014d01])
                )
                (.branch 124
                (.leaf [
                  0x64c3b503c542a403613e4d03e211b99804a91f108804751beccb04,
                  0xf101b8aa02c9f202])
                (.branch 136
                (.leaf [
                  0x22dfca03f2f04203aa3ba4034ce5b50d04a0a3984d04ec1b75cb04,
                  0xed01b901c5c302])
                (.branch 169
                (.leaf [
                  0x1bec028ef11103e5d6b54c04f242c9f0046e3b4d3e0475cbb99804,
                  0xc5019661029de202])
                (.branch 203
                (.leaf [
                  0xed617603f164f0039d8b4cde04a08ea3b5043b506e4d04221f0d1004,
                  0xb801423702])
                (.branch 214
                (.branch 27
                (.leaf [
                  0xca013701e29d02b1c502966122038e11f103])
                (.leaf [
                  0xe26e0237c9c303119d8e03984df24204226175b404cac53ef104,
                  0xb1010d01ec9602])
                )
                (.branch 237
                (.leaf [
                  0xf1641f034cc3029d26981104c53e4d3b04b437229604506eb94204,
                  0xb101a001aaa402])
                (.branch 241
                (.leaf [
                  0xe5a4023b2602b8aab5036122109604504d42038b769d03751bc3b404,
                  0xb101dec902])
                (.branch 66
                (.leaf [
                  0xca22023b64029d26110376613e03b8aadf03964c8b03a38ea0b504,
                  0xe5e202ecc302])
                (.branch 77
                (.leaf [
                  0xb50de503ec75c3039dc9de03e211aab904f0b81f10043722b49604,
                  0xb101a4018b01])
                (.branch 150
                (.leaf [
                  0xf2b102cade023bc502c3b8b503e5760ddf042611a39d041b503e6e04,
                  0xe201a001])
                (.branch 157
                (.branch 117
                (.leaf [
                  0xc501b50137e502506402b8a46e030dcadf03])
                (.leaf [
                  0xb5013701c5ec021fe5026e501b036164c303dfca220d04b9a4aab804,
                  0xf201])
                )
                (.branch 181
                (.leaf [
                  0x8b016101df3702c5b102a43b6e031f75220326ec1bf204e21150b904,
                  0xf001])
                (.branch 195
                (.leaf [
                  0x3e0122ca02f0de1f03263bf203b9aa119804df760de504a3e2506e04,
                  0xa401])
                (.branch 110
                (.leaf [
                  0x64014c3702ca100d03f2ecdec90498261103b422617504b18ef01f04,
                  0xc501aa01])
                (.branch 117
                (.branch 163
                (.leaf [
                  0x8b01f0c902c53e3b033710020ddfe503])
                (.branch 223
                (.leaf [
                  0xc901b101a4018b640226110210f0023e503b03])
                (.branch 59
                (.leaf [
                  0xc9018b01b1f0020dca0237a0e50311e21003])
                (.branch 229
                (.leaf [
                  0xc901c53e028eb10264501103b810ca03])
                (.branch 16
                (.leaf [
                  0xc901b101a40126016450023ec5028e8ba003])
                (.leaf [
                  0xe201a4018b010d0126b802c937a00364501103b18ef003c53eca03])
                )
                )
                )
                )
                )
                (.branch 202
                (.leaf [
                  0x7601b4a002643b02f0b11f8e04ec1b26f2044c37e503aa1150b904,
                  0xe201a401])
                (.branch 229
                (.leaf [
                  0xb801f2de02aa98028eb1026122100364a311033e503b03b4c91bec04,
                  0xc501])
                (.branch 17
                (.leaf [
                  0xdfc5028b2202f2f0b10376613e03b8a43b030d4cde03b4a037c904,
                  0x1b01])
                (.branch 27
                (.leaf [
                  0xe2c502a0a302de4c8b03b8aa3ba404f01fb18e04617664032237df03])
                (.branch 223
                (.branch 242
                (.leaf [
                  0xb9011f10028bb402a35064034c3e6103])
                (.leaf [
                  0xa4018b01ecc9021f10f003a3982603614c3e03b1b9b4033b506403])
                )
                (.leaf [
                  0xd1022032698a303f2dec9ec04b18e1ff0044c3e6103b8aaa43b04,
                  0xc501b950e203a037b40376648b03])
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

private theorem ok_Table2Half_c108 :
    checkPm1HalfCert 244
      0x73024d0400eb8033206192540492010616012000130044880004588032000 10
      t_Table2Half_c108 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_108`. -/
theorem Table2Half_244_chunk_108 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x73024d0400eb8033206192540492010616012000130044880004588032000 10 c = true :=
  ⟨t_Table2Half_c108, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c108⟩

private def t_Table2Half_c109 : NatCert :=
  (.branch 152
    (.leaf [
      0x31a9020719c903daa4c5d404855c8861043425104804ec2d3cb404,
      0xab012a01d54302])
    (.branch 27
      (.branch 202
        (.leaf [
          0xa401ab880234e2110354d4025748aa03])
        (.branch 170
          (.leaf [
            0xd4c5029a31028885610334f1254304])
          (.branch 136
            (.leaf [
              0xbc01a4015701b5c4023134480354d495c504])
            (.branch 52
              (.leaf [
                0xbc01a4019aa902b5890261c40254d4c59504])
              (.branch 197
                (.leaf [
                  0xb501613102578902a99a850311254303])
                (.branch 212
                (.leaf [
                  0xbc01b5012501a99a026143310311c48503])
                (.branch 37
                (.leaf [
                  0xbc01b501a401310161c4025489029aa99503])
                (.leaf [
                  0xe201b501a401ab6102bcf1029aa995035754890311c4850348314303])
                )
                ))))))
      (.branch 72
        (.branch 143
          (.leaf [
            0xb5015401ec110261ca85038819c9b404])
          (.branch 180
            (.leaf [
              0xf201ca3e02a49502c4852603f1e2201104])
            (.branch 17
              (.leaf [
                0xb501a40154f202c93c2d039aa99503613eca03])
              (.leaf [
                0x3c190254b69503e220f1032dc90cec0485a99a2604b5c4ca3e04,
                0xf2a402886102]))))
        (.branch 182
          (.leaf [
            0xc9192d03343143037af2e3f104a99a858804073c251004890c202604,
            0xceaa02d56102])
          (.branch 12
            (.branch 16
              (.leaf [
                0xf101d501c48502a495da035ca17ac504])
              (.branch 202
                (.leaf [
                  0xa401e2340254da02ab1988035c7a1803])
                (.branch 136
                (.leaf [
                  0xd501a4015401343102c4b5a10318da95c504])
                (.branch 197
                (.leaf [
                  0xd501b51902316102a99a850334254303])
                (.branch 133
                (.leaf [
                  0xf101d5015401a1e202ab1902314302a49518da04])
                (.leaf [
                  0xe2c40219b502ab6102a99a31037aa15c03f134254304a49518da04,
                  0xd5015401])
                )
                )
                )))
            (.branch 197
              (.branch 180
                (.leaf [
                  0xf2011001aa8957038526251104])
                (.branch 16
                (.leaf [
                  0xd501b901c9850226f202aa897e5704])
                (.leaf [
                  0xb92d02a99a88850431614303aa7e5789043c0719c9042611342504,
                  0xb501f2d502])
                ))
              (.branch 137
                (.branch 66
                (.leaf [
                  0xf101d501cb018501319aa90307c46103])
                (.branch 180
                (.leaf [
                  0xf101c4019501a4a1021025025c4d8503])
                (.branch 16
                (.leaf [
                  0xf101d501c901a1c402cb95a403854d5c03])
                (.branch 60
                (.leaf [
                  0xcb01c4019a01f14302a9a4a1035c614d8504])
                (.branch 97
                (.leaf [
                  0xcb0119c9023425f103a99a9503a1a42d03])
                (.leaf [
                  0xc401ab01cb95025c854d03a1a42d030719c903319aa903f143342504,
                  0xd501])
                )
                )
                )
                )
                )
                (.branch 180
                (.leaf [
                  0x10ca02da95aaa4045c26e3032520e21104c44d3ea704577ad48f04,
                  0xf1018501a1f202])
                (.branch 92
                (.branch 60
                (.leaf [
                  0xc401a4017e019aa90220f202f143ca03])
                (.branch 16
                (.leaf [
                  0xf101d501c401a49502c97ef203ec20dab904])
                (.leaf [
                  0xab01957e02d5f2ec03319aa9ca04a42ddab9041907c9034320342504,
                  0xf101c401])
                )
                )
                (.branch 218
                (.leaf [
                  0x34310261077e03c4b5caa1049a8885260442ab19c9041125431004,
                  0xa901f2ce02])
                (.branch 170
                (.leaf [
                  0x9a8f02e3d5d4f2043110ca61048843f13e043c1942c9043425852604,
                  0xec014d010701])
                (.branch 242
                (.leaf [
                  0xb50702e2c4b90388859aa9042d18193c04433e61ca041134251004,
                  0xab0195013101])
                (.branch 16
                (.leaf [
                  0xa17e02a495cb034d2685c4043ef1208f04ecbcb9a70457cee3d404,
                  0xd501c9017a01])
                (.branch 38
                (.branch 161
                (.leaf [
                  0xd5015401ab6102f1bcb90307c9193c04])
                (.branch 60
                (.leaf [
                  0xe201a4017e61027af102545702b5caa703])
                (.branch 167
                (.leaf [
                  0xe201d501ab017a57020761022d19c94204])
                (.branch 45
                (.leaf [
                  0xe201bc01ab015701b507027af102613eca03])
                (.branch 66
                (.leaf [
                  0xe201d501b5017e01bcf1022a0702613eca03])
                (.branch 7
                (.leaf [
                  0xd501bc01ab01a40154013ef1ca03577ab903])
                (.branch 185
                (.leaf [
                  0xd5017e0154012a01b519c903613eca03])
                (.branch 202
                (.leaf [
                  0xe201a4017e017a012a01ab1902545702])
                (.branch 201
                (.leaf [
                  0xe201a4017a015401d56102bc2a023ef102])
                (.branch 241
                (.leaf [
                  0xd501b501ab01a4012a015754027e6102])
                (.branch 97
                (.leaf [
                  0xe201a4017a01bc2a02b51902545702])
                (.branch 87
                (.leaf [
                  0xe201d501bc01b501a4013e2a02ab1902])
                (.branch 25
                (.leaf [
                  0xe201d501bc01a4017e017a0154013e2a02])
                (.branch 42
                (.leaf [
                  0xe201d501b501ab01a4017e017a015401])
                (.leaf [
                  0xe201d501bc01ab01a4017e017a015401b53e02])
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
                (.branch 60
                (.leaf [
                  0xa4e302a99a8803c44d856104cb5457d40420f17a1104b5a1caa704,
                  0xe2017e014301])
                (.branch 167
                (.leaf [
                  0xe20702abe3d40385886103188f577a042d4219c9044311342504,
                  0xd5019a3102])
                (.branch 201
                (.leaf [
                  0xd56102a17a02342502a99a31034d3e2a0318a4958f04e211f12004,
                  0x5401bcb902])
                (.branch 241
                (.branch 45
                (.leaf [
                  0xab0195015701b50702319aa903854dc46104])
                (.branch 97
                (.leaf [
                  0xb50154012a01a99a025742a103cb18a49504])
                (.branch 149
                (.leaf [
                  0xd501ab0185013101a157024d2a0207b5c403])
                (.branch 161
                (.leaf [
                  0xd501cb01ab0107019a85025431024d1802])
                (.branch 24
                (.leaf [
                  0xab017e013101544202c4b50703a99a8503])
                (.leaf [
                  0xd501ab0185017e01cba4022a4d02c4b5070357544203319aa903])
                )
                )
                )
                )
                )
                (.branch 37
                (.leaf [
                  0x54d402a99a3103b9ecbcce04614d3e0318cba49504c47aa18f04,
                  0xe301b51902])
                (.branch 161
                (.leaf [
                  0xe3ce0218d502543102ab881903bcb9cb95044d8561034334201104,
                  0x9a010701])
                (.branch 203
                (.leaf [
                  0x3101e3d502c48f022a4d02ab42340319b50703a99a88850420436103,
                  0x7e01])
                (.branch 66
                (.leaf [
                  0xe3d5028f18027e0702ecbc2a0388859aa90420e21103cac4613e04,
                  0xb5013101])
                (.branch 143
                (.branch 97
                (.leaf [
                  0xe30154013401b519022abc02b9ec1103])
                (.leaf [
                  0xe3d502b50702b9ab024d85027e34022abcec033143ca0319881103,
                  0x5401])
                )
                (.branch 17
                (.branch 202
                (.leaf [
                  0xab01a4017e07025457d4032a182d03])
                (.leaf [
                  0xb501ab01d52d029a31a9033e4d2a035754d4037e07610318a49503,
                  0xbc01])
                )
                (.branch 97
                (.branch 149
                (.leaf [
                  0x7a01e2ce02b519023457022d2aec03])
                (.leaf [
                  0xb501a40154012a01e234029aa902ecbcceb90419182d03e3d47a5704])
                )
                (.branch 185
                (.leaf [
                  0x7e0154013431024d2a1803190702e3d5d403a99a888504b53e43ca04])
                (.branch 202
                (.leaf [
                  0xab01a40154017e07027a88022aec02e234200319182d0357cee3d404])
                (.branch 212
                (.leaf [
                  0xec01343102c4bc0219b50703182d2a03a99a88850420433e03])
                (.branch 227
                (.leaf [
                  0x7e01c44d02543102204334032d2a180319b50703a99a888504])
                (.branch 24
                (.leaf [
                  0xe201bc017e0154013e01abecce03b507c403433134039a85a98804])
                (.branch 136
                (.leaf [
                  0xd5014d01a49502315402b507c40357347e032a2d02ce20ecbc04])
                (.branch 236
                (.leaf [
                  0xe201a4017e01545702854dc4039aa9950319b5070331433403])
                (.branch 52
                (.branch 196
                (.leaf [
                  0xd501ce01a40154012a019aa99503192d02])
                (.leaf [
                  0xd501a4017a015401cebc02b50702192d029aa995033e4d2a03])
                )
                (.branch 196
                (.branch 45
                (.leaf [
                  0xab01950157430220ce02319aa903])
                (.branch 169
                (.leaf [
                  0xce017e015701540143012a0120011901])
                (.leaf [
                  0xd501ce01a4012a019a310219ab027e5702549502204302])
                )
                )
                (.branch 169
                (.leaf [
                  0xe2017e017a01542d024d3e2a03435702b5190703bcce2003])
                (.branch 32
                (.branch 45
                (.leaf [
                  0xab0195015701b50702319a024d8502])
                (.leaf [
                  0xd501ab01a40185017e5702319a022a4d02549502b5190703])
                )
                (.branch 45
                (.leaf [
                  0xbc01ab017a013101e207029a95024d850257ce02b53e4303])
                (.branch 7
                (.branch 67
                (.leaf [
                  0xbc01a4019a017a01abce024d8502549502])
                (.leaf [
                  0xd501bc01ab01a4019a31027a850257ce023e4d02549502])
                )
                (.branch 67
                (.leaf [
                  0xa4019a017e01e2ce0219ab027a8502bc2a4d03549502])
                (.branch 149
                (.leaf [
                  0xe201d501b50131017a8502ab190257ce024d2a3e03])
                (.branch 77
                (.leaf [
                  0xd501b501a4017e017a01e2ce029a3102ab1902545702])
                (.branch 87
                (.leaf [
                  0xe201d501bc01ab01a4018501319a023e2a0219b502])
                (.branch 133
                (.leaf [
                  0xe201d501bc01a4017e0119015431023e2a02abce02])
                (.branch 206
                (.leaf [
                  0xd501a4019a017e017a01b519022a3e02543102])
                (.branch 25
                (.leaf [
                  0xe201d501bc01a4019a017e017a015431023e2a02])
                (.branch 42
                (.leaf [
                  0xe201d501b501ab01a4019a017e017a01543102])
                (.leaf [
                  0xe201d501bc01ab01a4019a017e017a01b53e02543102])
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
                )
                )
                ))))))))

private theorem ok_Table2Half_c109 :
    checkPm1HalfCert 244
      0x6100c04304e3012700e9205208320440000021090210c501224610b031080 10
      t_Table2Half_c109 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_109`. -/
theorem Table2Half_244_chunk_109 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6100c04304e3012700e9205208320440000021090210c501224610b031080 10 c = true :=
  ⟨t_Table2Half_c109, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c109⟩

end ForbiddenDifferences
