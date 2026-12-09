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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 37)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c170 : NatCert :=
  (.branch 107
    (.branch 150
      (.leaf [
        0xe501cf01c31b022e4f02a7a9bb033ad32b5b04])
      (.branch 46
        (.leaf [
          0xa401eccf029895a70313d5c31b045b3aa903])
        (.branch 213
          (.leaf [
            0xf001a40198a795035b4c2be5041fe1100a04])
          (.branch 16
            (.leaf [
              0xec01e50191b402bba4029895a7033ad32b4c04])
            (.leaf [
              0xf6cff0032d251303a9a4a7bb04ecb41bc3043ce10a1f04d32b4c5b04,
              0xe50191019895024f3a02])))))
    (.branch 226
      (.branch 60
        (.leaf [
          0xf801a401a0a9027a480254f2a7034f4ccf5704])
        (.branch 93
          (.leaf [
            0xf2014c01a9a00296a402422e1f03ec1bc3b404])
          (.branch 180
            (.leaf [
              0x95017a011301cf4f4c03a7a4f203391f485704])
            (.branch 72
              (.leaf [
                0xf2a402a0a995032dec1b0c04544c4fc304])
              (.leaf [
                0x132d960395a7540339f818034fa0c3d5042e421f57040cec2a1b04,
                0xbc01a9a402cf4c027af202])))))
      (.branch 211
        (.branch 24
          (.leaf [
            0xeb014201c3a9bb03969102f2e3ec0c04544f1f03])
          (.leaf [
            0x540a4f1004e35dda9504ec0cb4c304481f4257041b2a2d3c04,
            0xf2cf02961302eb6e9103bba9a40339f89803]))
        (.branch 32
          (.branch 16
            (.leaf [
              0xe301c401b4d502cb9502afa1e5a4045d57d4b604])
            (.branch 93
              (.leaf [
                0x4201e1dc02cb96a403ebe5c4f004b4c3a9af04])
              (.branch 225
                (.leaf [
                  0xd50195d402e513eb03b42dcb03b6a142a404])
                (.leaf [
                  0x2a39c3f60454cb95b604963c2db404485742d404af0a13f004,
                  0xe3015bcf02dca402d54fa903c4a1ebe504]))))
          (.branch 196
            (.branch 93
              (.leaf [
                0x96012e01f2a44203dca9821004eccb1bb404])
              (.leaf [
                0x95425403392e251004eccb962d04ced44857043c181bd504,
                0x1301f2a402b40c2a03dc4fa98204f8e3da8904]))
            (.branch 72
              (.branch 169
                (.leaf [
                  0x4c01f2ec020ae502eb6e9103b69854033c2d1b0c04])
                (.branch 110
                (.leaf [
                  0xf201e801dc01c3b4ec03bb5b4c03940a4f0398b6f703])
                (.branch 130
                (.leaf [
                  0xe801bb01af01ec3c02f2549803a4f7b695042d0c1b8f04])
                (.branch 143
                (.leaf [
                  0x5401f7ec02cdeb024c5b02afa0c3b404dc730a4f04])
                (.branch 152
                (.leaf [
                  0xa401c39102e8e55b4c042dec3cb4044f94730a04])
                (.leaf [
                  0x3c2dec035ba0e503544c4f031b0cb4c304e8b695a4049194730a04,
                  0xaf01a301f7f202ebdcbbcd04])
                )
                )
                )
                ))
              (.branch 87
                (.branch 169
                (.leaf [
                  0xf8f602e50a02ecc5bc0391eb022d1b3c2a04])
                (.branch 246
                (.leaf [
                  0xe501c501bb01910a02b4bc02ec2d4703afa495a704])
                (.branch 71
                (.leaf [
                  0xeb01af019401c5bc02a3a4e803f8d5c3b404dc100a8204])
                (.leaf [
                  0xcd5b100394a3d503ebdcbba7043c1bc3b404e8c5a495040a91738204,
                  0xbc01f8f7022d2aec03afa0e503])
                )
                )
                )
                (.branch 57
                (.branch 169
                (.leaf [
                  0xf201ebe502dacf0296914c03542d130a040ccee38904])
                (.branch 229
                (.leaf [
                  0x4f01a39502969102cdbbcf03b42d54030cf2a78904])
                (.branch 137
                (.leaf [
                  0xcf01f7a102b45b02af95a40382734f4c04130a2d9604])
                (.branch 130
                (.leaf [
                  0xaf015401f7e802cfbb022da1020ce3cef204da95a7a404])
                (.branch 164
                (.leaf [
                  0xeb01cf4c025413020cce02a0915bb4044f94730a04])
                (.branch 235
                (.leaf [
                  0xf201da01af01a30194f702b454025b4ccf03960c2d0a04])
                (.leaf [
                  0x542d1303bb5b4ccf04b4960cce04afa7a103e3e8da95049491730a04,
                  0xa301f7f202dccd02a04f02])
                )
                )
                )
                )
                )
                )
                (.branch 149
                (.branch 16
                (.leaf [
                  0xe5ce02d591b403bba17a033a2b4c030c89f2ec04])
                (.branch 42
                (.leaf [
                  0xe5ce02d5bb02917a023a5b024f2e4c03dc0a738204])
                (.leaf [
                  0xf6e1cff004252b5b4c04b40cec1b049182c3d504dc1f2e0a04,
                  0xf2ce024f3a022da102bb897a03e5731303])
                )
                )
                (.branch 205
                (.branch 218
                (.leaf [
                  0xa3014f4c02f2420c03b4a0912e04943a2b0a04])
                (.branch 12
                (.leaf [
                  0x5401f81802e8f702a3919403a02ee5034c4f3a2b04])
                (.branch 10
                (.leaf [
                  0x4c01ecbc02f88f02a0c3b403e8d4f7e3042aa71bf204])
                (.branch 180
                (.leaf [
                  0xa75d02e54c02f7f2d4e304a3948f034f3a2be804])
                (.branch 43
                (.leaf [
                  0x1801e3d402a7bc02c3a09103963cec038ff2f81b04])
                (.branch 60
                (.leaf [
                  0xe5a002f8f2a70394a39103544f4c03d4e3f7e804])
                (.leaf [
                  0x4cc302422e2d03e8d4f7e304a391948f042aa7f21b044f3a545d04,
                  0xbc01f81802a0e502ec9602])
                )
                )
                )
                )
                )
                )
                (.branch 218
                (.leaf [
                  0x4c2b3a250498ce0c4204476e917304a95b82a0042e1f100a04,
                  0xb401f2a102f694a303e14faf03ebbb13f004])
                (.branch 206
                (.branch 10
                (.leaf [
                  0xf801a0017a014c01b62a0225d5f603a9a4bba104])
                (.branch 16
                (.leaf [
                  0xf8017a01a0d5024caf9103bbb6a4a1042b3a94a304])
                (.branch 213
                (.leaf [
                  0x7a015b01b65402afa4a1032e2b4c032a1ff0e104])
                (.leaf [
                  0x2d132a18044c3a2b25044fa9a0af04e1f02e1f04a394738204,
                  0x7a015401f8f602915b02b6a4a1bb04])
                )
                )
                )
                (.branch 42
                (.branch 229
                (.leaf [
                  0xf801bb01a30154d402969102427a98034f3aa9d504])
                (.branch 79
                (.leaf [
                  0xcb01bb5b02f8e3d403919602a38fa40342b9987a04])
                (.branch 122
                (.leaf [
                  0xa4015401a0a902f896d5032e0a73034ce85b3a04])
                (.branch 145
                (.leaf [
                  0xcb01f8e302bba902543a0242b99803f7e8d4a404])
                (.leaf [
                  0xeb82a0033a5b4c03dc732e0a04e3e8a4d404d594a3a904cb96b99804,
                  0xaf01f8f702544202bb8f02])
                )
                )
                )
                )
                (.branch 235
                (.branch 45
                (.leaf [
                  0xf701e1af02bcf2024ccf5b03c5c3f803a3943aa904])
                (.leaf [
                  0x4c96025df8d5cf04f7475ba904c5188fa404543a2b0a041bb40c3c04,
                  0x4201a39402cbbcf203e1afc303])
                )
                (.branch 213
                (.leaf [
                  0xf7cbb6a4048fc5a17a04100a544204b9aaa798044c2be8e504,
                  0xaf01dc89025b4702bc0c6e032e1ff0e104])
                (.branch 10
                (.leaf [
                  0xa9a0b4c304d4e3f74704aaa789f804b68fa1a404f21b7a9804,
                  0x6e01f62502c5e802cfbb4c03eccbb9bc04])
                (.branch 152
                (.branch 16
                (.leaf [
                  0x5d01ecb402d4c502949102e56ea4034c3a2b03])
                (.leaf [
                  0xe56ea4032d135d0391b4c303e82b4c5b044f94738204253c1f2e04,
                  0xec01a93a02d4c502f6f0e1cf04])
                )
                (.branch 247
                (.branch 180
                (.leaf [
                  0x5d01f0e102a36e8f034cbbcf03aadca78904])
                (.branch 110
                (.leaf [
                  0xcf01aa01c3e102a7895d03964c02f02edcbb04])
                (.branch 12
                (.leaf [
                  0xaf01a3015401dcbb0218cf02a082e1032e73914c04])
                (.branch 137
                (.leaf [
                  0xcf01aff0022d2e42039682734c04c31b3ce104])
                (.leaf [
                  0x96aab903c3afa0e1045da75403f02edcbb044c82739104181b2d3c04,
                  0xbc01cf42028fa302])
                )
                )
                )
                )
                (.branch 27
                (.leaf [
                  0xd4c5e8a404a082a95b049491a38904f02e1fdc043a2b4f4c04,
                  0xcfbb02e5af0254aa025dbc0296732503])
                (.branch 45
                (.leaf [
                  0xa0af4fc304f0f6e1cf0491897adc04a394738204b6a7bce804,
                  0xf201e501bba902c5f8d4e3043a4c5b03])
                (.branch 169
                (.leaf [
                  0x4c2e2be50418f8cff004b90c3c9604c5b6544204e3d4895d04,
                  0xf601bc01916e02132502f2eccb7a04])
                (.branch 229
                (.branch 84
                (.leaf [
                  0xf801bb0191012501187a02a3f6cf03ec0c3c9604])
                (.leaf [
                  0x4fe1cf03ecc5b6a70491b496030cf2d44204f6103cc3047a89185d04,
                  0xbb01a301f8aa02253a02])
                )
                (.branch 66
                (.branch 137
                (.leaf [
                  0xcb015b01f6e1960313afc303734f4c8204])
                (.leaf [
                  0xe8a3f603bb5b4c038f18f85d04aacbbca7044fa0e1c3049491738204,
                  0xdc01af01ece302961302])
                )
                (.branch 93
                (.branch 145
                (.leaf [
                  0xf201e801bb01e11002c5ec02b9aacba404])
                (.branch 150
                (.leaf [
                  0xf201c501a3e802afc302dcbb2e03476ea003])
                (.leaf [
                  0xdcc5024c47bb03b4a0afc304b9aacba4041f10f02e046ea3738204,
                  0xf201e8019401e1ec02])
                )
                )
                (.branch 150
                (.branch 137
                (.leaf [
                  0xcf01c3013a01b6c5026eaf025b47022e2b4f03])
                (.leaf [
                  0x18cf02543a2b03bca7bb0347e3d47a04c3afa04f048fb6c5e804,
                  0xf2015b01a36e02dc2e02])
                )
                (.branch 137
                (.leaf [
                  0x6e473c03c5a4a1b6043a2b5b03c32513af042e734f4c041fe1f61004,
                  0xcb01f0cf0282b402])
                (.branch 195
                (.leaf [
                  0x6e73a303b6a7bc03dc2e1ff00447b9aa7a045b3a2be804d4a18fa404,
                  0x94011801f2e3cf03])
                (.branch 122
                (.leaf [
                  0xb6a7a4e804f8f0cfe1043c0cbcb4044c2b3a54041f2ef61004,
                  0x6e015b014fa00225137303])
                (.branch 232
                (.leaf [
                  0xaaf81803f2eca10325af1303dc821fe104b90c3cb4047391476e04,
                  0xcf01a001540194bb02])
                (.branch 84
                (.leaf [
                  0x18f8cf03afa1a4035b47bb030cec3cb9049491a38f04732e25f604,
                  0xdc01e3bc02a08202])
                (.branch 220
                (.leaf [
                  0x13af02f8f2e3cf0447a1a0033a2b4c5b04cb0cbcec043c188f6e04,
                  0xb6b402a39402])
                (.branch 60
                (.leaf [
                  0xcbc502afaa025ba0024f2b4c039473829104d4f8f2cf04b6a7a1a404,
                  0xe301a301f0bb02])
                (.branch 71
                (.leaf [
                  0xf8f2cf0382a3f603cbbc0cb404943a2b2504a48fc51804e11f10f004,
                  0x2e01af1302])
                (.branch 164
                (.leaf [
                  0x133a02ecbc0cb404911ff003e14fa082042b254c5b04f610732e04,
                  0x9401f8cf02])
                (.branch 207
                (.leaf [
                  0xcbc5bcb604827394038fa16e033a132503b90caaa7042ea091b404,
                  0xaf012b01])
                (.branch 130
                (.leaf [
                  0xe3c502bbb9022e2b2503aa18f8030cf2f003b6a1d48f04eccbbca704,
                  0xaf013a01])
                (.branch 46
                (.leaf [
                  0xaf1302c5e302a3943a03b9aa0c036e18f803b6d4a18f04eccbbca704,
                  0xf2015b01])
                (.branch 248
                (.leaf [
                  0xa3947303eccbbc0c041f104f03a1b6bb035ba091034c2b3a2504,
                  0xaf1302])
                (.branch 12
                (.leaf [
                  0xc51802bba1b603a39473910413afa0033a2b4f4c041ff6102504,
                  0xe15b02])
                (.branch 161
                (.leaf [
                  0xe3e102181302915b024f947303bcb9cbb4044c2b3a25041ff6f01004])
                (.branch 115
                (.leaf [
                  0xbb1f02f2e3d403aab902afa0e1033a2b5b0318c5b68f04eccbbca704])
                (.branch 175
                (.leaf [
                  0x1f0118013a2b02bbb902d4f2e303f6105b03a3948f03bccbc5b604,
                  0xec01])
                (.leaf [
                  0x13bb02e11f10f004a36ea0910418c5b68f043a2b255b04eccba7bc04,
                  0xb401f69402f2e3d403aab9024c4f02])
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

private theorem ok_Table2Half_c170 :
    checkPm1HalfCert 250
      0x1c5192e1438e8381a50869b01728204040848002890918416006c2189091400 11
      t_Table2Half_c170 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_170`. -/
theorem Table2Half_250_chunk_170 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1c5192e1438e8381a50869b01728204040848002890918416006c2189091400 11 c = true :=
  ⟨t_Table2Half_c170, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c170⟩

private def t_Table2Half_c171 : NatCert :=
  (.branch 27
    (.branch 240
      (.leaf [
        0xd401aa01a00188014c01bc5d02d0c5a4035b583703])
      (.leaf [
        0x905bcf580481a4c5d404aad6dccd04544c28370488791f2e04,
        0xebe802d0bcf103af7ca0035d57484004]))
    (.branch 144
      (.leaf [
        0xd6cbe82604165748390428d0afcd04ec2aa1b6040cce656e04,
        0xf86602473c02f1ebdc0340548475042f4da003])
      (.branch 87
        (.branch 121
          (.leaf [
            0xf8013701d6cd022db402a7c5d0a4043cec2abc04])
          (.branch 180
            (.leaf [
              0xa40147012f2602f1ebe803d0c54da70410d6dccd04])
            (.leaf [
              0xec472d3c045b4d2fcd0488ebd61004afa02837042abcc5a704,
              0xf8c302dca402e82602d019f10384817c03])))
        (.branch 129
          (.branch 110
            (.leaf [
              0xec01dc0119d60248a7025be82603c375131604])
            (.branch 167
              (.leaf [
                0xcd01c33902a05b02652688d6042d19131604])
              (.branch 22
                (.leaf [
                  0x665402ce4702ebd6a1034d2fbc03260c65ec04])
                (.branch 101
                (.leaf [
                  0xbc01a101540119015bcd02a0d04d032a75c31304])
                (.leaf [
                  0xf1eb88e804a12d47ec04d019a01304dccdd6ce042a0c4d2f04,
                  0xc3af025b2602bc48390354756603])
                ))))
          (.branch 72
            (.branch 40
              (.leaf [
                0x7c01f2ec02dc2f02e8b6a4036ef1eb0384750c9804])
              (.branch 47
                (.leaf [
                  0xf201e801c33c02d0a402eb7c19d604755484b404])
                (.branch 124
                (.leaf [
                  0xf201c301d0a402e888f103b6755498042d3c0cec04])
                (.leaf [
                  0xb698845404dcd6cda40437a0afd004750cc3b4048879ebf104,
                  0x6e01f2ec02e84c02193c2d03585b2603])
                )))
            (.branch 152
              (.branch 25
                (.leaf [
                  0xec016e015bcf02e8d4a403c32ac5da04])
                (.leaf [
                  0x58cf797c045d2d3c2a04d4a4d6e804e12e1f1004b437162804,
                  0x886e025b4c02f04002041302ecdac5c304]))
              (.branch 42
                (.branch 214
                (.leaf [
                  0xf1017e7902f8e36c03665b58035442403704])
                (.branch 55
                (.leaf [
                  0x7e01f8e36603eb796503cba4cdb90426cee8d404])
                (.branch 232
                (.leaf [
                  0xf8015401dccd027e6c02a0d0af034266b90358197c03])
                (.branch 124
                (.leaf [
                  0xf801f18802406c0254426603a4e3d403cbd0ceb904])
                (.leaf [
                  0xf8e3d403d004a01904cdb9cba4045b587926042e426603dcceebf104,
                  0x6c014c7e025440028865af03])
                )
                )
                )
                )
                (.branch 206
                (.branch 25
                (.leaf [
                  0xf8015b01afa4a103397e0254da66032f4db603])
                (.branch 40
                (.leaf [
                  0x7c014001a4a102f866da03e13910032f4db61804])
                (.branch 16
                (.leaf [
                  0xf8015801a4da027ea1b603a0047c034caf4d2f04])
                (.leaf [
                  0x7988af032dda5403402e1ff004585b4d2f041604391804137ca03704,
                  0xa401f8e1024c6602b6a17e03])
                )
                )
                )
                (.branch 102
                (.branch 205
                (.leaf [
                  0x7e2d02e826d4033c37c3390419a07903])
                (.leaf [
                  0xf1ebdc1f04d0cba4d604394db6d4042837afa0041916887904,
                  0x7e01477c02e1c33c032fa12d03e8402603])
                )
                (.branch 25
                (.branch 167
                (.leaf [
                  0xe301c3016e3902cf5bcd036526d403])
                (.branch 212
                (.leaf [
                  0xecc3025b8402cdaaaf036ebcb903])
                (.branch 182
                (.leaf [
                  0xdc01c301cf5b02afaa026e0c0226f2e3f804])
                (.branch 170
                (.leaf [
                  0xe801c3016e01f2cfec0384c5e3032f5b4d2604])
                (.branch 197
                (.leaf [
                  0xf201af01472602cf7e755b04b96e2f0c04])
                (.leaf [
                  0x26f8f203e8bce3da04af65a4034d47396e045b7e7584042fcb0cec04,
                  0xcf01a101c35402dcb9cd03])
                )
                )
                )
                )
                )
                (.branch 57
                (.branch 40
                (.leaf [
                  0x4001eba102cf7c020cf27503e8daa4e3042fdcf1a704])
                (.leaf [
                  0x88ebe8f104b440547504dcd67ccd047bdaa4a7042658792f04,
                  0xa12d02f2e30c035b4ccf03d013afa004])
                )
                (.branch 205
                (.leaf [
                  0xa7bcecda04e8d46526044c84547504042d3cb4047e0c5d7b04,
                  0x58011801c3a07903f2e36cf804422e3703])
                (.branch 45
                (.branch 232
                (.leaf [
                  0xf201dc01d001f8c3e1037cafa03704758458cf04])
                (.leaf [
                  0xf2e3d42604b6bca74d044037a0af045bcf758404dc79ebf104,
                  0xf001d0c502885802c3f8e1034c7cd603])
                )
                (.branch 117
                (.branch 121
                (.leaf [
                  0xe301d6e10237d00218c5a4033c5ddabc04])
                (.branch 214
                (.leaf [
                  0x5d014701373c02f1c5e3da046e2f4d1804])
                (.leaf [
                  0xf1ebe8e30428af37a004dabcc54d04f0dc102e042f886e6504,
                  0xe101d0a4027c4726035d3c1803])
                )
                )
                (.branch 121
                (.leaf [
                  0xaaa7a1a4043c136c5d044240375404b9ecbc0c04dac5b6cb04,
                  0xe1014c01b41802d0d60403f2d4e3f804])
                (.branch 167
                (.branch 40
                (.leaf [
                  0xe1014001d4e3027c6e65031810cf03])
                (.branch 55
                (.leaf [
                  0xe3016e1802d665d42604f01fe1cf04])
                (.leaf [
                  0x4cd6026ce3cf0365426e3c04a004b4160426585b7c04e12e1f1004,
                  0xd4018801c34002f0181303])
                )
                )
                (.branch 212
                (.branch 55
                (.leaf [
                  0xec018401aa1802f01fe1036ebcb903])
                (.leaf [
                  0x5b5802d0bcb96e04f07c13af04402e84b4041fe1103c0404a0162804,
                  0x8801ec6c02aa18024cc302])
                )
                (.branch 40
                (.branch 218
                (.leaf [
                  0xeb01e101f20c022fa102401002477c6e6504])
                (.branch 236
                (.leaf [
                  0xf801e801aaa4027c84024010dc034d6e1803])
                (.leaf [
                  0x408402ebdcb9aa0418cf1003e8f1bce304cba4b6c5040c2f6e6504,
                  0x7c01f8e102a1f2024d4702])
                )
                )
                (.branch 132
                (.leaf [
                  0xe1dc1ff004473cec0318264d03a03716f104afaaa4d6042f886e6504,
                  0xd0014201ebe802f26ccb03])
                (.branch 55
                (.leaf [
                  0xaad6a465041f7ecff0044726ece3046eb9bc0c04cbdac5b604,
                  0xe101f2a1025d18f803ebe84d03])
                (.branch 214
                (.leaf [
                  0xf8cff2e3042f585b0340544203ec3cc3b4044dc5da18040c7b5d6c04,
                  0xf101b67e026e4702131602])
                (.branch 236
                (.leaf [
                  0xa418aa03585b5d03dc2e40f0044dd06eaf040413a07c04421f101604,
                  0xf8017e01e88802544c02])
                (.branch 110
                (.leaf [
                  0xf0e11fdc0413c3160404b6cbc5da044c5bcf7e04402e10e804,
                  0xb401aa017b5d5803f2e32603])
                (.branch 180
                (.branch 241
                (.leaf [
                  0x7b01e1cf1003aaa1a4034d264703135d6c03])
                (.branch 164
                (.leaf [
                  0x5d014c4702f0eb1303582f264d04e11f10cf04])
                (.leaf [
                  0x13f00265aa47037bdac5031f10ebdc04582f264d046c5de3cf04,
                  0xe101d001f2a102e84c02])
                )
                )
                (.branch 232
                (.leaf [
                  0x182f0254f27b0347b9aa037cafa01304e11f7ecf046c5d0c3c04,
                  0xdc01f8c302d05802a14202])
                (.branch 93
                (.leaf [
                  0xd0c5f103aab9cba404474d4203882e2f2604c316a0af041ff0ebdc04,
                  0xf2017c4c02e11002])
                (.branch 47
                (.leaf [
                  0x423c4703f8e1cf03a4c5dae304161304c3047ef27b6c041ff0105404,
                  0xd001aa0140017ceb02])
                (.branch 66
                (.leaf [
                  0x7e7b6c03d0bcf1035b265803afa0c3e104cb18aada0413eb047c04,
                  0xdc0188014c01f8e302])
                (.branch 197
                (.leaf [
                  0x5888024ccf7e03043c0c03a01316af042e1f10f00426475b7c04,
                  0xf201e1014001ebb9aa03])
                (.branch 235
                (.branch 108
                (.leaf [
                  0xe101bc0118da02d0af025b47260354c34c03])
                (.leaf [
                  0x40af02473c02cf58d00326f81803164c5b037e0cf27b04dacb54c304,
                  0xe101bc01a401])
                )
                (.branch 218
                (.branch 124
                (.leaf [
                  0xe101d001a10140010cf26c0316881f1004])
                (.leaf [
                  0x884702f040af035b4c7e032e1f10e104f20c652604d0a0131604,
                  0xa1010401586c02])
                )
                (.branch 225
                (.leaf [
                  0xd058f1037c65470318161303cbbcb9b6040c4d26037bf2a46c04,
                  0x4c014001aaa102])
                (.branch 242
                (.leaf [
                  0x58013cb90288af0204a0d003dc401f2e044c7c5b47041813101604,
                  0xc301b601aa01])
                (.branch 124
                (.leaf [
                  0x4dd002a16c02c3544003aa18f8033cbc0c0388161f1004b9a4b6cb04,
                  0xf1e302])
                (.branch 12
                (.leaf [
                  0x5401cf5802dc2e4003b6a41803475b4c03d013afa004881f101604,
                  0xf801f101a101])
                (.branch 22
                (.leaf [
                  0x5401f8e3cf03a17eb6032e40f003bc3c7b034d472603a4cbb9aa04,
                  0x65015801])
                (.branch 24
                (.leaf [
                  0x88650254c302586c02a1a0af034c5b4703dc2e1f4004bcb9d0f104,
                  0xe3017e01])
                (.branch 71
                (.leaf [
                  0xafa4027ecf022edc02cb54c303587b6c030413d00340101ff004,
                  0xf801f1bc02])
                (.branch 108
                (.leaf [
                  0x4015b2602c3544c03bcb9aa03882e1003d0a04daf04f01fdcf104,
                  0x6501])
                (.leaf [
                  0x5b4ccf7e048858f103cbb9aaa404402e101f04c313a0af04,
                  0xa101f0540265dc02f8e326033c047b03d0bc4db604])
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

private theorem ok_Table2Half_c171 :
    checkPm1HalfCert 250
      0x107190a1451e82812508493010101125a205060299031851280e5408b491010 11
      t_Table2Half_c171 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_171`. -/
theorem Table2Half_250_chunk_171 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x107190a1451e82812508493010101125a205060299031851280e5408b491010 11 c = true :=
  ⟨t_Table2Half_c171, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c171⟩

private def t_Table2Half_c172 : NatCert :=
  (.branch 108
    (.branch 211
      (.leaf [
        0xee014201da845403c0bba976042a181003])
      (.branch 238
        (.leaf [
          0xe101a701790118c002425402842a251004])
        (.branch 169
          (.leaf [
            0x1801e5b9029d2502d45442032abc84da04])
          (.leaf [
            0xaa182a03d4425403e585f72604bc84a7da04c09d251004edcad9e804,
            0xe1017901bbb9cd031c7602]))))
    (.branch 123
      (.branch 238
        (.leaf [
          0xe101d301cf01a101420139012b0110010d01])
        (.branch 205
          (.leaf [
            0xd901423902e5e3f7260485e80d2b04])
          (.branch 211
            (.leaf [
              0xcf01a90155016be30213bb023942341004])
            (.branch 232
              (.leaf [
                0xa101e1550213bb02b9aa390342cf3403])
              (.branch 52
                (.leaf [
                  0xca01f7e5e303aaa9a103b9cbb66b04])
                (.leaf [
                  0xa9a102f69dcfe104cbb9aa6b0442391610040dbbd9ca04852b26f704,
                  0xe301b601550113e502]))))))
      (.branch 87
        (.leaf [
          0x9d9526f7046481797604a7c5cad3042a1b10f604a9eed9e804,
          0xe5bc021c85022dec3c03cdbba403f884ed03])
        (.branch 102
          (.leaf [
            0xbba98576042d2a162b0479f6cad304a495eecd0426f7d9e804,
            0x9d01e5a1023cce02b639d4cb04e155817e04])
          (.branch 207
            (.branch 203
              (.leaf [
                0x3c012b01a9a1025564023a13162504])
              (.branch 238
                (.leaf [
                  0x5401d3a1a70339253a2b043c0c1b2d04])
                (.leaf [
                  0x3a2bf72604bc39c56b042d131625049895a7aa04b6d9e8d304,
                  0xe5016401545502a9a4a1033c1b0cb904])))
            (.branch 203
              (.branch 37
                (.leaf [
                  0xa10179014f01f8e3e103de0dbba904])
                (.leaf [
                  0xbb580dde043c2a10f604493a4fa9047e2bed84048513341604,
                  0x1c01e19d02a14202f8e35d037976645504]))
              (.branch 93
                (.branch 238
                (.leaf [
                  0xe1d302b17902f275de03100d1b4204])
                (.branch 169
                (.leaf [
                  0xf201e501c501b9ec029d16d3039842751b04])
                (.leaf [
                  0xf726e58504e1cd109d041b75f24204bbed0d1604cad9e8d304,
                  0xb101ecde02a4c5027664790398aab903])
                )
                )
                (.branch 238
                (.branch 132
                (.leaf [
                  0xf201e1d302422d3c0318c048b104])
                (.leaf [
                  0x3c2d1003180dde03a7a1487e044fc0b18104750c2a1b0425392b4204,
                  0xf8f202d3ce0254e10258793a03])
                )
                (.branch 132
                (.branch 169
                (.leaf [
                  0xec01e50155019dd302183c2d03f2d46b034842341604])
                (.branch 22
                (.leaf [
                  0xe501d9ca02f2c0023cece103aaa495036bd426f704])
                (.branch 38
                (.leaf [
                  0xbb011cca02aaa402c0b148033c2d42036455cde104])
                (.leaf [
                  0xf7e54903c0f2ec03ca1ce8d304aa18486b04d9d495a404b19de13404,
                  0xbb01423c2d036455cd03])
                )
                )
                )
                (.branch 177
                (.branch 161
                (.leaf [
                  0x640149013c01f8de02e895260355105403761c0ded04])
                (.branch 237
                (.leaf [
                  0xa4016b013c2d024926f7036455cd03a7aa989504])
                (.branch 167
                (.leaf [
                  0xde016b016455cd03e549f726041c0d76033c2d1003])
                (.leaf [
                  0x103c1b2d04d9bb0d76049598cacd04de1c755404d3e826f704,
                  0xec01a40164550249e502f86baa03])
                )
                )
                )
                (.branch 211
                (.branch 27
                (.leaf [
                  0xbba9026b540248340281a49503554f765804])
                (.branch 129
                (.leaf [
                  0x75013901bba9026b5402483413032dec0c2a04])
                (.leaf [
                  0x7e34390342a49503554f5876043c2a2dda04980cf27504101848c004,
                  0xec01bba902541302f8e36b03])
                )
                )
                (.branch 27
                (.branch 169
                (.leaf [
                  0x9d01e5bc02815502d454c56b044834252b04])
                (.branch 43
                (.leaf [
                  0xd401bb016401585502c56bbcca04aaa495cd04])
                (.leaf [
                  0x81790285debbca0464554f7604bc48c56b043a34495804a495f7e804,
                  0xe501d9d402aa54029d25cd03])
                )
                )
                (.branch 72
                (.branch 169
                (.leaf [
                  0xf201e5019d015581023c2dec0c04b654759804])
                (.branch 38
                (.leaf [
                  0x7554023c2d02ca0dde03a4cdbbb6046455768104])
                (.branch 118
                (.leaf [
                  0xf701cda402de54f2033c2d0cec04ca98b69504])
                (.leaf [
                  0x3c2dec0c04d9a4e8f7048164554f0458bb0dde04ca95b69804,
                  0xcd01e58502799d02f2755403])
                )
                )
                )
                (.branch 232
                (.leaf [
                  0xb93c422d042aec39e104f8aa98810449133425040cdef27504,
                  0x58015401c01802cda1bb037e645503])
                (.branch 247
                (.branch 13
                (.leaf [
                  0xbc01790154013c2d02e1cd64550475a7b9aa04])
                (.leaf [
                  0x58bbca03b9423c810418c039de04aaa70c75046455341604,
                  0xcd01bc0154e1022d2a02ed79767e04])
                )
                (.branch 126
                (.branch 107
                (.leaf [
                  0xe55802ec3c02d9a402c0104fa90416bb1303])
                (.branch 19
                (.leaf [
                  0xf801ecce02a442b903a94f2603bcdae3c504])
                (.branch 197
                (.leaf [
                  0xa901e5b9023c100216bb85039d584f2604])
                (.branch 218
                (.leaf [
                  0xce4202854f2603cd9d16100458bbcaa904])
                (.branch 16
                (.leaf [
                  0xf801ec0185015801d9bc02b9a4bb03e5e3ce2604])
                (.leaf [
                  0x85ca02f8c01803e5e3a4039d16cdbb04bc3cceb90458a94f2604,
                  0xd901544202ec2a02])
                )
                )
                )
                )
                )
                (.branch 129
                (.leaf [
                  0x3a390275541ced0485266b03a72a0cec04d9bba9ca043425161304,
                  0xde01a12d02cebce503f69dcd03])
                (.branch 217
                (.branch 37
                (.leaf [
                  0xec01f81802e5e3025475f2030cb9aa6b04])
                (.branch 22
                (.leaf [
                  0xf80154013c01e55802ecf2c0e304b9aa6b0c04])
                (.leaf [
                  0xcdb9028564550354493a033c422d10042a0cf275041839aa6b04,
                  0xf801e5019d5802ece3c003])
                )
                )
                (.branch 22
                (.leaf [
                  0xec3cbcda0458264fa904d46bb6c5040cf2cee304b9aa95a704,
                  0x5401e5a402f8c0e103caa19803])
                (.branch 192
                (.leaf [
                  0x5826e503796455032d3c2a0c04ed541c2b04aa9895b904caa1b66b04,
                  0xcd018501bca70242a402])
                (.branch 107
                (.leaf [
                  0xe52b4903ec3c2d03bb0d58031cedde7504e1104fa9043a25133404,
                  0xf601a40155640298a79503])
                (.branch 117
                (.leaf [
                  0x64557903bba90d033c39f62504a4c5da9504854f3a2604cacde11004,
                  0x9d012d1802e5e3bc03])
                (.branch 37
                (.leaf [
                  0x18f802da95d45404bba90dde04c5b6a1a404eccebce304b9aa98a704,
                  0xe5017901e14f02f20c02])
                (.branch 169
                (.branch 57
                (.leaf [
                  0x9d015501e5da02f20ccee304132d5403])
                (.leaf [
                  0xe3d4f8032b9d34032d183c130498f2544204ecbcce0c042ab6c5da04,
                  0xf6015501e5b902])
                )
                (.branch 57
                (.leaf [
                  0x9dcd950364557903f2a7a1a404494f54030ccee326047658bb1304,
                  0xedca02da2d0285e502])
                (.branch 84
                (.leaf [
                  0xa4a1cd033c2a1803e5e32603850dcabb040ccebcb904795834f604,
                  0xf801ec019d01647602])
                (.branch 38
                (.leaf [
                  0x2d420255e164cd04761ced0d04daaab9a404a1b6bbca0413103c2a04,
                  0xf601de01c5bca703])
                (.branch 42
                (.leaf [
                  0x49e502a4d4e3033a79ed0364554f850442b9989504349d58bb04,
                  0xce017601f8de02cdca02])
                (.branch 202
                (.leaf [
                  0xe5b902f8d4f2e30464554f760449343a2b04aa2da4da043cce0c4204,
                  0xec019d011801])
                (.branch 66
                (.leaf [
                  0x49bb02e5e3021c850279f6ed034f5564e104aaa7bcda04139d587604,
                  0xec01cd01f81802])
                (.branch 187
                (.leaf [
                  0xdaaaf80379556403f2ec0cce043a2b1c4f0495c5d4e30410182d3c04,
                  0xe501f6e102])
                (.branch 205
                (.leaf [
                  0xe5857603f8de1803d4e3f20c044f3a4958043cecbcda040d1ced2b04,
                  0xa70179012d01])
                (.branch 218
                (.leaf [
                  0xde9de10385641303ce0cf29804ed0d10f6041c2b764f043a58793404,
                  0xa10155014901])
                (.branch 19
                (.leaf [
                  0x557902ecdee1034f2bed03a495b6c504ce0cf2e304b9aa98a704,
                  0xbc01f8f602a1d402])
                (.branch 236
                (.branch 52
                (.leaf [
                  0xf801e501d4a4024f1c760398aa189504])
                (.leaf [
                  0x1c01645502d4a402f69d10790498aa18950449583a4f042b0d857604,
                  0xf801e501])
                )
                (.branch 43
                (.leaf [
                  0x585502f8aa1803e3ce0cbc04f6e1103c04a1a4d4c504b9a7989504,
                  0xf201b6016401])
                (.branch 149
                (.leaf [
                  0x3a012da1025564e103cef20c034f10ed0349587934041c85760d04,
                  0xf601e501de01])
                (.branch 246
                (.leaf [
                  0xf2de02e5b9024f3a1c03aa2d1803c5d4e303bc98ce0c04b6a7a1a404,
                  0x5501])
                (.branch 12
                (.leaf [
                  0xf8ed02851c02e19d100349e502b6a4c5180479583a34046455764f04,
                  0xa101])
                (.branch 52
                (.leaf [
                  0xde01d4f2022db902764f1ced04c5e3bcce0418aa98f804b6a7a1a404,
                  0xe501])
                (.leaf [
                  0x2d183c1004b6d4a1a404851c0dde04b9aaa798046455764f04,
                  0xe501e19d02f8f2ed034958793a04c5cebce304])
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

private theorem ok_Table2Half_c172 :
    checkPm1HalfCert 250
      0x1c4712a4618ec211a420692212000324a60185021b0830416102c6019493000 11
      t_Table2Half_c172 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_172`. -/
theorem Table2Half_250_chunk_172 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1c4712a4618ec211a420692212000324a60185021b0830416102c6019493000 11 c = true :=
  ⟨t_Table2Half_c172, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c172⟩

end ForbiddenDifferences
