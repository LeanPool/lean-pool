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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 9)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c46 : NatCert :=
  (.branch 226
    (.branch 60
      (.leaf [
        0xa001f25402487a02a9a4a7034f4ccf5704])
      (.branch 42
        (.leaf [
          0x96017a015401a9a0d50342a49503574c2e4f04])
        (.branch 87
          (.leaf [
            0xbc01a0012dec02a9a4a795041bc3d5b404])
          (.branch 213
            (.leaf [
              0xa4017a014c01bc0c025495a7032e1f4203])
            (.branch 66
              (.leaf [
                0x964c02bca7ec0318135d03a9a04fc304])
              (.branch 93
                (.leaf [
                  0xf2014c01a9a00296a4022e1f02ec1bc3b404])
                (.branch 180
                (.leaf [
                  0x95017a011301cf4f4c03a7a4f203391f4803])
                (.leaf [
                  0x7af20296a49503132d18034f4cc3540448392e1f04a71b0cec04,
                  0xcf01bc01a9a002])
                )))))))
    (.branch 211
      (.branch 60
        (.leaf [
          0x91014feb02bba4a903f254980348e3cf5704])
        (.branch 16
          (.leaf [
            0xf201bb019101da5d02b4ec026e95a40398570ce304])
          (.branch 87
            (.leaf [
              0xec01bb010a2d0291eb0295a9a4032a1bc3b404])
            (.branch 42
              (.leaf [
                0xe3014feb0296910a03bba9a4035442989504])
              (.leaf [
                0x96b49103f2cfe3ec0418da95a404544f1f03980c1b42045d130a2d04,
                0xeb6e02c3a9bb03483902])))))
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
              (.branch 66
                (.leaf [
                  0xdc012a01e3d502c45b02cb960213ebe503a94fafc304])
                (.branch 19
                (.leaf [
                  0xe301b401a10139cb02cfc45b03dc4fa903b695a4d404])
                (.branch 212
                (.leaf [
                  0x5b01f09602c34fa9032d2a3cb404e5c4af0a04])
                (.branch 240
                (.leaf [
                  0xe301a1015b014f013c2d02cbb695a404d5c3b4a904])
                (.leaf [
                  0x2ac3393c04c45be50a0457e348cf042db454cb04a9afa4a104,
                  0xd501b601969502dc4feb03])
                )
                )
                )))))
        (.branch 87
          (.branch 169
            (.leaf [
              0x2d01c5bc02eb91020ae5c4031b3c2aec04])
            (.branch 196
              (.leaf [
                0xa49502ecd5b403dc1082032a3c1b2d04])
              (.branch 190
                (.leaf [
                  0xeb01c5013cec02a3e8029491820a042d2a1bb404])
                (.branch 130
                (.leaf [
                  0xe801af01bbbc022d47021bec3c2a04c5a495a704])
                (.leaf [
                  0x2dd53cb404ebdccd1004c5a7a49504940a739104ec2a1b4704,
                  0xa301bcbb025be5e803c3afa003])
                ))))
          (.branch 196
            (.branch 45
              (.leaf [
                0xf2019501483902dc824fa904e3ce89d404])
              (.branch 60
                (.leaf [
                  0xa40154f2cb03dca9824f0448e389d404])
                (.branch 72
                (.leaf [
                  0xb401a401955402ec1b0cf204dc4f82a904])
                (.leaf [
                  0x135d2a180496b4ce0c04da9554d404392e251004e3ec1bd504,
                  0xcb018901a9824fdc0442f2a403])
                )))
            (.branch 71
              (.branch 10
                (.leaf [
                  0xeb01cf01a401bcb40225c3d5038f89f203e8cbc5da04])
                (.branch 16
                (.leaf [
                  0x2b01f2bc02afb402a3943ad504dac5cba4045d0c898f04])
                (.branch 218
                (.leaf [
                  0xf201eb01af012b01b40c02a3948203e12e1ff0043a132503])
                (.branch 240
                (.leaf [
                  0xbc012501a4cbc5038f895d03d582b4c3042b3aa39404])
                (.branch 37
                (.leaf [
                  0xe801e1cf0282a302f254890318c5a48f04b40cbccb04])
                (.branch 84
                (.leaf [
                  0xaf01cf1802bc0c02ebdc2e03d596948204e8a48fa304])
                (.branch 213
                (.leaf [
                  0xeb01cb01af012b0189bc0c03e1dc1f2e048fa4c5e804])
                (.branch 137
                (.leaf [
                  0xcf01b4013a012e2b02c5a4cb0313afc303e11f829604])
                (.leaf [
                  0xebdc2e03c58fa403bcb40ccb04135d18033a2ba3e804e11f968204,
                  0x9401f2cf02c3af02])
                )
                )
                )
                )
                )
                )
                ))
              (.branch 72
                (.branch 169
                (.leaf [
                  0x4c01f2ec020ae502eb6e9103b69854033c2d1b0c04])
                (.branch 110
                (.leaf [
                  0xf201e801c301dc9802ecb4b603940a4f035b4cbebb04])
                (.branch 130
                (.leaf [
                  0xe801bb01af01ec3c02f2549803bea4b695042d0c1b8f04])
                (.branch 143
                (.leaf [
                  0xec01a0010a5b02dccd73eb0454c3b403af4cbe4f04])
                (.branch 190
                (.leaf [
                  0xebe802b43c02f2985403a394910a042dec1b0c04])
                (.branch 10
                (.leaf [
                  0xf201a001e84c02cdbba403ec1bb4c3049895ebb604])
                (.leaf [
                  0xe8e55b4c04cdbbb6a4044f73dceb041b0cc3b404a3a0959804,
                  0xaf01f25402949102ec3c2d03])
                )
                )
                )
                )
                )
                )
                (.branch 205
                (.branch 60
                (.leaf [
                  0xe5a002d4e30294a39103a754f2034f4c2be804])
                (.branch 12
                (.leaf [
                  0x5401a39402391802e8e5da0391a02e034c4f3a2b04])
                (.branch 218
                (.leaf [
                  0xf201a3014f4c02394202b4a0912e04940a3a2b04])
                (.branch 43
                (.leaf [
                  0xd4019601bce302188f02c3a091b404a7f2ec1b04])
                (.leaf [
                  0xa38f9491043a4f4c5404e3bce5e8042a18395d042e422d0a04,
                  0xd4019601c3a0b403f2a71bec04])
                )
                )
                )
                )
                (.branch 218
                (.branch 10
                (.leaf [
                  0xbb013901b4a902254cbe03f2ce98036eeba0a104])
                (.branch 46
                (.leaf [
                  0xf201be011301825b02af98a103ce0c6e033a94a3a904])
                (.branch 130
                (.leaf [
                  0xce013a01bebb02f20cf003afa198032b25394204])
                (.branch 169
                (.leaf [
                  0xf2014c0113f0026eeb9103392b250398ce0c4204])
                (.leaf [
                  0x3a2b4c5b0498ce0c4204a3949173046ea1afa004391f102504,
                  0xf201b401e1be4f03eb13bbf004])
                )
                )
                )
                )
                (.branch 235
                (.branch 60
                (.leaf [
                  0xf201a39402c5cb025bcf02544c2b03beafa9a404])
                (.branch 45
                (.leaf [
                  0xc301f2cf0294a302bcc539035b4c3a03afe1bea904])
                (.branch 57
                (.leaf [
                  0xa301f25402b40c025b4ccf03beafa4a90496940a03])
                (.branch 180
                (.leaf [
                  0xf201e1be025d3a024ccf02c5a48f032b0a94a304])
                (.branch 10
                (.leaf [
                  0xbe4c02f2d5cf03c5cbbc03a98fa4032a1bc303])
                (.leaf [
                  0xf242cf039694d503544c2b3a04c5188fa404bc0c2a5d04afa9e1c304,
                  0xa301be5b02cb1b02])
                )
                )
                )
                )
                )
                (.branch 57
                (.branch 169
                (.leaf [
                  0xe501cf01890196914c030cf2e3ce04542d130a04])
                (.branch 229
                (.leaf [
                  0xbb0195014fcf0291a3022d0cb49604f289a75404])
                (.branch 10
                (.leaf [
                  0xf201b4014ccf02be95a003e8e3ce8904bba1a4a704])
                (.leaf [
                  0xf2e3cf0396949503b45ba09104afbea1a40482734f4c040ccea78904,
                  0xdcbb02e8a302542d1303])
                )
                )
                )
                (.branch 66
                (.branch 169
                (.leaf [
                  0x1301ece302e5cbbc03914c9603185d2a8904])
                (.branch 137
                (.leaf [
                  0xe501d501e15b02cb9602c3af13034f734c8204])
                (.branch 213
                (.leaf [
                  0xdc01cb018f01afe1022abcaaa7045b4ce8e504])
                (.branch 229
                (.leaf [
                  0xec01bb01a301aa18029196024fe1c3035da72a03])
                (.branch 130
                (.leaf [
                  0xec01beaf02e8e302bb8f02cb18aa035d2abca704])
                (.branch 190
                (.leaf [
                  0xe8e302ec96cb035d2a1813049491a38f04])
                (.leaf [
                  0xece3e103aa18cb03a3948f034fafa0c3045d2abca70496734c9104,
                  0xdc01e85b0213bb02])
                )
                )
                )
                )
                )
                )
                (.branch 42
                (.branch 229
                (.leaf [
                  0xd401bb019601a3917a03549598034f3aa9d504])
                (.branch 169
                (.leaf [
                  0xce01544c027ae3d4030a2e9103cbb9989604])
                (.branch 145
                (.leaf [
                  0xbe01e8e3ce03543a4f03bbb99803d4cba49504])
                (.branch 149
                (.leaf [
                  0xd501ce017adc025b3a024c2ebb030a82734f04])
                (.branch 79
                (.leaf [
                  0xbb5b02e3d4ce03cb96b9a404a38f7a9804])
                (.branch 122
                (.leaf [
                  0xd501ce01a40154012ea0020a739603e85b3a4c04])
                (.branch 152
                (.leaf [
                  0x2e01d5d402bea40294820a7304e83a5b4c04])
                (.branch 164
                (.leaf [
                  0xce01a05b024c2e02d594738204543a0a03])
                (.branch 10
                (.leaf [
                  0xe301cbb902a0d5024cbbbe038fe8d4ce04])
                (.branch 76
                (.leaf [
                  0xe301dc01a001cbb90294a3d5038fd4ce03])
                (.branch 213
                (.leaf [
                  0xdc01af018f015b0154012ee802cbb9ce03])
                (.branch 232
                (.leaf [
                  0x5401afa0029694738204bbb9dcbe04])
                (.leaf [
                  0xe301beaf028fbb0254d40282a05b03b996cbce043aa394032e73dc03])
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
                (.branch 150
                (.branch 137
                (.leaf [
                  0xcf01c5b602e52e026e1b023a5b2b03c3afa94f04])
                (.branch 232
                (.leaf [
                  0xf2cf02c3afa0035d54021b186e03dcbbbe7a04])
                (.branch 93
                (.leaf [
                  0xf201e501a301c5c3026e1b02bb2edc03a9beafa004])
                (.branch 190
                (.leaf [
                  0x2e01f2e3cf03a33a2b03c5d454036e1b188f04])
                (.branch 143
                (.leaf [
                  0xe301dc2e025bcf02bca702c3afa003543a2b4f04])
                (.branch 79
                (.leaf [
                  0xf201a301e55b021b186e03bbb6a7bc04c5d4e37a04])
                (.branch 122
                (.leaf [
                  0xcf01c3016e01a95b02bcb6a7032ee5a0033a2b5403])
                (.leaf [
                  0xe52edc031b186e03f2e3d4cf04543a2b03c3afa9a004bbbcb6a704,
                  0xc501a3015b01])
                )
                )
                )
                )
                )
                )
                )
                (.branch 190
                (.branch 45
                (.leaf [
                  0xcf01e83a0298f202c5d4e3ce04918294a304])
                (.branch 206
                (.leaf [
                  0x5401a382021813022e911f03943a2b0a04])
                (.branch 10
                (.leaf [
                  0xb4016e01e3cfec03e8d4cbc5048f98f21b04])
                (.branch 143
                (.leaf [
                  0x82012b01e3cf022e1f02eccbb403133a5403])
                (.leaf [
                  0x2e1f91035d131803f2ece3cf043a2b94a304b40c1b3c04c5d4cb5404,
                  0xe8019801826e02])
                )
                )
                )
                )
                (.branch 84
                (.branch 229
                (.leaf [
                  0xcf0125010cec02a9bb02a3917a03181b3cd504])
                (.branch 213
                (.leaf [
                  0xe85b02dc2e02afa402bc0cceb9047aa18f03])
                (.leaf [
                  0xa05b023c2e2503dcb9bba4041b0cecce047382a3a90491948f7a04,
                  0xafa102cf1802e8bce303])
                )
                )
                (.branch 143
                (.branch 79
                (.leaf [
                  0xf001aa01ece3025bb402251302a7cbb9bc04])
                (.leaf [
                  0xdc2e73f004bcb9aaa7043a2b4c2504c382a0b4041f0a10e104,
                  0xcb015b01af1302ece3d5cf04])
                )
                (.branch 213
                (.branch 229
                (.leaf [
                  0x897a02e11002b695c5030caaa79804])
                (.branch 167
                (.leaf [
                  0xf0017a016e015b012e4c2b031fe1100a04])
                (.leaf [
                  0xcebc6e0c04af7aa198041f10e10a0495cbc5e80489b9aadc04,
                  0xf0015b01b6a4022e4c2b03])
                )
                )
                (.branch 220
                (.leaf [
                  0xa16eafa004943a2ba304b6e8bc9504133c185d04b40cec1b04,
                  0xc301f2e3022dcb025b4ccf03])
                (.branch 10
                (.branch 167
                (.leaf [
                  0xcf01b4016ea0027ae3d4034c25c303])
                (.branch 203
                (.leaf [
                  0xa9012501e389026ea1a003cf4cbb03])
                (.branch 206
                (.leaf [
                  0xb6017a014c2502a09502a9a4bba104])
                (.branch 161
                (.leaf [
                  0xcf01b40195b902c3254c03e8e389bc04])
                (.branch 188
                (.leaf [
                  0xcf01a4011b01a0a9027ad4024c25c303])
                (.leaf [
                  0x4c2502f2d4cf03b4a9a0c30489b998bb04e37aec1b04c5e8a49504,
                  0xb601aa016e01])
                )
                )
                )
                )
                )
                (.branch 203
                (.leaf [
                  0xbbf01fcf04a16eafa0044c2e7391045b2b3a25041082a94f04,
                  0xe3e102a39489033c135d03])
                (.branch 93
                (.branch 169
                (.leaf [
                  0xf0e502ecc50298f202914c2e036eb91b03])
                (.branch 130
                (.leaf [
                  0xf2ec02e8c502bb2ef003b9981b03afaaa403])
                (.branch 46
                (.leaf [
                  0xf2019401c5c302afaa9803b9ec1b03a36ea403])
                (.leaf [
                  0xaa98029473a303f01fbb03c31be11004e56eb9a404b491a0af04,
                  0x4c01f2ec02e8c502])
                )
                )
                )
                (.branch 169
                (.branch 206
                (.leaf [
                  0xb6017a014c9102f01318032d2b252e04])
                (.leaf [
                  0xe513f003252b4c2e04b6c5ecbc0498897a18042db91b0c04,
                  0x91013c6e02f2e3d4cf04])
                )
                (.branch 27
                (.branch 232
                (.leaf [
                  0xaa01a00125af02cfbb1f039473829104])
                (.leaf [
                  0x3a4f02a3a08903bbf02e1f04afaaa495049482739104252b5b4c04,
                  0xe501d4cf02c5bc02])
                )
                (.branch 229
                (.leaf [
                  0x3aa302c5b695d404bba78903e14f10c3047aaa981804b43c0cec04,
                  0x9101f2cf022d2502])
                (.branch 137
                (.leaf [
                  0xe1cff003b4825b03a12da46e043a2b4f4c041325c3af043c2e1f1004,
                  0x7301c5b69503])
                (.branch 60
                (.leaf [
                  0xa32b94035ba09103e3d4f2cf0482734f4c04b6c5a4e804aa98a17a04,
                  0xf0bb02afa702])
                (.branch 175
                (.leaf [
                  0xf2e3d4032e1fbb033a2ba39404b92dec0c041810cf03cebcc5e804,
                  0xb60173015b8202])
                (.branch 232
                (.leaf [
                  0xa0e102bb1fcf032513c303736e918204aaa1987a04b4b90c2d04,
                  0x94011801f2ec02])
                (.branch 187
                (.branch 110
                (.leaf [
                  0xb401aa01f2d4023a2b2503e1104f03c5ece303])
                (.leaf [
                  0xf2ce0218aa0291a0023a2ba303e3d4c595047310824f042dec0cb404,
                  0xe1012501])
                )
                (.branch 130
                (.leaf [
                  0xaaa102f018cf032e2b252d04f2e3ce0c04b6c595a404b998bca704,
                  0xec01d4013a01])
                (.branch 236
                (.leaf [
                  0x1301d4a402f01f910398aa18034f4c2b3a04a06ea3950425102e7304,
                  0x94015b01])
                (.branch 149
                (.leaf [
                  0x915b02f2a17a031373f003cec30cb4043a2b254c04e12e1f1004,
                  0x2d01cf4f02])
                (.branch 12
                (.leaf [
                  0xa17a0213a002b6a4c518042b254c5b04739194a3041f102e4f04,
                  0x3a01e1cf02])
                (.branch 16
                (.leaf [
                  0xb9b4024c3a2b036ea09103b6c5d4a404aaa7cebc04a37aa19804,
                  0x9401f2e302])
                (.branch 145
                (.leaf [
                  0xb901e14f02253a2b0318132d03f2d4e3cf04aa98bcce04b6a7a1a404,
                  0xc501])
                (.branch 152
                (.leaf [
                  0xd4cf02c3c502b45b026e2da403f01373034fe11f2e044c3a2b2504,
                  0x9401])
                (.branch 164
                (.leaf [
                  0xc3017a01bcce02739402f0e11fcf045ba0b4033a1325032b4c2e4f04])
                (.branch 206
                (.leaf [
                  0xb6a102f073025ba002947aa3032d1813034fe11f2e044c3a2b2504])
                (.branch 37
                (.leaf [
                  0xf001e3f202a3a06e03b6b418034fe1cf03aaa7b9bc04c5d47aa104])
                (.branch 79
                (.leaf [
                  0xf001b601a36e02e3f2025bb402132d1803aaa7b9bc04c5d47aa104])
                (.branch 161
                (.leaf [
                  0xe301c30194011813025b2b3a03bcb9b403f01fe1cf044c732e03])
                (.branch 24
                (.leaf [
                  0xc3a002f2e3d4039473a303b9a7bc031f2ee1035b4c3a2b04])
                (.branch 46
                (.leaf [
                  0xf201b6016e01c313025bcf02a3943a03aab9a7bc04c5e3d47a04])
                (.leaf [
                  0xc3a013036ea373035b4c3a2b04c5e3d47a04f01fe1cf04b9b6a7bc04,
                  0xf201b4019401aa2d02])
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

private theorem ok_Table2Half_c46 :
    checkPm1HalfCert 244
      0x5192e1438e8385a50869b01728204040840002890918416006c2189091400 10
      t_Table2Half_c46 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_46`. -/
theorem Table2Half_244_chunk_46 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5192e1438e8385a50869b01728204040840002890918416006c2189091400 10 c = true :=
  ⟨t_Table2Half_c46, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c46⟩

private def t_Table2Half_c47 : NatCert :=
  (.branch 108
    (.branch 124
      (.leaf [0xa694022a182f0354421f03e8d9dad404])
      (.branch 166
        (.leaf [
          0xed0196011801b2e802d44254032a84da03])
        (.leaf [
          0x42d454038576941c049682b4840418262f03eb911f2e04a3d9e8d604,
          0xedca02da2a02b25002])))
    (.branch 123
      (.leaf [
        0xeb13cad90442392e1f046e50829104e82b400d042f85a3a604,
        0x9401e3cf02cbb4969304d626b203])
      (.branch 147
        (.branch 163
          (.leaf [
            0xebce029f1802da6657e3043c2d282e04])
          (.branch 46
            (.leaf [
              0x8201dad90258b202cee3cf03188f6e5004])
            (.branch 143
              (.leaf [
                0xebd602abe3029f8202ca4358cf042b0a2803])
              (.branch 166
                (.leaf [
                  0xce01b2e8026657e3039f282b033c2d18da04])
                (.branch 178
                (.leaf [
                  0xebca02abce029f2d183c04da6657e304])
                (.leaf [
                  0xebcad903ab66e3030a28820357cf435804d6cee82604503c2d1804,
                  0xda016e2f029f2b02])
                )))))
        (.branch 207
          (.branch 45
            (.leaf [
              0xd601c50198eb023a390294918261044026e8d904])
            (.branch 145
              (.leaf [
                0xd901540139c5023c1302e8262b3a040c1b98cb04])
              (.leaf [
                0xb4402e039854cb0394968261043a13280a04501b0c3c042bd9e82604,
                0xebd602c539022f8f6e03])))
          (.branch 43
            (.branch 27
              (.leaf [
                0x9601ebd60258caa603d4c590034382911f04])
              (.branch 143
                (.leaf [
                  0xe301ca5802ecb4cb03d61feb039682134304])
                (.leaf [
                  0xd6d4cbce045843ca2f0466c5da18048291a6eb04ec0cb49604,
                  0x1f0113016e503c03f2e3989004])))
            (.branch 13
              (.branch 206
                (.leaf [
                  0x916102da2d02493a5428048250a32f04])
                (.branch 203
                (.leaf [
                  0xe3018f0161eb0249a3023c5d283a046e50829104])
                (.leaf [
                  0x3c2ddaec0448b1e3d4048261b496043a285d540450a32f8f04,
                  0xc501eb916e03f2759803d6492603])
                ))
              (.branch 177
                (.branch 67
                (.leaf [
                  0xec016e01d6ed02988fd903280a5403501b3c2d04])
                (.branch 97
                (.leaf [
                  0xec0198016e8f025d0a5403d649282604501b3c2d04])
                (.branch 143
                (.leaf [
                  0xec9602cade0282eb025449280a0476ed1cd604])
                (.leaf [
                  0xeb91826e049896847504280a5d5404502d2f1b04ede8d9d604,
                  0x7601ec3c02492602deca1c03])
                )
                )
                )
                (.branch 132
                (.branch 214
                (.leaf [
                  0xec0194014801909f02ca2f025742f2036e3c2d1804])
                (.leaf [
                  0xd9ca941c044857d4cb04a6916e500449a3262f042d281f0a04,
                  0xeceb02b2e8029042f2039f183c03])
                )
                (.branch 28
                (.branch 12
                (.leaf [
                  0xeb01b201dac51803ab9182038158492804])
                (.branch 129
                (.leaf [
                  0xeb01b201ab0157012d0126ecce03912f506e04])
                (.leaf [
                  0x425798032dda18cb043cab28b4048f6e502f04f2e3d4ce04,
                  0xeb01c5ec0296918203584926b204])
                )
                )
                (.branch 222
                (.branch 143
                (.leaf [
                  0xeb01760149012a01b48202cb9648033a0a281304])
                (.branch 60
                (.leaf [
                  0x4901e876029182eb0348cbc5d404a398262f04])
                (.leaf [
                  0x826e50eb04132a1b2d04c548cbce04490a2881043a26a32f04,
                  0x9801e876025ddad403b4919603])
                )
                )
                (.branch 143
                (.branch 19
                (.leaf [
                  0xe301ed7e02cbd602b4abec0340421f2e04])
                (.branch 64
                (.leaf [
                  0xe3017e01d6cb022aec02827ceb0358ab2803])
                (.branch 40
                (.leaf [
                  0xed01e3ec02857c02cb96480343eb61ca04])
                (.branch 124
                (.leaf [
                  0xe301cb54022aec02613aab0343421f4804])
                (.branch 31
                (.leaf [
                  0xe3014901edca02857602cbb4ec03583a6103])
                (.branch 97
                (.leaf [
                  0xece302d6cb02499f02420a54032a4802])
                (.branch 58
                (.leaf [
                  0xe301cb0176012aec02ca2eeb038296b49f04])
                (.branch 159
                (.leaf [
                  0xeb012aec020ad602ab48420358ca4303])
                (.leaf [
                  0xed7e0258ca0254490a03e3ebec038576d60382b496ab0448422e4304,
                  0xcb012a01])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 180
                (.branch 58
                (.leaf [
                  0xf20176011f01506e02dac5e3d404ca98ebd904])
                (.branch 163
                (.leaf [
                  0xf201eb01391f02761302dac5e303d45d574804])
                (.leaf [
                  0x395798031f0ad6036e2f5085045d13584904e8ebcad90448dae3d404,
                  0xc501f226029476ed03])
                )
                )
                (.branch 19
                (.leaf [
                  0xcece3ce046ea691500439421f2e04dacbc5d404a3982f2604,
                  0xd6b202ab9402f2817e0340e8ed03])
                (.branch 46
                (.branch 12
                (.leaf [
                  0xd90185820254490258760218dac5033ab2a39404])
                (.branch 117
                (.leaf [
                  0xd9b202e35d0285943a0318c5da03a3826e5004])
                (.branch 218
                (.leaf [
                  0xce0158019482027ef298036e857603493ab2a304])
                (.branch 152
                (.leaf [
                  0xd401947602ec2ac50358493a5d046e85825004])
                (.branch 110
                (.leaf [
                  0x7e01969402f2e3ec03585d493a04d9cbc5d404])
                (.branch 93
                (.leaf [
                  0xc501b2019601850176d902f21beccb04a350829404])
                (.branch 148
                (.leaf [
                  0xe3017e0158012a1802d454cbc504ceec1bf204])
                (.leaf [
                  0xd97602182a02497e028582500354d4c5033a58b2a3041beccecb04,
                  0x9601f2e302])
                )
                )
                )
                )
                )
                )
                )
                (.branch 58
                (.branch 203
                (.leaf [
                  0xe3012a017c7602a61feb039182506e04])
                (.branch 235
                (.leaf [
                  0xf201c5017601962dda03189f8103750c1b2a04])
                (.leaf [
                  0xe3c5d4ce042d2a18da04ca98a6d904827c9f8104f2ec1b0c04,
                  0x767502506e02961f9103])
                )
                )
                (.branch 31
                (.branch 38
                (.leaf [
                  0xcac5026e500276ed6194045dda6603])
                (.branch 47
                (.leaf [
                  0xf2019401e8c5ce037c76ed035dda66e304])
                (.branch 102
                (.leaf [
                  0x947602d4cecb037cb25003caa385e804])
                (.branch 232
                (.leaf [
                  0x94017c01f2ec021898025d5849036e0c1b5004])
                (.branch 27
                (.leaf [
                  0xb201d45d02cac502768594610449a37c5804])
                (.leaf [
                  0xb298025d4958038576946104f2e3ce0c0418dac5cb04a37c6e5004,
                  0xec01d401caed02])
                )
                )
                )
                )
                )
                (.branch 152
                (.branch 118
                (.leaf [
                  0xec010a01d4c50291825003495d48033c2d2ada04])
                (.branch 80
                (.leaf [
                  0x9f012a01e861ed03abd4c5030a28025d49434004])
                (.leaf [
                  0xed949f03ec2ac5da046e857c034943404804918261ab042d0a285d04,
                  0x58013c01e8d6d403])
                )
                )
                (.branch 212
                (.leaf [
                  0x96ec6603857640033c2d2a28041b18506e04a6944361040ab27ca304,
                  0xedca02918202495802])
                (.branch 10
                (.branch 236
                (.leaf [
                  0x9f01d9ca025748026e850243e8617604])
                (.branch 203
                (.leaf [
                  0x2a01edeb02e3ab660385506e0343766103])
                (.leaf [
                  0xda57e303ebca4303852f506e04ceabc54804ed61d9e8046675f21b04,
                  0x26019f7602392a02])
                )
                )
                (.branch 67
                (.leaf [
                  0x85507cd6042a393c6e0418dacbc5047e90819f042d0cec1b04,
                  0xd9012801f2ed5403abe3ce03])
                (.branch 80
                (.leaf [
                  0x755754f204ab66e3c5047e28495d04d926cecb047661ed4004,
                  0x2a01e8ca029f96908104])
                (.branch 203
                (.branch 171
                (.leaf [
                  0xeb01b2012a01907e0240ed02856e7c03])
                (.branch 97
                (.leaf [
                  0xe390026e420249a37c033c2a285d04])
                (.branch 110
                (.leaf [
                  0xe30194017e900240ed025828495d04])
                (.leaf [
                  0xebe30240ed0242660291829003a6948576043c2a5d280449b2a37c04,
                  0x7e015801])
                )
                )
                )
                (.branch 110
                (.leaf [
                  0xe8d9d62604ec75ab960481dac5e3045d58284904ca61ed4004,
                  0x94014801f29f907e04])
                (.branch 171
                (.leaf [
                  0xeb7ced03da575403e84085ca04182d2a1b04817e909f04d9d6b22604,
                  0xf2012f0c02])
                (.branch 64
                (.branch 27
                (.leaf [
                  0xc5019401582802ebd6a603907c8203])
                (.branch 236
                (.leaf [
                  0xd60118019482a6037e280258907c03])
                (.leaf [
                  0x7e2802ebced60339c5022fa68203f20c66e304587c90033c2d182a04,
                  0xda019401])
                )
                )
                (.branch 38
                (.leaf [
                  0x3c8102665457033948c54204767561ed042d2ada5d0490829f9604,
                  0x7e01ebca02949102])
                (.branch 93
                (.leaf [
                  0xb22f02a3e8ca03f2751bec049691827c04d9d676ed0485a6946104,
                  0xeb019f01c54202])
                (.branch 159
                (.leaf [
                  0xb2d602a658a303da665748042f2a1bec0461cae8d904750c42ce04,
                  0xeb01c53902])
                (.branch 97
                (.leaf [
                  0x48390290817c0357cef2e304542849032a18dac5040c1b3c4204,
                  0xd6a302ec2d02])
                (.branch 27
                (.leaf [
                  0x54c5029657480376a6859404a3d6e8d90481582849049091827c04,
                  0xb201ebca02])
                (.branch 87
                (.leaf [
                  0x81c5027694022d2a3c2804edd6e8d9049091827c042fa685a304,
                  0xec01b201caeb02])
                (.branch 124
                (.leaf [
                  0x2f1802d994a603e8e3ce03283c4203da6648c5042d0cec2a04,
                  0x3901f2755403])
                (.branch 197
                (.leaf [
                  0xebd602f27e75ed04963c2d0c0458b24928049485a6760491822fa304])
                (.branch 236
                (.leaf [
                  0xd9ca0291b202484202189002e8d6857604815849280482a694a304,
                  0x7e015401])
                (.branch 40
                (.leaf [
                  0x3901ebe8027596022fa68503da66481804f20ccee304a3d9caed04,
                  0x94019001])
                (.branch 144
                (.leaf [
                  0x4801a694023c39022f0c2a03ebe8d6ce047554664904caa3d9ed04,
                  0xb201])
                (.branch 163
                (.leaf [
                  0x54013c3902ebe3ce037e768103966648032d2a18da0442f2750c04])
                (.branch 102
                (.leaf [
                  0x8101e8ca02397e022d2a3c03b291822f04d9ced6eb04769485a604])
                (.branch 47
                (.leaf [
                  0x94015401ebe8e3037e394803963c81da04d6d976ed04f27542ce04])
                (.branch 117
                (.leaf [
                  0xca018101390191eb0248e302b2d6d9e8042d3c18da04858294a604])
                (.branch 129
                (.leaf [
                  0xce01b29102ed54023948022d0c2a03ca85a69404ebe8d9d604])
                (.leaf [
                  0x5849b203da2d5403ebd6d9e804423c0cce047685a694042a18394804,
                  0xe301ca0196918203f27eed03])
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

private theorem ok_Table2Half_c47 :
    checkPm1HalfCert 244
      0x439084650cc2000160848815b8036586050422191030d1600ed4099083400 10
      t_Table2Half_c47 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_47`. -/
theorem Table2Half_244_chunk_47 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x439084650cc2000160848815b8036586050422191030d1600ed4099083400 10 c = true :=
  ⟨t_Table2Half_c47, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c47⟩

end ForbiddenDifferences
