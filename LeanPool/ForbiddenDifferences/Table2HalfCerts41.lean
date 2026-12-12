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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 41)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c180 : NatCert :=
  (.branch 16
    (.leaf [
      0x7b761c7504c5dabcb604a17e6c9f04f20cceec045d57d46b04,
      0x6501f8e302df8502cbb9024d4c4703])
    (.branch 147
      (.branch 107
        (.leaf [
          0xf401ab01f09a027b3c2d9f0446554c3704])
        (.branch 71
          (.leaf [
            0xeb019f01dfdc02f87bda03ab973703576618f004])
          (.leaf [
            0x4dcaeb03659a970357e366da04ab3cceb904464c3755042d7b189f04,
            0xf401f00111f802dfdc02])))
      (.branch 123
        (.branch 107
          (.leaf [
            0xf001c301341302f45b4c9a04e11f965504])
          (.branch 71
            (.leaf [
              0xebdc02cbc30285df0296f01303e1971f3404])
            (.branch 151
              (.leaf [
                0xe301cb015b550213df02eba1f4034239b9b604])
              (.branch 235
                (.leaf [
                  0xe101420185df024c9602cbc33903115b5503])
                (.branch 85
                (.leaf [
                  0xf401e301caa102c31302b9cb02654239b604])
                (.branch 225
                (.leaf [
                  0xa10165014cf402b911cb0313859a034d42b603])
                (.branch 154
                (.leaf [
                  0xe301dc01a101cbb99603341f11034db6423904])
                (.branch 17
                (.leaf [
                  0xf001c3016501f4a102964c02dfcadc034d423903])
                (.branch 57
                (.leaf [
                  0xe301dc01a101889602f45b4c038513dfca04])
                (.leaf [
                  0x8801f0dc02cbb902c313025b4cf40365b64203854ddfca04341f9603,
                  0xe301a101])
                )
                )
                )
                )
                )))))
        (.branch 107
          (.leaf [
            0xe1815e9604c33cec1b0434312213045b4c5537041f909f7e04,
            0x2d01f44602f09a028475ab031c07ed03])
          (.branch 159
            (.leaf [
              0xab8475ce04704dcadf045d663431040c2a1bec046542483904,
              0xe15702471102eb070237f402dac5dc03])
            (.branch 72
              (.branch 55
                (.leaf [
                  0xf20184012d01117002ebcab603751b0cec04])
                (.branch 34
                (.leaf [
                  0xf2017601ebb60211978803c31b0cec045e5b4c9004])
                (.branch 76
                (.leaf [
                  0xf2013c011101ebdc02dfcab603887685032d1b0cec04])
                (.leaf [
                  0x9081f20397dcca035b5e550311ecb6030cc38475049a88768504,
                  0x5401f4eb0270df023c1b2d03])
                )
                ))
              (.branch 117
                (.leaf [
                  0xca9aeb0311888597042d3c654704da1881900446df375504,
                  0xf401e301075d02f0dce103c54dbc3904])
                (.branch 93
                (.branch 151
                (.leaf [
                  0xf201eb01c501474202df22f403b91bcbec04])
                (.branch 112
                (.leaf [
                  0xf201dc01c54202f49aeb0396883703b91bcbec04])
                (.branch 154
                (.leaf [
                  0xdcc50296e11f03f21b4d420411b9cbec04])
                (.leaf [
                  0xebcaed0311880247424d03e1dcf01f0485df223704b91bcbec04,
                  0x7601f4f202c5c302964c02])
                )
                )
                )
                (.branch 57
                (.branch 19
                (.leaf [
                  0xdc018801f4a10281da02ed709703555b4c03ce0ce3f204])
                (.leaf [
                  0x665e5b032d54da03e3ce0c1104edca9aeb044c819096047685465504,
                  0x8801dfdc02f2a1f403709702])
                )
                (.branch 102
                (.branch 71
                (.leaf [
                  0xeb01df01c3cb0297dc02817e1fe1049085763704])
                (.branch 31
                (.leaf [
                  0x7601cec302f4a1024dd402cab6cb03379a85df04])
                (.leaf [
                  0x3c2a2d0311cecb039a978837044db6caeb047e46e1c304557685df04,
                  0xdc017001f4a1029081d403])
                )
                )
                (.branch 144
                (.branch 182
                (.leaf [
                  0xf801f401979a02ce3c0c030770ed03dc55342204])
                (.branch 27
                (.leaf [
                  0xab0154011101ebdc02dff49a0370ca97035734552204])
                (.branch 34
                (.leaf [
                  0xf801cb01ab01a1016597024d4702ed07eb03110cceec04])
                (.leaf [
                  0x54cb5703ed9aeb034d70dfca042a0c07840411345503653cec4704,
                  0xf801dcce02f4a102ab9702])
                )
                )
                )
                (.branch 27
                (.branch 85
                (.leaf [
                  0xf401eb01d401ca01c501bc0197017001])
                (.leaf [
                  0xf49a5b4c04bcc5cadf0434118597045e96f01f043146223704,
                  0x81017001ebdc02ab8876035754d403])
                )
                (.branch 85
                (.leaf [
                  0x3c2d181304c384f8da046542ce0c042aa1b6c504b9cbbcec04,
                  0xf2011cf402ebe3d4039770caed04])
                (.branch 132
                (.branch 31
                (.leaf [
                  0xd4011801f43702ca4ddf03659a47036cecf2cb04])
                (.leaf [
                  0xd44d4203e1cadcdf0411463497046c57f2cb04889aeb033c2d654704,
                  0xec01f01802375e021cf402])
                )
                (.branch 225
                (.leaf [
                  0x65472d03dabc4d0311851c1304b9cecb0c044c379af40442d4c5b604,
                  0xeb011801f26ca1037607ed03])
                (.branch 55
                (.branch 182
                (.leaf [
                  0x70012d011c1f02e3ce0c03f8f2edf004])
                (.leaf [
                  0xe3c5f803a1caeb03704711034dda182a047e57f2d404bc0cceec04,
                  0x6501f0ed021f1c02cbb92d03])
                )
                (.branch 182
                (.branch 19
                (.leaf [
                  0xf801f401dc01ed5b02881f9703ce0ce3f204074c7003])
                (.branch 31
                (.leaf [
                  0x8501f8c302ed077603f2e3ce0c04f45b4c9a04])
                (.branch 151
                (.leaf [
                  0xf801f4012d015e5b02cee3f20331221c03073c0c03])
                (.leaf [
                  0x2d96029a88768504f2e3ce0c047007edf0041cf45b4c043c34312204,
                  0xf801dc015e0146c302])
                )
                )
                )
                (.branch 19
                (.leaf [
                  0xcbb981da04ab88971f044d5b4c4704bc0cf2ec04ce42c5d404,
                  0xf8e302f4a102dc6502ed7e077004])
                (.branch 31
                (.branch 197
                (.leaf [
                  0xf20185f402b90c02ed7607034c475b9a04])
                (.branch 236
                (.leaf [
                  0xd401ca01070118f8029a5b4c037685df4d04])
                (.branch 77
                (.leaf [
                  0xe301c301f4a102ed0702b9f802659a026ccbce03])
                (.branch 203
                (.leaf [
                  0xa10185016501f8e302ed0776035b4c479a04])
                (.leaf [
                  0xca8502b9bc026ca10218f8da03ed0776df04e3ce0cf2044c5b9a4704,
                  0xf401c301d46502])
                )
                )
                )
                )
                (.branch 236
                (.leaf [
                  0x5bca9a03077e1c4c043446312204f81881f00476854d7004,
                  0x5e01dfdc02889702575442d404])
                (.branch 12
                (.leaf [
                  0x8118dac50485709776045e475b4c04eb3134460422df9aca04,
                  0xf801dc01f4a102ab8802ed541c03])
                (.branch 71
                (.branch 240
                (.leaf [
                  0xdac30285761c036c342203cbc5bcdf04])
                (.branch 197
                (.leaf [
                  0xf2018501eb310297ed027e071c76049657223404])
                (.leaf [
                  0x54f2ed0331df02ab9697031881cbda047e071c76046c57342204,
                  0xbc018501ebdc02f8c302])
                )
                )
                (.branch 197
                (.leaf [
                  0x31eb029788769a043c2d2296047e1c5b4c047007edf0048511344604,
                  0x5e01f4f202b95702])
                (.branch 240
                (.branch 203
                (.leaf [
                  0xe301a1014d01886502465b4c033c2234031c768503])
                (.branch 133
                (.leaf [
                  0xc30165015b4c02e3dad403a16c2d03bcb9ce3c04])
                (.leaf [
                  0x887602f44c1c0365d4ce034ddfdabc0446345b11046c222d3c04,
                  0xe301c301b901caa102])
                )
                )
                (.branch 34
                (.branch 212
                (.leaf [
                  0xc301bc011801ed070211b9025e5b4c0388769703])
                (.leaf [
                  0xed07eb0318f8da03ab889776046542f2035b4c4d0311cbb9ce04,
                  0xc3015e01e3bc02a17e02])
                )
                (.branch 218
                (.leaf [
                  0x5e6c0234465b03f265ce4204761c077e0431ca9aeb041185977004,
                  0xed01a10188014cab02])
                (.branch 235
                (.leaf [
                  0x42ab026cf8810311857097041c5b7e4c042a182d3c0454f257cb04,
                  0xc301bc01960176df02])
                (.branch 242
                (.leaf [
                  0x71c02889a02b9962d3c0446df763104705e5b4c043411859704,
                  0xc301ab011801dcca02])
                (.branch 76
                (.leaf [
                  0xa1d40288857603182a026ce3f80331cadf0311b9cecb0465422d3c04,
                  0xed01bc01dc3402])
                (.branch 60
                (.leaf [
                  0x46f402f8e3110370cadf03cb5457d4047eed1c5b044d97768504,
                  0xdc01a1015e019a8802])
                (.branch 151
                (.leaf [
                  0xa17e025e5b02dfbcf40354422d032a071c03f8e3d481046cce57cb04,
                  0xb90131011801])
                (.branch 203
                (.leaf [
                  0xa12a02abe302659a88034d42021ced5b03314634037e07707604,
                  0xf801dc01855e02])
                (.branch 126
                (.leaf [
                  0x965e02543102886502e311f8034d2abc03cadf9a850442abb9ce04,
                  0xf401dc011801])
                (.branch 223
                (.leaf [
                  0x5e01c354025b1c1103182d2a0334ab6c03f881b9960465ce425704,
                  0xe301a1018801])
                (.branch 206
                (.leaf [
                  0xf4a102889a025e81022d2a180334314603ca5bed1c04704d857604,
                  0xf80154010701])
                (.branch 112
                (.leaf [
                  0xe3bc029a8802ab6c34031cf402182d2a03f881b9960454d4425704,
                  0xdc01a1014601])
                (.branch 28
                (.branch 66
                (.leaf [
                  0xdc01bc019a015e01180146c302968802e36cf803])
                (.leaf [
                  0xe3ab02c346024dbc029a88022d1802dc65d403346c5703f881b99604,
                  0xa1015e01])
                )
                (.branch 52
                (.leaf [
                  0x5e01f4a102ed0702c35402ca4dbc03f8e381d40488769a032d182a03,
                  0xb9016501])
                (.branch 212
                (.leaf [
                  0x960107ed026c5e02c33102b9bc022d182a03115b46038885769a04,
                  0xf401ca01])
                (.branch 118
                (.branch 45
                (.leaf [
                  0xf401dc015e01f8c30257e302cabc02115b02])
                (.branch 87
                (.leaf [
                  0xf4015e01dcca02f8c3022abc02115b02])
                (.branch 248
                (.leaf [
                  0xf401dc6502cabc025442025e5b022aa102])
                (.branch 161
                (.leaf [
                  0xe3015e011801dc6502c35402bcb9025b1102])
                (.branch 185
                (.leaf [
                  0xf401ca016501e36c02c35402182a025e5b02])
                (.branch 91
                (.leaf [
                  0xc301bc019601dc65026ce302544202182a02])
                (.leaf [
                  0xf401ca01c30196011801e3110265dc026c5e025442022abc02])
                )
                )
                )
                )
                )
                )
                (.branch 185
                (.leaf [
                  0x65010701f4a1028885025e6c024d182a03c354314604ed5bca9a04,
                  0xe301])
                (.branch 154
                (.leaf [
                  0xab01a1011101bc4d020746025e9602545742032d182a03f881e36c04,
                  0xdc01])
                (.branch 45
                (.leaf [
                  0x5e015701f4bc02ab8802c33102ed0702f881e303854dca035b114603,
                  0xdc01])
                (.branch 70
                (.leaf [
                  0xed015e01dc6502bcca02ab968803182a4d03e36cf8810442a15703])
                (.branch 87
                (.leaf [
                  0xed01dc01ab015e01f4bc02c3310281f802072a02881185035b4dca03])
                (.branch 202
                (.leaf [
                  0xf401c30165015e0118011101544202072a02ab968803e36cf88104])
                (.leaf [
                  0xc33102ed0702a196025e5b0254420285118803184d2a03e36c81f804,
                  0xab01f4bc02dc6502])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c180 :
    checkPm1HalfCert 250
      0x115380a94104c281240080284c901324861186068b031c412922404990b1080 11
      t_Table2Half_c180 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_180`. -/
theorem Table2Half_250_chunk_180 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x115380a94104c281240080284c901324861186068b031c412922404990b1080 11 c = true :=
  ⟨t_Table2Half_c180, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c180⟩

private def t_Table2Half_c181 : NatCert :=
  (.branch 107
    (.branch 126
      (.leaf [
        0xab01a4014001f4d3d6033e2fec03a9c74f5004])
      (.branch 222
        (.leaf [
          0xb401a401f6f402503e2f0398a795034f558103])
        (.leaf [
          0x50d6d30340b4a903817ba495042bc907ed042f3e5b4c04e11fc74f04,
          0x5501f6f402a79802eccfab03])))
    (.branch 211
      (.leaf [
        0x7b7e0c03cfecabc90439f83b3e049565a9c70498f2428104,
        0x6801b49702e3a4da032f6e02554f401f04])
      (.branch 152
        (.branch 112
          (.leaf [
            0xec01d6f402a9abde03dac5d4a404555088c704])
          (.leaf [
            0xecdaf40355885003c5d4a43b042b8eed5b044cdec9ab04e11f4fc704,
            0xd6016e5c02b4a94003f6cf0703]))
        (.branch 196
          (.leaf [
            0x2f0ceccb044f40a9dc04da95817b049788abb40489f2e3d404,
            0x7e01a44202687002f120ce03f83b395c04])
          (.branch 212
            (.leaf [
              0x686ef4034f408eed0455503e2004e11fc7a9042b705bb504,
              0xaaa702f6a302889702de4c0703ecbcb9b404])
            (.branch 62
              (.branch 207
                (.leaf [
                  0xe201a401bcb402262b027a7b02f468a903b9d6aa9504])
                (.branch 163
                (.leaf [
                  0xb40168017b4f02f2de42c904aab9bcce04e11f7e8104])
                (.branch 123
                (.leaf [
                  0x8e016801b44202f6e2f403262b02d6aab903e11fc7a904])
                (.branch 169
                (.leaf [
                  0x8e018101f6e2027af24203d6bcceb904c97e072b04])
                (.branch 185
                (.leaf [
                  0xf6f40226f2022b0702e11f8e4f04edc9de7e04])
                (.branch 43
                (.leaf [
                  0xf401a401ceb402e11ff6037a68f203bc95aad604])
                (.branch 214
                (.leaf [
                  0x81016801f6e2028eab027af24203c9b47e0704])
                (.branch 242
                (.leaf [
                  0xb4ab02f6e20703c795aa038e4f1fe104])
                (.leaf [
                  0x7a6802f6e2f403ab42b4ce048e4fe11f0481a495aa04dec9077e04,
                  0xed012601c7bc02])
                )
                )
                )
                )
                )
                )
                ))
              (.branch 226
                (.branch 222
                (.leaf [
                  0xb4018e01a7bc027a680281a495034f4d263b04])
                (.branch 242
                (.leaf [
                  0xb4018e01c7950239ab024cd6b503a9404f1f04])
                (.branch 66
                (.leaf [
                  0xf8018e017e01c7a968034cb502ecbc7ba70426d63b4f04])
                (.leaf [
                  0xa4d6c703ecbc0cb404ab4cc9cf044d263b037e95a77b04a9401f4f04,
                  0x6801b58e02f88102397a02])
                )
                )
                )
                (.branch 236
                (.branch 199
                (.leaf [
                  0x8e01f8f6024281024c7e07035c4d5b7004])
                (.leaf [
                  0xf88f5c6e04404fdc1f043baaa495044d5b4c5504a32b8e7004,
                  0x6801d6b5028142027ef60703a9889703])
                )
                (.branch 101
                (.branch 207
                (.leaf [
                  0xb4014d012b01f4a1027b8f023b554003cbb9a7bc04])
                (.branch 85
                (.leaf [
                  0xf601e301cb018f012b01a1f402edde7bf804b9a7bcda04])
                (.branch 126
                (.leaf [
                  0x4d01f88f02abe302404f3b03f4b5a303b9cbbcda04])
                (.branch 129
                (.leaf [
                  0xa1013b01dec9ab03f6f45b03bca74d03a307edb504])
                (.branch 181
                (.leaf [
                  0xe3014d011fab02f88f7b03404f3b03cbb9bcda04])
                (.leaf [
                  0x4d5b02401f4f03a7b9cbbc04ed07f6a3048f7bdaf804c94c2bde04,
                  0xb4013b01f4a102e3e1ab03])
                )
                )
                )
                )
                )
                (.branch 143
                (.branch 112
                (.leaf [
                  0xe301dc01885502f4cbd60342abde03bca7b9aa04])
                (.branch 222
                (.leaf [
                  0x3b01f6f402b9b402a7cbbcaa04554f4d4704])
                (.branch 85
                (.leaf [
                  0xe301a701f4d602422b02f6edcf03b9cbaabc04])
                (.branch 181
                (.leaf [
                  0x7e01e33b02cbb9bc0388ab024f4d470342401f03])
                (.branch 79
                (.leaf [
                  0xe301cb0188015b01b9aaa7bc0407f67e0342abc9b404])
                (.branch 126
                (.leaf [
                  0xf401e301dc0188ab02403b024d424703cbbcd6b904])
                (.leaf [
                  0xa7cb0240dc1f03ed07cff6044d474c5b04bcb9aad6042b42c9ab04,
                  0xf401e1013be302b48802])
                )
                )
                )
                )
                )
                )
                (.branch 170
                (.branch 112
                (.leaf [
                  0xf201f101e301de01c501b601880155014201])
                (.branch 207
                (.leaf [
                  0xb4016e01c57b022b400268b6025588f103264d2f03])
                (.branch 77
                (.leaf [
                  0xf601e3017b016801b440022bf102e1881f03ed07c9de04])
                (.branch 222
                (.leaf [
                  0xf601c501b4018e01554f0268b6022697026e2fa3f104])
                (.branch 241
                (.leaf [
                  0xb66802e15b024f2602c9077bed044042b403])
                (.leaf [
                  0x4f7b02b4b642038897e11f045b2f26034cc9075504402bed8e04,
                  0xf201f6a302c5e3026e6802])
                )
                )
                )
                )
                )
                (.branch 112
                (.leaf [
                  0xf4d695cb045588c750040c89e3f204a4b642c504bca7dab904,
                  0xdcce02f88102a1a902ab39de0320f17a03])
                (.branch 185
                (.leaf [
                  0x881f97a9045c3b4d26044cc9077e042b8e404f04decf5bb504,
                  0xf601e3c50255e102f2ed7b03a1f4a303])
                (.branch 163
                (.branch 92
                (.leaf [
                  0xb401f27b024c9702da6802e11f4f81040cc9de7e04])
                (.branch 129
                (.leaf [
                  0xdc015b01bcce028897023b39020cc9de0368a74703])
                (.leaf [
                  0xf8e33b037bcef20388971fe104b639424704bcdaa7c5040cc97ede04,
                  0xdc01b45b02cb68024f4c02])
                )
                )
                (.branch 242
                (.branch 199
                (.leaf [
                  0xf601da01b4015c018e0702b6ab39034c2f5b03])
                (.branch 220
                (.leaf [
                  0x5b01b69502074c2b0388b4ab03396e4703])
                (.branch 136
                (.leaf [
                  0x5b014f400239f602da95c5b60407b54c2b04])
                (.branch 181
                (.leaf [
                  0xab01da95c5034f401fa904396e475004])
                (.branch 171
                (.leaf [
                  0xda01d6015c0107012f5b02404f02956e475004])
                (.branch 91
                (.leaf [
                  0xda01d6010701c5b63903404f1f036e979503])
                (.leaf [
                  0xb44002dac5b6038e97024c2b0703a950950355e11f4f046e5c473904,
                  0xf601d6012f01])
                )
                )
                )
                )
                )
                )
                (.branch 220
                (.branch 126
                (.leaf [
                  0x2001ab8802f4cbbc03e33bf826044d42476e04])
                (.branch 66
                (.leaf [
                  0xcb01880120bc02ed077b03f45b4c03e33bf82604])
                (.branch 71
                (.leaf [
                  0x3b01cfab027b81f803bc0ccbb4042bed07c904])
                (.branch 188
                (.leaf [
                  0xa1018101ab8802f83b26035bedcf0307c94c2b04])
                (.branch 201
                (.leaf [
                  0xa1015bf402f8202603b68195034d393b6e04])
                (.leaf [
                  0x4d3902edcf5b03cbb6810388b4ab03206e0c03072b4c03263b95f804,
                  0xe3017b01f4a102])
                )
                )
                )
                )
                )
                (.branch 71
                (.leaf [
                  0xa4dac581048e97b5ed04bc0c2f8904c9077e7b04ab1fe1cf04,
                  0xd601f6f102b4cb023bf802de2b4003])
                (.branch 151
                (.branch 197
                (.leaf [
                  0x701f46802502f0c0340554f03de2b7e5b04])
                (.leaf [
                  0xce5ce3032f5b027e070c7b04f8393b500481402b4204bccbb6a704,
                  0xde01a4a102554f02da68f403])
                )
                (.branch 197
                (.leaf [
                  0x6e0c50032b40ed03892f882604b4c9077e048ee11f4f04de4cb55b04,
                  0xd6015501f6cf02a968f403])
                (.branch 222
                (.leaf [
                  0xf6f4f1035c8e7a03a49581cb044f4d263b04202f506e04b6dabca704,
                  0xce01a10155b402688902])
                (.branch 126
                (.branch 110
                (.leaf [
                  0xe301d6b502ab8e02cbda7a03a9404f2604])
                (.leaf [
                  0x42a4024d2f8e0320f17ada04a9c78850045ccecbbc04404f3b2604,
                  0xf8016801abe302d6b5f403])
                )
                (.branch 181
                (.leaf [
                  0x4dbc0288f17a034f40a91f0420ce0c2604a48195da043b39506e04,
                  0xe301cb68027bf80242ab02])
                (.branch 188
                (.leaf [
                  0x503b0281e1f8032688a903ed8e2b5b0442c9abcf04551f404f04,
                  0xf601a4a102687a024c0702])
                (.branch 66
                (.branch 38
                (.leaf [
                  0xf6018e01daa76803c755e1037bed07034cf4f103])
                (.leaf [
                  0xa968f4038e07ed03555be1037ba7da89044c2f20f1043bc7d64f04,
                  0xf601cb018801e3f802])
                )
                (.branch 38
                (.leaf [
                  0xb481b6037a680239506e034c55c907047ba4a7da04cfe11fab04,
                  0xc701a101ed8e02f6f4f103])
                (.branch 79
                (.branch 167
                (.leaf [
                  0x6e015b01e37a02f6073903b488c9ab04])
                (.leaf [
                  0x5bf60268890207b402395c7a03c9abcee30495dab6cb042f0c206e04,
                  0xf801a4a102f18802])
                )
                (.branch 110
                (.branch 129
                (.leaf [
                  0xf601d601a7017a01c9ab025ba9028e07ed03])
                (.leaf [
                  0xcbb6a703f607ed035540b4037b897ada04e15bcf8e042b4cc9ab04,
                  0xe301d601a91f02])
                )
                (.branch 167
                (.leaf [
                  0x39f602b4814003d6c7503b044cc9072b048e5be1cf041fab885504,
                  0xf401ed01e37a02])
                (.branch 85
                (.leaf [
                  0x2b39027b0cce03a9a4a103f6cff8ed048e2f897a0495dab6cb04,
                  0xd601e35c0268f402])
                (.branch 142
                (.leaf [
                  0xf44cd603b6680220ce02f639f803a9a15003c90cb4cb04da81a49504,
                  0xe301c7017b01])
                (.branch 218
                (.leaf [
                  0xf6ed025b5c020c2f023bc7d603b440a9034c2b07c90439e11fab04,
                  0xce01a1018801])
                (.branch 129
                (.leaf [
                  0xc76802ed07f603a1d602ab88c9035bf4a9033b397a5c04200c2f5004,
                  0x4d01f1ce02])
                (.branch 169
                (.leaf [
                  0x7b01f6f102e3cff803cb2f7a032bc9074c044d3b5c390420890cce04,
                  0xd601b601])
                (.branch 57
                (.leaf [
                  0xf4a10240b402688902edcf5b03f14c202f04c7a495d6047b0ccec904,
                  0xe3018801])
                (.branch 201
                (.leaf [
                  0x400168f402b6a4a1035b4d5c031fe1f60389207a2f04d695503b04,
                  0xf801f101])
                (.branch 214
                (.leaf [
                  0xf87b02f1f60240b402687a022b07025c4d5b03e3cfab032f20890c04,
                  0xb601])
                (.branch 47
                (.leaf [
                  0xf6f402c76802b440027ba495032bed07035ce33bf804ab1fe1cf04,
                  0xce01])
                (.branch 227
                (.leaf [
                  0x4d01b48802a1f4022050027bed070368cbb60340c71f032b4c5b03,
                  0xf601])
                (.branch 248
                (.leaf [
                  0xf45b02c74002cef102b6a4a1030c4d02ab881f037a68cb03074c2b03])
                (.branch 91
                (.leaf [
                  0xa1014001f1ce02cb68b603077b0c03881fab03c73b95a40420897a03])
                (.branch 171
                (.leaf [
                  0xf101a4a102ed40024d5c020c0702f468cb0389207a035095c73b04])
                (.leaf [
                  0x897bce0c044c2bf12004f6cfed0704a495b6cb0488e11fc704,
                  0xf46802b44002a15c7a03504d3b03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c181 :
    checkPm1HalfCert 250
      0x156300e5458cab012700e9a01a0c3024c0149201821b0854a00884180001080 11
      t_Table2Half_c181 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_181`. -/
theorem Table2Half_250_chunk_181 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x156300e5458cab012700e9a01a0c3024c0149201821b0854a00884180001080 11 c = true :=
  ⟨t_Table2Half_c181, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c181⟩

private def t_Table2Half_c182 : NatCert :=
  (.branch 196
    (.leaf [
      0x2f340268a9dc033b395c0393b48b4004f120d0df048810978204,
      0xe3014201b89a02cb9602])
    (.branch 226
      (.leaf [
        0x68c7ca03d6b8263b04964c8b0339420d1f048ec3a0b504859aa94004,
        0xcf01b493024d3e02])
      (.branch 217
        (.branch 130
          (.leaf [
            0xe301b9aa029dcf0255af029342391604])
          (.branch 22
            (.leaf [
              0xf4e502cfe30250aa02976b022fb9206e04])
            (.leaf [
              0xf45be5032f50b903cf97850355b4a0af044239931004f1206b6e04,
              0xe301c3019d01aa9602])))
        (.branch 133
          (.leaf [
            0xb4c3afa004cbb9aa960465b642390410dcc7eb049d20473e04,
            0xa101f1e3025b4c02f01fe103])
          (.branch 151
            (.leaf [
              0x5bd32b1604eb8b68f4043b4055af04d0cbb65c04b9aa504704,
              0xe301df0193423903a32fa103])
            (.branch 211
              (.leaf [
                0x396b0296b4938b043e3b55400468eb656e0442341f1004a9bbb89a04,
                0xe301c301df2f02c7cf02])
              (.branch 71
                (.leaf [
                  0xdcf0296b493cb04df2fdcf10482e110b5043baf408e04f61f163404,
                  0xd001c301a32b02f0ebd603])
                (.branch 130
                (.leaf [
                  0x2bf72603aaa1d603dfcab6cb04af55409a043916420d048e9d3b5c04,
                  0xe301b9019301f0cfbb03])
                (.branch 175
                (.leaf [
                  0x96cb93032026f703cfc7a3ca0442390d2b04bbeb68b904f6101f3404,
                  0xe301b6015b01dcf102])
                (.branch 235
                (.leaf [
                  0x9655e1032f204c03cb5cd0df044293b44004390d2b1604f7118e5b04,
                  0xcf01c301a926a303])
                (.branch 187
                (.leaf [
                  0x8e1102b455964004d6c7aa50042b26e5f704f693e110046b4da0a304,
                  0xe301f4cb026e423903])
                (.branch 160
                (.branch 16
                (.leaf [
                  0x4c2b02cbb9b6036550aa03e33b2603])
                (.leaf [
                  0x2b4c02cbb6ca039388961f0450aab9110426f765b804340d423904,
                  0xf4013b01f0dc02e3cf02])
                )
                (.branch 220
                (.leaf [
                  0x9688b493042b2026f7043b394d6e04d011b6cb044c0d5b9a04,
                  0xe301c30142cf02f4a3a103])
                (.branch 16
                (.branch 107
                (.leaf [
                  0xe501d001b4018b0150014c013e012f012b01])
                (.branch 110
                (.leaf [
                  0xe301cb01b601b401aa018e014c012b012601])
                (.branch 47
                (.leaf [
                  0xe301b4016801aa5c3b03d02be58b04])
                (.leaf [
                  0x658e02a3a15003264d3b034c2bf12004b9cb68e504d0b65c3e04,
                  0xe301dfaa02b48b02])
                )
                )
                )
                (.branch 91
                (.branch 107
                (.leaf [
                  0xf001d601d001c701c301b801960140011f01])
                (.branch 184
                (.leaf [
                  0x960168014201f1e3029dd0200339cb02])
                (.leaf [
                  0x9d3b02d6a3a103f120dfd0044240f01f0439aacbb904c788656e04,
                  0xe301c3019601b66802])
                )
                )
                (.branch 163
                (.leaf [
                  0xddf02f0e11f03e33b3e038b96938804b9cb68e5045cb6423904,
                  0xb401f7d0024cc302aa6502])
                (.branch 136
                (.branch 229
                (.leaf [
                  0xca01c3013b0120aa0234cff603b64d423904])
                (.branch 57
                (.leaf [
                  0xe3014001f46802cf4c0220dfd003a1b5ca03])
                (.leaf [
                  0x403b02d0b92003f6f0cf03aaa1f4b50434422b0d04cbdfb6ca04,
                  0xe301c30168014d4c02])
                )
                )
                (.branch 208
                (.branch 64
                (.leaf [
                  0xf601a1016801e3e1024c2fb5036539aa6b04])
                (.leaf [
                  0x4c2f02f0b85503e36b3b2604aaa19396040d1f4239048ee1c3b504,
                  0xf601b401686502])
                )
                (.branch 107
                (.leaf [
                  0xc3f602a9c75003b4965540049316340d04e59a8b4c04b8f0e11f04,
                  0xcf012b01f4d6023e2f02])
                (.branch 184
                (.leaf [
                  0x504d423904f4e568cb049d8e115c044c202f3e040d93163404,
                  0xf601e3f102b48b9603])
                (.branch 142
                (.leaf [
                  0x205502d6cb2603a1b63e039aa968ca040d4cf4e50439b96e5004,
                  0xf601e301c7aa02b44202])
                (.branch 57
                (.leaf [
                  0x9d6802b4965503f1df2fca04e5d64cb504201126f704a9409a8b04,
                  0xe301f4a102c7cf02])
                (.branch 154
                (.leaf [
                  0xcbf702164202b5aac7d604a13eb65c04341f9693042f20f11104,
                  0xf601b9014d01e3e102])
                (.branch 199
                (.leaf [
                  0x9d2602968b4c03cbdff4034db63e5c043416b4930411f1202f04,
                  0xe301f6c302a14202])
                (.branch 241
                (.leaf [
                  0x689d0226cbe5033b50aad604c3b440a9044d42b65c049693e18b04,
                  0xcf01a1b502])
                (.branch 229
                (.leaf [
                  0xc3a902553b022011aa50049dcff6e104b62f4d3e0493b4163404,
                  0xca0196015c4202])
                (.branch 157
                (.leaf [
                  0xb96e029693cb03554d5003420d1f4004b62fcadf04b5d6aaa104,
                  0xf401e301c3a902])
                (.branch 47
                (.leaf [
                  0xe3cf02a968f4035c3baa032b42160d04c3b4408b0496f0e11f04,
                  0xd6015501f69302])
                (.branch 66
                (.leaf [
                  0x3b01f711e32604e1c3b5f604ca688ba904203e4c5504dfd6aacb04,
                  0xf4019601])
                (.branch 85
                (.leaf [
                  0x6e012b01c39302a9f4aaa104cfcaf60d045c6526f704b968b6cb04,
                  0xe301d601])
                (.branch 169
                (.leaf [
                  0x6e01e3cf02cbb6b903b54cd603f693169604342b2011044d3b5c3e04,
                  0xf001])
                (.branch 203
                (.leaf [
                  0xe3018b01b5a1024d4c02403b026520506e0434160d2b041ff6e1cf04,
                  0xf001])
                (.branch 181
                (.leaf [
                  0xe301df011601b9680265f72603938b9640044d3b506e04341f112004,
                  0xf001])
                (.branch 214
                (.leaf [
                  0xe301b66802c340b4032b201103f6cf0dca046e5c4d3e049693163404])
                (.branch 32
                (.leaf [
                  0xa101c3b40268f4023b5c02e3cfe103160df6034db6ca03408b969304,
                  0xf001])
                (.branch 64
                (.leaf [
                  0xe301f4a102164c0265686e03f634e1cf04b9aa501104df4db65c04])
                (.branch 246
                (.leaf [
                  0xe301a101b48b024d4c022b26026865b603aa50b911043b6e3e5c04])
                (.branch 92
                (.leaf [
                  0xf001c301680150010df402b496b903cacfe1031693341f042b4c8b03])
                (.branch 139
                (.leaf [
                  0xf001df01b901a1b60265aa02341f160d044d3b3e5004e326f71104])
                (.leaf [
                  0xf0e196032bf72603df686ef404b91150aa04931f1634044d3ecab604,
                  0xa1016501c3b402e33b02cf0d4c03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c182 :
    checkPm1HalfCert 250
      0xd3082e92498c980b70860b24c8492400004920182130854a10884180432000 11
      t_Table2Half_c182 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_182`. -/
theorem Table2Half_250_chunk_182 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0xd3082e92498c980b70860b24c8492400004920182130854a10884180432000 11 c = true :=
  ⟨t_Table2Half_c182, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c182⟩

end ForbiddenDifferences
