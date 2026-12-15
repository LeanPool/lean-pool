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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 17)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c81 : NatCert :=
  (.branch 72
    (.branch 55
      (.leaf [
        0xf20184012d01117002ebcab603751b0cec04])
      (.branch 34
        (.leaf [
          0xf2017601ebb60211978803c31b0cec045e5b4c9004])
        (.branch 85
          (.leaf [
            0xf20197012d9002ebb6ca038475c370043cec0c1b04])
          (.branch 117
            (.leaf [
              0xeb9a029081023c2d02dfeedcca041197888504])
            (.leaf [
              0x2d540211889703dfcaeeb6045b5e904c043c1b0cec048470768504,
              0xebdc02f28102c39a02])))))
    (.branch 117
      (.branch 85
        (.leaf [
          0x1801ebe30297ca023c2d6503bcda90c504])
        (.branch 144
          (.leaf [
            0x3c011101ebdc02df07ee039a976503474dca03])
          (.branch 238
            (.leaf [
              0x81014d019a654703e12e978804185d2d3c04])
            (.leaf [
              0xf007eb03ca4dbcc5048837859a044611470318da5d3c04e1dc972e04,
              0xdf01e38102652d02]))))
      (.branch 85
        (.branch 27
          (.leaf [
            0xeb01d401ca01c501bc01970190017001])
          (.branch 236
            (.leaf [
              0x84011c011801ca977003d4429003])
            (.branch 197
              (.leaf [
                0xf201eb011c01b93c2d0c049770ed03])
              (.leaf [
                0x1c90028466e3039770caed04b6d44265042a2d18da04b9bcce0c04,
                0xf2cb023cc302eba102]))))
        (.branch 102
          (.branch 31
            (.leaf [
              0xd4a1029a7602cecbc303ca4db647043785eedf04])
            (.branch 71
              (.leaf [
                0xcb0197c302eeebdc0381907ee104df85763704])
              (.branch 223
                (.leaf [
                  0xce018101a1eb0297881103902d7e032a3cc303])
                (.branch 151
                (.leaf [
                  0xee019001cecb02a1eb023c2a2d03817eb6d404])
                (.branch 55
                (.leaf [
                  0xeb01e1012d2a02ce11cb03704dca037ed4a1b604])
                (.branch 126
                (.leaf [
                  0x9a014d01cecb023c2a0288851103eedcebca04])
                (.leaf [
                  0xa12d02cedc0270110281d4cb03e12a3cc30485764690044db6ebca04,
                  0xee019a8802])
                )
                )
                ))))
          (.branch 144
            (.branch 182
              (.leaf [
                0x9a01dcce02070c0270ed97033c342203])
              (.branch 236
                (.leaf [
                  0x9a014d01840702575402dc34970370dfca2204])
                (.branch 202
                (.leaf [
                  0xab0154011134022a84026557ce03073c1b0c04])
                (.branch 27
                (.leaf [
                  0xab017001eb9a0257540211973403eedcdf2204])
                (.branch 34
                (.leaf [
                  0xab01a1016597024d4702ed07eb03cb110cce04])
                (.branch 206
                (.leaf [
                  0xee01a1019a0154014d2a023497027007dfed04])
                (.branch 7
                (.leaf [
                  0xdc01ab01a1014d01cb5457039a65470311349703])
                (.branch 101
                (.leaf [
                  0xed01ab01cb54024ddf023411ee03a12a8403])
                (.branch 52
                (.leaf [
                  0xed01a101cb54029a47024d70df030c2a8403])
                (.branch 237
                (.leaf [
                  0xdc01cb01ab014d01a157021147023c2a0c03])
                (.leaf [
                  0xeb01ab01dfdc0257a1029a970254840211eecb03474d70033c2a0c03])
                )
                )
                )
                )
                )
                )
                )
                )))
            (.branch 132
              (.branch 31
                (.leaf [
                  0xec011801376c02d44df2039a654703cadfeecb04])
                (.branch 71
                (.leaf [
                  0x1c011801e1df02f0ebee03f26ccb57049737dc3404])
                (.branch 235
                (.leaf [
                  0xdf0197e1021c1102423702182d3c03f26c57cb04])
                (.leaf [
                  0x889a021c11ee036557f2d404cadce197042d6ceccb04423c343704,
                  0xf05e02df46024d1802])
                )
                ))
              (.branch 60
                (.branch 202
                (.leaf [
                  0xe3017601f05e028811024c7e460354d4f25704])
                (.branch 238
                (.leaf [
                  0x5e0154019a978803a17ef257044d705b4c04])
                (.branch 126
                (.leaf [
                  0xe301dc019a01cb54025eeb024ddfc5031188978504])
                (.branch 77
                (.branch 84
                (.leaf [
                  0xe301dc01a1019a0188015e011101])
                (.branch 17
                (.leaf [
                  0xf001ed01dc01a1019a015e015701])
                (.branch 240
                (.leaf [
                  0xe301cb01a101880146011c01])
                (.leaf [
                  0xe301dc01cb015e014601ed1c02889a02a15702])
                )
                )
                )
                (.branch 84
                (.leaf [
                  0xe301a1015e01dfdc025b11029a88eb039776708504])
                (.branch 151
                (.leaf [
                  0xf2015e01ebe3021c5b02dfcbc50357a1b6d404])
                (.leaf [
                  0xcbf257031c11029aedf003705e4c5b04b6a1d4eb04468576df04,
                  0xe3018801dcc502])
                )
                )
                )
                )
                )
                )
                (.branch 182
                (.branch 55
                (.leaf [
                  0x2d01ed1c02f2e3ce0c04e11f70f004])
                (.branch 151
                (.leaf [
                  0x2d0107015e5b0231221c03f2e3ce0c04])
                (.leaf [
                  0x9a88857604f2e3ce0c04705e5b4c04ed072ef00434221fe104,
                  0xdc011c01962d02c3463103])
                )
                )
                (.branch 225
                (.branch 12
                (.leaf [
                  0xedeb02dac5180347a102374c9a03851c76ee04])
                (.branch 238
                (.leaf [
                  0xf2ce029a4c02184d02a16c5d03652d424704])
                (.branch 206
                (.leaf [
                  0xed01a1014d012dda18034c1c07039a37857604])
                (.leaf [
                  0xc56ca1034c1c0703b9bccb038576379a04da182d5d044742d44d04,
                  0x1101f2ed02eb6502])
                )
                )
                )
                (.branch 55
                (.branch 12
                (.leaf [
                  0xeb0170ed02dac518031c1f0247a1ca03])
                (.branch 27
                (.leaf [
                  0xeb017011025dd402c5bcca0357f01f03])
                (.branch 236
                (.leaf [
                  0xd4011c01185d02ca704d0357f01f7e04])
                (.leaf [
                  0xcaa1eb0311b9cb0370f0ed7e0465472d03c5bc4d2a04ce5dd45704,
                  0xf2e3021f1c0218da02])
                )
                )
                )
                (.branch 93
                (.branch 151
                (.leaf [
                  0xeb012201f24202cbc5dfee04471bb9ec04])
                (.branch 202
                (.leaf [
                  0x76011101c34c02f2f04203b9ec1b03881f9603])
                (.branch 238
                (.leaf [
                  0xf2019a0196012e1f880370c34c03421b4d4704])
                (.branch 112
                (.leaf [
                  0xf201dc019a019601c5420288eb2e031bcbecb904])
                (.branch 154
                (.leaf [
                  0xc5019601dc2e1f03eccbb91104f24d1b4204])
                (.leaf [
                  0x4cc302f2f0ed032296028876850347424d03dceb2e1f04b91bcbec04,
                  0x1101dfc502])
                )
                )
                )
                )
                )
                (.branch 31
                (.branch 27
                (.leaf [
                  0xd401ca017685024c5b9a03bcc5eedf04])
                (.branch 197
                (.leaf [
                  0xf2018501b90c02ed7607034c475b9a04])
                (.branch 236
                (.leaf [
                  0xd401ca01180107019a5b4c037685df4d04])
                (.branch 77
                (.leaf [
                  0xe301c301b901a101659a02ed07ee036ccbce03])
                (.branch 203
                (.leaf [
                  0xe301a10185016501ed0776035b4c479a04])
                (.branch 238
                (.leaf [
                  0xc3011801a16c0265f2ce0c045b4c9a4704])
                (.leaf [
                  0xd46502c34c026ca102bcb9da03ed0776df04475bca9a04e3f2ce0c04,
                  0x85011801])
                )
                )
                )
                )
                )
                )
                (.branch 236
                (.branch 46
                (.leaf [
                  0xd4019a0118017e705b03544622034d7685df04])
                (.leaf [
                  0x1881025b4634031c077e4c049aca312204544257f00476854d7004,
                  0x5e01978802dfd4dc03])
                )
                (.branch 238
                (.leaf [
                  0x4d2a180365ce57032eab8897047e6ca12d0442f21b0c04475b704c04,
                  0x9a0154c30296815e03])
                (.branch 12
                (.branch 202
                (.leaf [
                  0x5e0134018876ab03da18810354464c03])
                (.branch 46
                (.leaf [
                  0xa10154019a760218dac503705b4703462285df04])
                (.branch 70
                (.leaf [
                  0xdc01ab01a101705e029a88021ced028118dac504])
                (.leaf [
                  0xed70df03ab3497038118dac504541c3122045e475b4c048885769a04,
                  0xdc01a1eb02])
                )
                )
                )
                (.branch 27
                (.branch 151
                (.leaf [
                  0xeb01bc01810157015b5e02df31220354c5d403])
                (.branch 34
                (.leaf [
                  0xd4014c01bcc502115b028876ab03f0eb5e2e04])
                (.branch 46
                (.leaf [
                  0xbc019a019601705b02d454c503468576df04])
                (.leaf [
                  0x574c029a8576880454c5d403815e96f0045b114634047031cadf04,
                  0xbc01ab01ebdc02])
                )
                )
                )
                (.branch 87
                (.branch 202
                (.leaf [
                  0xc301ab01815e021188022d2a0246077603])
                (.branch 118
                (.leaf [
                  0xdc01c3012d015eeb02115b4703bcc52a03])
                (.branch 112
                (.leaf [
                  0xdc01ab01810146012d011c019a88eb03bc2ac503])
                (.branch 70
                (.leaf [
                  0xdc01ab012d01815e02ed1c029a8802bc4d2ac504])
                (.leaf [
                  0x815e022d4702c33102ed07eb03115b1c03c5bc4d2a049785889a04,
                  0xab01dfdc02])
                )
                )
                )
                )
                (.branch 197
                (.leaf [
                  0xb92d960346312203ed7e1c7604341197850407f0eb2e04475b4c7004,
                  0xf2015e019a8802])
                (.branch 71
                (.branch 240
                (.leaf [
                  0xc3016c3402761c02bcdacb032285df03])
                (.branch 52
                (.leaf [
                  0xf201dfbc02c354021c7607ed048118dacb04])
                (.branch 118
                (.leaf [
                  0x96011801f2bc02ebdc2e036c2202c354dacb04])
                (.leaf [
                  0xebdc02c354027e6cf203ab96970331df22032e1c07ed041881dacb04,
                  0xbc018501])
                )
                )
                )
                (.branch 151
                (.leaf [
                  0xa14202072a025431221c04e3d4ceeb04182dcbda047ef26c8104,
                  0xdf015e5b02b9bc02])
                (.branch 235
                (.branch 203
                (.leaf [
                  0x76012a0142ab02857022035b4c7e1c04])
                (.branch 34
                (.leaf [
                  0xc30176011101f2bc02ab420218da025b4c7e03])
                (.leaf [
                  0x1101ab9602816c025442f203df768570042d182ada041c5b4c7e04,
                  0xc301bc01])
                )
                )
                (.branch 112
                (.branch 203
                (.leaf [
                  0xe301dc01a10146019a88021c2a02ab42342e04])
                (.branch 66
                (.leaf [
                  0xdc01bc019a0146011c016ce302968802182ada03])
                (.branch 218
                (.leaf [
                  0xce0146019a8802a1f2021c2e0234ab6c03])
                (.branch 171
                (.branch 42
                (.leaf [0xdc019a01810154014601])
                (.leaf [
                  0xdc01bc01a1019a014601182d0281f2021c5402])
                )
                (.branch 242
                (.leaf [
                  0x46011c0118019a8802b9962d03dc342e03])
                (.branch 45
                (.leaf [
                  0xbc011c019a880246340281e302dcd4ce03])
                (.leaf [
                  0xbc014601d4a1029a88021c5402dc342e03182a02ceb996036ce38103])
                )
                )
                )
                )
                )
                )
                (.branch 129
                (.branch 202
                (.leaf [
                  0xce0154c30288ab022d6502072a0234114603])
                (.leaf [
                  0xabce025b3402a12d2a039a88650307eddf031c118503c354314604,
                  0xdc01bc4d02])
                )
                (.branch 46
                (.leaf [
                  0x5b9a02a16c7e03182a4d0346df85220465ced4f204c354dacb04,
                  0x7601e3bc0296b902])
                (.branch 126
                (.branch 218
                (.leaf [
                  0xab015e0131011188026542ce03ca229a8504])
                (.leaf [
                  0xdc6502855e02544202ab968803182a4d039adfca220411cbb9ce04,
                  0x3101e3bc02])
                )
                (.branch 203
                (.branch 118
                (.leaf [
                  0xf001e301a12a025b4c5e03654202dc223403])
                (.branch 154
                (.leaf [
                  0xe301dc01a1015e014d014601ab4234031c072a03])
                (.branch 28
                (.leaf [
                  0xe301dc01a1014d0146015ef00288650234ab4203])
                (.branch 52
                (.leaf [
                  0xed01e301a1015e018865024d4c022af00703])
                (.branch 240
                (.leaf [
                  0xe301a1018865025b4d4c0385224603])
                (.branch 70
                (.leaf [
                  0xed01dc015e01e3ab02a12a028865024d4202])
                (.branch 76
                (.leaf [
                  0xed01e301dc01a10131018885024265022a2202])
                (.branch 34
                (.leaf [
                  0xa101e3ab02ed07026588025e5b024d4202])
                (.branch 66
                (.leaf [
                  0xed01e301dc0131018885025e5b022a0702])
                (.leaf [
                  0xed01dc01a1013101e3ab02855e026588024d5b02072a02])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 34
                (.branch 206
                (.leaf [
                  0xf001a10188015b4c5e0376ed0703da184d03])
                (.branch 77
                (.leaf [
                  0xe301c301a10165015e01b91102ed07f00388ab02])
                (.leaf [
                  0xa101f018028811025e5b4c03e3bcda0376ed070365d4f203b942ab03,
                  0xc301])
                )
                )
                (.branch 77
                (.leaf [
                  0xdc34029a8865031c110207edf003a12d6c03c346543104ceb9ab9604,
                  0xe3015e01])
                (.branch 206
                (.leaf [
                  0x888502f054024c5e025b344603da2d182a0431dfca9a047607ed1c04,
                  0xa101])
                (.branch 240
                (.leaf [
                  0xc301dfca0288760265d4026c2da1034c5b1c03b9bcda034634851104,
                  0xe301])
                (.branch 218
                (.leaf [
                  0xa10131015e6c02074c0265f242039a8876038511463404edca5b1c04,
                  0xab01])
                (.branch 28
                (.branch 66
                (.leaf [
                  0xdc011801e3bc02c39a029688026c5e0246df02])
                (.branch 108
                (.leaf [
                  0xbc011801c3460296b9029a658803dcd4df03])
                (.branch 150
                (.leaf [
                  0x1801df9a02c34602f2e3bc03dc65d403])
                (.branch 212
                (.leaf [
                  0xc3015e01bcb902889a02344602182d02])
                (.branch 101
                (.leaf [
                  0xdf01c301a1015e011801e3ab02b9bc02344602])
                (.leaf [
                  0xdf01a1015e01b9dc02c34602889a02182d02f2e3bc0334ab02])
                )
                )
                )
                )
                )
                (.branch 70
                (.leaf [
                  0xe301dc6502bcb9025e6c02ed9aca038896ab032a182d03d442a1f204])
                (.branch 154
                (.branch 45
                (.leaf [
                  0xdc015e010701f2bc02113402abd4e303])
                (.leaf [
                  0xdc0154011801e3bc02965e02072a0211b9026cab3403d442a1f204])
                )
                (.branch 171
                (.branch 202
                (.leaf [
                  0x5e0111010701f26502c354022d182a03])
                (.leaf [
                  0xbc01a101dc6502855e02c331025b110254f202ed07df03182d2a03])
                )
                (.branch 242
                (.leaf [
                  0xc301880118010701dcca02b9962d037631df035b5e4c0334118503])
                (.branch 45
                (.leaf [
                  0xc301e3bc02888502dcd4025e4c02ed0776035b34110331cadf03])
                (.branch 223
                (.leaf [
                  0xe301c301b901886502a16c02182a025442025b3411035e4c9603])
                (.branch 52
                (.branch 42
                (.leaf [
                  0xca01b9015e01e3d40276ed028865024c5402])
                (.leaf [
                  0xe30188015e011801caa10265d402b9bc02ed077603c3544c03])
                )
                (.branch 202
                (.leaf [
                  0xe30176011801b996026c5e022a0702d4654203118802c3544c03])
                (.branch 76
                (.leaf [
                  0xed01e301dc01bcb902317602a16c02182a02888511036542d403])
                (.branch 212
                (.leaf [
                  0xbc016c01c3310296b9025b5e02182a0288851103ed077603])
                (.branch 17
                (.leaf [
                  0xbc0196011801ed7602dc65026c5e0242a102c3315403072a02])
                (.branch 42
                (.leaf [
                  0xed013101e36c02dc650296b902544202888576035b5e02])
                (.branch 118
                (.leaf [
                  0xc3011801e3bc02dc6502a16c0296b9025b5e02544202])
                (.branch 66
                (.leaf [
                  0xdc01bc0196011801c33102ed07026ce3028588025b5e02])
                (.leaf [
                  0xdc0185011801e3bc02ed0702a16c0296b902658802c33154035b5e02])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c81 :
    checkPm1HalfCert 244
      0x5780a94104c281240080204c101324061106068b031c41092640499021080 10
      t_Table2Half_c81 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_81`. -/
theorem Table2Half_244_chunk_81 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5780a94104c281240080204c101324061106068b031c41092640499021080 10 c = true :=
  ⟨t_Table2Half_c81, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c81⟩

private def t_Table2Half_c82 : NatCert :=
  (.branch 76
    (.leaf [
      0xb41804d504e11f102a0465ce895d0493b13948040c2d3c1b04,
      0xa7016c01e288580342f2a103])
    (.branch 16
      (.branch 242
        (.leaf [0xb4016d5802d3c447035d043a03])
        (.leaf [
          0xa17502652089ce04b19f046d045dd53a5804c447a7d3047e6c570c04,
          0xde014d01eab4c903]))
      (.branch 177
        (.branch 211
          (.leaf [
            0xc9015d54027596438404651b3c2d04])
          (.branch 27
            (.leaf [
              0xeae20289545d03dec4d6b5049643827304])
            (.leaf [
              0x4d470289545da704ea193c2d040ddec4b504759643840420e2657304,
              0xc9018201d6a102])))
        (.branch 180
          (.leaf [
            0x6c580dde043a25e22004e1cf4f6d04a147d3c404395d485704,
            0xc001a74d02d61f026589f203])
          (.branch 225
            (.branch 102
              (.leaf [
                0xce019a014d01a12d9f0373204703])
              (.branch 12
                (.leaf [
                  0x1801a147029a739f03583a25d504])
                (.leaf [
                  0x9a7302586c750318d50d9f046547422d042089cef2043a25845d04,
                  0xc901a1014da702])))
            (.branch 13
              (.branch 206
                (.leaf [
                  0xa1014d01542d02883a250382734f1904])
                (.branch 101
                (.leaf [
                  0xa1014d01c9c302259602a7547503193a4f03])
                (.leaf [
                  0xe22089034d4f82032da147035475f2a7043c253a5d049619887304,
                  0xd6014801c9c302])
                ))
              (.branch 93
                (.leaf [
                  0xc9c4b5c30475f2421b044dd38270041fd62ede049f97887304,
                  0x9a01966d02e2204703])
                (.branch 58
                (.branch 159
                (.leaf [
                  0xc9b5027589024d472a0365ce1b0c04])
                (.leaf [
                  0xa12d470389811803deb52ec904cf1f752a046573829704a7f21b0c04,
                  0xc3014d0196ce02])
                )
                (.branch 222
                (.leaf [
                  0xa7a148034d704f03ce8920e20419963c040465978273042d2a1b4704,
                  0xea810225c302])
                (.branch 31
                (.branch 27
                (.leaf [
                  0x9a01b58902585b02ea73e2d304])
                (.leaf [
                  0x9a736503a1a7840318ea04d504c0b5c9c3045be247d304f2890c6604,
                  0xce6c024d5802])
                )
                (.branch 115
                (.leaf [
                  0xa12d6c034d42f203183c39035489a78404cf66485704932a0c1b04,
                  0xce015b5802c3c0b503])
                (.branch 132
                (.leaf [
                  0x3c6c02d6b5c4d304c0574818049a8897032d424765049f9019ea04,
                  0x5e01f24d02e22002])
                (.branch 207
                (.branch 27
                (.leaf [
                  0xea019682028954022ed60225e2d38804])
                (.branch 211
                (.leaf [
                  0x96016501540139c393032d043c0c04])
                (.leaf [
                  0x5493022ed619032539c30389200ca7044765e2880496043c2d04,
                  0xea01a101824d02])
                )
                )
                (.branch 117
                (.branch 46
                (.leaf [
                  0xea019a0182014d1802e2c4654704])
                (.leaf [
                  0x814f02c9b5970348394d03909f88820420e2654704182d19ea04,
                  0x9a013c2502d6c4d303])
                )
                (.branch 159
                (.branch 66
                (.leaf [
                  0x704f02892a025820e203d6c4b5d304])
                (.branch 101
                (.leaf [
                  0xab014f01d3b50293c9022a4d0243255803])
                (.leaf [
                  0xd6c4b5031b0cce03584f4d0320e247d304435766c9042a39482504,
                  0xab018901937002])
                )
                )
                (.branch 27
                (.branch 46
                (.leaf [
                  0xc4019a019601ea580289540282705be204])
                (.branch 130
                (.leaf [
                  0x9a01ea5802895402c4d60248255703])
                (.branch 88
                (.leaf [
                  0x9a01960170015401894802d6c4d3b504])
                (.branch 136
                (.leaf [
                  0x81015401c4b55b03485702706d5e4f04])
                (.leaf [
                  0x90816d039a970257548903b5d3705b0443489625045e4fd6ea04,
                  0xab01e2c402])
                )
                )
                )
                )
                (.branch 37
                (.branch 79
                (.leaf [
                  0xc90165011801a7a1b5c404f2ce0c8904])
                (.branch 242
                (.leaf [
                  0x6d0118019a4702d6b5c403825e1903])
                (.branch 167
                (.leaf [
                  0xc9019a0118018265026c816d03ead65e1904])
                (.branch 94
                (.leaf [
                  0xc9019a0154014d1802a1b5c403ce650c8904])
                (.leaf [
                  0x1801d6a1025493024dc447036d6c908104c9b5ea1904890cce6504,
                  0x9a018201])
                )
                )
                )
                )
                (.branch 144
                (.branch 101
                (.leaf [
                  0xab015401d3a1024d2a02c943b503])
                (.leaf [
                  0xd6c4a103ab3cce037097b5034d392a480466570cc90420e2d34704,
                  0x9a014301895402])
                )
                (.branch 201
                (.leaf [
                  0x9a6502a75489031804d539048220e2d304816d5e4f04482a4d4704,
                  0xd6015b016ca102])
                (.branch 72
                (.leaf [
                  0x6d81023c2d0c0320e2975804544fc3035e5b708204d3d619ea04,
                  0xf201c4b5029a8802])
                (.branch 79
                (.leaf [
                  0x7e5b02ab394203e2659788042a182d3c04c4b5a7a1040cce208904,
                  0xf201d301964302])
                (.branch 101
                (.branch 94
                (.leaf [
                  0xab017e01540143014d18022ac302d3b5a1a704])
                (.leaf [
                  0x2eab025b584d03c3c0d54304a7a1d3b504816c7e93041804ea1904,
                  0x960154012a01])
                )
                (.branch 108
                (.branch 151
                (.leaf [
                  0x5b012a01544202041802d3c4a74704])
                (.branch 211
                (.leaf [
                  0xc0019a0196015442022a180204c302])
                (.branch 71
                (.leaf [
                  0xd60196015401c02e0218ea040382c3b503])
                (.leaf [
                  0xa72002425402ead60403e25bc403182a4d03c02e88038270c3b504,
                  0x9a019601])
                )
                )
                )
                (.branch 195
                (.leaf [
                  0x96815e03f2a720034d5b5803422da147041889576604d388192e04,
                  0xe201d601ab01])
                (.branch 46
                (.branch 167
                (.leaf [
                  0x9a01960158018270e25b04ea1804d504])
                (.branch 242
                (.leaf [
                  0xc4019a0158019682021804027047e25b04])
                (.branch 91
                (.leaf [
                  0xce015401a196022a890c03ea18d50404])
                (.leaf [
                  0x9a0158018296025489027e709303ea1804d5044d2a0c03c4a147e204,
                  0xce01])
                )
                )
                )
                (.branch 150
                (.leaf [
                  0x7e7002544202d6c4b5032a183903e258ea0320f2a789045bd34d4704,
                  0xc0019a01])
                (.branch 234
                (.branch 167
                (.leaf [
                  0xc0019a01820170015b01570143013901])
                (.leaf [
                  0x9a015401cec0027ea10282432003392a93030c89665704705b4d4704,
                  0xc401])
                )
                (.branch 71
                (.leaf [
                  0xd6d502c0ab97037e0c9303816d5803b543820319180403f289576604,
                  0x5401])
                (.branch 137
                (.branch 94
                (.leaf [
                  0x9a014301c44d022da102ab3c394204])
                (.leaf [
                  0x93016d0143c002195802c4a1d6032dd5040382704d5b04ab3c394204,
                  0x9a01])
                )
                (.branch 66
                (.leaf [
                  0x2a012001d5c01803c4b5a7036d5e04d604e258889704d382705b04,
                  0x9a017e01])
                (.branch 130
                (.branch 87
                (.leaf [
                  0xd601c401a7019a0193013c012d012a01])
                (.leaf [
                  0x7e015801cec0025466022a3902d6c4a1032d3c04180493f2a70c04,
                  0x9a01])
                )
                (.branch 88
                (.leaf [
                  0x5401cec0027e70022a183903d6c4d3b504043c0c2d04f293a1a704,
                  0x9a01])
                (.branch 192
                (.leaf [
                  0x9a0154012001d6c402937ea1033c19042d04705be2d3044d2a0ca704])
                (.branch 4
                (.leaf [
                  0x7e015401c4b50220ce022a4d029a889703705be2d304a193f2a704,
                  0xab01])
                (.branch 167
                (.leaf [
                  0xe201d601ab01810143d5025739029a978803705b6d5e04192d3c1804])
                (.branch 211
                (.leaf [
                  0xab014301937e029a9702542d026d5e81033c182a39046657f20c04])
                (.branch 242
                (.leaf [
                  0xe2014301ab3902d6c4b5039a9788036d5e705b042d183c1904])
                (.branch 24
                (.leaf [
                  0xe20154014301abce02937e0c03d6b5c4a1049a9788036d5e705b04])
                (.branch 91
                (.branch 60
                (.leaf [
                  0xd601a101970188015701540143012001])
                (.branch 45
                (.leaf [
                  0x8101d6ce02432002395702ab978803])
                (.leaf [
                  0x81015401d697022aa10243200239d502ab198803ce0c5703])
                )
                )
                (.branch 12
                (.leaf [
                  0xe201810154011901d54302ab3902706d5e039a978803c4a1b5d604])
                (.branch 214
                (.leaf [
                  0xab019a0181014d01542d02e220024357660370937e033c2a3903])
                (.branch 147
                (.leaf [
                  0xd501b5019a016d01ceab024dc402576643032d193c03e2209703])
                (.branch 60
                (.leaf [
                  0x7e0154016d5e02e220029a8802b5c4a103665743034d977003])
                (.branch 151
                (.leaf [
                  0xd501ce01c401540119017e3902816d5e032aa12d0343665703])
                (.branch 87
                (.leaf [
                  0xd501b5019a018101e220022a2d024dc4026d5e7003ab881903])
                (.branch 45
                (.leaf [
                  0xb50181016601e2ce029a88024dc40239ab022043026d5e7003])
                (.leaf [
                  0x817e02c4b5a103ab881903ce20e203d56643034d2a3903706d5e03,
                  0x9a015401])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c82 :
    checkPm1HalfCert 244
      0x404064068c2190032088284c90316402930606990b18c160064218b013010 10
      t_Table2Half_c82 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_82`. -/
theorem Table2Half_244_chunk_82 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x404064068c2190032088284c90316402930606990b18c160064218b013010 10 c = true :=
  ⟨t_Table2Half_c82, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c82⟩

private def t_Table2Half_c83 : NatCert :=
  (.branch 169
    (.leaf [0xeccf02983e021696027e1b937504])
    (.branch 208
      (.leaf [0xec019596025b3a7e03c31b759304])
      (.branch 117
        (.leaf [0xea015001d9a49503463e029a3a8b03])
        (.branch 139
          (.leaf [
            0xec01a4017e0116490250950298a73e1b04])
          (.leaf [
            0x169602503eec03465822037ea798950404d5c31b04933a5b4904,
            0xea01d9a402cf9a02])))))

private theorem ok_Table2Half_c83 :
    checkPm1HalfCert 244
      0x140002218008000002900568080040200000090102404400000408400010 9
      t_Table2Half_c83 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_83`. -/
theorem Table2Half_244_chunk_83 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x140002218008000002900568080040200000090102404400000408400010 9 c = true :=
  ⟨t_Table2Half_c83, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c83⟩

end ForbiddenDifferences
