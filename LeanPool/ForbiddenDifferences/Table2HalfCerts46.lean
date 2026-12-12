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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 46)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c200 : NatCert :=
  (.branch 226
    (.leaf [
      0x2d3c02c9b54c03bc4df20304d539180495a77e9004ec2a0c1b04,
      0xf801ab01d6a4027a687c03])
    (.branch 27
      (.leaf [
        0x688902eaab88035bb54c2804c5a49590043425119d04bcdff4d604,
        0xd4017c01c4aa02d0f102])
      (.branch 152
        (.leaf [
          0x7c506e0325345b034cc9ab031607f62a04ea28d6df0404d52d3c04,
          0xf401e1ec025c8802daa4d4c504])
        (.branch 170
          (.leaf [
            0xd4e3c9f20407254c03f634e13c04162804d504886e2ff104,
            0x8f015b01ecea027c9d68034dd0c5b604])
          (.branch 236
            (.leaf [
              0xdf4dd45c047e7c4c5b04d004d6280495188f6e043425169d04,
              0xf801a4016801889002c4b507f604])
            (.branch 110
              (.leaf [
                0xf2d5ea900407c94cb5040434169d047adae3d40428255b7e04,
                0xd601891102f6abe103cba7c5b604])
              (.branch 212
                (.leaf [
                  0xd0bcb9a7042011349d04f4b55bc40404182d3c040725162804,
                  0xea0168015088024c7c02f62ae103])
                (.branch 167
                (.leaf [
                  0x7c657a03e15bf6038f182d5004ead64c28043411169d042504393c04,
                  0xf4010701e3d50288abc903])
                (.branch 143
                (.leaf [
                  0xf4b5f603b9cbbc03ea88c9ab047e7c5b4c04e104dfd6040716252804,
                  0x6501e3d5024d2a02341102])
                (.branch 185
                (.leaf [
                  0xeab54c03d5049d7c047ec9f2035b34f6e104182ac55c040728251604,
                  0xe301f4a1028865024ddf02])
                (.branch 188
                (.leaf [
                  0xabf6e1037c68657a04c94c077e045b1150032d04ea28043425169d04,
                  0xb5018801a4a102f8d51803])
                (.branch 24
                (.leaf [
                  0x8811f10307f6c403cec90cf2047cdff4d604ab25349d04b55b4c2804,
                  0xd001e3e102686502a17e02])
                (.branch 101
                (.leaf [
                  0xf811e3037ec94c03f4cbdfda04d5d004ea045b34f6e1040716252804,
                  0xab019001b5a1024d2a02])
                (.branch 223
                (.leaf [
                  0xf8d5f2035b4c7e9004503c39032a2da10334119d1604e3ce0cc904,
                  0xab01a401c4b502887a02])
                (.branch 17
                (.leaf [
                  0xa17ef203da95a4c5047cf4d60307c9b54c0404d52d90042af6393c04,
                  0x68014d01eae1ab03])
                (.branch 40
                (.branch 197
                (.leaf [
                  0xc9017c01f2896803502f0c03f6e1349d04])
                (.leaf [
                  0x5cce024d502f037c689d7a04f6e1f8390495dab6cb040c89f2e304,
                  0xc901a101f1340290a402])
                )
                (.branch 57
                (.branch 76
                (.leaf [
                  0xf201d00195018801da6802a12da403ce0ce38904])
                (.leaf [
                  0x7c5b02f12f8803daa42d900420899d03b5a1d6f4040ccee3f204,
                  0x95016801ead002c4c902])
                )
                (.branch 157
                (.leaf [
                  0x3c07025b4d5003f4d6a1b504f1e3cef2042f2d2a0c0490a4c5da04,
                  0xcb01f8ea027eb602])
                (.branch 218
                (.leaf [
                  0x2f8802f20cce03f6e1347e04d0ea04d604c907c4b50425165b4c04,
                  0xab017c01a15c02])
                (.branch 242
                (.leaf [
                  0x2d2f02f6c407b504d05cc5b6047cd65003e134043c0425164c5b04,
                  0x9501ab8802])
                (.branch 76
                (.branch 60
                (.leaf [
                  0xd0018801f8e38903a1b6a403cb7ac55c04])
                (.branch 197
                (.leaf [
                  0xd501896802e134f6035088020c2d0403])
                (.leaf [
                  0xa49502885002f634e1032aa1b603040c2d0389f8e303d0cb7a5c04,
                  0xd501ce016801])
                )
                )
                (.branch 197
                (.leaf [
                  0xf47c6803c907b503502f0c03eae1d688047e34f65b042d25043c04,
                  0x8901d51602])
                (.branch 60
                (.leaf [
                  0xcba402f18816037e7c5b9004b5a1f4d6044dd0b65c0489202f7a04,
                  0xc401f8e302])
                (.branch 208
                (.leaf [
                  0x7c680207c402ab882503e39590032a2f8903b55bf6e104c90c2d7e04,
                  0xf801a101])
                (.branch 47
                (.leaf [
                  0x5c0168f402f8eae103a495d603cec9abe304251607f604907c04d504,
                  0xc4017e01])
                (.branch 126
                (.leaf [
                  0xf120022a1602cb68f403abe3ce03504dc403887a5c03d504ead604,
                  0xf801b501a401])
                (.branch 214
                (.leaf [
                  0x5b01c9ab02902d024db602f8892003072a0c035c7ae30334f6162504,
                  0xf1016801])
                (.branch 227
                (.leaf [
                  0x88013420027c68f4032aa1b603ea042d03c44d5b500407f6251604,
                  0xcb01b501])
                (.branch 246
                (.leaf [
                  0xa1017c68024d5002885c7a039004ea2d04ce89200c04a495b6cb04,
                  0xc901])
                (.branch 45
                (.leaf [
                  0x701f89502ab34027c68f4034db602ce8920035c887a03e1c4b55b04,
                  0xf101])
                (.branch 91
                (.leaf [
                  0xf8d502a12a02070402687a02c9ab88ea04cb95a4b6048920ce0c04,
                  0xf101])
                (.leaf [
                  0x90a49503ce89200c04b5a15cb6047c687a032516072a04c9eaab8804,
                  0xf101f8d502cbf402e1340403504dc403])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c200 :
    checkPm1HalfCert 250
      0x156140e84714a3012600c922121830054004120180130001210a52109421090 11
      t_Table2Half_c200 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_200`. -/
theorem Table2Half_250_chunk_200 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x156140e84714a3012600c922121830054004120180130001210a52109421090 11 c = true :=
  ⟨t_Table2Half_c200, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c200⟩

private def t_Table2Half_c201 : NatCert :=
  (.branch 208
    (.branch 137
      (.leaf [0xc9c402b8a102f625ab03391b3c0704])
      (.leaf [
        0xc9ab3c0354847503b8b5a3a1042f266503392507f6042aec0c1b04,
        0xc401dc6802f83b02574802]))
    (.branch 101
      (.leaf [
        0xc9cacb0361ab8403b5a1a3a00449111628043475224304ed0725f604,
        0x5401f4df02f83b022a4d02])
      (.branch 163
        (.leaf [
          0x54847503f83b3e034857ce0328df2522041b0c2a3c04395cb6cb04,
          0xf7016101c9ec02dc68e503])
        (.branch 47
          (.branch 237
            (.leaf [
              0xf401ce5702c76802ab28029d3b5c0322393c03])
            (.branch 57
              (.leaf [
                0xce01c7b8025475029dc902f4a99a680428c4d6e504])
              (.leaf [
                0x54758403a9f49a68045c5748ce04c9c4169d043c25222804,
                0xf801e501ab0107f602d6c7b83b04])))
          (.branch 62
            (.branch 37
              (.leaf [
                0xe5017a01c9ce02547502b8d6c703a9f49a6804])
              (.leaf [
                0x68c7025422758404f4e5e228045748341604d626f7ce04a99adfed04,
                0xb801f6ab027a1102c90702]))
            (.branch 37
              (.branch 110
                (.leaf [
                  0xd601a9016101c9cb02b6b502897aec7504])
                (.branch 161
                (.leaf [
                  0xf8019a016101c9c702cb5468034d3b02ce0c8903])
                (.branch 203
                (.leaf [
                  0xa901f88902c7b8b5039a503b03614dc4a004])
                (.branch 160
                (.leaf [
                  0xf401ce01b8017a0154b602f8503b030cec751b04])
                (.branch 27
                (.leaf [
                  0xe501b80161015401893b02a9f49a6804c4b5d6c704])
                (.branch 196
                (.leaf [
                  0xec01b8015401a99a6803f85c3b03ce0c758904])
                (.branch 59
                (.leaf [
                  0xe501c90161015401b6b502a9f46803ce0cec7504])
                (.leaf [
                  0x5401f85002c9ce02b8d6b5c7044db65c030cec897504a9f49a6804,
                  0xe5017a016101])
                )
                )
                )
                )
                )
                ))
              (.branch 110
                (.branch 67
                (.leaf [
                  0xb6018901edd602aba90216072803f7cb7aec04])
                (.leaf [
                  0xd6282603c907ed03eccb11f704617584ab0489dcb5ca044816344904,
                  0xf601b601a922027a9d02])
                )
                (.branch 246
                (.leaf [
                  0xec897a20044d503b035468cb0322a9c7035c57b6a1040c11ce2604,
                  0xc901d6b8027561029ae52803])
                (.branch 38
                (.leaf [
                  0xa1577a03503c3903c9c7b5a004b6cadf68042a8475220448ed160704,
                  0xf4015401ab6102dcf1e203])
                (.branch 92
                (.leaf [
                  0xf4e5d62804503c0cec04caa99a680407c9c4ed043420224904,
                  0xab018901c7b802f1160243847503])
                (.branch 73
                (.branch 27
                (.leaf [
                  0x9d016101f4df02c7b5c4a004cadc896804])
                (.branch 137
                (.leaf [
                  0xc701f4cb02ed6102b6a1023c390703504dc403])
                (.leaf [
                  0xf884ed0361a04d03ce0ccbec04c7cadc68043c072a3904b6a1b5c404,
                  0x5001f4df029d7a02])
                )
                )
                (.branch 223
                (.branch 117
                (.leaf [
                  0x4801c9c7b503f7119dc4043c3b395004])
                (.branch 57
                (.leaf [
                  0xc70161015401a1b502ce0cc9039d11f7c404])
                (.leaf [
                  0x2a4802ab6184033c3b50039d11341604c4f77aa1041b0ccec904,
                  0xf801ec01c7b502575402])
                )
                )
                (.branch 117
                (.leaf [
                  0xf4e59a03b8d6dc03c768a9ca042011e2f7043c393b500428b5a0c404,
                  0xf1014d01c99d02480702])
                (.branch 196
                (.branch 34
                (.leaf [
                  0xf101ab01cb6802b83b02f88948031b0cecce04])
                (.branch 137
                (.leaf [
                  0x7001f14302cb1b02b8a99a03ab3c393404])
                (.leaf [
                  0xab4802703b025484029aa9680320f134430457cb0cce043c2a1b3904,
                  0xf801ec01dcb802])
                )
                )
                (.branch 137
                (.leaf [
                  0x70614d03c7e5d603ab3cc903f49a282204a9b8a1f7041607391b04,
                  0xed015001cbb602f1433403])
                (.branch 27
                (.branch 220
                (.leaf [
                  0xf40154013b01ab6102574802f7117003a09a2803])
                (.leaf [
                  0xc7b8a9035748340328e5b5d6047011e2f7044361ca22049d9a68a004,
                  0xab0154013b01f4f102])
                )
                (.branch 160
                (.leaf [
                  0xcab8ed033c3b50032a84b60334dc432204eccecb11047a57483904,
                  0xf80154010c01f4e2f703])
                (.branch 226
                (.branch 34
                (.leaf [
                  0xf801b501ab017a68020cecc9034d4802d6b83b03])
                (.leaf [
                  0x54570243618403d6c7b83b049a68a9ca04ec3c0cc9044d2a483904,
                  0xf801b501ab017a01])
                )
                (.branch 34
                (.leaf [
                  0xabce0268b6020c07c9033b7a9d03b8d6edb5044d504803f7cb11ec04,
                  0xf801e5a102f11602])
                (.branch 236
                (.leaf [
                  0xe5d628034d3b02caa9689a0457483443047061071604b8b5c7dc04,
                  0xf8019d01548402])
                (.branch 202
                (.leaf [
                  0xf8503b03ceab8403f428e5d6042a0c3c037af72011040716483904,
                  0x9d015401573402])
                (.branch 247
                (.leaf [
                  0x61ab023b4d029a28025484ed03500c3c035748344304392a160704,
                  0xdc6802c9b502])
                (.branch 57
                (.leaf [
                  0x542802ce0cc903dcc76803ed9ab8a9049d43201104f4e5d6b504,
                  0xf101a101706102])
                (.branch 17
                (.leaf [
                  0xab3cc9034d2a4803c7b83b03f49aa96804e5d6b5a104618407ed04,
                  0xdc01575402])
                (.branch 72
                (.branch 104
                (.leaf [
                  0xf101c901b83b0261840228d6b5030c2002])
                (.leaf [
                  0xb6540220f102c93c0c03dcc7b8a904617084039d9a3b0328e5d6b504,
                  0xf401])
                )
                (.branch 201
                (.leaf [
                  0x7a016101542802b8dcd6032ab6a10334f12003a9f49a68044d3b5003,
                  0xf801e501])
                (.branch 220
                (.leaf [
                  0xab01f4a102ed9a020c20024d3b02cb5457b6042a3c28037061078404,
                  0xf801])
                (.branch 132
                (.leaf [
                  0xb8014d013c01e5b528039d7a200357163403a9f49a6804d6c7503b04,
                  0xf101cb01])
                (.branch 40
                (.leaf [
                  0xb6017061ed03f1344303a1a9b8039d7a6803ce0ccb57044d503b03,
                  0xf801c701])
                (.branch 59
                (.leaf [
                  0x2a01aba902f12034036854b603f4e5b5a104611607ed04ce0ccb5704])
                (.branch 104
                (.leaf [
                  0xab01f8500257ce022a4d0c03b8b5d6a104611607ed04f134432004])
                (.branch 237
                (.leaf [
                  0xf401c701ab014d017af1023c5002b62aa1039d43342004cb57ce0c04])
                (.branch 161
                (.leaf [
                  0xf101c701ab019a014d01cb54023c0cce0370611607049d34432004,
                  0xf801])
                (.leaf [
                  0x4d2ab603a99a50037061160704b8c7d6b504ce0c57cb049d34432004,
                  0xf8015401f4e502ab3c027af102])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c201 :
    checkPm1HalfCert 250
      0x1d2302490414e9001600a0b2400021004214122109123085a10856508421080 11
      t_Table2Half_c201 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_201`. -/
theorem Table2Half_250_chunk_201 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d2302490414e9001600a0b2400021004214122109123085a10856508421080 11 c = true :=
  ⟨t_Table2Half_c201, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c201⟩

private def t_Table2Half_c202 : NatCert :=
  (.branch 126
    (.leaf [
      0x425402f83be30331b84f03182a3cda04aba38ec00488652f2604,
      0xec9602dc6802c4b502])
    (.branch 192
      (.branch 12
        (.leaf [
          0xa10154013b9502c45b1c03dc687303311f6403])
        (.leaf [
          0xaa96a103263b9503071cc403b484315404642fdc65042a1f3c2d04,
          0x5b014201896c02736802]))
      (.branch 93
        (.leaf [
          0x75b442032f8e880326f2ec1b0464dcf01f04e1c3c4b5047c9f967304,
          0xc901b1a3020d4c02aa3bb803])
        (.branch 150
          (.leaf [
            0xe33bd4f204c331b84f04182a39b1041b070d1c0465892f2604,
            0xa3016c01dc68024254025bc4b503])
          (.branch 177
            (.leaf [
              0xd4c840364dc7303b826953b041c07c4b504547589aa041bec2f6504,
              0xf801a1016801c93c2d03])
            (.branch 27
              (.leaf [
                0x5b9f4c7c04ab88258e045754aa89043b4f6473044831f01f04,
                0xc401dc6802b8a3b503d4819503])
              (.branch 137
                (.branch 31
                (.leaf [
                  0xc301a101950173015b7cb40307c94c03])
                (.leaf [
                  0x7c9f02c34f31b8042d42c9b40464c473f0045b0d1c4c04f625393c04,
                  0xa10195010701e1ab02])
                )
                (.branch 31
                (.leaf [
                  0x5bb48403a32fa1036865737c0407c94cb5043b1895f804e3f2ec0c04,
                  0xc3016c01d42602aada02])
                (.branch 240
                (.branch 38
                (.leaf [
                  0xb401da6802a1aa021c0db5036c3c2d034cc3847504])
                (.branch 45
                (.leaf [
                  0x880175016801b5a302e3d495034fc384030d5b1c4c04])
                (.leaf [
                  0x6865020d1c02a32fa1b5043be3d49504b4c3ec3c045b4c847504,
                  0xdaaa026c4f02882502])
                )
                )
                (.branch 60
                (.leaf [
                  0xc4b58e03f2d4547504dc4f6473042fa326034857aaa1040d5b4c1c04,
                  0x7c01b88802f8e38403])
                (.branch 132
                (.leaf [
                  0xe18ec4039f6cf203485742d404b51cb8a3043b2d18aa0464882f6504,
                  0xec01dc736803952602])
                (.branch 101
                (.branch 195
                (.leaf [
                  0xab015b013b1802a1a30281e36c03071c0d03])
                (.leaf [
                  0x3b1802a3a1b5032507f62a046c81f8e304543175b4040d5b4c1c04,
                  0xda019f01e14f02c9ab02])
                )
                (.branch 195
                (.leaf [
                  0xaa3b2d031c07a303dc687c730442a157480418810d0326f2e3d404,
                  0xab8802956c025b2f02])
                (.branch 170
                (.leaf [
                  0x25078e0342d4f2034f646c030d4c1c5b048873b4c904a3312f2604,
                  0xf6017c6802ece3e103])
                (.branch 212
                (.leaf [
                  0xec6c0218b42d2a04b8314fe1047c4c5b0d048825647304c4b5071c04,
                  0xf60168018ea302])
                (.branch 225
                (.leaf [
                  0xa395022f26180375a16cf2043b7c73030d071c4c04b4420c2d04,
                  0xc9019f012501da6802])
                (.branch 28
                (.leaf [
                  0xdc68da0381b44203a1ec2d03882f6473042695f818040cf2e36c04,
                  0x57013b01f6ab02])
                (.branch 115
                (.leaf [
                  0xf8da9503422d540307b50d03ecf22603e3576c0c042a18394804,
                  0xa10131018e5b02])
                (.branch 108
                (.branch 38
                (.leaf [
                  0x8e012a01dc68da03b44254034cc9b50704])
                (.branch 142
                (.leaf [
                  0xb80168014c0142c9022a18da0331b45403])
                (.leaf [
                  0x880142013bb802da6854035b4c2503a3317c032a182f03b507c9b404,
                  0xdc01c401])
                )
                )
                (.branch 180
                (.leaf [
                  0xe3da020d4c0268f2022f8edc03f664a3c4043925485704b8953b2604,
                  0xa1014f01])
                (.branch 38
                (.leaf [
                  0xda680248ab029f814c03a12a2d0364dcb503547557420407f6390d04,
                  0xc9018e01])
                (.branch 13
                (.leaf [
                  0x546802b8a39503252d02f275eca104888e2f0348f8e3da04644f3b03,
                  0xdc01c901])
                (.branch 37
                (.leaf [
                  0xc9c4027c6802750cec033b9518034f3154032fb5a3a10481f8e3f204,
                  0xda01b8019f01])
                (.branch 47
                (.leaf [
                  0xc9c40275ab027c6802b84f3b034839f6070454f24257049581f8e304,
                  0xda019f01])
                (.branch 242
                (.leaf [
                  0x8e880231b8022dda18034c5b7c03f6ab394804644fdc0307c4b5a304,
                  0x9501])
                (.leaf [
                  0x314f64030c57427504958118da049f7c5b4c0407f6394804,
                  0xdcb802546802c9ab8803f83be303a12aec2d04c4b5a38e04])
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c202 :
    checkPm1HalfCert 250
      0x145100a1410021901320c0a8060431250281130289091041a02a46099003080 11
      t_Table2Half_c202 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_202`. -/
theorem Table2Half_250_chunk_202 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x145100a1410021901320c0a8060431250281130289091041a02a46099003080 11 c = true :=
  ⟨t_Table2Half_c202, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c202⟩

private def t_Table2Half_c203 : NatCert :=
  (.branch 93
    (.leaf [
      0x9f96023bb8a40320f1df2f04b1a99a8804751bcbf2047c8b22b404,
      0xec01dc0170014201])
    (.branch 180
      (.leaf [
        0x5c3902f12025036c57f203892fdcdf043bb84f490448dae3d404,
        0xc00168014601a49502])
      (.branch 34
        (.leaf [
          0xa495da03882f890342abb1035cf83b1804cb1b0cf20448cee3d404,
          0x7e016801f1ec02b85e4f03])
        (.branch 177
          (.leaf [
            0xf1492003968b190389847554043c2dec1b04b8a4953b04432fdcdf04,
            0xea01680146015cf802])
          (.branch 73
            (.leaf [
              0x843931035ce3f803a49695cb042a3c2d1804ecce0c1b04dcd489da04,
              0xdf018b6802f242ea03])
            (.branch 192
              (.branch 223
                (.leaf [
                  0x960142017e6c025484023ba4022a3c0c2d04])
                (.branch 45
                (.leaf [
                  0x5c0146019a9502f120028968dc0384703103])
                (.branch 60
                (.leaf [
                  0xf101a4019a015cdc02847e700346540289202f03])
                (.leaf [
                  0xf120025cdc02847e700346315403960419033ba495032f2a0c8904,
                  0x6c019a6802ea4202])
                )
                ))
              (.branch 108
                (.leaf [
                  0x42d4540346317c8b04185c3b0320f12f032a842503a904dcdf04,
                  0xea01da96027068029ab88803])
                (.branch 150
                (.leaf [
                  0x9ab802546802185c391b04a9464f3104e33b89f2042fd4dcdf04,
                  0x2a017e7002ea4202f12002])
                (.branch 212
                (.leaf [
                  0x705e029a8b687c043c2d2a1b0434204325044fa946310418ea190404,
                  0xec018401b88802])
                (.branch 4
                (.branch 242
                (.leaf [
                  0xab01da9502705c02b89a8803462f3103])
                (.leaf [
                  0xb89a8803cb54680342a4950346312f03f8e33b5c0420ecda8904,
                  0xf1012a017e7002abce02])
                )
                (.branch 137
                (.leaf [
                  0xb8a9959a045c391bcb0443344631044fea5ed50425ab423c04,
                  0xf101a4017c0170012d9f1903])
                (.branch 213
                (.leaf [
                  0x7068022a0c023420f103cba4819504545c57420446312fdf04,
                  0x7e01dcce029a3b02ab198803])
                (.branch 27
                (.leaf [
                  0xa4953b03f1dcdf03ea5e819f049a688b7c044834432504314fb8a904,
                  0x70015701ab8802465402])
                (.branch 60
                (.branch 223
                (.leaf [
                  0xa4018b88025e4f027e4802f8e384035475f25704])
                (.branch 67
                (.leaf [
                  0x54017e70029a8b7c03f8e35c03cba4f203b8a95e4f04])
                (.leaf [
                  0x7e70840320f12f039a8b7c035475f203cb57485c0446b8a94f04,
                  0x88015e01f8e302dca402])
                )
                )
                (.branch 203
                (.branch 37
                (.leaf [
                  0x9a01f8e302ea198b035e7c3b0331a9b84f04])
                (.branch 79
                (.leaf [
                  0x2a01f8e3028b88027e7c0242ab02f120433404])
                (.branch 49
                (.leaf [
                  0xdc0188017e015e012a01f8e33b0320f10242ab19ea04])
                (.leaf [
                  0x20f8027c5e02f134dc03ab421903707e840343463b038b88a9ea04,
                  0xe3012a01b89a02])
                )
                )
                )
                (.branch 66
                (.leaf [
                  0x2a8402705e3b4f0488f12f039a688b7c04f81820da04a94631df04,
                  0xece302dcb8027e9f02])
                (.branch 223
                (.leaf [
                  0x7e573403a43b2d035e819f03548475032a18483904ce0ce3f204,
                  0xf8014f01ecab028b8802])
                (.branch 132
                (.leaf [
                  0xdc688b0357485c039a953b033420f12f045eeab8a904199f2d1804,
                  0xec0188014601a4f202])
                (.branch 242
                (.leaf [
                  0x705c5e03ab25394804b84fdc03192d18038b9aa988044334463104,
                  0x7c012f01da9502])
                (.branch 24
                (.leaf [
                  0x705e02ab88029a8b7c6804dc43342504ecce0c7504a94f463104,
                  0xb8017e015401f1e302])
                (.branch 220
                (.leaf [
                  0xab881903463154037e57394804705e3b03f8e3819f04ec2a0c7504,
                  0x2d0120019a9502])
                (.branch 49
                (.branch 227
                (.leaf [
                  0x88017e01680120015eea19032a2d2503])
                (.leaf [
                  0x8819ab037e572503f83b5c03f120da035eea9f81040cec2a2d04,
                  0xce016801a49502])
                )
                (.branch 59
                (.leaf [
                  0x817e9f032a75026854da032f200cec04342548570419ea88ab04,
                  0xf1ce02a98b02])
                (.branch 159
                (.leaf [
                  0xf14302395c022ada024fb8a903ceab75032f200cec043425485704,
                  0x9501706802])
                (.branch 37
                (.leaf [
                  0x1901b8a402545c029a8b7c6804ecce0c75049581dae304a9ea4f5e04,
                  0xf8012f01])
                (.branch 218
                (.leaf [
                  0xb89a022f0c02395c027c467e03195e4f03433475038beaa98804,
                  0x7001ceab02])
                (.branch 117
                (.leaf [
                  0x9a7c68035c483903f1202f03a49581e304ea8b198804464fb8a904,
                  0x2d01])
                (.branch 72
                (.leaf [
                  0x5401f12002a48195039a7c6803ea88198b042f0cec2d045e4fb8a904,
                  0x7001])
                (.branch 169
                (.leaf [
                  0x700154017c8102f14320032d190239347e03e3ce5c57042a2fec0c04,
                  0xf801])
                (.branch 47
                (.leaf [
                  0xb8017e015401ceab029a8b7c68045c57390319ea5e4f04a4e3958104,
                  0xf801])
                (.branch 227
                (.leaf [
                  0x54012001b88802397e022a2d029a8b7c68045e4fea190443344603,
                  0x7001])
                (.branch 234
                (.leaf [
                  0x7001a49502f143022a5c029a7c68034654020cce20037e39345704])
                (.branch 126
                (.leaf [
                  0xab01a4019a0143015468022a5c025eb84f03eccef120048b198803,
                  0xf801])
                (.branch 79
                (.leaf [
                  0xf8012d01ab3402a495028b7c6803f14388032a5c3903ce200cec04])
                (.leaf [
                  0x542d029a7c680357ce0c03a48195034334f120048b8819032a395c03,
                  0xf801ecab02b84602705e02])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c203 :
    checkPm1HalfCert 250
      0x10614089430480101120a1084600b12502111007090834c1a12a4250b001010 11
      t_Table2Half_c203 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_203`. -/
theorem Table2Half_250_chunk_203 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x10614089430480101120a1084600b12502111007090834c1a12a4250b001010 11 c = true :=
  ⟨t_Table2Half_c203, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c203⟩

private def t_Table2Half_c204 : NatCert :=
  (.branch 115
    (.branch 137
      (.leaf [
        0xf101ed01c79502464902a12da4035bf4f703])
      (.leaf [
        0x46f4df03c7cab5032da4a10354da95a7048b5b8ea004cee326f704,
        0xed019d01f149020cf202]))
    (.branch 73
      (.leaf [
        0xe3ce0cf204eab5b4a00496a4da95048564768b04a7dc896804,
        0xc7019d01f4df022da10261edca03])
      (.branch 160
        (.leaf [
          0x542d0a03ce0cf27504daa4a7dc04851126f7044c5e819604,
          0xf401edcab803e3e2027664438804])
        (.branch 163
          (.leaf [
            0x61887603544f464c04dca768da040c96b47504ea8b289f04,
            0xdf0181012d01f75be503c9f2cee304])
          (.branch 223
            (.leaf [
              0x2da4a1030a5b6403e3ce0cc904544f4c03881126f7045e9fb49604,
              0xc7b5029d8b02f28102617502])
            (.branch 76
              (.branch 169
                (.leaf [
                  0xf201da2d028e11020ae2020ccee38904])
                (.branch 247
                (.leaf [
                  0xb401edca026476022d0c0a03a78968dc04])
                (.branch 137
                (.leaf [
                  0xed01b401a101856476030a2d02c795a4b804])
                (.leaf [
                  0x8eed022da1028864768504da95a7a404ce0c2611040ab8c7dc04,
                  0xf201b401e2e302ca6802])
                )
                ))
              (.branch 136
                (.branch 167
                (.leaf [
                  0xed012d01e38102f44602705e4f030ae57c5b04])
                (.branch 229
                (.leaf [
                  0xca012d0181950275700220f20c034f465403])
                (.leaf [
                  0xa12d02ed70b5ca04540a4f039581a4da04f4465b7c04ce0c75f204,
                  0xe3015e012001dc6802])
                )
                )
                (.branch 229
                (.leaf [
                  0x8e9d026170ca037554a7890464a9464f042d0c96b4044320112f04,
                  0xf101c901b895029f81f203])
                (.branch 79
                (.leaf [
                  0x755b022da4a10311f1cee30443b52fca047c9fb49604200c89a704,
                  0xe201f2c90295da028b6802])
                (.branch 91
                (.branch 242
                (.leaf [
                  0x8501dcda0219962d03769d430395b8c7d604])
                (.leaf [
                  0x200cce03ea192d03dcc7b8d604968195a4049d4376c9046889a7da04,
                  0xa10185015401f1e302])
                )
                (.branch 118
                (.branch 247
                (.leaf [
                  0x540119b402dccaa789040c962d0a04])
                (.leaf [
                  0x8e5e02ce26f203e3a4da95040a192d9604caa7dcf1040c112f8904,
                  0xb801b45402f4e2a103])
                )
                (.branch 220
                (.leaf [
                  0xf7f4a10311460296819503615e70850420260cf20419b4289f04,
                  0xe3019a012dc9027554ed03])
                (.branch 247
                (.leaf [
                  0x81ea02750ca78904b54643640454282d0a048b7cedca049f1996b404,
                  0xc90161019a6802])
                (.branch 180
                (.leaf [
                  0xa1ca02a768f20364468503e3e2daf104a495d6b8048920112f04,
                  0xf4012601ed8e02c70a02])
                (.branch 133
                (.leaf [
                  0xc7ea020c9602f1ce20e204a48195da04282d190a048975a7f204,
                  0xe301a101ed54029d4302])
                (.branch 137
                (.leaf [
                  0x6170ed0346644303285ed6039a95b8a904a12d9f9604c7ea0a1904,
                  0xf101c901a4017cf402])
                (.branch 150
                (.branch 38
                (.leaf [
                  0xf101ed01c7ea0268540246f4e203a7cab503])
                (.leaf [
                  0x9d0170ed0254462803a7f1f203caa99a68042f2011e204d6c7b8b504,
                  0xf401ea01e301])
                )
                (.branch 38
                (.leaf [
                  0x46f4e203ea810a6404a75468da048eed8b03a4a12d9f0419c7c9b504,
                  0xf1ca02756102])
                (.branch 100
                (.leaf [
                  0xf4e2a1039d687c03e3daa49504c970edca0454282d9f040c75a7f204,
                  0xce01b8018e01])
                (.branch 159
                (.leaf [
                  0xda68f403ce750c03612f7003c7b8a995041120f1e20443c9b5ca04,
                  0x8e01d60a02])
                (.branch 202
                (.leaf [
                  0x2d5402f4e246038e9d1103e381a4da0420ce0cf20419ea0a2804,
                  0xd601755e02])
                (.branch 40
                (.leaf [
                  0x6101cee3029d7c6803ed70c903b8a9a49504f1432f8e040c75f2a704,
                  0xda01c701a101])
                (.branch 237
                (.leaf [
                  0xc75e024346029d68022d0a1903a7ce0c0381daa495042f2011f104,
                  0xe301f4a102])
                (.branch 167
                (.leaf [
                  0xe381027061029d8e43032d0ac90346e21103c7b8ea5e0419f48b7c04,
                  0xd6019a01])
                (.branch 244
                (.leaf [
                  0x54019d8e02eac7b803e381a4032f432011047561705e040c2d0ac904,
                  0xce01])
                (.branch 201
                (.leaf [
                  0x9a01610175a1028e8b02da546803a9b8a4950420f1112f04817c5e03,
                  0xe201d601])
                (.branch 17
                (.leaf [
                  0x9501f2a4a103615e75030a7c81038b689aa9042dda5403ead6c7b804,
                  0xb501])
                (.branch 94
                (.leaf [
                  0x9501e20a02689a02a4a1028b4602f20ccee3042dda540343f1202f04,
                  0xb501])
                (.leaf [
                  0xd6b5b8a1047c9a8b6804da81a495046120432f04c719ea0a04,
                  0x9d01a946022d0c02708e02f2755403e2f1e3ce04])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c204 :
    checkPm1HalfCert 250
      0x96242c944046800130029ba4604b2210690112481092480000a14102021400 11
      t_Table2Half_c204 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_204`. -/
theorem Table2Half_250_chunk_204 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x96242c944046800130029ba4604b2210690112481092480000a14102021400 11 c = true :=
  ⟨t_Table2Half_c204, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c204⟩

end ForbiddenDifferences
