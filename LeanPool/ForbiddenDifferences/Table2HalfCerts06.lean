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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 6)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c36 : NatCert :=
  (.branch 66
    (.branch 148
      (.leaf [
        0xe8017e0158012a1802a0d602ec6ccb0384e3dabc04])
      (.branch 79
        (.leaf [
          0x7e01e33e02182a02c4e5bc0396919f03eeeccbda04])
        (.branch 238
          (.leaf [
            0x700158011801d6c4022a84029f6c7e039682917304])
          (.branch 62
            (.leaf [
              0x9601189f02318402e5c7bc037e6c64031cb8e8d604])
            (.branch 49
              (.leaf [
                0xe301c701960118cb0273c4e5037e6c9f032aecdabc04])
              (.branch 159
                (.leaf [
                  0xec01e5016401d97002b85802842ada03e8c4d6c704])
                (.branch 199
                (.leaf [
                  0x840146011c016ce302182a0273707e03cb96ecda04])
                (.leaf [
                  0x7e646c03e8d91c037391827004ec96cbda04b858465504bce5c4d604,
                  0xa001e38402182a02])
                )))))))
    (.branch 108
      (.branch 145
        (.leaf [
          0xb9011801d454022a8402e8d91c03e5eebcda04])
        (.branch 148
          (.leaf [
            0xb90154012e011801a04702d465e8d6042abc84da04])
          (.branch 214
            (.leaf [
              0xee01960154460218da02708284032a5c473e04])
            (.branch 71
              (.leaf [
                0xeebc02968202ea18025484da032ee81c3104])
              (.branch 232
                (.leaf [
                  0xa0012a1802544602b99684037350823e04])
                (.branch 238
                (.leaf [
                  0xc401960154012e01ea18022a84028270657304])
                (.branch 62
                (.leaf [
                  0xd4019601ea1802845402e5c7bcb904b81c312e04])
                (.branch 199
                (.leaf [
                  0xd4014601737002da9684032a185c031c315403])
                (.branch 115
                (.leaf [
                  0xb9011801d9d402a04602541c31032abc84da04])
                (.branch 218
                (.leaf [
                  0xea01c40146015c65022e1cb803827031a004])
                (.leaf [
                  0xeaa0025446022a1802e5bcb9c404829684037065d95c042e1cb83104,
                  0xd4015001])
                )
                )
                )
                )
                ))))))
      (.branch 101
        (.branch 159
          (.leaf [
            0xda0137ee0293752a16044f84583104])
          (.branch 129
            (.leaf [
              0xbc015401a0190294ee463104752a161c04])
            (.branch 49
              (.leaf [
                0xea01e30196017e012a0119181603cbb9bcda04])
              (.branch 144
                (.leaf [
                  0xcb01a0019455ee03847554032b2a281604])
                (.branch 22
                (.leaf [
                  0xe30194017e012e01cb540258ea4f03b9bcda8404])
                (.branch 132
                (.leaf [
                  0xcb01550128011c940218ea1903a03746ee04])
                (.branch 40
                (.leaf [
                  0x55011801e3bcda037596b9cb04940d1c9304])
                (.branch 28
                (.leaf [
                  0xa001e3bc0218ea0296b9cbda045846553704])
                (.branch 79
                (.leaf [
                  0xe3017e0137012a180d03cb967503b9eebcda04])
                (.branch 55
                (.leaf [
                  0xe301949302dab9cbbc042b7e7503180d2a03])
                (.branch 13
                (.leaf [
                  0xe301a01902cb75960355465403b9dabcee04])
                (.branch 85
                (.leaf [
                  0xe3019301ea191803dab9cbbc042b752a03])
                (.leaf [
                  0x7e01969402a02e025846022a2b02b9dabcee0418ea190354cb937504,
                  0xe301])
                )
                )
                )
                )
                )
                )
                )
                )))))
        (.branch 49
          (.branch 27
            (.leaf [
              0xeae502d45702c5c4bcc704969f817304])
            (.branch 203
              (.leaf [
                0xe301c7017e012a160273ea1903c4506e4704])
              (.branch 185
                (.leaf [
                  0x1601e33e027ef2d403ea197303182ac55c04])
                (.branch 71
                (.leaf [
                  0xdac5bc0319169603f27e0c5704ea9f811804])
                (.branch 188
                (.leaf [
                  0xea01d401503e029657027e81730316192d1804])
                (.branch 24
                (.leaf [
                  0xe5c702ec9602d47e023ec47303f2e3ce0c04])
                (.branch 12
                (.leaf [
                  0x5c011601e5c7c403da81b6c5049f19ea7304])
                (.leaf [
                  0x2af20250c7c46e049619162d04d45cce57047e819f7304c53eecda04,
                  0xea01b601e3e502])
                )
                )
                )
                ))))
          (.branch 71
            (.branch 129
              (.leaf [
                0xbc019401540119d60275570c6604eee8161c04])
              (.branch 13
                (.leaf [
                  0xee01d6019601f25475038219372804dac5bccb04])
                (.branch 144
                (.leaf [
                  0x94010c0128ee0284665403d6e8cb037557162b04])
                (.branch 159
                (.leaf [
                  0xd6019301585702e8dac50337ee16030c75846604])
                (.branch 87
                (.leaf [
                  0x8401ead60294931c038237281904c5bce8ee04])
                (.branch 132
                (.leaf [
                  0xf201d601940118cb02ee16e81c04372819ea04])
                (.branch 28
                (.leaf [
                  0x968202c518da03ea58283704f20cbccb04])
                (.leaf [
                  0x96829403f254660316e82b037e0c9375045837192804dac5bccb04,
                  0xee01ea18022ed602])
                )
                )
                )
                )
                )))
            (.branch 159
              (.branch 110
                (.leaf [
                  0xec018401640137580248dac50316759303e8d9d64f04])
                (.branch 197
                (.leaf [
                  0xb8017001570c02e53758031b167503d664504f04])
                (.branch 27
                (.leaf [
                  0xb80170014801c46402e537ee0357584f03d9e8d6c704])
                (.branch 79
                (.leaf [
                  0x4801eee5da03ec750cce04c43716035c3e392a04])
                (.leaf [
                  0x8475665804ce5c4857040cec3e50041693392a04b8d9e8ee04,
                  0xda01700137e50264d6c7c404])
                )
                )
                ))
              (.branch 79
                (.branch 27
                (.leaf [
                  0xeed402c4e50248c5bc0396913703])
                (.branch 203
                (.leaf [
                  0xe3017e019137026e2a3c030d16c403])
                (.branch 42
                (.leaf [
                  0xee017e0196913703cee3d403c4b9e503])
                (.branch 188
                (.leaf [
                  0x3e01180d02379102d4757e032d961603])
                (.branch 57
                (.leaf [
                  0xf2012d01c49102eee5e3da049675ce0c04])
                (.branch 12
                (.leaf [
                  0x91014801eee5da0316c437035c18b6c504])
                (.branch 218
                (.leaf [
                  0x913702f27e75036e5cce030d16c403])
                (.leaf [
                  0x3c3702f275d47e04c4913e6e040d181603eeb6c55c04ec96b9ce04,
                  0xe5012d0148e302])
                )
                )
                )
                )
                )
                )
                )
                (.branch 203
                (.branch 46
                (.leaf [
                  0xea01e301c4017e01706e025846022a160282509403])
                (.branch 145
                (.leaf [
                  0xe3013c2a027e64550358668403162b1c0d04])
                (.leaf [
                  0xb85546580470a0826e04ea193728045094647304161c2b0d04,
                  0xc7c402907e023c2a02e3668403])
                )
                )
                (.branch 27
                (.branch 199
                (.leaf [
                  0x7001d457480390817396045446283704])
                (.branch 40
                (.leaf [
                  0xb801900170015748d4039464559604bcc5e8d904])
                (.branch 46
                (.leaf [
                  0xeed402968202ea5802544602c4bcc50370d99403])
                (.branch 148
                (.leaf [
                  0xa0015801485702e8d6bc035437029081c5d404])
                (.branch 55
                (.leaf [
                  0xd4017001bcc5026473022b574803b8d6e8d904])
                (.leaf [
                  0x57542b0348c5d40358b8465504827091a004c4bcd9e8049081647304,
                  0xee019601ead6e503])
                )
                )
                )
                )
                )
                (.branch 188
                (.branch 85
                (.leaf [
                  0xd4012d011c7502180d02918270032bea281904])
                (.branch 25
                (.leaf [
                  0xb801810170015001d4547503463e9403570d7e03])
                (.branch 40
                (.leaf [
                  0xd401b8016401703e02185002967557031c0d9403])
                (.branch 43
                (.leaf [
                  0xd401a00118019673640358463703503e918204])
                (.branch 115
                (.leaf [
                  0xd401a00158012d011c014637540357180d1604])
                (.branch 22
                (.leaf [
                  0x7e015001b82e0254d402ea5881033e82949104])
                (.branch 145
                (.leaf [
                  0x640158012d01188102d4547557041c0d7e03])
                (.leaf [
                  0x2d9602b81c2e03d47e577504503e9482045437460318ea0d8104,
                  0x64015801a07002])
                )
                )
                )
                )
                )
                )
                )
                (.branch 43
                (.branch 62
                (.leaf [
                  0xb9016401f29302d6d4ce0318660237969003])
                (.branch 144
                (.leaf [
                  0xb6015501d6ce0266ec02a05cee03503c0c6e04])
                (.branch 80
                (.leaf [
                  0xb601969302f2e36603a0463703ce5cd4c504])
                (.branch 150
                (.leaf [
                  0xd601b6015801f2e3026e180246a002d4c5ee5c04])
                (.branch 238
                (.leaf [
                  0x93015801d6ce02183c028273910366f20c03])
                (.leaf [
                  0x64d602b693d403585546370418c5da66043cce0cec0473916e5c04,
                  0xb901f2e302a08202])
                )
                )
                )
                )
                )
                (.branch 238
                (.branch 13
                (.leaf [
                  0x54014801d691023c2d02f275ce038273199604])
                (.branch 150
                (.leaf [
                  0xc4017e7002ea580254f2022ed6022a183903])
                (.branch 132
                (.leaf [
                  0xf2013c2d02485702d6c4917304189019ea04])
                (.branch 144
                (.leaf [
                  0x70015401d6c40248ce023c392a030c75665704])
                (.branch 87
                (.leaf [
                  0xea01c4019370028281022a2d3c03d619917304])
                (.branch 115
                (.leaf [
                  0xce01930158016654f203391848033c2d0c2a04])
                (.leaf [
                  0xea588103c4d691036654f20339482e03192d3c18040c757e9304,
                  0xce012a01827002])
                )
                )
                )
                )
                )
                )
                (.branch 46
                (.branch 62
                (.leaf [
                  0xea017e015401161802ceb99603f2d4937504])
                (.branch 117
                (.leaf [
                  0xea01e3014601d9da026ec402185cc50382509403])
                (.branch 147
                (.leaf [
                  0xea01e3018201465802da1802d9ce5c03c4b96e5004])
                (.branch 92
                (.leaf [
                  0xda01c401f27e0258ea028296024616020cecb95004])
                (.branch 218
                (.leaf [
                  0xc401f27e0258ea0216460282709403ce0c6e03])
                (.branch 12
                (.leaf [
                  0x5801540118ea02164602d9c4c5b60482709403])
                (.branch 182
                (.leaf [
                  0x9601706e02ea5802461602f2e3ce0350829403])
                (.branch 110
                (.leaf [
                  0xe3017e015801969402f2ecea03164602d9c5d403])
                (.leaf [
                  0xea580296b902544602e3f2ec032a18160382945003d9d4cec504,
                  0xc4017e7002])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 150
                (.branch 232
                (.leaf [
                  0xa0015801f27e02185002544628032a396e3e04])
                (.leaf [
                  0x7ef2d40350186e0354462803a0c4d6c7042a391c0d04b6c55c3e04,
                  0xe5e302d97002b8ea5803])
                )
                (.branch 62
                (.branch 234
                (.leaf [
                  0xce017e0166b9840316931c480454d4577504])
                (.branch 126
                (.leaf [
                  0xce01543702b8e80266b90218160219e5c7d604])
                (.leaf [
                  0xb8e8c7d604846675540493901c0d044857ceb9042d28191604,
                  0x64011801e53702f2d48103])
                )
                )
                (.branch 13
                (.branch 80
                (.leaf [
                  0xf27502b84602c5e3ce0319a03728045cb6d45404])
                (.branch 84
                (.leaf [
                  0xb801e34802a0918203ec3cceb904647319d604])
                (.leaf [
                  0x55b802c5b65c03463728a0042ddaecb904198291730448e3d4ce04,
                  0xf27502d664026e3c02])
                )
                )
                (.branch 110
                (.leaf [
                  0x5819ea03b684757e04e8d9d61c04283746160493d4908104,
                  0xf2ec029464550348dac5e304])
                (.branch 129
                (.branch 28
                (.leaf [
                  0x4601e5c70257ce02502dec0c04705ca09104])
                (.leaf [
                  0xec2d0c0319e5a0037566575404d9d6e8ce0450c794910448392a1604,
                  0xc401705c02b84602])
                )
                (.branch 144
                (.branch 92
                (.leaf [
                  0xb8011601ec3c02e5d628038475660c0455c7c45004])
                (.branch 196
                (.leaf [
                  0xb8017001ce4802548402ec3c392a0457660c7504])
                (.leaf [
                  0xce3cec03e5a02803555094033916485704b8e8d6c7042a0c847504,
                  0xb60170d902665402])
                )
                )
                (.branch 22
                (.leaf [
                  0x6684c55404b8ead673040ce3ced404918294c7043cecdab904,
                  0xe501f27e02505802d95cb603])
                (.branch 80
                (.branch 84
                (.leaf [
                  0x2a01d9b802a019ea037e7002e5e3cee804])
                (.branch 117
                (.leaf [
                  0xea01e3e50246b802d9c55ce804193728a004])
                (.branch 232
                (.leaf [
                  0x46012a016657f20384937e0319a0372804])
                (.leaf [
                  0xb62a02e36657f2041cd9b80319a03728047084937e04ced4c55c04,
                  0x4601eae502])
                )
                )
                )
                (.branch 92
                (.branch 185
                (.leaf [
                  0x8201f2ea025546021c937e035819372804])
                (.leaf [
                  0x1c6602e5c7d6c4043c2decda0446b85558047e93750c0437ea192804,
                  0xf201848202])
                )
                (.branch 234
                (.branch 132
                (.leaf [
                  0xd901d401c40157015501480146011c01])
                (.branch 72
                (.leaf [
                  0xd9010c0155c402827002b6547503])
                (.leaf [
                  0x554602d9ce02c4b902937e700366541c03392ab6c5040c75d45704,
                  0x8201e3da02])
                )
                )
                (.branch 117
                (.leaf [
                  0x2d3c02d9b8e80364554694041848c5da048237281904a0d6c4c704,
                  0x91013901e5e302])
                (.branch 197
                (.leaf [
                  0x5857021c94023c2db90c049173d6b8044664557e048237281904,
                  0xf201e50170a002])
                (.branch 126
                (.leaf [
                  0xe8e3ce032a183c0394d9b8039182371904b9ec66da04d6c4c7e504,
                  0xa00158015401])
                (.branch 185
                (.leaf [
                  0x64012a1802e8d91c0358554603f2d493540473917094048237281904,
                  0xe301a001])
                (.branch 218
                (.leaf [
                  0x390170a0021cb8d603f20c9303c46473940458374655042819829104,
                  0xce01c701])
                (.branch 25
                (.branch 147
                (.leaf [
                  0xce01c40146550266e35703b8d9e803])
                (.leaf [
                  0x5401480170e8d903ec0cf26604b84655940484392ab604e3ced45704,
                  0xc401])
                )
                (.branch 196
                (.leaf [
                  0x93d402b85846032d3c0282708403665754032a18394804e3f2ec0c04,
                  0xce01])
                (.branch 147
                (.leaf [
                  0xa00173640266e357033c2d1803e8d9c7d604b858465504823728e504,
                  0xce01])
                (.branch 40
                (.leaf [
                  0x64017084021ce8d9034818390355c7b89404f2ec0c6604e3ced45704,
                  0xb601])
                (.branch 87
                (.leaf [
                  0x6401d91c028470024637a003ec3c2d2a04b8e8c7d6047394918204,
                  0xe501])
                (.branch 184
                (.leaf [
                  0x700164012d01d4ce4803e537a003846654033c182a3904e3f2ec0c04])
                (.branch 206
                (.leaf [
                  0xa00158012d011c66029464c703b6392a180473709182045437465504])
                (.branch 42
                (.leaf [
                  0xe301586602d9e8d403a091700373e5d6035455463704648294c704])
                (.branch 102
                (.leaf [
                  0x2d0194554603e8d4b6d9043c393703a0e5d6c7047370829104])
                (.branch 148
                (.leaf [
                  0xe8014801ec2d02a0d602583702b68454033c183903f20ce3d404])
                (.branch 55
                (.leaf [
                  0xec016401481c0284b6027370022d1802e8d9c7d604f20ce3d404])
                (.branch 199
                (.leaf [
                  0x8401484602737002ec3c2d031c5402d4f2e30c0418b63903])
                (.leaf [
                  0xe5a0d603184839033c2dec0c04739170820454554603e8d9b6d404,
                  0x64011c01f2e302588402])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c36 :
    checkPm1HalfCert 244
      0x45528065048b013400001805b00164029507011b181c452826d001b403000 10
      t_Table2Half_c36 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_36`. -/
theorem Table2Half_244_chunk_36 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x45528065048b013400001805b00164029507011b181c452826d001b403000 10 c = true :=
  ⟨t_Table2Half_c36, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c36⟩

private def t_Table2Half_c37 : NatCert :=
  (.branch 193
    (.branch 100
      (.leaf [0xd9a60d03f2757a033c2d0c03])
      (.branch 166
        (.leaf [
          0xf201ee019601750166013c012d010c01])
        (.leaf [
          0x20f202b5ebdc033c2d960c044746cd5504660d5b3d045cd97a6504,
          0x7501eea902])))
    (.branch 166
      (.leaf [
        0xd0e2d3b2043c2d0c9604f2666b6804113a2813043e3bbeee04,
        0x7c0175016401e895df03])
      (.branch 178
        (.branch 52
          (.leaf [0xf201df012d650c0347ca4d6b04])
          (.leaf [
            0x5b75663d044711be55043c2d0c6504df46371304cacd4d6b04,
            0xf2019601eeebdc03]))
        (.branch 205
          (.branch 61
            (.leaf [
              0xe8019101f2de022d0c8f0367686503])
            (.branch 12
              (.leaf [
                0x9101e8e5b50367d968033a371903])
              (.leaf [
                0x3a1102b50de5e804963791038ff27566042d3c0a19042665d96704,
                0xde0168013e01])))
          (.branch 101
            (.leaf [
              0xee463b5504ea3a193704ca0db5d3042813dfd00411345b3d04,
              0x8f014d01960a02decf7503])
            (.branch 238
              (.leaf [
                0xdecfc40d044720739104f275660c0419d6b5d3045be23a3d04,
                0xea018901824d02963c2d03])
              (.branch 145
                (.branch 13
                (.leaf [
                  0x75013a016bf2022d3c026455be0395982603])
                (.branch 38
                (.leaf [
                  0x7501be55023c2d02decfcabb0464661303])
                (.branch 52
                (.leaf [
                  0xe50198012d01ded3026bf20c03a995e8ca04])
                (.branch 202
                (.leaf [
                  0xe5013a012d3c026455be03f275660c04])
                (.branch 102
                (.leaf [
                  0xe501bb0155013c2d02d9e8d30395a9be03])
                (.branch 217
                (.leaf [
                  0xe5013a01cf75022d3c026455be036bf20c03])
                (.branch 117
                (.leaf [
                  0xbb0195016b01e5d3022d3c02a93ae8035564be03])
                (.leaf [
                  0x6701989502cf3d026b0cf2033ad3e8032d133c03a9bbde035564be03,
                  0xe501])
                )
                )
                )
                )
                )
                )
                )
                (.branch 196
                (.branch 223
                (.leaf [
                  0x8201f23b02756634033c2d0c9604])
                (.leaf [
                  0x3c953b03f120d003660c89f2047c6882dc042d96191304462f346704,
                  0x75015c01eab8a903])
                )
                (.branch 208
                (.branch 59
                (.leaf [
                  0x684702b52fdc0396750c03660d5b03])
                (.leaf [
                  0xf27566030db5e80364477355043c2d0c9604eb896b6804262f5b3d04,
                  0x3a01dc7c0295b802])
                )
                (.branch 61
                (.branch 143
                (.leaf [
                  0x1301dedc0247be02674d55df04])
                (.leaf [
                  0x6755f103e8a995b8042d0c50037a6b8968045c4d6e4704bbdcbedf04,
                  0x1301f29802d3de02])
                )
                (.branch 220
                (.leaf [
                  0xf2758f03af46281304674d3b03cf660d5b040c6e2d3c043a20112604,
                  0xe801961902479502])
                (.branch 223
                (.leaf [
                  0x960a2d03cfb5c7034711d3260475667a980434738264040c3c3e5004,
                  0x5b01f28f02eb3b02])
                (.branch 91
                (.leaf [
                  0xf2f198030c206b6e042d13ea1904897a688f0495b83beb04,
                  0xaf0173013c9602d9c767d604])
                (.branch 115
                (.branch 143
                (.leaf [
                  0x4d013a01decf02af463703ca0db56704])
                (.branch 152
                (.leaf [
                  0xe801cf0146012d013c3a370367de0dc704])
                (.branch 202
                (.leaf [
                  0x2d01af4602667a023c3a370326f20c03])
                (.branch 13
                (.leaf [
                  0x95012d01897a0246af023c3a37034df22603])
                (.leaf [
                  0xf1e802af9502decfbb0366897a033c3a37034d260cf204c7b5d96704,
                  0x46012d01])
                )
                )
                )
                )
                (.branch 235
                (.leaf [
                  0x960a3c2d046766de0d0455beaf3704283a26110420f28f0c04,
                  0xa9012f01cf7502d35c4703])
                (.branch 71
                (.branch 103
                (.leaf [
                  0xcf01af01e83a02f20c8f89049682130a04])
                (.leaf [
                  0x9682023bd63ae804f134372f04decf0db504f20c75660428190a1304,
                  0xea01af018f8902])
                )
                (.branch 103
                (.leaf [
                  0xe5826e033ae8a903960c98032d3c130a04e2d3beaf046b89208f04,
                  0x9501f2cf02bb7a02])
                (.branch 143
                (.leaf [
                  0x9637340328113a03cfca0d7c04eab5d66404beaf46550482190a1304,
                  0xde014d3b02])
                (.branch 175
                (.leaf [
                  0x7566de03263a02962d3c1904ca68e8c7042089f20c04cfbb0d3404,
                  0xea01d901f18202])
                (.branch 130
                (.branch 59
                (.leaf [
                  0xea01cfca029875020c66de0d04])
                (.leaf [
                  0x899802ea2d3c035546be033ad6e82604bb0dcad904f275660c04,
                  0x95015c01decf02])
                )
                (.branch 190
                (.leaf [
                  0xded9026e502f0328d63a2604130a3c2d04cfca0d7c049875660c04,
                  0xf201e8019601])
                (.branch 59
                (.leaf [
                  0x2ff102eae50ae204967566340420110c98042813193704b5deca0d04,
                  0xd301cf01a96802])
                (.branch 181
                (.leaf [
                  0x7c3702a995260368667af2043c0a13960420113a34042d6e500c04,
                  0x75014d01f1e202])
                (.branch 17
                (.leaf [
                  0x37eae503f275cfde0495b8a90366686e03960a2d3c04ca0d7cc704,
                  0xd601bb014d3e02])
                (.branch 32
                (.branch 19
                (.leaf [
                  0xdecf025c4d0295d60268a9c703])
                (.leaf [
                  0x5c4d02683c02decf756604b895a9d9042dea190a04ca7c0dc704,
                  0x96014601e5d602])
                )
                (.branch 19
                (.leaf [
                  0x2ff13e03d6d3de03f268897a046e95c750045ce26be804980c4d2604,
                  0xcf01a9015501])
                (.branch 199
                (.leaf [
                  0x75667a03e24628034d5cd303963c373404266bf20c04bb89982f04,
                  0x2d01f13e02])
                (.branch 211
                (.leaf [
                  0xb8a99503967c55036b686e0334cfbb03280a2d3c049875660c04,
                  0xf2013e2f02])
                (.branch 38
                (.leaf [
                  0x7a75023e50023746026e686603cf0dcabb0496192d3c0464550af104,
                  0xde01eae202])
                (.branch 226
                (.leaf [
                  0xcf0d023e4d022d3c027a68f203b895a9ca049637197c04de75660c04,
                  0xd66402])
                (.branch 202
                (.leaf [
                  0x7a5c023ad6022d6e0255645003f2750c66043c3796340428ea190a04,
                  0xe5014601])
                (.branch 12
                (.leaf [
                  0x5c01cf7c02a93a024664553404b895d6e8047a68d9bb04ea28193704,
                  0xf101e501])
                (.branch 241
                (.leaf [
                  0x46015c4d028968023c2dea2804decf756604d995b8a904507cd603,
                  0xe5019601])
                (.branch 124
                (.leaf [
                  0x75016bf28903645c023c2d28ea043a3466034d983e2f0495b8a9e804,
                  0xd901])
                (.branch 102
                (.leaf [
                  0x3c2d02e5d6e8035546370395d9a9b8042f504d3e0428190aea04,
                  0xbb5c02])
                (.branch 217
                (.leaf [
                  0xcf0196016b014664550389f275033a3c37036e2d502f0428ea190a04,
                  0xe501])
                (.branch 234
                (.leaf [
                  0x9501decf026b5c6e03989675034655340389687abb04504d3e2f04])
                (.branch 47
                (.leaf [
                  0x6b5c02965502e50d023c6802decf75f204b895a9e804d628190a04])
                (.branch 60
                (.leaf [
                  0xe501cf01980164d6025546b803897af27504e86b5c4d04a9de0dbb04])
                (.branch 169
                (.leaf [
                  0xe501cf012d016bf20296553403897a9875046e5c3e4d04d628190a04])
                (.branch 10
                (.leaf [
                  0xe8013701bbde02509502463e0275cf34036e6b5c4d04987a688904,
                  0xf201])
                (.branch 187
                (.leaf [
                  0xe5014601f26b0296750295d6e8032d6e026455504d043a37281904])
                (.branch 232
                (.leaf [
                  0xdecf026446026e503e0328192d03987af275043755349604])
                (.branch 110
                (.leaf [
                  0x9801649602decf0d033a28d61904897af275044655373404])
                (.branch 52
                (.leaf [
                  0x2d01f2de02b895025c6b02503e4d03e52819d6047a68899804])
                (.branch 152
                (.leaf [
                  0xe501b8016b01645c022d5002decf0d03374655033a2819d604])
                (.leaf [
                  0xe50d022d9602decf75033e4d50037a686bf204374655033a2819d604,
                  0x8901b89502645c02])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c37 :
    checkPm1HalfCert 244
      0x64d24d249a4924924824001628204142849f0182120c07c90a141020a3400 10
      t_Table2Half_c37 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_37`. -/
theorem Table2Half_244_chunk_37 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x64d24d249a4924924824001628204142849f0182120c07c90a141020a3400 10 c = true :=
  ⟨t_Table2Half_c37, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c37⟩

private def t_Table2Half_c38 : NatCert :=
  (.branch 122
    (.leaf [0xce01b501b40184015b014c012b010c01])
    (.branch 27
      (.leaf [0xc5015dd4029485ee035b4cb52b04])
      (.leaf [
        0x654702b418cb035b4c2bb5047bda845d04f2ec0c6604cec5d45c04,
        0xe301a16c029485ee03])))

private theorem ok_Table2Half_c38 :
    checkPm1HalfCert 244
      0x450080410482000300002001000300c001060380010800000080009001000 9
      t_Table2Half_c38 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_38`. -/
theorem Table2Half_244_chunk_38 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x450080410482000300002001000300c001060380010800000080009001000 9 c = true :=
  ⟨t_Table2Half_c38, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c38⟩

private def t_Table2Half_c39 : NatCert :=
  (.branch 67
    (.leaf [0xee0154013c2d02a1d97a5c04ec651b4704])
    (.leaf [
      0xdccd556404d9b50d4c045d5c7aa1044654102204ec1b654704,
      0x2001eeeb028475023c2d9603]))

private theorem ok_Table2Half_c39 :
    checkPm1HalfCert 244
      0x580012002000002000020040001004200030303010c81000200508012000 9
      t_Table2Half_c39 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_39`. -/
theorem Table2Half_244_chunk_39 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x580012002000002000020040001004200030303010c81000200508012000 9 c = true :=
  ⟨t_Table2Half_c39, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c39⟩

private def t_Table2Half_c40 : NatCert :=
  (.branch 122
    (.leaf [0x64014c6d02ceb40c032b9f7e3d04])
    (.branch 212
      (.leaf [0xecb4029485a6036c6d64032b4c3d2004])
      (.branch 87
        (.leaf [
          0xecb402d9c5026d9f02a6472003ee85649404])
        (.branch 108
          (.leaf [
            0xda01b40165019485ee034c3d20035c47d9a604])
          (.branch 206
            (.leaf [
              0xda01a6016d017ea102ee859464044c3d2b9f04])
            (.branch 236
              (.leaf [
                0x6d01d9a6027e5d026485945c044c3d9f2b04])
              (.branch 92
                (.leaf [
                  0xf201da01b4016d9f02202b4c3d047b0c7e7504])
                (.leaf [
                  0x9485ee035dda7b034ca6d903b4cb0c750464476520042b3d7e9f04,
                  0x6d01f2e302c5a102]))))))))

private theorem ok_Table2Half_c40 :
    checkPm1HalfCert 244
      0x450080610482000100042801000204c203030308010802000080100001000 9
      t_Table2Half_c40 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_40`. -/
theorem Table2Half_244_chunk_40 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x450080610482000100042801000204c203030308010802000080100001000 9 c = true :=
  ⟨t_Table2Half_c40, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c40⟩

private def t_Table2Half_c41 : NatCert :=
  (.branch 100
    (.leaf [
      0x9301d9a6029f3c2d03c584ab03ec2a1bb404])
    (.branch 180
      (.leaf [
        0xc50185016ddc022094024779d903eeebcd4604])
      (.branch 70
        (.leaf [
          0x81012001dcd902ab88022d1bec3c042a9384c504])
        (.branch 121
          (.leaf [
            0xecc5029f6d0231eecd032a1b2d3c04b5a6859404])
          (.branch 166
            (.leaf [
              0xc50131ee023c2dec039f6d8190041b2a849304])
            (.leaf [
              0x816d9003b5dcebd90420ecc5039f859794045b47cda9041b2a849304,
              0xab8802ee31022d3c02]))))))

private theorem ok_Table2Half_c41 :
    checkPm1HalfCert 244
      0x58001200202000300a408099013202002010080000c01002240108000000 9
      t_Table2Half_c41 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_41`. -/
theorem Table2Half_244_chunk_41 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x58001200202000300a408099013202002010080000c01002240108000000 9 c = true :=
  ⟨t_Table2Half_c41, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c41⟩

private def t_Table2Half_c42 : NatCert :=
  (.branch 122
    (.leaf [0xf001e1016d0164014c0146012b010d01])
    (.branch 92
      (.leaf [
        0xeb01f27b02da2002e1f0022b0d6c034c466d03])
      (.branch 100
        (.leaf [
          0xe301a1f20239c5024c2b0dd904da5d48d404])
        (.branch 217
          (.leaf [
            0x8501f2e302cd20027b6d4603395d486c04])
          (.branch 72
            (.leaf [
              0xf201850179016d940d03eeebcddc044c2002])
            (.branch 212
              (.leaf [
                0x6c01f079024c200294850d2b04e1cd466d04])
              (.branch 70
                (.leaf [
                  0xf001e301dcda02a1f202392b0d6c042065c503])
                (.leaf [
                  0xeba1027b5d02f0e1cd6d0479654720046c390d2b04dceedac504,
                  0x4c01f2e302948502]))))))))

private theorem ok_Table2Half_c42 :
    checkPm1HalfCert 244
      0x5480a1610202000000002001000200e003030300011c00200080100002000 9
      t_Table2Half_c42 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_42`. -/
theorem Table2Half_244_chunk_42 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5480a1610202000000002001000200e003030300011c00200080100002000 9 c = true :=
  ⟨t_Table2Half_c42, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c42⟩

end ForbiddenDifferences
