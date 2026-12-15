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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 23)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c97 : NatCert :=
  (.branch 226
    (.branch 27
      (.leaf [0xbc01b501ab016801a495027c6d4cd604])
      (.branch 60
        (.leaf [
          0xb501a4017e017a014df2a703d66d7c4c04])
        (.leaf [
          0xa49502687a024dbc027e2dc903d66d7c4c04d5041839042a0ca7f204,
          0xb501ecab02])))
    (.branch 27
      (.branch 223
        (.leaf [
          0xa4018801c4b502ab9d4c0334115b8204])
        (.leaf [
          0x7c686d03c4bcc50388118903a495aad604ab25589d04825b4c2804,
          0xd401eab50234f102]))
      (.branch 47
        (.branch 60
          (.leaf [
            0xf2015c01aa7e02d66d7c03c5e3a403c4169d03])
          (.branch 157
            (.leaf [
              0x3901f2ea02d6ceaa0328077e03e3c5daa404])
            (.branch 57
              (.leaf [
                0xc4017c6802f2cec903da95a4e304ea6d28d604])
              (.leaf [
                0x7c6802c416c903ce5caa47042825077e04a495c5e304ea6d04d604,
                0xf201e1ab02dad502]))))
        (.branch 71
          (.branch 223
            (.leaf [
              0xb501a48f02ab348203d5161803f27e0cc904])
            (.branch 40
              (.leaf [
                0xf101c901cbc502e13402890cf2bc04a418da8f04])
              (.branch 4
                (.leaf [
                  0xf101cbbc02b58202ab58c903a48fdac5047e89f203])
                (.leaf [
                  0xb58202c90716036de1ead604c5a4da1804ab342558047e890cf204,
                  0xd501f18f02cbbc02]))))
          (.branch 101
            (.branch 40
              (.leaf [
                0xe301a18f0234e102cbc9024d1802b9a7bcda04])
              (.branch 37
                (.leaf [
                  0xcb01e3e102a18f02c9eab5034d1802b9a7bcda04])
                (.branch 218
                (.leaf [
                  0xb5a102ab580204e1ea037e074cc90416115b3404])
                (.leaf [
                  0xeadf5803cbb9110334abe1037e074cc9042a4dbca704d518041604,
                  0xe301b55b028fa102])
                )))
            (.branch 32
              (.branch 57
                (.leaf [
                  0x88016801e3a495032deac9035b7c6d03c4b5a1d604])
                (.branch 214
                (.leaf [
                  0x6801e3ab027e5b023c2dc9035c4db60316072a03])
                (.branch 182
                (.leaf [
                  0xe30188017cd5026d5be10307c916032dea3c0404])
                (.branch 201
                (.leaf [
                  0xe101a101680195a402d504024d5c2a037c6d5b03])
                (.branch 225
                (.leaf [
                  0xd501cb95027c6802071602a1a42d034d5cd403])
                (.branch 45
                (.leaf [
                  0x950188017c6d6803c4b50703e3d4ab035c4d5b03])
                (.leaf [
                  0xab88027e07027c6d68034d2a5c03ead5043c0416c45b03a495e3d404,
                  0xcb01b5a102])
                )
                )
                )
                )
                ))
              (.branch 57
                (.branch 40
                (.leaf [
                  0xf101a101c9ce027c689d03a495dae3040c89f2a704])
                (.leaf [
                  0x2da1a4037c6ddfd6048882f11104b54ceac904da6889a704,
                  0x9501c45b02589d02f2ce0ce304])
                )
                (.branch 167
                (.branch 40
                (.leaf [
                  0xe3d4c9037c6e5003e1349d03188f7a03])
                (.branch 157
                (.leaf [
                  0xea01e301825b02d6d402073c022d186e5004])
                (.branch 60
                (.leaf [
                  0xe30158011601d6d402827a1188047c6d4c5b04])
                (.leaf [
                  0x117ae3034cead6036e508f18042d25160404c9ab5888047c6d5b8204,
                  0x701d5d402e13402])
                )
                )
                )
                (.branch 60
                (.branch 122
                (.leaf [
                  0xb501a4017e0158016dd602df4db603165b4c03])
                (.branch 17
                (.leaf [
                  0xb501f27e02df584d03d66d7c4c04c5a4a1d404])
                (.branch 212
                (.leaf [
                  0x7c5802c4b5aa980488169d036d825b4c04])
                (.branch 152
                (.leaf [
                  0x82015801d6a402c55cdf031688027c6d4c5b04])
                (.branch 76
                (.leaf [
                  0xe301885802a1f2a403dfaa8903cbb6c55c04])
                (.branch 92
                (.leaf [
                  0xd6a402f18202c41602897ef203586d7c03])
                (.leaf [
                  0x824d5b03cba4c5b6049d16880389e3f203aab5a1c4047c6d58df04,
                  0xf101d6017e01])
                )
                )
                )
                )
                )
                )
                (.branch 170
                (.branch 88
                (.leaf [
                  0xf201e101b6d4024c8202160402c5ece3036e688f03])
                (.branch 76
                (.leaf [
                  0x8801d4c5b6033404e103f2d5ece3046e688f03])
                (.branch 130
                (.leaf [
                  0x9d01ecea02c5b68f030725160404d4e3f2c904])
                (.branch 157
                (.leaf [
                  0xea016e015b01072802f1e3f2ec04c5b6d44d04])
                (.branch 241
                (.leaf [
                  0xe101d501b601c907027c68024d5b026dea280404])
                (.leaf [
                  0x5b34024dc5b60388eae1036e687c6d04c9e3d4f2042516280404,
                  0x8f010701ecd502])
                )
                )
                )
                )
                )
                (.branch 182
                (.branch 136
                (.leaf [
                  0xce0134012d01f2e3d5037c6d4c5b04070c0403])
                (.leaf [
                  0x6ef1820358349d03f2e30cce045b507c6d040725164c042dd5280404,
                  0xc901897a02e1d6ea03])
                )
                (.branch 110
                (.branch 40
                (.leaf [
                  0x9801ecc902e1349d03d4dac5cb04f2e3897a04])
                (.branch 157
                (.leaf [
                  0x5b01f2ece303077e02ead6b503dac5cbd404])
                (.leaf [
                  0xd604d5ea04dac5cbd404115b342504897aece30416074cc904,
                  0xe1b50258ab02f2987e03])
                )
                )
                (.branch 122
                (.branch 40
                (.leaf [
                  0xc901e13402bcce02a49502504d0c03])
                (.branch 37
                (.leaf [
                  0xcebc02b5c902a49502504d0c03eae16dd604])
                (.branch 214
                (.leaf [
                  0xab014d015b3458032d2a16037e0c07c904])
                (.branch 88
                (.leaf [
                  0xcebc02e1b502a495024c7e02162a02042d0c03])
                (.leaf [
                  0xa49502ceab02502d0216345b03c9074c7e04bc4d2a0c04df6dea0404,
                  0xd501e1b502])
                )
                )
                )
                )
                (.branch 40
                (.branch 143
                (.leaf [
                  0x7c014d01e3c90234e102cbb9bcec04])
                (.branch 203
                (.leaf [
                  0xf101a1017c0189e3024d5002e1349d03])
                (.branch 227
                (.leaf [
                  0xb901a10134019d7c68034d185003])
                (.leaf [
                  0x504d1803a4a1f203e1349d03b9f1ceec0495dad4c504bc0c899804,
                  0xc9015c017c6802])
                )
                )
                )
                (.branch 157
                (.branch 218
                (.leaf [
                  0xea01825b02cef202077e0c03a1d6b503])
                (.leaf [
                  0x4d825b03f1e3f20350b9d6032a182d03a1a4c5d404cebcec0c04,
                  0xeab502cbdf027e0702])
                )
                (.branch 212
                (.leaf [
                  0x689802182d2a0388e1ea03c4b911500407042516047c6d825b04,
                  0xecbc02b54c02583402])
                (.branch 236
                (.branch 91
                (.leaf [
                  0xa401880168010701df04d603988f189504])
                (.leaf [
                  0x7e3402885c02584d027c68820395188f98046d04dfd6042516074c04,
                  0xa401c4b502])
                )
                (.branch 152
                (.branch 37
                (.leaf [
                  0x5c01eac90282e102daa4c5037c50d66d04])
                (.leaf [
                  0x507c022a2dda03e134825b04c94c071604df6dd60404ab88ea5804,
                  0xd501a4015cc502])
                )
                (.branch 214
                (.leaf [
                  0x585b02e3c5ab038968f28f0407c97e0c0425163411044dda182a04,
                  0x5c012d01f18202])
                (.branch 218
                (.leaf [
                  0x7e0cf203885c110304eae103ab5825340416c407c9046d7c4c5b04,
                  0xce01a10182b502])
                (.branch 12
                (.leaf [
                  0x5cb5a103341602ea88abe104a495c51804f12558df046d824c5b04,
                  0xd501c401687c02])
                (.branch 223
                (.leaf [
                  0x888202b9ceab032aa1f203c4b54cc904508f182d04345b111604,
                  0xd5017e01a4e302])
                (.branch 91
                (.leaf [
                  0x72a028968b903eac9ab880495a48fc504d5042d1804e3bccef204,
                  0xf101cb01a101])
                (.branch 242
                (.leaf [
                  0x2db9027c6d025cc518034cb5c4035834ab0307251604048882115004,
                  0xe1019501])
                (.branch 24
                (.leaf [
                  0xa17e02c4bcb903586d7c03e18288ab04342511f104b5c9074c04,
                  0x6801e3ce02])
                (.branch 17
                (.leaf [
                  0xe1b502957e02580702a48fa12d047c6d0403bc4dc52a04ab4cc9ea04,
                  0xd5016801])
                (.branch 45
                (.branch 130
                (.leaf [
                  0xc4019501ce89025807025ce3c5bc04])
                (.branch 188
                (.leaf [
                  0xe188027c686d03b5074c0334ab5803])
                (.leaf [
                  0xe10195014d018988027c6d6803ab3458035ccec5e304b507c44c04,
                  0xf101])
                )
                )
                (.branch 76
                (.leaf [
                  0x2a01e3d502885802a1a4023404e103b9688903958f5003cebc5cc504,
                  0xcb01])
                (.branch 197
                (.leaf [
                  0xd501b5017e3402c9881603b968890304eae103507c6d820407255803])
                (.branch 88
                (.leaf [
                  0xc4017e01cb68020416028fa4950382b5e1032a5ca103b9cebc8904,
                  0xe301])
                (.branch 130
                (.leaf [
                  0xc401a4017e012a8902e3cec9035ca18f03042516070495cbb9bc04,
                  0xea01])
                (.branch 185
                (.branch 4
                (.leaf [
                  0xe301b5018f0188014d017ec9022aa15c03])
                (.branch 225
                (.leaf [
                  0xc9014d01d57c02a18f5c0325071603])
                (.leaf [
                  0xb5014d01e3d5027e34026d7c0288eac9038fa15c032a07251604])
                )
                )
                (.branch 201
                (.leaf [
                  0xf101e101d5018901a495027c6d68035c4d2abc043425040350a18f03])
                (.branch 225
                (.leaf [
                  0xf101d50189014d01a495027c680207251603cb5ccebc0450a18f03])
                (.branch 37
                (.leaf [
                  0xea014d0189b502a495e3037c6d6803cbce5cbc04c450a18f04])
                (.branch 92
                (.leaf [
                  0xf101d501c401a49502896802abea027e3402506d7c0307160403])
                (.branch 137
                (.leaf [
                  0xf101a101d57c02ab34026dea02cb95a4034dc4500307160403])
                (.leaf [
                  0xcba495036d687c03ab88ea03f1e3cebc04c4a18f500407041603,
                  0xd501b5017e34024d2a02])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c97 :
    checkPm1HalfCert 244
      0x6140e84704a3012600c922120830454006120190130801210a52109421090 10
      t_Table2Half_c97 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_97`. -/
theorem Table2Half_244_chunk_97 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6140e84704a3012600c922120830454006120190130801210a52109421090 10 c = true :=
  ⟨t_Table2Half_c97, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c97⟩

private def t_Table2Half_c98 : NatCert :=
  (.branch 32
    (.leaf [
      0xb4c90784045c4d3b8504a46c2dcb04a142d4b6041c7c0d9f04,
      0xed01955d02d575160368e59a03])
    (.branch 143
      (.branch 159
        (.leaf [
          0x65014d3b02114702c90758032537164204])
        (.branch 22
          (.leaf [
            0xcb01584d3b03b9aabca7047c73654704])
          (.branch 124
            (.leaf [
              0xc901bc0111014d420207282503a7cbaab904])
            (.branch 37
              (.leaf [
                0x65013b010d01cbc9b4034d4702bcb9a7aa04])
              (.branch 201
                (.leaf [
                  0x65013b0128010dd502bca74d0311b947aa04])
                (.branch 40
                (.leaf [
                  0xed01cb0165013b014d47021c0d8503bcb9a7aa04])
                (.leaf [
                  0x426502cbbcb403853b4d03d5584937041c070d7604b9aa114704,
                  0xed01a701734c02])
                ))))))
      (.branch 152
        (.branch 118
          (.leaf [
            0xb4015d014c4902d4c5a43b0450da2d03])
          (.branch 124
            (.leaf [
              0xc9015c015d0702daa4c5d4042825162d04])
            (.leaf [
              0x580de5034c1c07c904736e5c3b042db4d59f043728251604,
              0xed018550025d4902c5a4d4da04])))
        (.branch 110
          (.branch 117
            (.leaf [
              0xc901c5012611029f0d025dda023707252804])
            (.branch 132
              (.leaf [
                0x3701aa7a021c9f0226f2d4cb044928161104])
              (.branch 159
                (.leaf [
                  0xc501c95802112602da5d897a041637072504])
                (.branch 22
                (.leaf [
                  0xf201b601aa015826025ddaa78904c57ad4cb04])
                (.leaf [
                  0x2611024937d503daaaa789044c1c07c904c57ad4cb045828255d04,
                  0xf201b6b4020ded02])
                ))))
          (.branch 203
            (.branch 124
              (.leaf [
                0xf101a101895d024d42020728162504])
              (.branch 37
                (.leaf [
                  0xa1010d01893b024da3029a65475004])
                (.leaf [
                  0x89655d034d42470385760d84043728d558043b50739a04071c16a304,
                  0xed01a101f14c4903])))
            (.branch 101
              (.branch 22
                (.leaf [
                  0xda01a19f02583b4d0384b9bca704])
                (.branch 132
                (.leaf [
                  0x9f01a3111c034d3b1803376c284904])
                (.branch 159
                (.leaf [
                  0xda01c9017501a311023b4d022537075804])
                (.branch 88
                (.leaf [
                  0xed01a1014c01b4180285111c03daa7bcb904])
                (.leaf [
                  0xdd51803a3118503a16c7503bca7da4d043725284904ed1c077604,
                  0x3b01c94c02b9b402])
                )
                )
                ))
              (.branch 159
                (.branch 88
                (.leaf [
                  0x68011601c595da03ce110c89047a5c474204])
                (.branch 12
                (.leaf [
                  0xda01a39502e5684703372516f1045c3bc57a04])
                (.branch 122
                (.leaf [
                  0x9501c984024d3e5003e5ce26032537160704])
                (.branch 206
                (.leaf [
                  0xa301da68023b950237251607042f3e4d5004])
                (.branch 38
                (.leaf [
                  0x847502685d025042023716c90704f1c53eda04])
                (.branch 66
                (.leaf [
                  0xe5013e3b02840702a311f12f04685dda8904])
                (.branch 218
                (.leaf [
                  0xc901750147013b5c02a32f11032537071604])
                (.leaf [
                  0x95c502e5684703c93716035d250784045c4d3b3e04502fa31104,
                  0xf101897502])
                )
                )
                )
                )
                )
                )
                )
                (.branch 12
                (.branch 124
                (.leaf [
                  0xf101a4da025ca102282516039518b6c504])
                (.leaf [
                  0x85761c037aa147035c3b18c504d55849a304283725160468739ae504,
                  0xed01f14c02b6a495da04])
                )
                (.branch 71
                (.leaf [
                  0x75f2ed0325853703c5a43b18045ddabc8404286cd558041c07761604,
                  0xc9b402f10d0289a32f03])
                (.branch 47
                (.branch 118
                (.leaf [
                  0xf201daaa026c5d02b442ce033bc5a49504])
                (.leaf [
                  0xf26c75ce043bc595a4049a7c0ded04255dd5840428b4164204,
                  0xaa5c02c91c0703e568da03])
                )
                (.branch 93
                (.branch 133
                (.leaf [
                  0xc501f2ed02aaa4024c3ef103b9b4427504])
                (.leaf [
                  0x4c3ef103ed76e50d0411aab903f2263b4d0442c9371604509a7c7304,
                  0xc501b47502a3a402])
                )
                (.branch 117
                (.branch 133
                (.leaf [
                  0xbc01a42d023ef1020728021895c5da04])
                (.branch 38
                (.leaf [
                  0xbc01a40168010d01502d02c93707033ef1c5da04])
                (.branch 218
                (.leaf [
                  0xc901a3013b015c11020d9a7c032825370704])
                (.leaf [
                  0xa42d025c3e02c90737035095a303282511030de57c9a044dc5183b04,
                  0x6801f1bc02])
                )
                )
                )
                (.branch 22
                (.branch 59
                (.leaf [
                  0xa101da6802cebce503b9b684a704])
                (.leaf [
                  0x9a737c6804a495aab904584d3e500489ced42604dac5b6a704,
                  0xf201e50184bc025c7aa103])
                )
                (.branch 59
                (.branch 132
                (.leaf [
                  0xf1016c01e568021ca3110342372803])
                (.branch 55
                (.leaf [
                  0xa1016801cebc02ed0d0211a31c03dab9b6a704])
                (.leaf [
                  0xa1a302e54c0d03c942b4ce041125280376ed1c0704daa7b6b904,
                  0x6801f1bc02d56c02])
                )
                )
                (.branch 132
                (.branch 38
                (.leaf [
                  0xf101aa011c016c370273503e03687a0242a42d03])
                (.leaf [
                  0x3e5c02a4956c0328e59a7304502daa180449f1a311044df2d44204,
                  0x37011c017a6802])
                )
                (.branch 66
                (.branch 124
                (.leaf [
                  0xbc016c013e011801070111f102a7daaa8904])
                (.leaf [
                  0xed9ae503f13e58031c074c03aaa789da048568737604492611a304,
                  0xbc016c0118d502])
                )
                (.branch 163
                (.branch 182
                (.leaf [
                  0xaa2d02e5760d03f2cec9034c37252804])
                (.leaf [
                  0x3ec5020d4c02e568b9da04252837760418b42d035ca7bcce04,
                  0xaa016c01d4c9f203])
                )
                (.branch 218
                (.leaf [
                  0xb49a026c580d035c11ce26044c1c07c90425493728047c73857604,
                  0xed01a1f202])
                (.branch 118
                (.leaf [
                  0x6ca1022611490350182d03d47af2f104a495c5b604ce89aab904,
                  0xb4014c01a7bc02])
                (.branch 229
                (.leaf [
                  0xc907b403b63ea7031c112503897a6cf2044d5cc5d4042d50aa1804,
                  0xf101d5019501])
                (.branch 17
                (.branch 242
                (.leaf [
                  0x95013ec50237075803b42d18039a7c4c0d04])
                (.branch 197
                (.leaf [
                  0xed016801d5b42d03583707c9044c0d9a7c04])
                (.leaf [
                  0x6801d4a102583707c90495a46c034d3ea703d5b4182d044c9a7c0d04,
                  0xed01bc01])
                )
                )
                (.branch 108
                (.leaf [
                  0x503e02b4c9024c251c0704aabca7b90418265c4d049a7c857304,
                  0xed016801f1d402])
                (.branch 124
                (.leaf [
                  0xa15c3e03282507034df2d40318aa2d03c5b695a40489cebca704,
                  0xc901f1b902])
                (.branch 167
                (.leaf [
                  0x7a0126d402580d0273509a8504d5b42d18044c1c07c9044937282504,
                  0xed01])
                (.branch 24
                (.leaf [
                  0xb9013728023ea102bccef2038568739a04255849f1044c1c07c904,
                  0xed01d401])
                (.branch 212
                (.leaf [
                  0x6801bcb40258493e034c1c0d03aa2db9035085739a040737282504,
                  0xed01])
                (.branch 37
                (.leaf [
                  0xd01a4a102cec9b4039a955003687af203bc89aab9043e5cc5b604,
                  0x4d01])
                (.branch 154
                (.leaf [
                  0x1c01b64d02c9075803b9a42d03f17af2033e5cc5a104aa89cebc04,
                  0xd501])
                (.branch 185
                (.leaf [
                  0xd501a1012601857302edc9f2034dc53e5c0437284958040d1c074c04])
                (.branch 201
                (.leaf [
                  0xf101a4a1024dbc02282602d50d0289687a035095aa033e5cb6c504])
                (.branch 62
                (.leaf [
                  0xbc0137017a688503a495aa03d5b4282d04ed1c0d070426cef203])
                (.branch 242
                (.leaf [
                  0xb4015849021c0d02c595b60385735c032daa50034c07372804])
                (.branch 92
                (.leaf [
                  0xed01b401a49502896802f15802502d024937d528044c1c0d0704])
                (.leaf [
                  0x897a680358492603851c0d034db6c5bc04502da1aa044c07372804,
                  0xed01f1ce02a49502d573b403])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c98 :
    checkPm1HalfCert 244
      0x6202004304a201250049a8520823014685120310132844880a16111423080 10
      t_Table2Half_c98 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_98`. -/
theorem Table2Half_244_chunk_98 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6202004304a201250049a8520823014685120310132844880a16111423080 10 c = true :=
  ⟨t_Table2Half_c98, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c98⟩

private def t_Table2Half_c99 : NatCert :=
  (.branch 67
    (.branch 129
      (.leaf [
        0xaf01ab01ed5402bc0c0285d60219160703])
      (.branch 159
        (.leaf [
          0xda01d60a02abc5020c898f033716af0704])
        (.branch 177
          (.leaf [
            0xedea02a48f02895402073702d6190a2804])
          (.branch 40
            (.leaf [
              0xed018501cbc50289f20cbc04a4da188f04])
            (.leaf [
              0xf2bc8903c5cb5403edea6dd60419163703a48fda18047e0c070a04,
              0xaf01ab018501])))))
    (.branch 4
      (.branch 222
        (.leaf [
          0xf101108202afa43b03cbbcdac504898fa32f04])
        (.branch 163
          (.leaf [
            0xc9013baf026c7e02dabcc503101ff00354cbf203])
          (.branch 242
            (.leaf [
              0xaf011c01dac50258ab0285b52f03311f108204])
            (.branch 47
              (.leaf [
                0xda01c9016c7e02541f1c033ba4c50310f0c0ab04])
              (.branch 197
                (.leaf [
                  0x5801f0af02897e028231101f04c91c85b504])
                (.branch 201
                (.leaf [
                  0x3b01f1bc02a46c8f033110821f0454da8903])
                (.branch 31
                (.leaf [
                  0xbc015801b58502dacbc003afa43b036c8f8903])
                (.leaf [
                  0xaf3b02cbbc02315802b5851c038fa46c03c0ab10f00454da8903,
                  0x7e01f18202])
                )
                ))))))
      (.branch 13
        (.branch 195
          (.leaf [
            0xf201dc015dbc029619f0033ba4d603a38f2f8904])
          (.branch 203
            (.leaf [
              0xf0dc023baf025d25028237192804a38f898e04])
            (.leaf [
              0xf0c99603dac5bcb1045d285403d6af3ba404821937b4048e2f8f8904,
              0xa301f27502dc2502])))
        (.branch 40
          (.branch 242
            (.leaf [
              0xdc01a31c029684100318c5da03852f8e3404])
            (.branch 142
              (.leaf [
                0xa401dec902101802dac5bc8404750c57cb04])
              (.branch 218
                (.leaf [
                  0x3b01ed10020c7502a32f3403dec91c8504])
                (.branch 12
                (.leaf [
                  0xf1dc02ed1c02c01002a43b18c5048534a303])
                (.leaf [
                  0x961002edde1cc9043ba4c50385a3342f048f89758404b1c0571804,
                  0xf1dc02cbbc02])
                ))))
          (.branch 132
            (.branch 25
              (.leaf [
                0xc001afa43b03b157cbf204dc2f348e04])
              (.branch 142
                (.leaf [
                  0x57013701d6a402ea0a18039ff2cb6c04])
                (.leaf [
                  0xdf37af2f049f6cf2a4041ff1341604dcf00ad60418c057b104,
                  0xea01cb013b01a31cb503])))
            (.branch 177
              (.branch 25
                (.leaf [
                  0xdc0176013ba4028f2f8903edde547504])
                (.leaf [
                  0xde755403a43bd6032f8f89039682100a041c07edb5042237dfdc04,
                  0xf1015d01c976ea03]))
              (.branch 55
                (.leaf [
                  0x7e0a1ff0048fda5d8904b5a31cd604de9fc0180475570cf204,
                  0xcbbc02ed8e023ba4c503])
                (.branch 222
                (.branch 129
                (.leaf [
                  0xc301bc0119013baf02a32f02f134258e04])
                (.leaf [
                  0x190aea03af3ba40382c3b4038fda895d048e2fa3f1043422109604,
                  0x762502cbc5bc03])
                )
                (.branch 240
                (.branch 117
                (.leaf [
                  0xb501a43b025d2502dfbcdac504a3822f8504])
                (.leaf [
                  0xb576028f6c5d8904b48222d504bccbc5da045834a32f0425161c8504,
                  0xdf01c301a43b02])
                )
                (.branch 34
                (.branch 137
                (.leaf [
                  0xf101ed01c301ab01d60a02a4cbc503761607c904])
                (.branch 163
                (.leaf [
                  0xf201767e02dabc5d033bc51803c3c90ccb04])
                (.leaf [
                  0xc53b022fcbbc03c3168e035d0a7e0c04a4da8f1804ed7607c904,
                  0xab01f2f102d6b502])
                )
                )
                (.branch 10
                (.branch 192
                (.leaf [
                  0xed01b4018f013ba402851602dfbc892f04])
                (.branch 117
                (.leaf [
                  0x9f0125013ba402dfbcdac504b52f8e8504])
                (.leaf [
                  0xa43bf20385b57603da578f8904c3b4d59f04c5dfbccb043416258e04,
                  0xed01ab012f01])
                )
                )
                (.branch 22
                (.branch 129
                (.leaf [
                  0xb501ab0154013b01df31d6030cbc2f03])
                (.leaf [
                  0xead6b50358312f033ba4f203829f6d03c5dfbccb047e0c895d04,
                  0x8f01c0ab0254da02])
                )
                (.branch 117
                (.leaf [
                  0xd63baf03dabc5d03a32f828504100719b504c5a48118048ef1dcdf04,
                  0xc90125019fea02])
                (.branch 142
                (.leaf [
                  0x19821003c97ef20354dac5cb04ead576d6046c0c575d0418b49f8104,
                  0xbc01a4013101])
                (.branch 159
                (.leaf [
                  0x31a302af07c903f1dac5df04dc10b5d6040c8f892f045d25345804,
                  0xab0157013b01])
                (.branch 93
                (.leaf [
                  0x10ed021fdcf10396b4cbc904af3ba403852fb5820476df6dd604,
                  0xf201a301c5c302])
                (.branch 37
                (.leaf [
                  0x18da02a382312f043b6dd603c9b519b4046c0c8f8904c5a481cb04,
                  0xea01bc0154f202])
                (.branch 129
                (.branch 163
                (.leaf [
                  0xdc01c35402bcdf023baf0257c90c03])
                (.branch 214
                (.leaf [
                  0xc301ab01575402f12f340307c90c03])
                (.branch 201
                (.leaf [
                  0xdc01d50154013b01343102bcf1df2f04])
                (.branch 47
                (.leaf [
                  0xed01ab013b01d5c30257540219071c03])
                (.branch 223
                (.leaf [
                  0xd501b501ab013b01573402541c020cc302])
                (.branch 181
                (.leaf [
                  0xd501ab0154013b01f1bc02570c02313402])
                (.branch 28
                (.leaf [
                  0xbc01ab01d5c3023baf02570c02f1dc3403])
                (.branch 52
                (.leaf [
                  0xed01d501bc011901af3b0254c3020c0702])
                (.branch 195
                (.leaf [
                  0xed01dc01ab015701853b02bcf102071902])
                (.branch 7
                (.leaf [
                  0xdc01d501ab015701853b02bcf102315402])
                (.branch 84
                (.leaf [
                  0xdc01d501af01ab01bc0c02853b0219f102])
                (.branch 241
                (.leaf [
                  0xed01d501af01ab013101570c02853b02])
                (.leaf [
                  0xed01dc01d501bc01af013101ab1902853b02570c02])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 163
                (.leaf [
                  0xaf3b02f26c7e0318ea02961f100354c3b403bcdfdac50457c90ccb04,
                  0xdc017601])
                (.branch 201
                (.leaf [
                  0xf1bc02d58202a46c026d3bd6038f2f1889043431101f04c5dadfdc04,
                  0x5401])
                (.branch 214
                (.leaf [
                  0xc35402f12f580307b47e0318c0dac5049682ab34040c8f895704,
                  0xf26c02])
                (.branch 180
                (.leaf [
                  0x89011f1002853b02f1582f03ed1c766d04576c8ff204c5dadcdf04,
                  0xc001a401])
                (.branch 223
                (.leaf [
                  0x8f017e01ab9602541c02b5c0c3033ba41803341f8210046c0cf25704,
                  0xd501])
                (.branch 242
                (.leaf [
                  0xc3af02ab9602766d0218dac50358312f03191c07b504341f108204,
                  0xdc018501])
                (.branch 16
                (.leaf [
                  0xead502cbbc02853b028fdac5a4046d1c760358f12f03890c576c04,
                  0xaf017e01])
                (.branch 47
                (.leaf [
                  0x701a43b02c0d5027e576c03961fab190454c3dac5041ced766d04,
                  0xea01])
                (.branch 218
                (.leaf [
                  0xea01af017e0c0285b5026d3b026cab19580431821f340407ed1c7604])
                (.branch 108
                (.branch 181
                (.leaf [
                  0xf101bc01960154013b0131011f011801])
                (.branch 28
                (.leaf [
                  0xea01c001bc019601afc3023b1802f1dc8203])
                (.branch 130
                (.leaf [
                  0xea01c001bc01af0154013b180207ed7603])
                (.leaf [
                  0xc00196018501f1bc02eadc02afc3023b180254311f0307ed7603])
                )
                )
                )
                (.branch 31
                (.leaf [
                  0xbc01af018501ead558038f890c03cbc0c30307ed76b5043ba4c51804])
                (.branch 118
                (.leaf [
                  0xbc01af01961902c354cb03f1dc3482048f89570c043b18a4c504])
                (.branch 195
                (.leaf [
                  0xed01bc01ab01dca402851c028ff1023b1889035796340307581903])
                (.branch 24
                (.leaf [
                  0xf101af0154016ddc020cbc0285b5023158027e07ed1c04ab96823404])
                (.branch 52
                (.leaf [
                  0xd501bc01af0154cb02ed6dea038f890c033ba4c503191c07b504])
                (.branch 181
                (.branch 197
                (.leaf [
                  0xd50196017e016d015801570131010c01])
                (.leaf [
                  0xd501ab017e01f1bc02543102a48f026d3b5803cb960c5704])
                )
                (.branch 88
                (.branch 197
                (.leaf [
                  0xed01af01968202851c02890c7e03])
                (.leaf [
                  0xdc01c001bc01af018f01858202ed541c03cb96a4037e890c03])
                )
                (.branch 197
                (.leaf [
                  0xd501af01850131016dea0289570c0319968203ed7e071c04])
                (.branch 130
                (.leaf [
                  0xea01c001bc018f0154cb02071ced03af3ba4037e89570c04])
                (.branch 12
                (.leaf [
                  0xf101ed018501d5c002ab1902afa43b03dc6dea0331541c03])
                (.branch 28
                (.leaf [
                  0xdc01d5c002bcf102abea028f890296cb5703af3ba403])
                (.leaf [
                  0xf18f02cbbc02ed7e0703af3ba403ab199603dcea6d0354895703,
                  0x85013101d5c002])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c99 :
    checkPm1HalfCert 244
      0x72400d4600a29103288188040c23640603000219000080892812493413490 10
      t_Table2Half_c99 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_99`. -/
theorem Table2Half_244_chunk_99 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x72400d4600a29103288188040c23640603000219000080892812493413490 10 c = true :=
  ⟨t_Table2Half_c99, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c99⟩

end ForbiddenDifferences
