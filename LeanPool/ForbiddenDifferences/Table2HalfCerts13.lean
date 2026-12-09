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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 13)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c68 : NatCert :=
  (.branch 144
    (.branch 112
      (.leaf [
        0xec015401e5b20248ab020c57023c1b2a3904])
      (.leaf [
        0x110c02b2a068e504ab6175840426a3d9e8045422574904ec3c1b3e04,
        0x6501edc9b5032a394803]))
    (.branch 132
      (.branch 25
        (.leaf [
          0xf2013eec02e8680248b157c004d926d46504])
        (.leaf [
          0xf2b19fc004180a2d3c043eb5a0b20457486c4904d926d46504,
          0xec014237028b68e503a31c11e804]))
      (.branch 192
        (.branch 12
          (.leaf [
            0xd901a00154ed1c0385e8706804581937e504])
          (.branch 60
            (.leaf [
              0xa701a001850158e5027e7002541ced032611d9e804])
            (.branch 232
              (.leaf [
                0xa0019601580154012a3e027e6c2d0a0442b4371904])
              (.branch 25
                (.leaf [
                  0xbc018f018501ed7e025468023e2aa703266570d904])
                (.branch 45
                (.leaf [
                  0xbca702ed1c02a03e028568025837e503261170d904])
                (.branch 112
                (.leaf [
                  0x4201e58f02960402a72abc036c5837031c540a03])
                (.branch 229
                (.leaf [
                  0x7e6c025442023e2aa703d9111c039604b403])
                (.branch 217
                (.leaf [
                  0xa00185017e012a01544202586c0a039604b43704])
                (.branch 55
                (.leaf [
                  0xed01bc018f01656802112602a72a3e030a7e1c03])
                (.branch 10
                (.leaf [
                  0xed01bc018f01a0b40265680285112603a72a3e03])
                (.branch 180
                (.leaf [
                  0xa7018f6c02ed1c02656802583e0285112603])
                (.branch 28
                (.leaf [
                  0xa0016c014201bca702268f02960402656802583e02])
                (.branch 62
                (.leaf [
                  0xed01bc0168016c7e0296040226118503425402])
                (.leaf [
                  0xa0018f01ed7e02654202bc2a02586c0296040285112603a7546803])
                )
                )
                )
                )
                )
                )
                )
                )
                )))))
        (.branch 201
          (.branch 232
            (.leaf [
              0x8b01810175013e01549f02485d6c03392ab11804])
            (.branch 93
              (.leaf [
                0xe501b10175019f8b023e6102a31126030d22d903])
              (.branch 217
                (.leaf [
                  0xe5012a019f8102755402483a6c03391804b104])
                (.branch 57
                (.leaf [
                  0xe501810175019f8b02614f02a3112603da68a75404])
                (.branch 177
                (.leaf [
                  0xa7018f018b010d01112602613e025475220365e56803])
                (.branch 218
                (.leaf [
                  0x8b0175016501a31126030d9f2204046c614f3a04])
                (.branch 4
                (.leaf [
                  0xbc01540111016c6102e56568033e2aa703a3268f03])
                (.leaf [
                  0x3e6102188f024f540265e56803bc482aa704a3113a2604810d226c04,
                  0x75019f8b02])
                )
                )
                )
                ))))
          (.branch 4
            (.branch 217
              (.leaf [
                0x85017e0154012a0158e502ab422e03ece36cf204])
              (.branch 222
                (.leaf [
                  0xbc01d465023ea72a03a311702604e5688fda04])
                (.branch 242
                (.leaf [
                  0xda01ab01b5e502583e02118570a304611c2e4c04])
                (.branch 38
                (.leaf [
                  0xbc01b5016801ab6c025442027e611c4c043e2adaa704])
                (.branch 62
                (.leaf [
                  0xd401e5bc026c7e026854022eab4203a385111c04])
                (.branch 229
                (.leaf [
                  0xab017001a72aec0354d442036c617e03a3111c03])
                (.branch 28
                (.leaf [
                  0xe3018f01706802d4426503586cab03ecbca7da04])
                (.branch 171
                (.leaf [
                  0xb5018f017e016501bc2a0211857003a754da6804])
                (.leaf [
                  0xece302686502b52e4c035442d40358616c03bc2aa7da0411a3857004,
                  0x8f017e01])
                )
                )
                )
                )
                )
                )))
            (.branch 58
              (.branch 12
                (.leaf [
                  0xda0122019f188103e5b5a02e04d9687603])
                (.branch 159
                (.leaf [
                  0xec01e5b5028f7502d96865032ada1b3e04])
                (.branch 218
                (.leaf [
                  0xa0017601f26502b4227503de0d2eb504])
                (.branch 27
                (.leaf [
                  0xde01d401bc0196228103e5a0b52e046876d903])
                (.branch 180
                (.leaf [
                  0xde01a701d4e302e5760d038f68f203653ed903])
                (.branch 217
                (.leaf [
                  0x9601e5a02e03182d02f2e38103c3752aec04])
                (.branch 236
                (.leaf [
                  0x2201d48f02b5a02e037668e50318810d03])
                (.branch 242
                (.leaf [
                  0xc301763e02962d2203180d02e52ea0b504])
                (.branch 229
                (.leaf [
                  0xde01d401c301a73e029681022d180222752a03])
                (.branch 42
                (.leaf [
                  0x96017601e3de02656802a02eb5038fd48103])
                (.branch 129
                (.leaf [
                  0xde01bc01a06802c375022d6502b53ea703])
                (.leaf [
                  0xe3d402c3a002a7bc022d188f03766802653e02de2e0db50496227503])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                ))
              (.branch 159
                (.branch 101
                (.leaf [
                  0xb5011101da8f02ab37022a75020aa302b24f615804])
                (.branch 143
                (.leaf [
                  0xec01b5016101482a021170020a584f034237ab03])
                (.leaf [
                  0x2611ec0c04374239ab04a3e8d970043e1b2ada044f0ab25804,
                  0xb50175610268e5025d485703])
                )
                )
                (.branch 12
                (.branch 28
                (.leaf [
                  0xab017001da1802e5b2a068048137584904])
                (.branch 79
                (.leaf [
                  0xb501aba3028b68e5034818da0322373903])
                (.branch 229
                (.leaf [
                  0x81015401aba30248391803d970612204])
                (.leaf [
                  0xb2a0a3b50481225849048576688b042eab3719046170d9e804,
                  0xed01da014c540239184803])
                )
                )
                )
                (.branch 13
                (.branch 218
                (.leaf [
                  0x8b01750165f2024f6102a31149260437b4a01904])
                (.branch 93
                (.leaf [
                  0xf2018b013e01a3b102967561031126ec0337a0c3b404])
                (.branch 180
                (.leaf [
                  0xe30168014f01a748028f3e02a311490365f2d42604])
                (.branch 236
                (.leaf [
                  0xa3018b016101d448b103688f02544f49033719a003])
                (.branch 242
                (.leaf [
                  0x8b0148013e012d01a3114903c34f61a004963c371904])
                (.leaf [
                  0x2d6502bce3b14804c34f61a004a7755403a349112604963c371904,
                  0xd4018b68023e8f02])
                )
                )
                )
                )
                )
                (.branch 25
                (.branch 242
                (.leaf [
                  0xc301e885024839023eda02d976706104])
                (.branch 218
                (.leaf [
                  0xed018501652602397ede037576617004])
                (.branch 112
                (.leaf [
                  0xa7018f8102ecdee30354d45703bc2a483904])
                (.branch 212
                (.leaf [
                  0xc301bc016801edde02857661033ea72aec04])
                (.branch 57
                (.leaf [
                  0xed016801e38102852602a77554036176d9e804])
                (.branch 117
                (.leaf [
                  0x81013e0185680226e8d96504bc48b1e304])
                (.leaf [
                  0xedde540326e302857661033ea72aec04b157487e046568e8d904,
                  0xc301bc018f8102])
                )
                )
                )
                )
                )
                )
                (.branch 117
                (.branch 46
                (.leaf [
                  0x1801a38502653e02e3bcda5d04b28b68d904])
                (.branch 218
                (.leaf [
                  0xb5018b0165010a013739024fb2a003a311268504])
                (.branch 178
                (.leaf [
                  0xbc01850181370211e302654839032d183c5d04])
                (.leaf [
                  0x378102a0b53e03bcb1483904858b68e504a31126e8040a183c5d04,
                  0xe301d94f022d6502])
                )
                )
                )
                (.branch 93
                (.branch 112
                (.leaf [
                  0x963702f21bec03e5b28b032e42de03])
                (.leaf [
                  0xf2edec1b04a3851126044c2eb5de0437a0c3b40476e8d96104,
                  0xe501b142023eb20296228b03])
                )
                (.branch 232
                (.leaf [
                  0xf2deec034818b103584937ab042d0a5442042a1b3cb40439577e6c04,
                  0x3e01968102c3a08b03])
                (.branch 177
                (.branch 217
                (.leaf [
                  0xe5a002ec1b0254493703963c2d0a04])
                (.branch 229
                (.leaf [
                  0xde01a701960111013e610254221c032d3c1bec04])
                (.branch 28
                (.leaf [
                  0xa701a00126019637028f6802493e0265ec2d3c04])
                (.branch 62
                (.leaf [
                  0x680137012611020a9602edde8b032d225403])
                (.branch 60
                (.leaf [
                  0xb5a7028ba0024926110361ed760354de4c03])
                (.branch 84
                (.leaf [
                  0x8f011101b5a002968b02766102ec651b2604])
                (.branch 236
                (.leaf [
                  0x8f010a01b5a002614c02768b680322493703])
                (.branch 139
                (.leaf [
                  0x610137011101b5a7028f2d020a490265261b03])
                (.branch 97
                (.leaf [
                  0x37012d011101b5a7028f68020a490265261b03])
                (.branch 27
                (.leaf [
                  0xa0011101960a02766802de4cb50349223703])
                (.leaf [
                  0xa701a0018f01ed7602112602960a2d036568024cdeb50349223703])
                )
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
                  0x8be5a003a7487e0311a38570045457de4c04b25826490476ed1cd904,
                  0xb501614f02f2e3d403])
                (.branch 217
                (.branch 55
                (.leaf [
                  0xa01f2ece3037e485703182d2a1b04])
                (.branch 108
                (.leaf [
                  0x960185011801544202e5a02e032ac3b403])
                (.branch 180
                (.leaf [
                  0x8501f2e30258490ae50439485703])
                (.branch 87
                (.leaf [
                  0xc301e58502810a02aba0022d2a1bec04])
                (.branch 10
                (.leaf [
                  0xf2018501c3a002e348ab03392a1bec04])
                (.branch 27
                (.leaf [
                  0x5401e58502964802aba02e0381584903])
                (.branch 72
                (.leaf [
                  0xec01850181f202a0c30258e5022d5402])
                (.branch 129
                (.leaf [
                  0xe58502542d02aba002ec392ac304])
                (.leaf [
                  0xa001960185017e01f2e3ec0354c3025849e503182a2d0342392eab04])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 180
                (.branch 87
                (.leaf [
                  0xed0126010a01a73e026876e5031ca3118504])
                (.branch 229
                (.leaf [
                  0xd4014f01a73e02a31102de6cf20348391c03])
                (.branch 28
                (.leaf [
                  0xe301a7680258496c038fda3e0365d426f204])
                (.branch 38
                (.leaf [
                  0xed010a014cde0268760248396c03daa73e03])
                (.branch 62
                (.leaf [
                  0x6801d44802eddef203a31185034f0a6c03])
                (.branch 108
                (.leaf [
                  0xed014c01daa70265d40211a30285766803])
                (.leaf [
                  0x4c01ed7602a3118503e3f2de03da8f6803580a494f046539d44804,
                  0xa701])
                )
                )
                )
                )
                )
                )
                (.branch 57
                (.branch 229
                (.leaf [
                  0x8101a311022d9602f2a7540370614f03])
                (.leaf [
                  0x11e32603964c8103b5a0b2a304daa76854046176857004580a494f04,
                  0xf2012d018bed02])
                )
                (.branch 73
                (.leaf [
                  0xc3a061038f182d036542d4f20485768b68042eed1cde04da2aec1b04,
                  0x9601e3bc02b5a702])
                (.branch 222
                (.leaf [
                  0xbca74803c3a04f036568e5039622378104a3112670043e1b2ada04,
                  0x7601d48f020a2d02])
                (.branch 218
                (.branch 97
                (.leaf [
                  0xb5018b0137010a01f2654203a3112603])
                (.branch 28
                (.leaf [
                  0xb2a002f242026c58ab370470652603])
                (.leaf [
                  0xf26542037eed7603b2a0a3b5040a4f2e0322376c58041126857004,
                  0xab018b4c02])
                )
                )
                (.branch 28
                (.leaf [
                  0x8f68029681370365703e035826b2e504ab6ce3ec044257d4f204,
                  0xbca702c3a0022d1802])
                (.branch 229
                (.leaf [
                  0x11a302a73e2aec04c34f61700457d44248042d9622031bf27e6c04,
                  0xab015401811802])
                (.branch 242
                (.leaf [
                  0xb5a03e0396222d038b768503a30ab258044c37ab2e04c3704f6104,
                  0x1101481802])
                (.branch 79
                (.branch 27
                (.leaf [
                  0xbc01b5018b680211a302d4ab480337229603])
                (.branch 72
                (.leaf [
                  0xec018b6802b53e02372202a311022d8f02])
                (.branch 236
                (.leaf [
                  0x7e01b5a3028b680242d402372202188f02])
                (.leaf [
                  0xe3bc028f6802a3110296228b0365d402b5a73e034237ab032a182d03,
                  0x7e01])
                )
                )
                )
                (.branch 97
                (.branch 27
                (.leaf [
                  0xb50111018b6802bc48028137020aa302d4575403])
                (.leaf [
                  0xb5a30237810268650257188f03bca72a4804ece31126042d0a544204,
                  0xd4018b01])
                )
                (.branch 27
                (.leaf [
                  0xa540296ab4803b2a08b6804118570a304574c2e035822813704,
                  0xd401bc01b57602])
                (.branch 72
                (.leaf [
                  0x22018f2602c34c8b030a2d5403b53ea0b204813776580411a3857004,
                  0xec016801])
                (.branch 112
                (.leaf [
                  0xb28b0254d4029637ab038f182d03bca72aec04586c5703422e0a8104,
                  0xe301])
                (.branch 129
                (.branch 236
                (.leaf [
                  0x575402b5a38503b2a08b6804])
                (.leaf [
                  0xbc01ab01655702c38b022d2a02852611a304a76854033eb5b2a004,
                  0xed01])
                )
                (.branch 87
                (.leaf [
                  0xc301bc012611022d0a02ab37028b68857604b5a0b2a3043ea72aec04,
                  0xed01])
                (.branch 236
                (.leaf [
                  0xa0017e018f180242d4024cb52e0385768b6804580aa3b20454223703])
                (.branch 55
                (.leaf [
                  0xb5018b680211e3027eed0265d402180a2d033e2aa703a3268fb204,
                  0xbc01])
                (.branch 45
                (.leaf [
                  0xed015801bca702c34c02e3d4ab03a31126038568768b04a0b23eb504])
                (.branch 38
                (.leaf [
                  0x6801ab6c02420a02bc2aa703968b2203b53ea0037eed760354c34c03])
                (.branch 62
                (.branch 10
                (.leaf [
                  0xed01c301bc0168011101d4ab0222858b03])
                (.branch 84
                (.leaf [
                  0xbc011801968b027e6c02a31185032eab02])
                (.branch 139
                (.leaf [
                  0xd401bc011801a311026c7e022e42ab03])
                (.branch 171
                (.leaf [
                  0xed01bc01680122011801c37e02118502])
                (.branch 126
                (.leaf [
                  0xbc0168011801422e02962202a3118503])
                (.branch 133
                (.leaf [
                  0xed01d401c301bc0196016c011801422e02])
                (.leaf [
                  0xc301bc01960168011801eda302d442026c2202112e02])
                )
                )
                )
                )
                )
                )
                (.branch 139
                (.leaf [
                  0xb501650154017e6c0211a302188f02bc2aa703e3abd4032e420a03])
                (.branch 171
                (.branch 167
                (.leaf [
                  0xed01c3018f01650122011185020a1802])
                (.leaf [
                  0xbc0165012201edb502c37e02118502b28f6803182a020a5402])
                )
                (.branch 10
                (.leaf [
                  0xed01a0012201e311028fd4024cc302656802bca72a038576b503])
                (.branch 181
                (.leaf [
                  0xbc0196018f017e0111e3026568022a180258226c035442d403])
                (.branch 84
                (.branch 163
                (.leaf [
                  0x9601760165012e01e3bc027e6c02182a02])
                (.branch 108
                (.leaf [
                  0xbc0196016501b2a002857602182a022e1102])
                (.branch 17
                (.leaf [
                  0xbc01a00196018f0165017e76022a180258b202])
                (.leaf [
                  0x960185017e016501e3bc02b28f022ea0022a1802587602])
                )
                )
                )
                (.branch 104
                (.leaf [
                  0x9601e3bc02eda30242d402182a022e11026c582203c34c7e03])
                (.branch 126
                (.leaf [
                  0xa00196018501e3bc026542028f18022a22022e110258b2a303])
                (.branch 163
                (.leaf [
                  0xe301c3019601760118016c22022e4c02d4654203bca72a03])
                (.branch 34
                (.leaf [
                  0xe301a0011801ed76024cc302a7bc028fb2026542d403112e02])
                (.branch 46
                (.leaf [
                  0xe301c301b201960185760265d4026c5802188f02bca72a03])
                (.leaf [
                  0xc301ed7602b2a002964c028511026542d4036c5802188f02bca72a03,
                  0xe301])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c68 :
    checkPm1HalfCert 244
      0x431284610020910360889804188324061112221909304568064441b023410 10
      t_Table2Half_c68 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_68`. -/
theorem Table2Half_244_chunk_68 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x431284610020910360889804188324061112221909304568064441b023410 10 c = true :=
  ⟨t_Table2Half_c68, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c68⟩

private def t_Table2Half_c69 : NatCert :=
  (.branch 123
    (.leaf [
      0x39aab9039342b403a147bba60413afa08b042f3e6e500496e11f3404,
      0xd0cf02dc5502c38202])
    (.branch 19
      (.leaf [
        0x7b45503ecdec90c0450a12fa604e11f817e044739b94204,
        0xf2016e3e02abcf02dcaa7a9804])
      (.branch 126
        (.branch 110
          (.leaf [
            0xc00196ecd503dc7abb0358ab193704])
          (.branch 55
            (.leaf [
              0xb95002c08bbb037a6618032a3eec4704])
            (.branch 80
              (.leaf [
                0x7a0154012a01a01902c0bbd58b04ab966603])
              (.branch 47
                (.leaf [
                  0xd00154014701d5c06603ab193c4204966d8b03])
                (.leaf [
                  0xd5c01803af7aa6033ed058bb0442b9ab66042a47ec3c04a0826d8b04,
                  0xdc015401961902])))))
        (.branch 180
          (.branch 87
            (.leaf [
              0xbb01644647030ad06d0350dc2f3e04])
            (.leaf [
              0xa64e11f046e50a14704983e2fdc04255d48390449d0586d04,
              0xaa014601f26c7a03bbc0decf04]))
          (.branch 108
            (.branch 70
              (.leaf [
                0x4201c0bb02aa2a18038496b9038273dc5004])
              (.branch 130
                (.leaf [
                  0xbb01540125c002af07c903b9474203182aaa03])
                (.branch 175
                (.leaf [
                  0xdc01c00184019673022a180247bbb90354421f03])
                (.branch 187
                (.leaf [
                  0xa001420196730254e102aa1850032a07842504])
                (.leaf [
                  0x541f42032a18aa03a0a62f0325968403e18bc0c3043e73475004,
                  0xdc7c02c90702d0b902])
                )
                )))
            (.branch 150
              (.branch 166
                (.leaf [
                  0x1801f24202d03e025d5449280407391b2a04])
                (.branch 57
                (.leaf [
                  0xdc01cf01afa00254f20258bb2f0349d0284604])
                (.branch 47
                (.leaf [
                  0xd00147010701c3c0b1035d54280342f2decf04])
                (.branch 62
                (.leaf [
                  0x7a01c3b102072802de54f242045d18c0cf04])
                (.branch 207
                (.leaf [
                  0xdc7a02c354026e50471b044628a0af04])
                (.leaf [
                  0xc05d4903c3a0af03f2de42540447bb7a032a6e181b045807462804,
                  0xdc01b101d05002])
                )
                )
                )
                ))
              (.branch 66
                (.branch 70
                (.leaf [
                  0xec01bb01aa01842a028273dc0318c0d503])
                (.branch 213
                (.leaf [
                  0xaa01a601072a02e16ddc033e2faf03])
                (.leaf [
                  0x7caf02ece1c3c00484075d2a0464dc73550449bb3e2f04a0828b6d04,
                  0xd001a65802aa9f1803])
                )
                )
                (.branch 213
                (.branch 166
                (.leaf [
                  0xb9013e01e16d8103aa54570307932a0c04])
                (.branch 170
                (.leaf [
                  0x6d013e2f6e03c919070a0434e11f4604])
                (.branch 225
                (.leaf [
                  0xb96e02c90702a1987a4704503e2f0c04])
                (.branch 47
                (.leaf [
                  0xab01930147015754021907c903816d0a1f04])
                (.leaf [
                  0xdc50b903573402af4607c9042a3e6e0c0447a17a9804816d0a1f04,
                  0x935402ab1902])
                )
                )
                )
                )
                (.branch 88
                (.branch 27
                (.leaf [
                  0x73014801afa002aa549f03dc64821f04])
                (.leaf [
                  0x930cecc304afa1a06e04541f2d9f04477a98aa04e13c392a04,
                  0xf201b901c0184803827364dc04])
                )
                (.branch 31
                (.branch 27
                (.leaf [
                  0xaa017301d08b025d4902afa0377c04])
                (.branch 175
                (.leaf [
                  0xf2017301490118c002ecb947035d840c6604])
                (.branch 12
                (.leaf [
                  0xc001a10173017a1802d0374903a08b477c04])
                (.branch 71
                (.leaf [
                  0xd001f2c0022f1802c9c3370384075d6604])
                (.branch 102
                (.leaf [
                  0xd001c301a1017c8b02733e50032f37a003])
                (.leaf [
                  0x84b9025d49c003736e7c0318aa987a04a037c3c90450a13e2f04,
                  0x701f2ec02d08b02])
                )
                )
                )
                )
                )
                (.branch 225
                (.branch 152
                (.leaf [
                  0x9f2d02c93749036e50737c04075d252804])
                (.branch 161
                (.leaf [
                  0x1801d0b9027c7302c9070c66042528493704])
                (.branch 12
                (.leaf [
                  0xd001a60118019f73027c47bb7a042537284904])
                (.branch 73
                (.leaf [
                  0xf201a67302840702b9aa7a03182d6e5004])
                (.branch 122
                (.leaf [
                  0x9f0184013e0137c907036e502d0325287303])
                (.leaf [
                  0xc9a6bb03b9aa9f03d02837033e6e47730425078466042f50182d04,
                  0x7c015d01f27502])
                )
                )
                )
                )
                )
                (.branch 93
                (.branch 80
                (.leaf [
                  0xbb01b101f27598039f8bde03c937a0c304])
                (.branch 109
                (.leaf [
                  0xf2ec02afa6c903aab947033e2f1b9804])
                (.branch 47
                (.leaf [
                  0xd0014701f2c902c3b102aa7502de8b7c9f04])
                (.leaf [
                  0xd0bb8bde04736482dc041b7598b904af37a6c3047ca06e4704,
                  0xc901aa013eec02b19ff203])
                )
                )
                )
                (.branch 124
                (.branch 27
                (.leaf [
                  0xd001aa016401a6ab025428025748253404])
                (.branch 42
                (.leaf [
                  0xc9016401d0b902aba634035498576604])
                (.branch 102
                (.leaf [
                  0xd001a60139c302a12f3e032d283c03])
                (.branch 12
                (.leaf [
                  0xd001ab0164011801a1a6025428024839253404])
                (.branch 57
                (.leaf [
                  0xd001c901640175f202a62fa10354282d03])
                (.branch 60
                (.leaf [
                  0xf201d001a6014801aa5402642f027557a19804])
                (.branch 87
                (.leaf [
                  0xc36402d03e02aba6022dec2f03072802])
                (.branch 152
                (.leaf [
                  0x64012d01ecc9c3034834ab0307282503])
                (.branch 45
                (.leaf [
                  0xa6010701f27502d03e0264c30248ab3403])
                (.leaf [
                  0x6401d03e0207c902aab9025428c303182f02f2a175ec04482534ab04,
                  0xa601])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 195
                (.leaf [
                  0xab347355047a98b9aa04d049190a046e503e2f044866571804,
                  0xdc01f28102472da10307decf03])
                (.branch 102
                (.branch 130
                (.leaf [
                  0xbb013901af55460393a1023c2d2a4704])
                (.leaf [
                  0xd0bb8b6d04a655730a04afa04637043950473e042d9f192804,
                  0xdc013c01939081032fa12a03])
                )
                (.branch 47
                (.branch 207
                (.leaf [
                  0x9301250155540247aa3903190a283c04])
                (.branch 222
                (.leaf [
                  0xaa8102554702b1254803190a283c04])
                (.branch 192
                (.leaf [
                  0xd001aa0155013c47028493540328190a0704])
                (.leaf [
                  0xd06d8b0325ab5503aa755457043c190a2804b190819f043907849304,
                  0xf2c902484702])
                )
                )
                )
                (.branch 57
                (.branch 10
                (.leaf [
                  0xcfbb02a1f27503a0468b9f04])
                (.leaf [
                  0xcf49bb0390817364040cf2750319a0d08b044655a6c904826d289f04,
                  0xdc01afa102542d02])
                )
                (.branch 201
                (.leaf [
                  0xdc64253404476e3e500418b1482a04288b826d04b97a98aa04,
                  0xd001a10154750290819f03])
                (.branch 109
                (.leaf [
                  0xf254930347b94803573425550419182d3c04aaa17a98040cec2a1b04,
                  0x3e01aba60207af02])
                (.branch 71
                (.branch 222
                (.leaf [
                  0xaf01810a023425b1031982372804])
                (.branch 177
                (.leaf [
                  0xdc01d001847554030737028219280a04])
                (.leaf [
                  0x9f9018039384755404572534030c070a0381f2c0cf048219283704,
                  0xdc01ab01d0af02])
                )
                )
                (.branch 159
                (.branch 12
                (.leaf [
                  0xd001480164af02dcbba67a04ab37253404])
                (.branch 52
                (.leaf [
                  0x8401ec5002987a020a07af036e3e2a1b04])
                (.leaf [
                  0xab3702dc640a0384931b7504af6e3e5004482a072504bba67a9804,
                  0xec01d0015701])
                )
                )
                (.branch 152
                (.branch 37
                (.leaf [
                  0xec016e5002decf8b030a198203])
                (.leaf [
                  0x72a025546648b046e2d50034948c0cf04730a1928043c3734ab04,
                  0xb1018201ecde02])
                )
                (.branch 171
                (.leaf [
                  0x70c9303af46d08b0418577a032aa13e039081640a042d1b506e04,
                  0xdcbb02f25402])
                (.branch 42
                (.leaf [
                  0xbb7ab903543755030a6419900457c0344904a046afd0047382dca604,
                  0x81015001de8b02])
                (.branch 52
                (.leaf [
                  0x542802f2eca17a0407de8403190a1890043e6ea0af042d500c1b04,
                  0x8b01b9aa8103])
                (.branch 80
                (.leaf [
                  0x908b025725b1030a0719037554849304f2dec0cf044637284904,
                  0xa0018101bb7a02])
                (.branch 10
                (.leaf [
                  0x372502f2ecdecf04aa7ab90346a08b03c0b148570493751ba104,
                  0xbb0184016e3e02])
                (.branch 87
                (.leaf [
                  0xdcbb8b03ec3c2d039384071b048173648204af46d03e04a037281904,
                  0xa6019001])
                (.branch 129
                (.leaf [
                  0xa61902482507036e0c2d038bdcbbde04d0a0af4604751b7aa104,
                  0x5401ec3e02])
                (.branch 27
                (.leaf [
                  0xaa5402af642503b1cf90037355dca60482a0d08b044928374604,
                  0x4801debb02])
                (.branch 139
                (.leaf [
                  0xa6b1023e7302495402aa18480337072503ec7aa175043c2db90c04,
                  0xf2018401])
                (.branch 166
                (.leaf [
                  0x84016401d03e0248b90218aa90032807250349755493042d3cec0c04,
                  0xf201])
                (.branch 37
                (.leaf [
                  0x54011901b90c6e03a17aaa03decf9018043ea082d00493f2ec7504,
                  0xbb01])
                (.branch 144
                (.leaf [
                  0xec01dc5502d0bb023c07025449280348a17a030c847503afa06e3e04])
                (.branch 62
                (.leaf [
                  0xcf017a0164019384022db9aa033728190704c0b118480454f2de7504])
                (.leaf [
                  0xb93c2d6e0418b1c0cf0448aaa17a04a019372804de0c937504,
                  0xf2ec02845402d0bb4903dc7364820407af554604])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c69 :
    checkPm1HalfCert 244
      0x41002502182090a128c43814908165c28705021b103c45290a5208b081480 10
      t_Table2Half_c69 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_69`. -/
theorem Table2Half_244_chunk_69 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x41002502182090a128c43814908165c28705021b103c45290a5208b081480 10 c = true :=
  ⟨t_Table2Half_c69, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c69⟩

end ForbiddenDifferences
