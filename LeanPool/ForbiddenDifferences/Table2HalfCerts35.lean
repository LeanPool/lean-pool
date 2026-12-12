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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 35)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c165 : NatCert :=
  (.branch 123
    (.branch 199
      (.leaf [0xf401e30196cb02421693033e5cb63904])
      (.branch 196
        (.leaf [
          0xe3019301b8ee029682025c39cb03422e4003])
        (.branch 238
          (.leaf [
            0x9301d62e02829602476591032b0d423904])
          (.branch 71
            (.leaf [
              0x4001d6cb02948202169396032ee82b0d04])
            (.leaf [
              0xb9b8d603e8d9cbb60496554003506e8291042b0d2ee50439655c3e04,
              0xe301a001f4940293421603])))))
    (.branch 93
      (.branch 196
        (.leaf [
          0xec017001b8ee02422e029f968203cbf21b7504])
        (.branch 199
          (.leaf [
            0x9f014201f4ec0273703e0337169603cbf21b7504])
          (.branch 238
            (.leaf [
              0xd6017047029f2e0d03f2751b42049682917304])
            (.branch 71
              (.leaf [
                0xd601c501372e02f275cb03160de8039f94829604])
              (.branch 115
                (.leaf [
                  0xf4f202e8d9c503a0370242160d03b91beccb04])
                (.branch 130
                (.leaf [
                  0xf201b901d9c5022ee8d603160d4203751beccb04])
                (.branch 203
                (.leaf [
                  0xb801371602945064030d422e03a0706e9104])
                (.leaf [
                  0x37f40270e8d903ec75b99604421b0d1604a0e5d62e04503e949104,
                  0xc5016401f29f02b86e02])
                )
                ))))))
      (.branch 162
        (.leaf [
          0xeed95c3e045564739604e8d6c7c40428ea190a0450476e6504,
          0xb846023c2d02e50d02f275660c04918237f404])
        (.branch 108
          (.branch 145
            (.leaf [
              0xb98402182a02d4544203e8d91c03e5eebcda04])
            (.branch 71
              (.leaf [
                0xee01ea1802d6bc02968294035484da032ee81c3104])
              (.branch 148
                (.leaf [
                  0xb901a001540118012e4202d465e8d6042abc84da04])
                (.branch 214
                (.leaf [
                  0xee019601420154460218da02708284032a5c3e03])
                (.branch 238
                (.leaf [
                  0xc40196015401ea18022e42022a84028270657304])
                (.branch 232
                (.leaf [
                  0xf401a00142012a1802544602b996840373503e8204])
                (.leaf [
                  0x708202d45c544204d91cb831042ee5c7a0042a84bcda04503e736504,
                  0xc401ea180246f40296b902])
                )
                )
                ))))
          (.branch 66
            (.branch 148
              (.leaf [
                0xf801ec01a0017e0158012a1802e8d6cb0384e3bcda04])
              (.branch 238
                (.leaf [
                  0x2a01d6c4027e7002f89f1803584f84039682917304])
                (.leaf [
                  0x829684037e73645504e5cbdabc0470a0913e041cb8314f04,
                  0xe8e302f45846032aec0218f89f03d9c7d6c404])))
            (.branch 79
              (.branch 27
                (.leaf [
                  0xee01c4e5029fd4029691370348c5bc03])
                (.branch 203
                (.leaf [
                  0x7e01f8e3023c37022a160d03c491656e04])
                (.leaf [
                  0xc46ee50348f8e3d4042d1696033eb6c565040c3cbcb9045c182a3904,
                  0xeeda029137027e0d9f03f2ce75ec04])
                ))
              (.branch 10
                (.branch 27
                (.leaf [
                  0xf4019f0170015748d403a0374603e8d9c5bc04])
                (.branch 57
                (.leaf [
                  0xf4da02ce7502a09f4603e8d9700366f2e303])
                (.leaf [
                  0xf8e3f29f04ec2a937504d4ce5748046e5c3e4704b6dac5bc04,
                  0x5001f4cb028466b903a016463704d965e87004])
                )
                )
                (.branch 101
                (.branch 159
                (.leaf [
                  0xda0137f4ee03932a16038475583104])
                (.branch 129
                (.leaf [
                  0x5401f4bc02a0190294ee314604752a161c04])
                (.branch 49
                (.leaf [
                  0xf401ea01e3017e012a0196f80219161803b9cbbcda04])
                (.branch 132
                (.leaf [
                  0xcb011cf402ea189019045546ee940416a0283704])
                (.branch 144
                (.leaf [
                  0xf801cb0194012a0128f4027540542b0416a055ee04])
                (.branch 22
                (.leaf [
                  0x7e015401f8e302f49402402e0258ea02b9cbbcda04])
                (.branch 64
                (.leaf [
                  0x7e01f8e302f494022a1802ea582803b9cbbcda04])
                (.branch 40
                (.leaf [
                  0x5501f81802bce3da0394931c0d04cbb9759604])
                (.branch 28
                (.leaf [
                  0xa001e3bc02f818ea035855463704cb96b9da04])
                (.branch 55
                (.leaf [
                  0xf8e302949302dab9cbbc042b7e7503180d2a03])
                (.branch 218
                (.leaf [
                  0x937e7503a02e190358465503ea942b0d04])
                (.leaf [
                  0x182a02b996f8032ef41903eea046550454cb937504ea942b0d04,
                  0x7e015801e3bc02])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 159
                (.branch 71
                (.leaf [
                  0xd6015701e8c5da030c93840337ee16037566583104])
                (.branch 110
                (.leaf [
                  0xec013701d6640293481603e8d9dac5048475583104])
                (.branch 197
                (.leaf [
                  0xb8017001f4e502570c026450d6031b75160337315803])
                (.leaf [
                  0xe8c7d6c40457485cce04932a391604503edaee045875843104,
                  0xb801640170d902f4e53703ec1b0c6604])
                )
                )
                )
                (.branch 49
                (.branch 27
                (.leaf [
                  0xf401d45702eae50296817303c5c7bcc404])
                (.branch 203
                (.leaf [
                  0xc7017e01f8e3022a160273ea1903c4506e4704])
                (.branch 110
                (.leaf [
                  0xea01e3011619027ef20296daec03c5b6d48104])
                (.branch 218
                (.leaf [
                  0xce01c41602eac719037e0cf2035c477303])
                (.branch 71
                (.leaf [
                  0xea01bc0196161903f27e570c04c5f8811804])
                (.branch 236
                (.leaf [
                  0xf801e5c7c40357d45c03817e730319161803])
                (.leaf [
                  0xc5e381f804eae5197304b9c7bcc404b65c2a1804d4ce570c04,
                  0xf401503e027ef20296162d03])
                )
                )
                )
                )
                )
                )
                (.branch 27
                (.branch 64
                (.leaf [
                  0xd401ea5802829402bcc59003d6c428f404])
                (.branch 199
                (.leaf [
                  0xf4017001d457480390817396045446283704])
                (.branch 40
                (.leaf [
                  0xb801900170015748d4039464559604bcc5e8d904])
                (.leaf [
                  0x90ea580348c5d403c4bcd9e8047082919404a0554637048164732e04,
                  0x9601eeb802f4e5d60357542b03])
                )
                )
                )
                (.branch 238
                (.branch 132
                (.leaf [
                  0xf201d6013c2d02485702c491734704189019ea04])
                (.branch 13
                (.leaf [
                  0x2d01d69102f84802f27554033c47ce038273199604])
                (.branch 150
                (.leaf [
                  0xc4017e01580154f2022ed60270470218ea022a392b03])
                (.branch 43
                (.leaf [
                  0xd60193015801f81802ce473c0366f20c038273919004])
                (.branch 115
                (.leaf [
                  0xf801ce015801542d029348023c392a18040cf2665704])
                (.branch 242
                (.leaf [
                  0x82015801d6c40248391803709147033c2d2e1904])
                (.branch 24
                (.leaf [
                  0xce01c4018201580154012ed602704791030c7e937504])
                (.branch 46
                (.leaf [
                  0xf801ce01c40182017e01540158ea027047022a0c937504])
                (.leaf [
                  0x58810282709103487e93032dea1990043c392a470466570c7504,
                  0xf801ce015401c4d602])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 71
                (.branch 129
                (.leaf [
                  0x94015401e8d6bc0375570c660419161c03])
                (.branch 13
                (.leaf [
                  0xd601f89602bcc5da038237281904f27554cb04])
                (.branch 117
                (.leaf [
                  0x1801948202d628ea03dac5bce8042e37199004])
                (.branch 132
                (.leaf [
                  0xd6019401f290021857cb0316e81c03372819ea04])
                (.leaf [
                  0x94829603ead628032e401c2b04bc0ccb930418da6657045837199004,
                  0xf801e816027ef20254c502])
                )
                )
                )
                )
                (.branch 129
                (.branch 110
                (.leaf [
                  0x9401ec7502484602e8d6d90319161c03])
                (.leaf [
                  0x756657540419e5c7a004d6e8cebc04503e949104392a161c04,
                  0xb801f4c4022d0cec03484602705cd903])
                )
                (.branch 188
                (.leaf [
                  0x2d28ea033e9482730454374655041c0d2b160491192e4004,
                  0xa07002966402b85802f8185003d47e577504])
                (.branch 46
                (.branch 62
                (.leaf [
                  0xea017e015401161802ceb99603f2d4937504])
                (.branch 117
                (.leaf [
                  0xea01e3014601d9da026ec402185cc50382509403])
                (.branch 197
                (.leaf [
                  0x9601f27e0258ea02164602708294036e50b90c04])
                (.branch 203
                (.leaf [
                  0xc401f8e3027e700258ea024694022a1602826e5003])
                (.leaf [
                  0x16460282709403f8dab950049354b6d4042a186e5c0496ceec0c04,
                  0xe301d9c402ea58027ef202])
                )
                )
                )
                )
                (.branch 62
                (.branch 43
                (.leaf [
                  0xf4016401186602d493f203b9ced60337969003])
                (.leaf [
                  0xc7b8e8d60484667554044857b99604e528ea19047e931c0d04,
                  0xf4016401371602d4cef2032d189003])
                )
                (.branch 150
                (.leaf [
                  0x5846b8031c0df403c5b6d45404a0eae528045c182a3904c7c4d9e804,
                  0xd601f2e3026e50027e2b7003])
                (.branch 13
                (.leaf [
                  0xa037465504b6cb755404829119280448d4c55c042ddab95004,
                  0xf8013c01d66402b8736e03f2e3ecce04])
                (.branch 110
                (.leaf [
                  0x48401c2b041664554604d4cbd9e80437ea199004b67e759304,
                  0xd6019401f2ec0258280284dac5e304])
                (.branch 43
                (.branch 144
                (.leaf [
                  0xf401ce015501f86602a0d602b6cb5c03503c0cec04])
                (.branch 80
                (.leaf [
                  0xf401ce01b69302a046370366e3f203cb5cd4c504])
                (.leaf [
                  0x58f402557364033cec0cce044637a0910418f8da6604b6c5d4cb04,
                  0x8201d6b902f293025ce302])
                )
                )
                (.branch 203
                (.branch 145
                (.leaf [
                  0x58013c017e6455032a1c1603f8e3846604])
                (.leaf [
                  0x5890460382c7b89404f8e36684042a161c03a0283719045055736404,
                  0xc4017e01ea3c02407002])
                )
                (.branch 218
                (.branch 145
                (.leaf [
                  0xce016401585502391c16037ef20c7504])
                (.branch 115
                (.leaf [
                  0xce01c75802391c02f20c9303a046371604])
                (.branch 160
                (.leaf [
                  0xce01b8580264940239931c037ef20c7504])
                (.leaf [
                  0x58ea02395c024055021cb894030c7e9375044628371604d619c76404,
                  0xc401f2ce02827002])
                )
                )
                )
                (.branch 64
                (.leaf [
                  0xf866b90394825003d6c4f4280490e3d4f20418395cc5042d3c0cec04,
                  0xce01b67e02ea5802162a02])
                (.branch 234
                (.branch 72
                (.leaf [
                  0xf401d9010c0182700255c402b654758404])
                (.branch 117
                (.leaf [
                  0xe301d901820146f40239c55c035550c403])
                (.branch 132
                (.leaf [
                  0xf401d901500157d45c03465502161cc403])
                (.leaf [
                  0x82f40270d9027e5546035466c50350b90c031639931c04b65cd45704,
                  0xc4012a01e3ce02])
                )
                )
                )
                (.branch 92
                (.leaf [
                  0xf4e5c4d6047e55460350c782031693751c042dec0cb9042819375804,
                  0xb8013c01f29002846602])
                (.branch 117
                (.branch 196
                (.leaf [
                  0xe301b80139019082024846023c2d191804])
                (.leaf [
                  0x3c2d02e8e3e503483918c50464945546045091d6c7048237281904,
                  0xf401a0019001d9b802])
                )
                (.branch 196
                (.leaf [
                  0xecce3c03b8584603f866e348042d181990042a39938404d457f20c04,
                  0x820154017e7002])
                (.branch 25
                (.leaf [
                  0xe8d9700354665703b8944655042ab6938404e3f2ec0c043948d4c504,
                  0xce017e01f850b903])
                (.branch 57
                (.leaf [
                  0xa07002545502660cf2e304f458284604b8e8c7d6049473918204,
                  0xe5016401d9ce022d9002])
                (.branch 80
                (.leaf [
                  0x2a8402907ef203e8d9b81c0457d4cee3044637281604c5b6935404,
                  0x6601f4e50270a002])
                (.branch 126
                (.leaf [
                  0x9491f403ce3cb903162a1803ece366c504a08237e504d9d6b8c704,
                  0xf801e80158015401])
                (.branch 197
                (.leaf [
                  0xf458e503b81cd603575516033c2d0cb90464827394049146372804,
                  0xf201a07002])
                (.branch 185
                (.leaf [
                  0x82640255540258f42803e8e3d4032a931c037391709404a037461604,
                  0xf201d9011801])
                (.branch 22
                (.leaf [
                  0x3cec0273d602f884660354b6d403c7e55803b894918204f2e30cce04,
                  0xf401d9019001])
                (.branch 40
                (.leaf [
                  0x847002c7556403f86648180494d9b81c04f2ec0c930457cee3d404,
                  0x9001e8b602])
                (.branch 144
                (.leaf [
                  0xa070025755022a4802f4e5940366548403d6d9b8c704ec3c0cce04,
                  0xf801e8b602])
                (.branch 148
                (.leaf [
                  0xa001583702e8d6d4038454b603485766033c2d2a1804f2e3ce0c04,
                  0xf801ec01])
                (.branch 102
                (.leaf [
                  0xc7017001554602d4b6930373e5023c2d2a03b8d9e8d60437a0829104,
                  0xf401ce01])
                (.branch 206
                (.leaf [
                  0xc701b60170017364021c5493032d182a03b85846550437a0829104,
                  0xf801f401])
                (.branch 147
                (.leaf [
                  0xe801a001640157e3023c2d18037382e5035855463704d9d6b8c704,
                  0xf801f401])
                (.branch 184
                (.leaf [
                  0x70016401f4f2023c1802548402a0e537035748d4e3042dec2a0c04,
                  0xf801])
                (.branch 212
                (.leaf [
                  0xec01e5c7028470021cf40264730255465803183c2d2a0437a0918204])
                (.leaf [
                  0x5718b6036473820348f8e30391a0c7d60454554637042dec0c2a04,
                  0xf2013c01847002f4e558031cd9e803])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c165 :
    checkPm1HalfCert 250
      0x1145528065048b013400005805b00164829507031b181c552826d001b403400 11
      t_Table2Half_c165 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_165`. -/
theorem Table2Half_250_chunk_165 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1145528065048b013400005805b00164829507031b181c552826d001b403400 11 c = true :=
  ⟨t_Table2Half_c165, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c165⟩

private def t_Table2Half_c166 : NatCert :=
  (.branch 162
    (.leaf [
      0x5cb50255eedc033c2d960c04660d5b3d04d9a67a65044746cd6404,
      0xeb01a901750120f202])
    (.branch 31
      (.leaf [
        0x9485b5036c0ccb035b4c2b8404f87b665d04cec5d45c04f2ec1b7a04,
        0xa101b41802eee3da03654702])
      (.branch 177
        (.leaf [
          0xebdccd64042d1bec65045475842204a1477a5c041046554304,
          0xee0196015d3c0220f802d9b50d4c04])
        (.branch 16
          (.branch 122
            (.leaf [
              0xf80164014c6d02ce0cb4032b9f7e3d04])
            (.branch 212
              (.leaf [
                0xecb4029485a6036c6d64032b4c3d2004])
              (.leaf [
                0x7e0c575d044c3d2b9f04ce65472004cbc5d95c04f2757b6c04,
                0x6d01f8b402a1a602e3daec03948564ee04])))
          (.branch 180
            (.branch 122
              (.leaf [
                0xf001e1016d0164014c0146012b010d01])
              (.branch 92
                (.leaf [
                  0xeb01f27b02da2002e1f0022b0d6c034c466d03])
                (.branch 72
                (.leaf [
                  0xf201ee850279d9024c20026d0d9403ebdccd6404])
                (.leaf [
                  0x94850d03dae3ee0379654720042b6c5d5704c5d4dcd9046dcd466404,
                  0x4c01f27b02eba102e139f003])
                )))
            (.branch 72
              (.branch 13
                (.leaf [
                  0xee017554023c2d028879eb0320f2ec03dccd645504])
                (.branch 85
                (.leaf [
                  0x3c01ebd902f2900297a90284756d032dec1b0c04])
                (.leaf [
                  0x3c2d9f03201b0cec04756d5b4c04a9859422049788796404,
                  0xd901845402cdee02f2908103b5a6ebdc04])
                ))
              (.branch 13
                (.branch 122
                (.leaf [
                  0xf801ce0164015446023c2d0255f0e19604])
                (.branch 206
                (.leaf [
                  0xee01a1018801f8f0e103da2d54037946645504])
                (.branch 212
                (.leaf [
                  0xf001880120013c2dec0346cde1039679645504])
                (.branch 236
                (.leaf [
                  0x8801f8f00246cd02545d5c03dc79645504])
                (.branch 100
                (.leaf [
                  0xa101f8e3c503cb5475f2043c2d5dda04])
                (.leaf [
                  0x4720657904cb5475f2047b3c2d5d048855e19604eecdc55c04,
                  0xa1014601f8e3da03f0dceb03])
                )
                )
                )
                )
                )
                (.branch 100
                (.branch 117
                (.leaf [
                  0xa6013901e39f02d9dac5035d2d3c1804])
                (.leaf [
                  0x3c2d189f04222b545704ce0cec1b04cb7ac5d404932a845d04,
                  0xf2a102daf8e3034ca6d9034239ab03])
                )
                (.branch 87
                (.branch 70
                (.leaf [
                  0x3c01dcd902f82002ab88022d2aec1b04938184c504])
                (.leaf [
                  0xeeebdccd042d2a1bec0485a6979404938184c50447a9887904,
                  0xab01d9b502f820023c3102906d5b9f04])
                )
                (.branch 93
                (.leaf [
                  0xcbf2751b0447a988cd044c9f6d960422eedcd9043d2ea69704,
                  0xe101421602eb79f0039485b503ecc52003])
                (.branch 117
                (.leaf [
                  0x47cd88039f2d183c04d9dcc55c04f079552e0446a997a604,
                  0xeeeb02e13902206502b5859403da9081e304])
                (.branch 159
                (.branch 101
                (.leaf [
                  0xda01b501ab0116ee0293842a03cd4331e104])
                (.branch 122
                (.leaf [
                  0xce01b5011601a9ab024331e103932a0c8404])
                (.leaf [
                  0xebb5a6030c66ec03d9a9477904e1cd31430493392a1b04dc5ccec504,
                  0xee01ab840242160220da02])
                )
                )
                (.branch 122
                (.branch 225
                (.leaf [
                  0xce0184014c0140013d012d012b0116010c01])
                (.branch 132
                (.leaf [
                  0xa901f09002b555023c2d0216463d03])
                (.branch 61
                (.leaf [
                  0xf801ce01a9ab022d2a0c0355312203])
                (.branch 150
                (.leaf [
                  0xb501a90154012a017e5b4603312e2b03])
                (.branch 85
                (.leaf [
                  0xf801ce01a90193012b016d90023c2d2a0c04])
                (.branch 43
                (.leaf [
                  0xf801a9019301434602ce3c0c03906df003])
                (.branch 70
                (.leaf [
                  0xf8019301ceab022ef081032d2a0c3c04])
                (.leaf [
                  0xf88102b54302a9ab020c7e93033c2d2a22046d905b4c0440312ef004,
                  0xce0154011601])
                )
                )
                )
                )
                )
                )
                )
                (.branch 225
                (.leaf [
                  0x4085ee03182d1603dac5667b04a147a65c044c3d2b2004d4ce654204,
                  0xeb019401847902f2cb6c0c04])
                (.branch 132
                (.branch 166
                (.leaf [
                  0xeecb021816029042f2d4043cec6c2d04])
                (.branch 101
                (.leaf [
                  0xcd0194016ccb023db50218f0900316ee554604])
                (.leaf [
                  0x20f2ec0318f09003d4cb5cd9043c2d42470497b5463d0455dceecd04,
                  0xeb016c01a99402168802])
                )
                )
                (.branch 240
                (.branch 27
                (.leaf [
                  0xd4c502a98802b54c2b5b042294854604])
                (.branch 71
                (.leaf [
                  0xb5011601da7b022294852b04cbc5936c04])
                (.branch 108
                (.leaf [
                  0xd40120da025b464c03a9886503b594855c04])
                (.leaf [
                  0x20da02a98865034c2b165b047b3c2dec044685942204ced4c55c04,
                  0xe301cb01b501a19302])
                )
                )
                )
                (.branch 108
                (.branch 166
                (.leaf [
                  0x4201967902ee31022a180254d4da03])
                (.leaf [
                  0xd44254032a18da03cdeedceb04204c3d2e0485a9974604d965475c04,
                  0xb55b0231940296887903])
                )
                (.branch 92
                (.branch 150
                (.leaf [
                  0xeb01a901f27e022e2b20037b463103])
                (.branch 46
                (.leaf [
                  0xecda02169302a94622037ef20c7b04])
                (.branch 61
                (.leaf [
                  0xf201da01aba902553122032d0cec7b04])
                (.leaf [
                  0xda3c2d03a997ab03937e90810420f20cec041655464c044331227b04,
                  0xeb016d016601402b02])
                )
                )
                )
                (.branch 147
                (.branch 166
                (.leaf [
                  0xee016d012b01ce3c02f866e3032dda187b04])
                (.leaf [
                  0xabe3ce03a9974603da18667b042d3c47650455eecddc0443204c2e04,
                  0xf801eb016d012bd9b503])
                )
                (.branch 70
                (.branch 197
                (.leaf [
                  0xf201960188013c012e012d012b011b010c01])
                (.branch 27
                (.leaf [
                  0xdc01d901d401ab019601880181012e012b01])
                (.branch 236
                (.leaf [
                  0x8801f81802dcd9d4032e2b428104])
                (.leaf [
                  0xe366f8038865d9033c81960339ab422e042a2d18da04f20cced404,
                  0xdc01cb01a1012b2002])
                )
                )
                )
                (.branch 150
                (.branch 197
                (.leaf [
                  0xf2018501471b0231a9027e5b2b03eb2eb5a604])
                (.leaf [
                  0x2a187b03b5dcd9eb045bcda9a6044254f2d404202e2b03391b654704,
                  0xe30185017e0131ee02])
                )
                (.branch 46
                (.branch 27
                (.leaf [
                  0xd9018501cd5b0254d4c5039422a9ee04])
                (.branch 197
                (.leaf [
                  0x4701f27e0c03165b02948522a904])
                (.branch 212
                (.leaf [
                  0xec01cd5b02948522a9042a181603])
                (.leaf [
                  0xcb540285ee026547025b16cd032a7b18da049422d9a904ce0cf2ec04,
                  0xf8e302a17e02])
                )
                )
                )
                (.branch 123
                (.branch 166
                (.leaf [
                  0xee01e301cb014201400139012b011601])
                (.branch 217
                (.leaf [
                  0xe3018501423902209702cd5b551604])
                (.leaf [
                  0x40ee02b5a1eb034239654704979485a9045b4c3d2b04dc1655cd04,
                  0xe301cb0188012001])
                )
                )
                (.branch 101
                (.branch 85
                (.leaf [
                  0xf801cb01a10190e3022b3d022a18da03])
                (.branch 43
                (.leaf [
                  0xa1014301f8e302eecbcd039018da03])
                (.leaf [
                  0xcb5402abe3025b16cd034394b5032a18da03403122ee044c3d908104,
                  0xf8018501a17e02])
                )
                )
                (.branch 85
                (.leaf [
                  0xcb3902a9a1d9033c2a2d18042b423d03e3dad4c504f20cec1b04,
                  0x9701ebce02906d02f86602])
                (.branch 197
                (.leaf [
                  0x47a602403122033c0c2d1b047988eb4304979485a9042b5b4c3d04,
                  0xb5016d011601f27e02])
                (.branch 43
                (.leaf [
                  0x3c4702f866180343ebdc0390dae3d404a988a6cd04ce0cec1b04,
                  0x97016d01f2a102eecb02])
                (.branch 27
                (.leaf [
                  0x90817903b59485036d5b3d4c044331402204d4ebdcd90488a997a604,
                  0xab015401eecd02])
                (.branch 61
                (.leaf [
                  0xdcda02ab790231cd02cb183903472d2aec049422eea9040ccee3d404,
                  0xf8018501a1f202])
                (.branch 212
                (.leaf [
                  0x792002a988cd033c2d2a18044c5b16039485a697044043312204,
                  0xb5016d01ec6602])
                (.branch 34
                (.leaf [
                  0xb5a1eb03cbda18034c97ab037e799003ecce0cf2045bcda64704,
                  0x8801f8e302421602])
                (.branch 71
                (.leaf [
                  0x4001ab9794037e0cf20316ee8503ebb543dc04da1890810431546603,
                  0xf801cb016d01])
                (.branch 205
                (.leaf [
                  0xd9790285b59403423c39ab0490817e4c04e30c66f2042a2d18da04,
                  0xf801ec015401])
                (.branch 217
                (.leaf [
                  0x8597027e81024320026d5b90032a16391804ec66e3f2043c0c2d4204,
                  0xf801ab015401])
                (.branch 236
                (.leaf [
                  0x544202859702f81881038879160331a9400394b5a643046d905b4c04,
                  0xdc017e01])
                (.branch 66
                (.branch 166
                (.leaf [
                  0xcb016d01f8e3027e790231ee022a18da03])
                (.branch 151
                (.leaf [
                  0xcb017e01f8e3026d5b0231ebee032a18da03])
                (.leaf [
                  0xcb017e012a0185b5028879eb036d4c5b03f82018da043194a9ee04,
                  0xe301dc01])
                )
                )
                (.branch 76
                (.leaf [
                  0x3901948502f8e3da038879eb03cbf20cce04183c2d2a043140a9ee04,
                  0xdc01a101])
                (.branch 218
                (.leaf [
                  0x4001b5a10239ab02165b023194020cf27e038879eb43048597a9a604,
                  0xce016d01])
                (.branch 121
                (.leaf [
                  0x6d013901f866e303b5a68594042d3c2a180454403103cbce0cf204,
                  0xee01a101])
                (.branch 166
                (.leaf [
                  0x7e01f866e3033c39026d908103544031032d162a1804cbce0cf204,
                  0xee01])
                (.branch 242
                (.leaf [
                  0xee0188016d5b023c39ab03b5ebdc03434031032d181603979485a904])
                (.branch 24
                (.leaf [
                  0xab8802a17e026d5b02544031030ccee303dcb543eb04979485a904,
                  0xee01])
                (.branch 49
                (.leaf [
                  0xb501ab016ddc027ea10220ce02165b02f8e38103888597032a2d0c03,
                  0xcb01])
                (.branch 169
                (.leaf [
                  0x7e01ce200254cb02f8e36603ebb543031639026d9081033c2a2d0c04])
                (.branch 12
                (.leaf [
                  0xa101810139f802ab9794035440025b906d03ebdc43b50416888503,
                  0xee01])
                (.branch 220
                (.leaf [
                  0xa1015401888502f8810294200239cb02e366ab035b7e90033c2a2d03])
                (.branch 45
                (.leaf [
                  0xee016d5b02f83902ce2002408102eb884303ab66e303b585979404])
                (.branch 129
                (.leaf [
                  0xee01ab01a1015b0120ce025466028843eb03392a1603b585979404])
                (.leaf [
                  0x54cb026d905b0343b5eb033c2a3903ab66e3032097940316888503,
                  0xf801ce01a17e02ee4002])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c166 :
    checkPm1HalfCert 250
      0x105580a1610682000320a4680d901324e20307038b011cd32026c0589413000 11
      t_Table2Half_c166 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_166`. -/
theorem Table2Half_250_chunk_166 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x105580a1610682000320a4680d901324e20307038b011cd32026c0589413000 11 c = true :=
  ⟨t_Table2Half_c166, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c166⟩

end ForbiddenDifferences
