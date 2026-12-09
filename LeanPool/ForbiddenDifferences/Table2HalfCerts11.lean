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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 11)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c62 : NatCert :=
  (.branch 87
    (.branch 148
      (.leaf [
        0x37012d01d6bc02c5cda4d0041bb4ec2a04])
      (.branch 214
        (.leaf [
          0xc5019f016801370111ec02bb613e032a1b2db404])
        (.branch 133
          (.leaf [
            0xbc016d0131b4023eb202cdc5a495042d1bec2a04])
          (.branch 187
            (.leaf [
              0xec019f0195c502a31c1103e5375e032a1b2db404])
            (.branch 180
              (.leaf [
                0x3e01e56802a31c1103c53b95a404cdd0df6d04])
              (.branch 208
                (.leaf [
                  0x9f0168013101953b02ec2a1b2d04b5a6a31c04])
                (.branch 109
                (.leaf [
                  0xbc01a60111013eb502316102a495c5032d1b2aec04])
                (.branch 164
                (.leaf [
                  0xbc01b50168015e0111ec02613e023731df032a1b1c03])
                (.branch 28
                (.leaf [
                  0xbc0168015e013eb2022dec0237dfe503cdc5953b04])
                (.branch 62
                (.leaf [
                  0xa60168015e01bc95022d9f0231cd0211a30237e5df03])
                (.branch 223
                (.leaf [
                  0x9f011101b261023b5e02a6b5a303ec2a1b2d04])
                (.leaf [
                  0xbc9f02b268023161022d1b2aec04a6b5a303cdc53b9504e5375e03,
                  0x1101])
                )
                )
                )
                )
                )))))))
    (.branch 214
      (.branch 42
        (.leaf [
          0xc9019f01610111e30242375440048f68bb9404])
        (.branch 27
          (.leaf [
            0xc5019f01680111015d48250361bb94033754402204])
          (.branch 66
            (.leaf [
              0x68019f2202ec11e303188f5dda04613ebb9404])
            (.branch 34
              (.leaf [
                0x48011101f268023ec5025d18da8f04c90cece304])
              (.branch 143
                (.leaf [
                  0xc90161014825029f0d0211ece3033754b44004])
                (.branch 236
                (.leaf [
                  0x9f0168016101250118485d030dbb940337544003])
                (.branch 84
                (.leaf [
                  0xc9014825020d18390311e30c03613ebb9404])
                (.branch 12
                (.leaf [
                  0xda68029f400225370261bb940339c5184804])
                (.branch 24
                (.leaf [
                  0x75016801374002112502e3c9f203613ebb9404])
                (.leaf [
                  0xc53e029f2d0268f202393725030dbb94035d48dae3047561b44004,
                  0xc9011101])
                )
                )
                )
                ))))))
      (.branch 148
        (.branch 27
          (.leaf [
            0xd401aa014c01bc5d4803d0cda4c50440375403])
          (.branch 72
            (.leaf [
              0xf2013701d0cda403b42dec0c044c755403])
            (.branch 12
              (.leaf [
                0xe101da01d0014c0139180240543703a1cda4c504])
              (.branch 197
                (.leaf [
                  0xf201e1015d014c01403702b9aa2d0304b47503])
                (.leaf [
                  0xa1f2d4035d180403d0cdb9ce04da2daaa40439bcec2a044054427504,
                  0xb401e3e1024c3702])))))
        (.branch 180
          (.branch 143
            (.leaf [
              0x4c0d02e3e14803aacddf033b4f6d038511251c04])
            (.branch 223
              (.leaf [
                0xa1014f0111a3024c3e02f2a4e33b0448395d1c04])
              (.branch 59
                (.leaf [
                  0xe101d001a101da6802a311024c0de5035d48251c04])
                (.branch 164
                (.leaf [
                  0xe1013e011101685d020d85024c6d4f034839251c04])
                (.branch 28
                (.leaf [
                  0xf201e101aa01e56802d0bbcd03e3d495da043ec5a103])
                (.branch 161
                (.leaf [
                  0xd00168014f0139e102e395da03251185030d4c6d03])
                (.branch 227
                (.leaf [
                  0xa30168014f01d0cd0239aa022585024c0dbb6d04])
                (.branch 109
                (.leaf [
                  0xf201aa013e01851102d4c595da04255d483904])
                (.branch 57
                (.leaf [
                  0xf201cdbb02a395024f4c02e5da680311d08503])
                (.leaf [
                  0xf26802e14f020de502aa95cd034c3ebb035dd448da0425118503,
                  0xa301d0c502])
                )
                )
                )
                )
                )
                ))))
          (.branch 28
            (.branch 164
              (.leaf [
                0xe1013e0168df02cebc0cec045e370403])
              (.branch 143
                (.leaf [
                  0xe301df01423702b9ecbc035e04e1033baacd03])
                (.leaf [
                  0xb2e56803bb3ea1035e3704d0042d18aa3b040cbcceb904dad495c504,
                  0x4201ece3f203dfcde103])))
            (.branch 143
              (.branch 225
                (.leaf [
                  0xbc013b01c94c0211b9aa03423725039f0d408504])
                (.branch 64
                (.leaf [
                  0xe3016d0125df0403c9b54c03b9ec11032abcaa03])
                (.branch 133
                (.leaf [
                  0xcd014c01ece30242b902046d023154022aaabc4804])
                (.branch 13
                (.leaf [
                  0xcd01c901610154013b4f0225370211ece303bc48b9aa04])
                (.branch 55
                (.leaf [
                  0xcd01b5019f0161012a014f3b02ec11e30348bcb9aa04])
                (.branch 170
                (.leaf [
                  0x6d0142013101ece3c90325042203615e4f4c04])
                (.branch 34
                (.leaf [
                  0xbc01c9b502cd3b025e4f4c0311ece3034248b903])
                (.branch 76
                (.leaf [
                  0x42010401e33b02df31cd03ec11b9032abc4803])
                (.branch 72
                (.leaf [
                  0x6101dfcd029f5402ec1102b5c9024f3b6d5e04])
                (.branch 79
                (.leaf [
                  0xb50142012a011101ece3c903dfcd25039fbcb903])
                (.leaf [
                  0x3b01c9b50261310211e30254420225dfcd032abcec036d5e049f04,
                  0xb901])
                )
                )
                )
                )
                )
                )
                )
                )
                ))
              (.branch 170
                (.branch 133
                (.leaf [
                  0xf2014c015d3102e16d0403c542d4033e1bece304])
                (.branch 55
                (.leaf [
                  0xf201a301bb0d02c5d4025d6802e1614f033e1bece304])
                (.branch 13
                (.leaf [
                  0xd001a3016801d4c9f203e14f6103255d02c53eece304])
                (.branch 94
                (.leaf [
                  0xd401a6016801254202ec3ec5033122bb03e31bf2c904])
                (.branch 187
                (.leaf [
                  0xf201e501a3012501c5d442035d4f4003e11bece304])
                (.branch 227
                (.leaf [
                  0xa30168014ca602422502614f314004d06d042204])
                (.leaf [
                  0xe56802d4c502a3a6023e614c03421bf2c904d022046d045d4f314004,
                  0x2501ece102])
                )
                )
                )
                )
                )
                )
                (.branch 187
                (.branch 93
                (.leaf [
                  0xe501e101c5019f01a31102423702f2751bec04])
                (.branch 66
                (.leaf [
                  0xe501a3019f01da2a1803e14f5e0311ece303])
                (.branch 227
                (.leaf [
                  0xa30175013925024f54022d182a03375e4003])
                (.branch 42
                (.leaf [
                  0xce019f014f01a3110295d45403e5375e4004])
                (.branch 84
                (.leaf [
                  0xe501482502a35e021b18390311ec0cce04])
                (.leaf [
                  0xda2d02a395022511029ff2d403e537405e0418c5394804750c1bec04,
                  0xce01e14f02])
                )
                )
                )
                )
                )
                (.branch 93
                (.branch 109
                (.leaf [
                  0xb501a40111b90261a68503ecc53e0342f21bc904])
                (.branch 133
                (.leaf [
                  0xf201b201e1cd024c3e02c542a403b975ec1b04])
                (.branch 164
                (.leaf [
                  0x1101e1df02c93702756122033e1bec030db54c03])
                (.branch 208
                (.leaf [
                  0xe101a3019f013b01c9ec020d4ca6b50475f2421b04])
                (.branch 13
                (.leaf [
                  0xf201cd01a3110261e10237c9023ec53b03b975ec03])
                (.leaf [
                  0x9ff202a31102dfcdc5036122e1033bb23e0342751bb904c937a64c04,
                  0xec01e5b502])
                )
                )
                )
                )
                )
                (.branch 13
                (.branch 197
                (.leaf [
                  0xa301750137250268f2022dc902e14f610311b902])
                (.branch 227
                (.leaf [
                  0xa301680137250275a1024f6102d0cdb9032d5402])
                (.branch 185
                (.leaf [
                  0xc901a30161013b3e02253702f2d4a103e14f5403])
                (.branch 212
                (.branch 208
                (.leaf [
                  0xec01e101a30168014f012d012501])
                (.branch 236
                (.leaf [
                  0xcd01a301680161014f0137012501])
                (.branch 37
                (.leaf [
                  0xe101bc01a301680161014f013e01])
                (.leaf [
                  0xcd01bc0168013e0137012d01a31102e14f6103])
                )
                )
                )
                (.branch 236
                (.leaf [
                  0xa30168014801d06102544f02253702cd3ba49504])
                (.branch 84
                (.leaf [
                  0xcd01c901bc0161013e3b02482502a3a4a10311ced003])
                (.leaf [
                  0xc93702a31102a175f203252d02d03e610348bcce03cd953ba404,
                  0xda6802e14f02])
                )
                )
                )
                )
                )
                )
                (.branch 197
                (.branch 133
                (.leaf [
                  0xf201b201e13102b92d024c6d02041b0c7504])
                (.branch 4
                (.leaf [
                  0xf201a31102e5b9680361314003c9b54ca604])
                (.branch 76
                (.leaf [
                  0xf201e101a31102b2680240223103b92d1b0c04])
                (.branch 64
                (.leaf [
                  0xf201e1012511026d6802c9a6b503b92d1b0c04])
                (.leaf [
                  0xe14f0225110268f202a3b5b2037522316104b92d1b0c04e5375e6d04,
                  0x9f01c9a602])
                )
                )
                )
                )
                (.branch 117
                (.branch 133
                (.leaf [
                  0xbc012d01e1cd02b23e0218483903a495e3da04])
                (.branch 164
                (.leaf [
                  0xc901bc0168011101e14f023eb50237df0225483903])
                (.branch 178
                (.leaf [
                  0xe1cd029f2d0237a60211e302dabcdf0318394803])
                (.branch 227
                (.leaf [
                  0x68014f012d1802d0cddf03b5a3a60339372503])
                (.branch 223
                (.leaf [
                  0xc9019f014f01480111013e3902a3a6b5033b2d1803])
                (.branch 57
                (.leaf [
                  0xc9014f01d0110295cd029f2d02e568da03a3b5a603])
                (.branch 218
                (.leaf [
                  0xe1019f01d011023b4f02c9370225cd02a3b5a603])
                (.branch 59
                (.branch 229
                (.leaf [
                  0xe101c901a3019f01480125011101])
                (.leaf [
                  0xe101d0019f016801a3b50248bc02251102c9a63703])
                )
                (.branch 166
                (.leaf [
                  0x68013e01bc9502e14f0211d0022548029f2d1803])
                (.branch 208
                (.leaf [
                  0xc90195016801e14f02254802a3b5029f2d1803])
                (.branch 37
                (.leaf [
                  0xc901a301e56802e14f029fbc021895023eb502])
                (.branch 181
                (.leaf [
                  0xcd0168014f01480137011101bc95029f2d1803])
                (.branch 24
                (.leaf [
                  0xcd01c901bc0168013e01a311024fe10237e502])
                (.leaf [
                  0xcd013e011101e568024fe102a39502c937029f2d0248bc02])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 229
                (.branch 57
                (.leaf [
                  0xcd011101614f02a39502f2c90c032d9f5403])
                (.branch 45
                (.leaf [
                  0xf201cd013e01110148d402a39502614fe13104])
                (.branch 225
                (.leaf [
                  0xc901a3019f013e01251102953b1803420cf2d404])
                (.branch 12
                (.leaf [
                  0xcd01a3019f01614f02482502953b180354223103])
                (.branch 242
                (.leaf [
                  0xcd014f013e01a395022511021848040322613103])
                (.branch 4
                (.leaf [
                  0xc901cd3b02a31102613102ec2a3e035442d49504])
                (.leaf [
                  0xc901614f02a311029fd40248422503183b950354223103ec3e1b2a04,
                  0xcd01])
                )
                )
                )
                )
                )
                )
                (.branch 4
                (.branch 242
                (.leaf [
                  0xda014c0131011101cd95b90340613e03b5a685a304])
                (.branch 149
                (.leaf [
                  0x68014c01ce110240316103c9b5a68504ec2aa13e04])
                (.branch 62
                (.leaf [
                  0xc901bc01cd3102688502d4425403a3a6a40311ceb903])
                (.branch 164
                (.leaf [
                  0x6801bc2a02315402c9b54c0311ceec0361408503])
                (.branch 133
                (.leaf [
                  0x4c01e3da02cd3102a12a0242d45403ecbcb9ce04])
                (.leaf [
                  0xc94202614c02bc2ada033be3d403b5a3a6a1045431400311ecb9ce04,
                  0xcd016801])
                )
                )
                )
                )
                )
                (.branch 66
                (.branch 109
                (.leaf [
                  0xbc01b5013101180111e30261a685032aecda3e04])
                (.branch 133
                (.leaf [
                  0xb2014c011801e3bc02cd31e1033eecda2a04])
                (.branch 225
                (.leaf [
                  0xda6802a64c02d0bc02a31102189f023bb23e03])
                (.branch 62
                (.leaf [
                  0xbc016801cda60211a302189f024f5e0222df3103])
                (.leaf [
                  0xcd310211e302183b0222dfd003a6b5a3032aecdabc04614f4c5e04,
                  0x9f01b26802])
                )
                )
                )
                )
                (.branch 133
                (.branch 27
                (.leaf [
                  0xd401bc01cd6d02544c02483102b2a49503])
                (.leaf [
                  0xb26d022da1024c3e02e13154031848392a04cebc0cec04d4a495da04,
                  0xf2e302cdb902])
                )
                (.branch 227
                (.leaf [
                  0x546802b9cdd003b5a3a1a6042d2a25034f4c5e6d044031372204,
                  0xdf01b26102391802])
                (.branch 185
                (.leaf [
                  0x54f2d403182a023eb23b03a6a3b5a104615e4f4c044031223704,
                  0xc9012501e16ddf03])
                (.branch 42
                (.leaf [
                  0xc9b5a603d49f5403ced0cd03a395a4034f403bb204374c5e6d04,
                  0x1101df6802613102])
                (.branch 59
                (.branch 34
                (.leaf [
                  0xa101680111a302dabc4803c94cb5a6041bce0cec04])
                (.leaf [
                  0xd01102614c02a3a1b5a604e1315403cebc48032537df03c90c1bec04,
                  0x9f01da6802])
                )
                (.branch 84
                (.leaf [
                  0x112502a4a3a1a604183948033eb5b2031bce0cec045e6dcdd004,
                  0xc9016101dfbc02])
                (.branch 109
                (.branch 236
                (.leaf [
                  0xd401b501250161a6021895a40340314803])
                (.leaf [
                  0xb5a602112502bc95da0361403e03f2d4a4a10418394803cec90c1b04,
                  0x31012d01])
                )
                (.branch 161
                (.branch 55
                (.leaf [
                  0xe101bc016801b2614f0311ce0c0318da9503])
                (.leaf [
                  0xd011024c5e02da95180368b2020ccebc032522df0331404f6104,
                  0xc901e13902])
                )
                (.branch 57
                (.leaf [
                  0xb5a602da68029f2d02dfd0cd03f2ce0cc904614f5e4c04b2a395a404,
                  0x40011101])
                (.branch 64
                (.leaf [
                  0x250168f202b5a64c03d011ce03bc95df032d18daa404ec1b0cc904,
                  0xe101d401])
                (.branch 164
                (.leaf [
                  0x1101df68025e4f0248bc023eb50225374c031bceec0c04612231e104,
                  0xc901])
                (.branch 201
                (.leaf [
                  0x3e01bc9f02a395022511024f5e024818da032261d003e131cddf04,
                  0x6801])
                (.branch 223
                (.leaf [
                  0xf20148011101b23e029f2d1803a6b5a3035e4f614c04ce1bec0c04])
                (.branch 97
                (.branch 206
                (.leaf [
                  0xb501da6802372502a395029f2d1803])
                (.branch 218
                (.leaf [
                  0xcd01b5a302f29f023725020c1102])
                (.leaf [
                  0xcd0168013701b5a302d44802bc9ff2031125021895022d1bec0c04])
                )
                )
                (.branch 206
                (.leaf [
                  0xa6019f0168013eb5024f5e022d18da032231e10395b2a30325374c03])
                (.branch 218
                (.leaf [
                  0xd001a6014f01f29f0225cd020c1102b5a3b203e1312203374c5e03])
                (.branch 225
                (.leaf [
                  0xa6016801d4950211a3029f2d18034c372503d03eb203bcf20c03])
                (.branch 12
                (.leaf [
                  0xd0019f016801b5a60248180231cd0295b2a3034f4c5e0325223703])
                (.branch 37
                (.leaf [
                  0xd4016801d05e02189502314f02ec3e1b03b5a6a303bc9ff203])
                (.branch 159
                (.branch 178
                (.leaf [
                  0xec01cd01a6014801370131011b011101])
                (.leaf [
                  0x68014f014801d0110295cd02b5a6a303ec1b3e03373102])
                )
                (.branch 208
                (.leaf [
                  0xec0195014c0168f202314f0248d402b5a6a3032d1b1803])
                (.branch 163
                (.branch 27
                (.leaf [
                  0xd401cd0168014f4c02bc4802223702])
                (.leaf [
                  0xcd0168014f013e012201d448022d1802374c02f2bcec03])
                )
                (.branch 76
                (.leaf [
                  0xd401cd01b2011101bc480268f2022231022d1bec03189502])
                (.leaf [
                  0xcda6024f5e02bc480268f202b53eb203189502372231032d1bec03,
                  0xd4011101])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c62 :
    checkPm1HalfCert 244
      0x4102a845162201a34045a8030802000202102609091054a82242419023010 10
      t_Table2Half_c62 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_62`. -/
theorem Table2Half_244_chunk_62 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4102a845162201a34045a8030802000202102609091054a82242419023010 10 c = true :=
  ⟨t_Table2Half_c62, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c62⟩

end ForbiddenDifferences
