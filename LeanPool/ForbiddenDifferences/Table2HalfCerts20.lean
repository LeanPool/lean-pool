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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 20)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c88 : NatCert :=
  (.branch 93
    (.branch 80
      (.leaf [0xf2a4028b220216de7503cbc5dfd904])
      (.leaf [
        0x8b226d7c04ec1bb94704164275de04a43baaaf04cbc5d0d904,
        0xf201eb01df2f02d3c4a303]))
    (.branch 147
      (.branch 80
        (.leaf [
          0xd5016801a4e30219df02ce5cd9035766430404])
        (.branch 185
          (.leaf [
            0xe301d901af016d01d543a3031904df03185c3b03])
          (.branch 217
            (.leaf [
              0x6d011901e3d502af2f02576643033c2d180404])
            (.branch 4
              (.leaf [
                0xe301c40168da022fa302af3ba403d3ce5c4704])
              (.leaf [
                0x686ddf033ba4af03e35766da04a32f4303d347ce5c04d53c2d1804,
                0xebc402d01902])))))
      (.branch 167
        (.branch 222
          (.leaf [
            0xd401a301228102504f3b0319042d3c04])
          (.leaf [
            0xd4425739047c505e6d04311c434004182d1619043cd5220404,
            0x8b5b02e33b02a30702816c4f03]))
        (.branch 222
          (.branch 170
            (.leaf [
              0xc501a30168014f0122012fd4b6031b3c041904])
            (.branch 182
              (.leaf [
                0xa3012201ce4802af4f3b500419042d3c04])
              (.leaf [
                0xa3a12f5004cb81d4a40419044feb04bc5cc54804473c1b2d04,
                0xce01af3b022a2202da68b903])))
          (.branch 27
            (.branch 217
              (.leaf [
                0xaf0181015b01540143014857aa03906d7c5e04])
              (.branch 124
                (.leaf [
                  0xd401d001aaa4024f54024843405704c4d3bcc504])
                (.branch 64
                (.leaf [
                  0xebd4025bc402df6d6803aaa49003d3d0bcc504])
                (.branch 170
                (.leaf [
                  0xd40168015b01d0c502a3430231228b034f5e6d03])
                (.branch 109
                (.leaf [
                  0xbc01a401575402eb433103afd3c40348d4c503])
                (.branch 197
                (.leaf [
                  0xa3015b015701eb688b03af4f5e0322433103])
                (.leaf [
                  0x81a402546802a3d3c403905b8b034857d403af3b4f5e04df22433104,
                  0xeb01d0bc02])
                )
                )
                )
                )))
            (.branch 182
              (.leaf [
                0x7c6d5b9004a3191607044f5e3b50044340311c042d22d50404,
                0x3c01af8b026648aa03f2e3ce0c04])
              (.branch 72
                (.branch 109
                (.leaf [
                  0xeb01f25402d9a4023c1902afd3c4032fec0c2d04])
                (.branch 124
                (.leaf [
                  0x4f013c01d3c402f2755403a4d0d9032f2dec0c04])
                (.branch 25
                (.leaf [
                  0xd9c4028481026854022f5b02af3ba403ec0c75f204])
                (.branch 217
                (.leaf [
                  0xaf013c01845402f2908103755b5e032f2dec0c04])
                (.branch 175
                (.leaf [
                  0xa3018101eb68025b90025484023c2d02ec0c75f204])
                (.leaf [
                  0x3c68025bc4d303f2a48190042fec0c2d04eb3b4f5e048475542204,
                  0xdf01a3018bd002])
                )
                )
                )
                )
                )
                (.branch 117
                (.branch 217
                (.leaf [
                  0xe30139017c9081032faf50033c192d1804])
                (.branch 80
                (.leaf [
                  0xa4018b6802bc5c021907df0381e3c59004])
                (.branch 197
                (.leaf [
                  0x68014f01a32f0207af022d473c038b7ceb1904])
                (.branch 25
                (.leaf [
                  0x6801c4af02da81a4033947022fbc023b5ce303])
                (.branch 175
                (.leaf [
                  0xbc01a301eb68024739028190e3032d18da3c04])
                (.branch 71
                (.leaf [
                  0xda01d001eb3b02a307022fbcdf03908118a404])
                (.leaf [
                  0xe381da038b687c033c3907034f3beb0390a42d1804d3d05cbc04,
                  0xdf01c401a32f02])
                )
                )
                )
                )
                )
                )
                (.branch 170
                (.branch 213
                (.leaf [
                  0x6d6802c542022f5b02071902d931401c04])
                (.branch 25
                (.leaf [
                  0x6d68022f5b02f2e3ec03d9c5d40343318403])
                (.branch 28
                (.leaf [
                  0x84012f01683c02f2d44203d05e0403ec6ce3c504])
                (.branch 4
                (.leaf [
                  0x68015b0140d902f2ece36c04a3312f0342d4c503])
                (.leaf [
                  0xd442f203a307160384e3c5034f31d9035e5b7c6d044340226c04,
                  0xd08b02ec2f02683c02])
                )
                )
                )
                )
                (.branch 108
                (.branch 217
                (.leaf [
                  0xb901af015b012a01544202047c8403182f5003])
                (.branch 80
                (.leaf [
                  0xd4012a018b68028407040354311c03bc5cdf03])
                (.branch 92
                (.leaf [
                  0xebc4022fa30284040703da68b9038b1c317c04])
                (.branch 124
                (.leaf [
                  0xda01d001070142d454032f182a03c4d3bcb904])
                (.branch 185
                (.leaf [
                  0xd401af01a3012a015b8b02183b0204df070354311c03])
                (.branch 7
                (.leaf [
                  0x5b013b01d0bc026854da03318b02182f024742d403])
                (.branch 47
                (.leaf [
                  0x8401474202eb3b021cd3c40368da5403d0048b03])
                (.leaf [
                  0x3b1802543102d0afdf034742d403bc842ada045b1cc4d30404eb8b03,
                  0xa3016801])
                )
                )
                )
                )
                )
                )
                )
                (.branch 132
                (.branch 80
                (.leaf [
                  0xa4011601df680257f202908b1c1904d95cd4cb04])
                (.branch 217
                (.leaf [
                  0x905e02ec3c02af2f0257f242031619182d04])
                (.branch 25
                (.leaf [
                  0xf201c4012fec02684702a43baf035c57d4cb04])
                (.leaf [
                  0xc41ca303f2a44290048b684703d316d0af043c3b182d04575cd4cb04,
                  0xec015eeb02df2f02])
                )
                )
                )
                (.branch 212
                (.branch 28
                (.leaf [
                  0xaf0168011801ecbc02045ed003b9502d3c04])
                (.branch 4
                (.leaf [
                  0xaf0168012a01ecbcb903a33140035bc45003])
                (.branch 80
                (.leaf [
                  0x8b01bc2a02686602191607034340312204])
                (.leaf [
                  0x4331022d2a183c047c5b6d5e04a3c4071604ecbcb96604408b221904,
                  0xd00168014faf02])
                )
                )
                )
                (.branch 80
                (.branch 34
                (.leaf [
                  0xce017e016801160702c5bc5ccb04a4e390f204])
                (.branch 242
                (.leaf [
                  0x43011601d9c55c03190704df048b31401c04])
                (.branch 28
                (.leaf [
                  0xd501a401df6802810402ce57e303bc5cc5cb04])
                (.branch 197
                (.leaf [
                  0xd5017e5702688b02433140031907160404])
                (.branch 4
                (.leaf [
                  0xce017e0168012a01a4e30240315403bc5ccbd904])
                (.branch 217
                (.leaf [
                  0x54012a01e3d5021916027e81900343665703])
                (.branch 87
                (.leaf [
                  0xd50168013101a48102bc2a0207df02198b9003])
                (.branch 144
                (.leaf [
                  0xdf014043022a160703cecb5c0366685403])
                (.branch 102
                (.leaf [
                  0xdf01a4012a16027e81028b401903ce5ccb03])
                (.leaf [
                  0x7e012a01d58b02e3a481035468021916070343314003cebc5ccb04,
                  0xdf01])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 217
                (.branch 4
                (.leaf [
                  0xe301b901af017e015442025b2f022aecf203])
                (.branch 45
                (.leaf [
                  0xaf01810143013901f2e36657045b6d7c5e04])
                (.branch 66
                (.leaf [
                  0xaf017e01ece3d503182a2f036d5b5e7c04])
                (.branch 102
                (.leaf [
                  0x7e01af2f023c1902392a16036d81907c04])
                (.branch 144
                (.leaf [
                  0xaf01540143013c01391657032f0cec2a04])
                (.branch 87
                (.leaf [
                  0xd50181011901af2f022aec3c035b6d7c5e04])
                (.branch 213
                (.leaf [
                  0xb901af01540119017e5b026d81022a0c2f03])
                (.leaf [
                  0xaf0143017e5b0254f202b93c3903191816032f2aec0c046d5e7c8104,
                  0xe301])
                )
                )
                )
                )
                )
                )
                )
                (.branch 4
                (.leaf [
                  0xda68cbb9044031a31c04e33bf2a404ec2a47a104cebc5cc504,
                  0x7e01544202af2f02d3c45b03])
                (.branch 102
                (.branch 175
                (.leaf [
                  0xeb01cbce027e3902a319026d908103472a3c2d04])
                (.branch 25
                (.leaf [
                  0xce01c4017e016d3b022fa102cba48103472a395c04])
                (.branch 45
                (.leaf [
                  0xeb01df013901a3c4028b4002d3ced05c04817c6d03])
                (.branch 71
                (.leaf [
                  0xeb017e01df2f02403b02a4d0cb0316a30290816d03])
                (.branch 92
                (.leaf [
                  0xeb01a4017e013c012f01408b02c416a30381906d7c04])
                (.leaf [
                  0xdf2f02408b023c3b02a4d0cb03162a3903d3c4a3a10481906d7c04,
                  0x7e01ebce02])
                )
                )
                )
                )
                )
                (.branch 144
                (.leaf [
                  0x3b400247c4a103dfd02243040cec2a3c040716d3af043957cb5c04,
                  0xebce02a32f02546802])
                (.branch 203
                (.branch 28
                (.leaf [
                  0xeba102d5e3023c424703af5e3b03])
                (.leaf [
                  0x42a1024331eb033c2a4703a3c41607048b224019046d3b5e7c04,
                  0xe3d5027e5b02af4f02])
                )
                (.branch 60
                (.leaf [
                  0xdf2f4303c5a4e303544f405704d3c4a3a1046d7c5b1c045e5cd0af04,
                  0x1601eb8b02f27e02])
                (.branch 28
                (.branch 185
                (.leaf [
                  0xdf01a101e3d5f2035eaf0218c53b5c04])
                (.branch 227
                (.leaf [
                  0xdf6802a142025ed0af03182d2f03])
                (.leaf [
                  0x476802a48118da04af3b5e03a15742f2040c2fec2d04d0bcc55c04,
                  0xdf01d501ebce02])
                )
                )
                (.branch 92
                (.branch 163
                (.leaf [
                  0x4f0122010c01eb688b03f27e8103ec2ddab904])
                (.leaf [
                  0x43312f036d680216d502c407eb03404f810319228b7c040cecb92d04,
                  0xf27e02daa402])
                )
                (.branch 45
                (.leaf [
                  0xeb8b6803f2e35703d3c4af0704a343403104d0cec5bc045b5e6d7c04,
                  0xdf013901814f02])
                (.branch 197
                (.leaf [
                  0x7160247b96803f27e570c04312f43a304af405e4f0419228b7c04,
                  0xeb01d5016d5b02])
                (.branch 87
                (.branch 124
                (.leaf [
                  0xd0a402c407d303ec2f2abc04])
                (.branch 94
                (.leaf [
                  0xa401df68028b3102d3c40703ec2a2fbc04])
                (.leaf [
                  0x5b4702eb3102afa43b03df686d03c407d3a304ec2abc2f0419d08b03,
                  0xd5018101])
                )
                )
                (.branch 124
                (.leaf [
                  0x2f1802d3d0ce03544f4003392a071604a4a1f242040cecb9bc04,
                  0xc4014301e3da02])
                (.branch 185
                (.branch 34
                (.leaf [
                  0xe3015b011801f2a17e03a30716035e4f3b03])
                (.branch 64
                (.leaf [
                  0xe3d502df07025b6d02f2a17e032a181603])
                (.branch 163
                (.leaf [
                  0xe301df018b01540118017e5b022af202af4f3b03])
                (.branch 59
                (.leaf [
                  0xdf01d58b02a12a027e5b0254310219160703])
                (.leaf [
                  0x7e0154018b6d5b034331022aa1f203af07df03195e4f031816d503,
                  0xe301])
                )
                )
                )
                )
                (.branch 175
                (.branch 242
                (.leaf [
                  0xeb01da016d5b02394702191802a3433103])
                (.branch 236
                (.leaf [
                  0x7e01685402188102a34331035b6d02194202])
                (.branch 57
                (.leaf [
                  0x8101eb4302a319025b6d02da5468030ccee303])
                (.branch 218
                (.leaf [
                  0x7e016d01eb1902475b024331a3030cce4203])
                (.branch 66
                (.leaf [
                  0xe301a3017e0168012abc0231eb0218d5025b6d02])
                (.branch 227
                (.leaf [
                  0x7e012a016854026d5b021918024331a303])
                (.leaf [
                  0xd5015401ebce02817e026d5b021918024768022abc0c033143a303])
                )
                )
                )
                )
                )
                )
                (.branch 213
                (.branch 66
                (.leaf [
                  0x68017e5b02bc2a023b6d02ebc40703312fdf03])
                (.leaf [
                  0x817e023ba402df686d03543140035bc44703bc0c2a2f041907eb03,
                  0xce01a101])
                )
                (.branch 25
                (.branch 242
                (.leaf [
                  0xda016d013901432f3103c4475b03])
                (.leaf [
                  0x816d02397e02da546803432f3103e3a43b035bc447030cbc2aec04,
                  0xce01a101])
                )
                (.branch 71
                (.branch 67
                (.leaf [
                  0xbc016d01160154f202077e0c03da18a48104])
                (.leaf [
                  0xf2bc02eb3b02a32f02dfd06d037e0c07035440223104da18a48104,
                  0x1601])
                )
                (.branch 242
                (.branch 49
                (.leaf [
                  0xd001da18025b6d5e0307c4d31604])
                (.leaf [
                  0xeb01da01d35b02391802404f5e03df432f038b6dd02204c41607a304])
                )
                (.branch 235
                (.leaf [
                  0xda54027e0c02a3d3026d5b0242a4022fdfbc03402281032a18391604,
                  0xd001])
                (.branch 163
                (.leaf [
                  0xdf68027e5b024f5402393b024281022a18da038bd02203ce0cecbc04,
                  0xe301])
                (.branch 188
                (.leaf [
                  0x8b0118015468027e5b0207160281a442033b4f5e6d044331224004,
                  0xa101])
                (.branch 34
                (.leaf [
                  0x7e01da68025e4f0242a1022f5b023b18a40307d3c41604ece3ce0c04])
                (.branch 66
                (.leaf [
                  0xd001ece3027e0702318b02d3c45b03da68df03182a2f034f3b5e6d04])
                (.branch 42
                (.leaf [
                  0xce017e018b6802e3a48103d3c45b0354314003df43d0033b4f5e6d04])
                (.leaf [
                  0xe3ce0cec0418a481da0407c4d31604df43312f045e4f403b04,
                  0xd001a101685402397e025b8b6d03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c88 :
    checkPm1HalfCert 244
      0x41808c63948301240849a00090812502031407891818d1a02a4041b401090 10
      t_Table2Half_c88 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_88`. -/
theorem Table2Half_244_chunk_88 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x41808c63948301240849a00090812502031407891818d1a02a4041b401090 10 c = true :=
  ⟨t_Table2Half_c88, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c88⟩

private def t_Table2Half_c89 : NatCert :=
  (.branch 102
    (.branch 31
      (.leaf [0xdf01c3013e2f02a4953b038b767c9a04])
      (.branch 118
        (.leaf [
          0xeb012f010a2d02c3393c2a04a4b8953b04])
        (.branch 195
          (.leaf [
            0xdf01eb3e022d2f02810a7c03a495c73b04])
          (.branch 59
            (.leaf [
              0x9f01dfa9022a2f0293908b030a817e2804])
            (.leaf [
              0x397e02938b40032f2a3e030a3c2d28049aa9b8950481906d7c04,
              0xdf01ebc7029fa402])))))
    (.branch 108
      (.branch 16
        (.leaf [
          0x3b01c9b402dfda6803652f3e038b76047c04])
        (.branch 124
          (.leaf [
            0xc9013e2f02b8a9c30354421f0318da2a03])
          (.branch 169
            (.leaf [
              0x2f01544202c9968403eb3b3e03182ada03])
            (.branch 49
              (.leaf [
                0xc0013e3b0296040242c902c76865032a18da03])
              (.branch 180
                (.leaf [
                  0x3b01dac00276df6803652f3e031febc7b804])
                (.branch 118
                (.leaf [
                  0xc301650196da023bebb8032f2a180354421f03])
                (.leaf [
                  0xc9c002182f02c7b83b03968b040354421f039a6865eb042ada84c304,
                  0xdf013e01])
                ))))))
      (.branch 147
        (.branch 110
          (.leaf [
            0xda01aba9024304020a2858039fe3c003])
          (.branch 59
            (.leaf [
              0xab019f01df2f02da57c0036568a9030a280403])
            (.leaf [
              0xa28029aa9b8036b57dae304432fdf58043c2d1804046dc7686504,
              0xc0ab02eb3e02a49f02])))
        (.branch 4
          (.branch 101
            (.leaf [
              0x7e015401583b022ada02e3c0abc90440311f1004])
            (.branch 110
              (.leaf [
                0xda01ab5802f2987e034031101f04c9ece3c004])
              (.leaf [
                0xc9abc00358c7b8032f3e2aec04544298950431401f10046b3be3f204,
                0x7e01daa4029a6802])))
          (.branch 31
            (.branch 27
              (.leaf [
                0x8b01df6b025d5802a4953b039a7c766804])
              (.leaf [
                0x583e0284b4c3c904a418953b04688b7c76046b5de3da042f0c656e04,
                0xdf01989a02ecc0f203]))
            (.branch 180
              (.branch 101
                (.leaf [
                  0x3b011001df7602e3dac0030a584f03])
                (.branch 110
                (.leaf [
                  0x5801f2e39803104f0a03da48c05d04])
                (.branch 59
                (.leaf [
                  0xc001982f020a1002df7668035748da5d04])
                (.leaf [
                  0xda95a4033910c003766d58df04ebe3983e040a4fc7b8046b48575d04,
                  0x2f01f26802])
                )
                ))
              (.branch 192
                (.branch 110
                (.leaf [
                  0x9801960184017e015801310128010a01])
                (.leaf [
                  0x426b54033e2f2a03c73ba4950428df3158043c0c0a2d049aeb986504,
                  0x960168017e8402])
                )
                (.branch 93
                (.branch 110
                (.leaf [
                  0xa901ecc9029875f2039fb1c30310229603])
                (.branch 154
                (.leaf [
                  0xc9c7023e2f02a442026d960275f2ec1b04])
                (.leaf [
                  0xdfa976034210022f3e9803c7b83ba404c375ec1b048b227c6d04,
                  0xeb01c99602f2b19f03])
                )
                )
                (.branch 16
                (.branch 110
                (.leaf [
                  0xda01c9ec022858029fb1e30398757ef204])
                (.branch 242
                (.leaf [
                  0x8b7c023e2f02da95df03286d765804])
                (.branch 88
                (.leaf [
                  0xec019f016801987e026b650c03a495dae304])
                (.branch 227
                (.leaf [
                  0xdf018b017501652f027e28027c68766d04])
                (.leaf [
                  0x3b6b029f8b2803a495da039875577e047c68766d043e2f0c6504,
                  0xdf01b101ecc902])
                )
                )
                )
                )
                (.branch 88
                (.leaf [
                  0xe30cf26b04a4962d9f049aeb9598041b2a18da043c6e426504,
                  0xec016854024840027e39c303])
                (.branch 110
                (.leaf [
                  0x5e284f03abece3030ac97e0343313475049f8190b1048422409604,
                  0xf29802da4802a9c302])
                (.branch 150
                (.leaf [
                  0x68c765037e287603e33e3beb04182a391b045442f26b04a99a4f3104,
                  0xb101df2f02c3b802])
                (.branch 49
                (.leaf [
                  0xc9abece3046d5ec73b046b5742650481a418da04981b0cf204,
                  0x950168013e2a029f7e2d03])
                (.branch 66
                (.branch 109
                (.leaf [
                  0x7e01ebe30218da02a99a022f2aec3e04])
                (.branch 124
                (.leaf [
                  0xe3012f1802c3b8a94f043eecda2a04])
                (.branch 154
                (.leaf [
                  0xe301c75e022f18027e8402ec3eda2a04])
                (.leaf [
                  0xdfb802c72202189f02ec3e2f035e4feb3b0484c3da2a048b68a97604,
                  0xe3017e01])
                )
                )
                )
                (.branch 195
                (.branch 101
                (.leaf [
                  0xe301760122df025e3b0234ab02180a8103])
                (.leaf [
                  0x2234020a2d02df7c68760448e3576b0498958118045ec7eb3b04,
                  0xab01f2a4023e2f02])
                )
                (.branch 101
                (.branch 129
                (.leaf [
                  0xdf018b0154013b012a01c9ab0275344303])
                (.leaf [
                  0xc9abe3033443022a282203189f90b10475847e76040a544f4004,
                  0x8b01dfda025e3b02])
                )
                (.branch 118
                (.leaf [
                  0x2f9802a4b83b9504b1483439040a3c2d03570cf2e3041b2ada1804,
                  0xec015422025eeb02])
                (.branch 177
                (.branch 45
                (.leaf [
                  0xdf018b01983e02c7b89503847543036b68eb03])
                (.branch 235
                (.leaf [
                  0xc901a401df2f02540a0275841b033c282203])
                (.leaf [
                  0xc90a026b68022f43022822df03953bb8c70484759854043eec1b3c04,
                  0xa4018b01])
                )
                )
                (.branch 34
                (.leaf [
                  0x7e0ac9033e2f9803486bda035e4f3beb04a4959018041b0cf2e304,
                  0xb8016801ecab02])
                (.branch 59
                (.leaf [
                  0x342f0290810a038b68a90375579803549f2803482ada03841b0c7e04,
                  0xdf01ecc9ab03])
                (.branch 126
                (.leaf [
                  0xc76d0218a4029a8b40a9042f2aec3e0454686bda045eb84feb04,
                  0xe301df43023cab02])
                (.branch 218
                (.leaf [
                  0xc90ac7039a8b28032f433403f2750c98049f7c5e6d04a9b84f4004,
                  0xeb01ab3902])
                (.branch 152
                (.leaf [
                  0xa4c7029f8b7c03483443032aec2d3c04b8a95e40040a4f6d2804,
                  0xc9ab02df6b02])
                (.branch 60
                (.leaf [
                  0xc7a4028b9a0284755403ebe36b0348574303905e7c6d04b8a94f4004,
                  0xf201df2f02])
                (.branch 64
                (.leaf [
                  0x7ceb02a49590033439ab036b68df6d042f2d2a18041b0cf2e304,
                  0x2801ecc902])
                (.branch 227
                (.leaf [
                  0x7501c7a90239182a0334432f038b9a7c6804540a2d2804b84f5e6d04,
                  0xdf01])
                (.branch 109
                (.leaf [
                  0xc9ab0254f202eb3e43032f182d03a99a950339344857042a0c1bec04,
                  0xa401])
                (.branch 24
                (.leaf [
                  0xf25402344302df9a2803abecc903b8a95e4f040c8475038b687ceb04,
                  0xc7013e01])
                (.branch 235
                (.leaf [
                  0xdf2f02aba902a490810357483903549f28032a1b75f204c90c0a2d04,
                  0x8401])
                (.branch 242
                (.leaf [
                  0x3e012d01df9502c70a7c0348ab3903342f43038b9a28035e4fb8a904,
                  0x8401])
                (.branch 12
                (.leaf [
                  0xdf430290a402544f02ab394834048b7c6803815e9f28049a95b8a904,
                  0xc701])
                (.branch 40
                (.branch 57
                (.leaf [
                  0xc901b80190017501687c022f4302a495a9c704])
                (.leaf [
                  0xb80190016b01758402687c023e2fec1b04a495a9c7044857344304,
                  0xc901])
                )
                (.branch 79
                (.leaf [
                  0x95016bdf0275ab023e3902a49f2d038b7c6803483443032fec1b2a04,
                  0xc901])
                (.branch 124
                (.leaf [
                  0xc9016b0175ab023e3902b8a495a9042d540248433457042fec1b2a04])
                (.branch 42
                (.leaf [
                  0xab01a4018b0154680257433403c70ac9035e9f8190049a95b8a904,
                  0xdf01])
                (.leaf [
                  0x758443039f90815e043e2fec1b045734483904540a2d039a95b8a904,
                  0x8b01c9ab02a4c702df6b6803])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c89 :
    checkPm1HalfCert 244
      0x418088400028901120a1085690812506079606190810d5a12a50489011410 10
      t_Table2Half_c89 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_89`. -/
theorem Table2Half_244_chunk_89 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x418088400028901120a1085690812506079606190810d5a12a50489011410 10 c = true :=
  ⟨t_Table2Half_c89, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c89⟩

private def t_Table2Half_c90 : NatCert :=
  (.branch 101
    (.branch 67
      (.leaf [
        0xed01ab01a101cb54024da0022a16072804])
      (.leaf [
        0xb5a1a303dfd04d032a2284750425113449046140edca0428a0071604,
        0x3b01cb5402abc902]))
    (.branch 107
      (.branch 73
        (.leaf [0xd9c702ec3c1b50048461ed0704])
        (.branch 237
          (.leaf [0xc75002ab3402433e2f0328223c03])
          (.branch 34
            (.leaf [
              0xe501b801ab0150d6021607c9033e2fec1b04])
            (.branch 208
              (.leaf [
                0xb801ec2f0225ab02408475033c07c91b04])
              (.leaf [
                0x2f3402d6c75003847561430428250716043e3cec1b04b8a9d94004,
                0xc9ab02e59a02])))))
      (.branch 62
        (.leaf [
          0xd628e5df04c984abce049ab826a3047566542204162507ed04,
          0x7a574803c7a96803e2113403])
        (.branch 217
          (.branch 37
            (.leaf [
              0xc901500189755403e5a06e032fec1b0c04])
            (.branch 110
              (.leaf [
                0xec01488902c99d1603758443032849ab03])
              (.leaf [
                0x202f50038475548904ab3c280316c99da0042a1b0cec046657434904,
                0xf101e5af02483902])))
          (.branch 110
            (.leaf [
              0xecc9ab03b6b5ca039d891126042261847504481607ed044943342504,
              0xd628027acb02a940dc03])
            (.branch 71
              (.branch 67
                (.leaf [
                  0xab01edd6020ccb028954021607af2804])
                (.leaf [
                  0xaf28dfd604d0f13416047554402204a3b52f890466ed072504,
                  0xdc01ab84023beb02cb570cc904]))
              (.branch 163
                (.branch 203
                (.leaf [
                  0xaf01ebdc023c3b02846661032a28252204])
                (.leaf [
                  0x3c3b02dc68dfe50454847566043957b65c04c91b0cce042a28252204,
                  0x4801eceb02d0af6103])
                )
                (.branch 208
                (.branch 137
                (.leaf [
                  0x4001c9c40225ab02b8a102391b3c0704])
                (.leaf [
                  0xc9c4b503685466033b26b8400457483925042fa12aec04840c1b0704,
                  0x7501ebdc023cab02])
                )
                (.branch 235
                (.branch 73
                (.leaf [
                  0xcb01840c02afdf5c033c392a1b04])
                (.branch 34
                (.leaf [
                  0x2f01c9ab025c4802161102261b0ccb04])
                (.branch 27
                (.leaf [
                  0x5401df7002aba90211af280348574003])
                (.leaf [
                  0x2028028466c9ab0440755754042fdfaf700448392a16042611cb0c04,
                  0xa9015c013c01])
                )
                )
                )
                (.branch 175
                (.branch 117
                (.leaf [
                  0xf10148013c3902262002dccac76804])
                (.branch 236
                (.leaf [
                  0x8401575402dccac768044948344304])
                (.leaf [
                  0xcb575403f12043038968dcca042a8439b604261b0cce044934486604,
                  0xed01c701ab3c02])
                )
                )
                (.branch 73
                (.branch 27
                (.leaf [
                  0x6101dfdc02c4c7b5ca049d8968a004])
                (.branch 92
                (.leaf [
                  0xc7c40284ed07038968ca03ec503c0c04])
                (.branch 137
                (.leaf [
                  0xcb01c701ed6102a1b6023c390703504dc403])
                (.branch 196
                (.leaf [
                  0xdc01cbdf6803842a39033cecce0c04])
                (.leaf [
                  0xed618403dc9d7a03504d390307b5a0032a3c0cec0468dfcab604,
                  0xc701a101cecb02])
                )
                )
                )
                )
                (.branch 37
                (.branch 160
                (.leaf [
                  0xb8017a01ce0c0254b602503b02cb75ec1b04])
                (.branch 161
                (.leaf [
                  0xc701614d02895468039a403b03cbc9ce0c04])
                (.branch 203
                (.leaf [
                  0x6101c7a90289b502504dc4039ab8403b04])
                (.branch 27
                (.leaf [
                  0x6101895402e5d6c4b504a99a6803403bb8c704])
                (.branch 199
                (.leaf [
                  0xce019a01b654027a2f02614d5c030cec897504])
                (.leaf [
                  0x502f02b6546803614d5c03b8409a3b04e5d6b5c4040cec758904,
                  0xa9017a01cec902])
                )
                )
                )
                )
                )
                (.branch 47
                (.leaf [
                  0xd6c7b83b045c5748ce047566542204c41607c904a99a40ed04,
                  0x8401e528029d68023c39ab03])
                (.branch 160
                (.branch 117
                (.leaf [
                  0xe2014801261102dccab8033c3b395004])
                (.branch 27
                (.leaf [
                  0x540148013b01e21102dccab8035722344304])
                (.leaf [
                  0x50e2dc03ed84546604b6cab80357483443040cec11cb043c222a3904,
                  0xce017a013b2602])
                )
                )
                (.branch 38
                (.branch 7
                (.leaf [
                  0xb6ab02f17a0250a102dcc768ca042254577504])
                (.branch 34
                (.leaf [
                  0xb501f17a02abc90268b602ede2160350a14803])
                (.branch 182
                (.leaf [
                  0xf17a02c93c02616602c750dc0348ed1603])
                (.branch 237
                (.leaf [
                  0xf101c701ab015701a1500268dc7a032a3c3903])
                (.branch 22
                (.leaf [
                  0xdf01c7017a01ab8402503c02cab5a10354666803])
                (.leaf [
                  0x2a01f1df02e250a103c9ab3c037a57483904c768cadc046184756604,
                  0xb5015401])
                )
                )
                )
                )
                )
                (.branch 117
                (.leaf [
                  0x5c4d4803e568c70320e2119d04d6b528c4043c393b5004a9cadcdf04,
                  0xf101b89a02c90702])
                (.branch 202
                (.leaf [
                  0x548466033c503b0320e22803574816340411ec0cce04072a1b3904,
                  0xab01e5d6027a5c9d03])
                (.branch 92
                (.leaf [
                  0xab3c3403e5d6c4280443846603500cec20049aa94022041607c9ed04,
                  0xf101c7b802896802])
                (.branch 237
                (.leaf [
                  0x4d503b03cb68b603a1577a0343349ddc042a223c39040c89201104,
                  0xc701f1ce0228ab02])
                (.branch 220
                (.branch 27
                (.leaf [
                  0x9a015401ab6102574802703b02c4112803])
                (.leaf [
                  0xa148570370614d03ab3cc903201128032aec39b604660c840704,
                  0xc401cb54029a3b02])
                )
                (.branch 17
                (.leaf [
                  0x3c393b034866ab03a9df9a6804a1b5d6b8042a841b07045754402204,
                  0xe501614d02c9c702])
                (.branch 27
                (.branch 64
                (.leaf [
                  0xf101ab018968df03c4b5d62804349de203])
                (.branch 223
                (.leaf [
                  0x5401ab61023b9d02c7b5c40357483403])
                (.branch 34
                (.leaf [
                  0xb8016801f1e202ab4802d6b5c4e5043b9d8903])
                (.leaf [
                  0xa99a0261700248ab0289546803d6c7b83b04b5c4e5280443349d03,
                  0x5701f1e202])
                )
                )
                )
                (.branch 34
                (.leaf [
                  0x504d4803ecabb6033b9d897a040716e203c90ccecb04d6b5a1c404,
                  0xf101b801e56802])
                (.branch 72
                (.branch 223
                (.leaf [
                  0x61019d3b02548402c7b5c403ec3c0cc904])
                (.branch 196
                (.leaf [
                  0xf101b80170015484023c3b0220ec0c03a99a6803])
                (.branch 104
                (.leaf [
                  0xb5016101f1ec023bd6b803840cc90328e22003])
                (.leaf [
                  0xc7b8a903f1e22003b65484039d9a3b03ec3c0cc904d6b5e52804,
                  0x706102])
                )
                )
                )
                (.branch 201
                (.branch 223
                (.leaf [
                  0x7a01610134012aa102544002503b3903])
                (.leaf [
                  0xe5d6280354896803b8a99a4004f134e220042ab6a1034d39503b04,
                  0x7a016101])
                )
                (.branch 223
                (.leaf [
                  0x61ab027a3b0216349d035484400350a1c4030c6657032aec3c3904,
                  0xce01c7b502])
                (.branch 226
                (.branch 59
                (.leaf [
                  0xb501a96802575402ec2a0c03ab61846604])
                (.leaf [
                  0x4d01d6c7b5035468020c57029ab8a940042a3cec39044361846604,
                  0xab017a01])
                )
                (.branch 57
                (.branch 181
                (.leaf [
                  0xf101a9016661025440029d9a68030cce2003])
                (.branch 64
                (.leaf [
                  0xf101a1019d0166680228d6c403ce0c892004])
                (.branch 104
                (.leaf [
                  0xf101c428020cce02b8a1d60361432003])
                (.branch 32
                (.leaf [
                  0xc70170016654029ab8a903e5c4d6a104])
                (.branch 196
                (.leaf [
                  0xce017001540143f102b8a99a030c896603])
                (.branch 214
                (.leaf [
                  0xf101a901700154019d9a026143020c896603])
                (.leaf [
                  0xc7019d0170015401f1ce02a1b8a903614302e5289a030c896603])
                )
                )
                )
                )
                )
                )
                (.branch 132
                (.leaf [
                  0x3c01b8a902571634039d9a6803e5b5c42804f1ec207a04d6c73b5004,
                  0xcb014d01])
                (.branch 196
                (.leaf [
                  0x70012a01ceab3c03cb5468036657433404b89a3b400420ec0c8904,
                  0xf101a901])
                (.branch 236
                (.leaf [
                  0x54014d0157433403e5d6b52804a9c7680370610716049ab83b4004,
                  0x9d01])
                (.leaf [
                  0x9d34432004b654cb6804162a0728040c896657049ab8403b04,
                  0xf17a0270614d03e5d6c7b504ab3cce03a9a15003])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c90 :
    checkPm1HalfCert 244
      0x2382492414e9001608a0b2400021004214962109123895a10856508421080 10
      t_Table2Half_c90 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_90`. -/
theorem Table2Half_244_chunk_90 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x2382492414e9001608a0b2400021004214962109123895a10856508421080 10 c = true :=
  ⟨t_Table2Half_c90, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c90⟩

end ForbiddenDifferences
