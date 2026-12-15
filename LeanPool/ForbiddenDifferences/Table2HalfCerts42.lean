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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 42)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c183 : NatCert :=
  (.branch 211
    (.leaf [
      0xa995df033e3b390396550a040468eb6e650493b44054042d1b0c3c04,
      0xa4016b01982f02c32802])
    (.branch 226
      (.branch 180
        (.leaf [
          0x64017a680226d602a7a495033e394d3b04])
        (.leaf [
          0x2da402961964035493a795043e394d3b04a037c340040c1b043c04,
          0x6101d6bc027a6802a92602]))
      (.branch 101
        (.leaf [
          0x614da0032b112503a75493cb043b554640040aea192804160437b404,
          0xc301b99602f4dfbc038fa102])
        (.branch 175
          (.leaf [
            0xf72b2620049339bcc50473ea19040447d9b668042d1b0cb904,
            0xcb96028954028f3c02f1ebdc8204])
          (.branch 71
            (.leaf [
              0x542b400a04dfbc2f89040cb493cb042537f1dc04ea28190404,
              0x8f01ebd602c31602968202c53ba403])
            (.branch 235
              (.leaf [
                0x2b540a40048f395cc50411262f20041628c33704b41b0ccb04,
                0xdf550293bc02f7a4a9033c2d9603])
              (.branch 47
                (.leaf [
                  0x3c960a03d9a968032b16253904d6a4953b0493b4405404ea19280404,
                  0x5501f4e502c5c302aa6b5c03])
                (.branch 203
                (.leaf [
                  0xf125168804ea0a042b0420826e5004281937a004dc55736404,
                  0x89013c01614d02a9a18f0346403b03])
                (.branch 32
                (.leaf [
                  0x3b4d395c04dc0ae5d60493c35440043c2d04190495a4d9a904,
                  0xea01a10168b60246f402961688b404])
                (.branch 220
                (.leaf [
                  0x46c3a0033b394d0354b695032b11192804960c93b4041b8f3c6e04,
                  0x6101f4bc022da1028826f703])
                (.branch 136
                (.leaf [
                  0xa18fa4c504b9aa983904a0df68e5041b3c0c2d04bcb6a79504,
                  0xf4014d01c304023b46022b0a544004])
                (.branch 160
                (.leaf [
                  0x960a7364042b26251104b6a4c5d9043c8f1b39042d0cb9aa04,
                  0xf77a02bcf402503b0254a79303])
                (.branch 223
                (.leaf [
                  0x3b3e5003f7262b11048f7a98390496736140042d3c0c1b04,
                  0xb9015401a1a40282640a031693c3b404])
                (.branch 17
                (.leaf [
                  0x4d39bc03c53ba4950454c33740041ba18f6e042db4043c04,
                  0xf4013e0196936103a968a703ea0ad6e504])
                (.branch 57
                (.branch 169
                (.leaf [
                  0xf101e501890161015554022d0c9603d628190a04])
                (.branch 10
                (.leaf [
                  0x68014601b46102268902f7a1f403a7a495d904])
                (.leaf [
                  0x8968540361826403d6a1f7f40495a4d9a7045540b49604e528731904,
                  0xf1014601ea2d02260c02])
                )
                )
                (.branch 62
                (.leaf [
                  0x37c3b45404bcf4d6e5042d96251604b9a495aa04ea28190404,
                  0xa90193010a64027a6b68032b26f703])
                (.branch 150
                (.leaf [
                  0x463b02895468a70428d6e5f404501b8f6e042bf7d92604b6c56b5c04,
                  0xf17a024dbc02eac3a903])
                (.branch 84
                (.branch 214
                (.leaf [
                  0xa9017a012516f103614d82038f3c0c1b04])
                (.leaf [
                  0x3b264dd9048219f4f1043c500c1b04a9a4a18f04ea04736404,
                  0x6101f77a02251602e5bcb903])
                )
                (.branch 143
                (.leaf [
                  0x55463b40042b04251604b9bcaad6042837c3b404190a736404,
                  0xea01f7f402a7930282614d03])
                (.branch 59
                (.leaf [
                  0xf7a1a90393bc0c032825162b041bb6a798041982f4e5043704c3b404,
                  0xf101610168b902ea0a02])
                (.branch 169
                (.leaf [
                  0x897a98033c252803c5b65c4d042b0af10316192d1b046b0cb9bc04,
                  0xd60155019361026ee502])
                (.branch 185
                (.leaf [
                  0x2b406103c5a1f7035546251604264d5cd904042837c304190a736404,
                  0xea019301f48202])
                (.branch 188
                (.leaf [
                  0x82687a03ea192b0346c33703a1502d1b040a736440042825160404,
                  0xa4016101550126f702])
                (.branch 4
                (.leaf [
                  0x89987a035095025c6b2603e568826e044dc5b6d90493a7aaa104,
                  0xa4016101f4f102464002])
                (.branch 161
                (.branch 40
                (.leaf [
                  0xf101950161018968024d0c0240556403])
                (.leaf [
                  0x8968024d0c2603ea37c33c0473b4618204402b0a19041625556404,
                  0xf10195014601])
                )
                (.branch 25
                (.leaf [
                  0xf7b6a4c5046e500c0355462503aa9398950468897a6b04a7d95c4d04,
                  0x2601c36102])
                (.branch 40
                (.leaf [
                  0x6889026ea49503646140031b0c4d5004c55c7a6b04d9b698a704,
                  0xf701aa930255f102])
                (.branch 247
                (.leaf [
                  0xea0a026889a703463716c304b4617382044d505564042d3c1b0c04,
                  0x6e01aa9302])
                (.branch 12
                (.leaf [
                  0x5546027a826803a4d6e50395c5b6d9042516f137044061736404,
                  0xf4015c01ea2b02])
                (.branch 100
                (.leaf [
                  0x37012bd902b43c2d03897a6baa0426981b03f4e56e6804c5b6a79504,
                  0xa4019301])
                (.branch 27
                (.leaf [
                  0x8901c5f102aaa4950382686b0361402bd9042555463704d6e50a7304,
                  0xf401ea01])
                (.branch 115
                (.leaf [
                  0x4d01f4f1023c2d02d9262b03c346371604aa897a9804c5b6a79504,
                  0xa4019301])
                (.branch 217
                (.leaf [
                  0x8901f4e50250aa025546251604ea0a2d036b6e82f1043cb4c33704,
                  0x9301])
                (.branch 130
                (.leaf [
                  0x554602ea3c02c5b65c03d6aaa4034026022d2b1625049893a79504,
                  0x8901])
                (.branch 149
                (.leaf [
                  0x5c01ea2d02554d0261c3b40389687a6b0440e52b0a044637251604,
                  0xf101])
                (.branch 241
                (.leaf [
                  0x89014601b69302e5d6a4033c68025c4d2603502daa036140c3b404,
                  0xea01])
                (.branch 170
                (.leaf [
                  0xea01610126016e68025546251604c5b64d030ae5402b043cb4c33704])
                (.branch 55
                (.leaf [
                  0xa401610126d602c5a793030a2b02506e2d037a68899804b66b5c4d04])
                (.leaf [
                  0x55461625047a98896804b4936140040aea3c2d04b66b5c4d04,
                  0xf401c3012b01a7a4c503506e0226d6e503])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c183 :
    checkPm1HalfCert 250
      0x920c2492480828125086930168830404084932103120c15a80a9610a421410 11
      t_Table2Half_c183 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_183`. -/
theorem Table2Half_250_chunk_183 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x920c2492480828125086930168830404084932103120c15a80a9610a421410 11 c = true :=
  ⟨t_Table2Half_c183, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c183⟩

private def t_Table2Half_c184 : NatCert :=
  (.branch 108
    (.leaf [
      0x2f1802c768eb6504c3842ada04968b047c04b8971f100431a99abb04,
      0xdf013e3b02b4544203c9c07603])
    (.branch 180
      (.leaf [
        0xa1f104f042f583ebb04485ddae3046ddf686b04b8c76e6504,
        0xf201eb0176c00298395703a4953b03])
      (.branch 31
        (.leaf [
          0x3e2f9865046b5df8da04688b7c760495183b6e04e30c1b6604,
          0x9a01f2a40284580204df02ecc0c9c304])
        (.branch 93
          (.branch 187
            (.leaf [
              0xec01b19f02c76e02109602f275421b04])
            (.branch 110
              (.leaf [
                0xa901ecc9029875f2039fb1c30310229603])
              (.leaf [
                0xecc99603982f3e03a43bb8c704751b42f2048b227c6d04c397a99a04,
                0xdf01b101eb10029f7602])))
          (.branch 192
            (.branch 110
              (.leaf [
                0x58312803987e9384049604550a04])
              (.leaf [
                0x6beb686504df9a3128043e3b58550442939895040a3c2d0c04,
                0x7e015401c7a4022f2a0296048403]))
            (.branch 4
              (.branch 110
                (.leaf [
                  0xda01580140103103ece3c9ab04987ef29304])
                (.leaf [
                  0x97b865c7042aec2f3e049a31401004e33b6bf2045442989504,
                  0xf801a401937e0268da02ab58c903]))
              (.branch 16
                (.branch 110
                (.leaf [
                  0x2801ecda02c9bb58039fb1e30398757ef204])
                (.branch 242
                (.leaf [
                  0x95018b28023eda02bb2fdf037c6d765804])
                (.leaf [
                  0xa4953b038b289f032f9865bb04757e570c043ef8dae3047c766d5804,
                  0xb101ecc902df6b6803])
                )
                )
                (.branch 88
                (.leaf [
                  0x96daf848046e68656b043c182d9f0442939895042aec0c1b04,
                  0xeb9a027e3902f2a4e3035440c303])
                (.branch 150
                (.leaf [
                  0x2fdfbb0342542803f26be33b0418392a1b044fa99a310468eb656e04,
                  0xc7b802b17ec3033e7602])
                (.branch 110
                (.leaf [
                  0xdaece3033448ab03bb43c9c3040a4f4055049fb19081043184759304,
                  0xa95e02f2987e03222802])
                (.branch 49
                (.branch 242
                (.leaf [
                  0xab012d01c76d5e033e9702da189503])
                (.leaf [
                  0xecabc9039f815e6d04989597033b2da4180457420c65041bf8dae304,
                  0xc7017e016b68023e2a02])
                )
                (.branch 195
                (.branch 101
                (.leaf [
                  0xe30176015e0122df0234ab02183b020a815503])
                (.branch 59
                (.leaf [
                  0xab01982f022257020a8102df6876034834664204])
                (.leaf [
                  0x22df022f2d18037668c7033ee398eb040a7c5581044857664204,
                  0x5e01f26b02ab340295a402])
                )
                )
                (.branch 66
                (.leaf [
                  0xbb97a903f8189f03ece3da3e04558b9a22044fb8eb3b04686d7c7604,
                  0xdf01847e02c75e022f2a02])
                (.branch 101
                (.branch 129
                (.leaf [
                  0xdf018b0154013b012a01c9ab0275344303])
                (.branch 85
                (.leaf [
                  0x2801f8e302b19018da049375842a04])
                (.branch 132
                (.leaf [
                  0xdf018b0134015e3b020a280218b19f9004])
                (.branch 147
                (.leaf [
                  0xda01ab0143df029fe3020a28023bf81803])
                (.branch 159
                (.leaf [
                  0xdf013b01c9ab022ada024f0a0275344303])
                (.branch 40
                (.leaf [
                  0xf801c9e3023475023b40430318da90b104])
                (.leaf [
                  0x2a01540a02abe3027ec9760318dab1900443342275043b5e4f4004,
                  0xf801df018b01])
                )
                )
                )
                )
                )
                )
                (.branch 118
                (.leaf [
                  0x54f29803223439030a3c2d0c04a4b8953b04e3b15766042a1bda1804,
                  0xf84802ec2f025eeb02])
                (.branch 34
                (.leaf [
                  0xb1ab97032fec3e035e4fb83b04907e9895046b48da18041b0cf2e304,
                  0xf801a401eb6802c90a02])
                (.branch 177
                (.leaf [
                  0xc9c70a55048475985404433e2fbb043c2dec1b0495b8eb3b04,
                  0xf801a4018b2802df6b6803])
                (.branch 152
                (.leaf [
                  0x344302c7a4b8a904da6b2a48049f5e7c6d040a2d3c28044f3b405504,
                  0xdf018b01ecc9ab03])
                (.branch 59
                (.leaf [
                  0x90810a038b68a903ec2a1bda04549f280348345766040c84937e04,
                  0x7501df2f02c997ab03])
                (.branch 102
                (.leaf [
                  0x3e392a036d908103eb9a8bbb042d3c0a280497a9b895047e9f557c04,
                  0xc7a402df2f02934002])
                (.branch 129
                (.branch 187
                (.leaf [
                  0xc701ab75022d540248396b5704ec1b0c2a04])
                (.leaf [
                  0x5475022f2d02396b02b8c79703a98b9a680448574334042a0c1bec04,
                  0xdf01c9ab02eb3e02])
                )
                (.branch 147
                (.branch 187
                (.leaf [
                  0xf801abe302c70a55033c2d289f04576bda1804])
                (.leaf [
                  0xa4e302df689aa9042f433e03550ac7b8045718da6b043c2d289f04,
                  0xf801eb016d01ab9702])
                )
                (.branch 85
                (.branch 42
                (.leaf [
                  0xf801eb01a997026d68bb03a490e39504])
                (.leaf [
                  0x3c28022fec0248f839036d68bb0390a495036b0cf2e3041b2d18da04,
                  0xeb01a99702847502])
                )
                (.branch 218
                (.leaf [
                  0xab97a903f27e0cc9046d5e289f04433475034fb8c70a047c8b9abb04,
                  0xeb01400139012f01])
                (.branch 159
                (.leaf [
                  0xdf6b680339ab84033e2fbb03c795b8a9044857344304ec2a1b0c04,
                  0xeb01c90175014f0a02])
                (.branch 10
                (.leaf [
                  0xab843903a495a9035748433404f2ec2a75048b9a68bb043e1bf8e304,
                  0x2f01eb5e02df6b02])
                (.branch 27
                (.leaf [
                  0x5e9002ab9728034334eb0357544f4004bb687c6d04959ab8a904,
                  0xdf018b01c7a402486b02])
                (.branch 187
                (.leaf [
                  0xab3c2803f8f275037e9095034f8440540418394857042dec0c2a04,
                  0xe36b02c75e02])
                (.branch 87
                (.leaf [
                  0x2fdf02ab8402905e02ec3eeb032d2a3c28048b686d7c0497a9b89504,
                  0xf8019a01c7a402])
                (.branch 132
                (.leaf [
                  0xc75e02486b023c2802ec3e2f03a4902d18049a8b68eb0497a9b89504,
                  0xf201df013401])
                (.branch 149
                (.leaf [
                  0xc92d02f26b6803483934ab043e4043034f285e6d042fec0c2a04,
                  0x75018b7c02])
                (.branch 107
                (.leaf [
                  0xc7a4023e2f029a8b2803437534035e907c03ecc93c2d04b84fa94004,
                  0xab017e01])
                (.branch 40
                (.leaf [
                  0x342f02b8a9a4033e434003f8483918047c68c7eb04c90cf2e304,
                  0x9001ec7502])
                (.branch 117
                (.leaf [
                  0xdf2f02c797c9038beb7c68043c393e03a4902d18044fb8a99a04,
                  0xe34802])
                (.branch 235
                (.leaf [
                  0xdf6d02544002c93c02907ef203ab97a903f8483918042f2a0c2d04,
                  0xa401])
                (.branch 169
                (.leaf [
                  0x54013c3402f2e3c903432f3e037c907e03f8184839042d2aec0c04,
                  0x6d01])
                (.branch 45
                (.leaf [
                  0xc701df43029a9702f8e33e03ab393448048b6d7c68045eb84f4004,
                  0xf201])
                (.leaf [
                  0xc7b8a4033cabc9038b9a7c68047e343948044f5e6d90042a0cec3e04,
                  0x97011801544002f8e3f203df432f03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c184 :
    checkPm1HalfCert 250
      0x10418088400028909120a1085e908125060796061b0810d5a12a50489011410 11
      t_Table2Half_c184 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_184`. -/
theorem Table2Half_250_chunk_184 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x10418088400028909120a1085e908125060796061b0810d5a12a50489011410 11 c = true :=
  ⟨t_Table2Half_c184, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c184⟩

private def t_Table2Half_c185 : NatCert :=
  (.branch 93
    (.leaf [
      0xa32f023baaaf03754216de04cba4c5d9046d227cf4041b47b95004,
      0xc401f2ec02dfd0028beb02])
    (.branch 108
      (.branch 167
        (.leaf [
          0xf40131010401d4420207a3023b1850035b8b1c7c04])
        (.branch 217
          (.leaf [
            0xb9015b012a01544202f4afaa03047c8403182f5003])
          (.branch 80
            (.leaf [
              0xd4012a01f48b68038407040354311c03bc5cdf03])
            (.branch 244
              (.leaf [
                0xb9013b0131012a182f03040784035442d45c04])
              (.leaf [
                0xd4424703a31c07c404312fdf03da84bcb90404eb8b7c04182aaa5c04,
                0xd0015b016854023baf02])))))
      (.branch 117
        (.branch 80
          (.leaf [
            0x701e3a48103f468df03908b1903d95cbcc504])
          (.leaf [
            0x9081a4e304c40755af04193c2d18047c68f44704dfbcc5d904,
            0xeb4f02da4802a32f02d08b025c393b03]))
        (.branch 147
          (.branch 80
            (.leaf [
              0xd50168012b01a4e302f4df1903ce5cd9035766430404])
            (.branch 4
              (.leaf [
                0x2f01f8e302f4c4a30368dab903af3ba403ce5c47d904])
              (.branch 185
                (.leaf [
                  0xd901af01e3d5026df4024355df032b19a303185c3b03])
                (.branch 59
                (.leaf [
                  0xd501ce012f01684702c42ba303da665703d019dff404])
                (.branch 218
                (.leaf [
                  0xeb01d06d022f4302475cce03c455af03192ba303])
                (.branch 208
                (.leaf [
                  0xf801eb01a355c4035766e303683c47032f2d1803])
                (.leaf [
                  0xf8d56603df6df468045755430347ce5ce304193c2d1804d92bc4a304,
                  0xeb01a4012faf02])
                )
                )
                ))))
          (.branch 167
            (.leaf [
              0x3c393b032d1816d504507c5e550440311cde042204192b04,
              0x4f01a30702e3d48103434257038b5bf46d04])
            (.branch 57
              (.branch 244
                (.leaf [
                  0x5401d9ce02432f02a4902d0366e30c03815e554004])
                (.leaf [
                  0x19d0df03c4a1ebd904e38190a4045b8b6d7c0455404f5e04,
                  0xaf01f2ce02a343022d0c2f03da68546604]))
              (.branch 222
                (.leaf [
                  0x2d2204190481c5d4b604554f503b042a1b47a104dacbb9aa04,
                  0x3c01afa402a32f02eb68f4035c48cebc04])
                (.branch 27
                (.branch 85
                (.leaf [
                  0xeb012b0190d4026df4680348bcaa03d0a4c5d904])
                (.branch 217
                (.leaf [
                  0xaf018101540143015bf4024857aa03906d5e7c04])
                (.leaf [
                  0x90814f5e04dfd0bcc504af3ba4aa045431402b048bf46d7c04,
                  0xa301eb680248d4025bc40222574303])
                )
                )
                (.branch 72
                (.branch 124
                (.leaf [
                  0xf201c4013c014f54022f2dec0c04d0a4d9b604])
                (.branch 244
                (.leaf [
                  0x90013c01b68454033bd9a403555e81032f0c2d03])
                (.branch 34
                (.leaf [
                  0xa3015bc402f2a49003ec0c2f033b4f5e0368b6eb03])
                (.leaf [
                  0x3c1902f281a403908b5b6d042fec0c2d04df68d9b604553b5e4f04,
                  0xeb01d0af02845402a3c402])
                )
                )
                )
                (.branch 132
                (.leaf [
                  0xa3c455160418aa3ba4041c198bf404d95cdfcb04473c2d5004,
                  0x9001ec2f0268eb02d0af5e0357f242d404])
                (.branch 170
                (.branch 43
                (.leaf [
                  0xc5016d015543023c68022fecb603d4f2e3d504])
                (.leaf [
                  0x7c5b5e6d04c5b6d4420440318bd9040719a31c04225504d504,
                  0x4f01683c02d016022f4302f2e3ec03])
                )
                (.branch 217
                (.branch 4
                (.leaf [
                  0xe3017e01f4af02b9f8025442025b2f50032aecf203])
                (.branch 45
                (.leaf [
                  0xf8014301f4af02816d025766e3f2045b7c5e5504])
                (.branch 80
                (.leaf [
                  0xf40154012a01d54302191602817e90035766e3f204])
                (.branch 102
                (.leaf [
                  0x3c01f4af02906d022f2a02161902557e817c04])
                (.branch 129
                (.leaf [
                  0xd501af0154015bf402574302ec2a0c2f04191602])
                (.branch 144
                (.leaf [
                  0xf801540143013c01f4af02165755032fec2a0c04])
                (.branch 87
                (.leaf [
                  0xf8d502f4af023c19022f2aec036d5b5e7c04])
                (.branch 213
                (.leaf [
                  0xb901af017e0154011942026d5bf4032a2f0c03])
                (.branch 12
                (.leaf [
                  0xf801af01540143016df402191816037c5e5b5504])
                (.branch 85
                (.leaf [
                  0xf46d02b94202f8e3f203183c19032f2aec03])
                (.leaf [
                  0x5401f8e302f4af02432f02b93c42035e6d7c5b04181619032aecf203,
                  0x7e01])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 4
                (.branch 182
                (.leaf [
                  0xce01f4af025b50024031a31c04f2e3f83b04])
                (.branch 161
                (.leaf [
                  0x5b01cebc02f83be3035440311c0468cbb9da04])
                (.branch 197
                (.leaf [
                  0xaf01f27e02314002b9476803a3502f035b1cf403])
                (.branch 242
                (.leaf [
                  0xdab902af5c021c4002a3312f035b47c45004])
                (.branch 71
                (.leaf [
                  0xa3017e01f8da02cbbc2f03af3ba40354311c4004])
                (.branch 218
                (.leaf [
                  0xc4017e01ce42022f5b02af3b5c034031a31c04])
                (.leaf [
                  0x2abc02afa43b035bc4f4034031a31c04ecb9502f0442ced45c04,
                  0x7e01f8e302cb685403])
                )
                )
                )
                )
                )
                )
                (.branch 66
                (.branch 244
                (.leaf [
                  0x31017e0702f8e3d5032f2a18033b5e5503])
                (.branch 124
                (.leaf [
                  0xd0014f01f8e302c40702cb2f18032adaecbc04])
                (.leaf [
                  0x68dfcb03a3312f03eb3b4f5e042aecbcda04228b1c6d04c407af5504,
                  0xe301d0017e5b0218f8d503])
                )
                )
                (.branch 218
                (.branch 85
                (.leaf [
                  0xeb016d015cd0022fa1021c2b1903f20cce03])
                (.leaf [
                  0xf20cce0316c4070343312fa3048b7c475b044f3b5eaf0440192b1c04,
                  0xeb017e01d06d22035ca102])
                )
                (.branch 85
                (.branch 188
                (.leaf [
                  0xf81802ebd4026d68022da4a1031c2b1903])
                (.branch 203
                (.leaf [
                  0xeba102906d023c2a02f866e3032b191c03])
                (.branch 236
                (.leaf [
                  0xa40168011c6d02f85cd4032bd00219189003])
                (.leaf [
                  0x2bd002f86618031cf4190390e3d4f2042ab65cc5042f2d0cb904,
                  0x6d01ebce02a4a1023c6802])
                )
                )
                )
                (.branch 124
                (.branch 87
                (.leaf [
                  0xf801c4012d013c0702d0a4c5032fbcec2a04])
                (.branch 197
                (.leaf [
                  0xf2014f013c014340021607022fb92d0c04])
                (.leaf [
                  0x3c0702a4d0cb03f866e3f20454b65cd404162d2a1804b90cecbc04,
                  0xce01c4a1024f4002432f02])
                )
                )
                (.branch 182
                (.branch 28
                (.leaf [
                  0xf8d502af5e02ce0cf2e3043c2d503b04])
                (.branch 213
                (.leaf [
                  0xaf01ce0c025bf4023140026d3b500307192b03])
                (.branch 25
                (.leaf [
                  0xf801ce01af015b014331020cf2e366046d503b03])
                (.leaf [
                  0x2d1602f866e3f204908b6d5b04073c0c032b403122045e4f503b04,
                  0xce01f4af0243a302])
                )
                )
                )
                (.branch 45
                (.leaf [
                  0x57f2e3d404814f405e04cebcc55c045b8b6df40443311c6604,
                  0xf801eb6802d0afdf03a3c40703])
                (.branch 102
                (.branch 161
                (.leaf [
                  0xdf0116013c3b02cecbd00390816d03408b2b1904])
                (.branch 208
                (.leaf [
                  0xebc402403b022fa302473c2a0390817ed404])
                (.leaf [
                  0x6d908103dfaf2f0347c4f4033c3b5003402b8b1904ce5ccbd404,
                  0xeb017e01a4a3022a1602])
                )
                )
                (.branch 212
                (.leaf [
                  0x314302a307c41604ecbc2a3c04af228bf4044f6d5e500440192b1c04,
                  0xd0015b01180168b902])
                (.branch 208
                (.leaf [
                  0xc407eb032fa3a10390811803ec472a3c044f40311c04570ce3f204,
                  0x7e5b02685402f83b02])
                (.branch 28
                (.branch 185
                (.leaf [
                  0xdf01a101e3d5f2035eaf0218c53b5c04])
                (.branch 227
                (.leaf [
                  0x5e013c1802dfcb6803afa1502f04])
                (.leaf [
                  0xd55e0268473c03a481f203af2fa150045cc53b1804eccebccb04,
                  0xf801eb01df01570c02])
                )
                )
                (.branch 242
                (.leaf [
                  0x8b6d2203c55c180307dfaf03a32f4331045b47c450045e402b1904,
                  0x1601eb4f023cb902])
                (.branch 80
                (.branch 34
                (.leaf [
                  0x7e01cb6802160702e3a49003ce5cbcc504])
                (.branch 43
                (.leaf [
                  0xce01d54302f468df03a490e303cb5cc5bc04])
                (.branch 197
                (.leaf [
                  0xd501f468027e570231430207160240198b03])
                (.leaf [
                  0xcebc02d543022a16070340318b0319f4df03a481e3900454575ccb04,
                  0x7e016801])
                )
                )
                )
                (.branch 43
                (.leaf [
                  0x473cce03afa12f03a490e3036ddf68f4045cc5183b04b90cbcec04,
                  0xf801eb01cb01d54302])
                (.branch 92
                (.leaf [
                  0x2f430268f4eb0390816d4f044031228b04ec0c3cb904190716a304,
                  0xd501c401a4017e01])
                (.branch 244
                (.branch 24
                (.leaf [
                  0xe3015e0154017e070243314003b9ce0c03])
                (.leaf [
                  0xceb9025e3b02312f02f8e3d503434057032a073c0c04c5a4908104,
                  0x7e0154011601])
                )
                (.branch 60
                (.leaf [
                  0x7ea1028b6d02c4165b03cb545703a3432f03e390a4c5045e4f40af04,
                  0xf801eb01df01])
                (.branch 144
                (.leaf [
                  0x47010cce02af3b0254cb6803a316c407044340225704ec2aa12f04,
                  0xf801eb01df01])
                (.branch 197
                (.leaf [
                  0x6d5b02ebb968035716027e0c0703a343312f04475e4f031940228b04,
                  0xd501af01])
                (.branch 235
                (.leaf [
                  0x7e016ddf02475b02d5a316032a0cbc2f045754402204a481cb1804,
                  0xf801af01])
                (.branch 47
                (.leaf [
                  0xa4017e015457028b684703c4071603816d22033bf8e30319405e4f04,
                  0xd501ce01])
                (.branch 87
                (.leaf [
                  0x680181f80231df02a4af02ec2abc03a31907035b478b033b6d5e03,
                  0xd501c401])
                (.branch 34
                (.leaf [
                  0xf8e302a17e025e5b02cbbc0c03a30716c404a4183b03ecceb94704,
                  0x68014f01])
                (.leaf [
                  0x2a0cbc035b6d8b03a48118cb045e4f403b04190716a304b9ceec4704,
                  0x7e01685402f8e3d503c4afa1034331df03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c185 :
    checkPm1HalfCert 250
      0x1141808c63148301240849a000908125020314078b1818d1a02ac041b401090 11
      t_Table2Half_c185 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_185`. -/
theorem Table2Half_250_chunk_185 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1141808c63148301240849a000908125020314078b1818d1a02ac041b401090 11 c = true :=
  ⟨t_Table2Half_c185, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c185⟩

private def t_Table2Half_c186 : NatCert :=
  (.branch 235
    (.branch 27
      (.leaf [0xc5bc02afa9a4036d96900355df583704])
      (.branch 144
        (.leaf [
          0xf801a9015501cb5c02660c023c47022fafdf03])
        (.leaf [
          0xafa4a903cbbc5cdf042f0c8f036dc0e1c3046618dac50437d596b404,
          0xf80158550293f2023c4702])))
    (.branch 62
      (.branch 144
        (.leaf [0xf601d6ce02a9f4df037a666b6804])
        (.leaf [
          0xf0c018660437d5c3a9047a6bd4f204d6bc95aa041f10f69604,
          0xa401930164e102ceb9b403f468df6d04]))
      (.branch 107
        (.leaf [
          0x90f0c0033c509503554346580498a71b2f0437b4c3d504961fe11004,
          0xf66402ec9302d6f402bba4a903])
        (.branch 27
          (.branch 223
            (.leaf [
              0xf001a43b0288821f039690736404])
            (.branch 220
              (.leaf [
                0xa001f4bc02968802465890033baf9503])
              (.leaf [
                0x88735543046889cabb04af4637a904d695a43b041f64969004,
                0xf0015801d4c502f4aabc03a0826d03])))
          (.branch 220
            (.leaf [
              0xf88f66f20446c3a0af04e3c0d590040c93cbec04183c6e9504,
              0xf4bc029688b4034d3b5803b6a14703])
            (.branch 144
              (.branch 71
                (.leaf [
                  0xf601cb01afd602660c02f8893b03432fdf03])
                (.branch 223
                (.leaf [
                  0xce01a101667a02f8503b033c0c65ec04])
                (.branch 101
                (.leaf [
                  0xf801f4cb02a0a102554d3b03f643ca03])
                (.leaf [
                  0xbbb65c03ca43f603ec0ccecb04667a896804554d503b046eafa12f04,
                  0xf8013c01f4d602a9a002])
                )
                ))
              (.branch 47
                (.leaf [
                  0xa43bf20393c3c503e11f6dd60495f447a90466c0e3f80410f63c9604,
                  0xf001da6802ce5caa03d5b45503])
                (.branch 149
                (.branch 67
                (.leaf [
                  0xce0168014d01376d02a17a5c030cec89f204])
                (.branch 100
                (.leaf [
                  0xc001a1015801b4ce02103702687abb030c89f2ec04])
                (.leaf [
                  0xce0cb403a17a5c031ff06dbb0489ec66f2045837558804c3f6108204,
                  0x4d01e14602d5c002687302])
                )
                )
                (.branch 150
                (.branch 223
                (.leaf [
                  0xc3c0026547028f185003e33bf27a04])
                (.leaf [
                  0xc3a046af048f18506e04a768bba904d4897a3b04b64d5c4704,
                  0xf4580265d602e3c0f203cac5bc03])
                )
                (.branch 169
                (.leaf [
                  0xce3c6e035543f003b693cbd4047aecdab904c55c183b04f2980cbc04,
                  0xf6014d01d66d02e38966f804])
                (.branch 71
                (.leaf [
                  0x3758df03afa43b03bc930cb404f01f6dd604daf8186604f6e1c0c304,
                  0xd501cbc502108243038f89f203])
                (.branch 102
                (.branch 223
                (.leaf [
                  0xa1013ba4021f9302cec33c038882735004])
                (.branch 175
                (.leaf [
                  0xce01cabb0282736d03d493cbb6043cf61f03])
                (.leaf [
                  0x46f43703a4bba10355881f034dd4b65c04a0c3e1f604503b6dd604,
                  0xca01827302ce3c0293cb02])
                )
                )
                (.branch 223
                (.leaf [
                  0x3b7a0282881f1004988ff818046573645004b4ce0c3c04c0ece3f204,
                  0xf001d5c302b9a402a19302])
                (.branch 59
                (.branch 236
                (.leaf [
                  0xf001ca01a0018837028f986803821ff61004])
                (.branch 203
                (.leaf [
                  0xf0e102a18f02658802d537a0031f10f68204])
                (.branch 130
                (.leaf [
                  0xf001ca019301dab902cec0028fa1b6030cbca79804])
                (.leaf [
                  0x881f02a18f02c3a0b43704b9a7b66804c0e110f60498bc0c9304,
                  0xf001f4da02ce6502cad502])
                )
                )
                )
                (.branch 101
                (.branch 246
                (.leaf [
                  0xe301a18f02554d02cbb41803b9a7bcda04])
                (.branch 16
                (.leaf [
                  0xcb01f8e302584d02a18f02a0b4d503bcb9a7da04])
                (.leaf [
                  0xf44658038fa102f8f0c01804551f43e104b9a7bcda0437c3b4d504,
                  0xe301ca0193cb02a04d02])
                )
                )
                (.branch 203
                (.leaf [
                  0x8f89f8038858bb036d4637a0043c10f6e10473826e50041f43645504,
                  0xf001a101e3d5024daf02])
                (.branch 188
                (.leaf [
                  0x687a8f0350a1af0318d5c0f804a037466d041f10885504f643648204,
                  0x5801d4a402f07302c3e102])
                (.branch 195
                (.branch 161
                (.leaf [
                  0xe3015801f073024d1802b96889031f885503])
                (.leaf [
                  0xb9aaa703f01f55038fd4f2a404887350d60418b65c4d0468987a8904,
                  0xe301f46e02ca5802])
                )
                (.branch 213
                (.leaf [
                  0x897ab9680488e11f1004a15cc58f044daf506e040caa98a704,
                  0xf001ce01a40193b602f4466d03])
                (.branch 80
                (.branch 187
                (.leaf [
                  0xb401f4f202a0463703c5e3d4ce04f6e1109304])
                (.branch 242
                (.leaf [
                  0xca01b4011f015cc5b6034637a003e14310f604])
                (.branch 246
                (.leaf [
                  0xb401a401e3d4ce0368987a89045cc5b6a704])
                (.branch 197
                (.leaf [
                  0xf401f0e102b43702988968a004431f461004])
                (.leaf [
                  0xf44602cec00293b602a037b4037a5ce3d404a7688998041f43e11004,
                  0xf001ca01a401])
                )
                )
                )
                )
                (.branch 152
                (.leaf [
                  0x5c6e02ecb43c03d4dac5c00455886473044637f46d04431fe11004,
                  0xf0018201a4d60258f602])
                (.branch 225
                (.leaf [
                  0x5837f403da18b6a404bb7a68034d0c6e03aa89b9a7045cc5d48f04,
                  0xce01a1f20273b402])
                (.branch 92
                (.leaf [
                  0x555802f2c0f003dab98968044637f46d043cb40cec04431ff61004,
                  0xca0193018201d6a402])
                (.branch 137
                (.leaf [
                  0xf0d67303c5b6a4a1044d826e035837f46d04466455af04431ff61004,
                  0xc00193013cb402])
                (.branch 110
                (.leaf [
                  0xf064d6037af2d4035846375504b6a7cabb04e3ecdac5041f10f64304,
                  0xc001b401aa9302])
                (.branch 167
                (.leaf [
                  0x7ae3d403b4a082038f3c180355647388045846376d041f43f61004,
                  0xf401c001f0d602])
                (.branch 16
                (.leaf [
                  0xbb586d03aaa40264af4d03e3ecce0c0468dab6b904d48fa17a04,
                  0xf201c501a001b4f802])
                (.branch 180
                (.leaf [
                  0xf0c0bb03f646f4034dca5803e3c57ada04d6641f6d04d48fa4a104,
                  0xaa01f26802])
                (.branch 218
                (.leaf [
                  0xbbca0282738803f20cf003d6afa0a1045846376d045543641f04,
                  0xce01f69302])
                (.branch 161
                (.leaf [
                  0x4d8202f8f0c0180488557303b93cce0c045846376d041f6443f604,
                  0xe3016801])
                (.branch 246
                (.leaf [
                  0x6d011801b9aad6034d55af03e3ecce0c04b6c5d4a404bb688f7a04,
                  0xf2018801])
                (.branch 242
                (.leaf [
                  0x58ca02d6afaa033c1802b9bbb60382736d03a055463704641f438804,
                  0xc501])
                (.branch 109
                (.leaf [
                  0xf8e302884302ecb69303af554d0318aa7a033cb9ce0c04a48fd4c504,
                  0xca01])
                (.branch 136
                (.leaf [
                  0xec01ca6802aaf802a04d0246f402a4e3d4033cb9ce0c048f18b6c504,
                  0xf001])
                (.branch 197
                (.leaf [
                  0x3c01f4af02bb435803b90caa03738268031ff064d604a037465504])
                (.branch 175
                (.leaf [
                  0x1801ec9302ca5802f8d4e3c0041f824303b9bb68b604ce0c3c8f04,
                  0x7301])
                (.branch 185
                (.leaf [
                  0xe30193017382028fd402f018c003a0463703ca584d031f64554304,
                  0xf401])
                (.branch 212
                (.leaf [
                  0xf001ec01aa01a001cabb023c1802f4584637047382680355641f4304])
                (.branch 67
                (.leaf [
                  0x93014d01f8e302687a0237a002f4d6aa033cecce0c04b6a4188f04])
                (.leaf [
                  0xf4d6aa034dca5803738268033cecce0c044655641f04b6a48f1804,
                  0xf8019301a037027ae302bbf0c003])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c186 :
    checkPm1HalfCert 250
      0x155180a94704c291a5086930169830404086970112120c85880800089011000 11
      t_Table2Half_c186 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_186`. -/
theorem Table2Half_250_chunk_186 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x155180a94704c291a5086930169830404086970112120c85880800089011000 11 c = true :=
  ⟨t_Table2Half_c186, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c186⟩

end ForbiddenDifferences
