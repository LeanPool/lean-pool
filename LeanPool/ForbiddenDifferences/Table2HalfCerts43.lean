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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 43)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c187 : NatCert :=
  (.branch 180
    (.leaf [
      0xf2e3896b04c0251039040ae5586d04492ff120046c5d574804,
      0xf4aa026e500264468503])
    (.branch 213
      (.branch 110
        (.leaf [
          0x93014601ab19c9030a5b100389aa817e04])
        (.branch 170
          (.leaf [
            0xf101e56d02c985025b2f46031042190a04])
          (.branch 10
            (.leaf [
              0xab0193015701f44685032a896b0350b9202f04])
            (.branch 12
              (.leaf [
                0xf101af01ab0185015401816d0219e502105b46f404])
              (.branch 66
                (.leaf [
                  0xf101af0185017e012a012089026de5f4035b462f03])
                (.leaf [
                  0x85e502ab19c9038957546b046d5bf446042a931003b920502f04,
                  0xf101af01817e02]))))))
      (.branch 108
        (.branch 37
          (.leaf [
            0xf401b901eac90254aa02a0827ce504182f5003])
          (.branch 124
            (.leaf [
              0xc301aa5402eac94203f12f20b904102a1803])
            (.leaf [
              0xf485e5032aaa029673040346afa0c9041850202f045b84821004,
              0xeac302f1b9029dc002544202])))
        (.branch 4
          (.branch 107
            (.leaf [
              0x7e015001f4e502931002c0abc9ec042f58465b04])
            (.branch 47
              (.leaf [
                0xf801f4017e01e5e30210abc00354aa024293c9f204])
              (.branch 242
                (.leaf [
                  0xaf0158e502b9abaa03105b460385826e5004])
                (.branch 110
                (.leaf [
                  0x5801ec930289aa7e0310465b03e3c0abc904])
                (.branch 170
                (.leaf [
                  0xf1014201e58502c0ece303105b82035846c903])
                (.leaf [
                  0x2a89028582e50354429303e3c0abc90446f45b10045020b9ec04,
                  0xf801af017e01f15802])
                )
                ))))
          (.branch 37
            (.leaf [
              0x180aea1904f8aa6b89047c6d826e04f2ec1b0c045e9f908104,
              0xf401e3c902a0e50275549303502fb903])
            (.branch 55
              (.leaf [
                0x736e50032a8489037e9faa2d045df848180493f2751b046b57660c04,
                0xece302640a02b9b102439dc003])
              (.branch 93
                (.branch 130
                (.leaf [
                  0xb9aa02f2c9ec03b19daf03751b421604])
                (.branch 110
                (.leaf [
                  0xec0164019dc902b19ff203aa75960310c31603])
                (.leaf [
                  0x104202642f8503f4f1ecf20420501bb904967c6d7304a0afc31604,
                  0xe501c901aa7502b19f9d03])
                )
                )
                (.branch 159
                (.leaf [
                  0x898475030a64f103502f6eaf04576643580410394842042aec1b0c04,
                  0xab01f4e5026b20029316c903])
                (.branch 201
                (.leaf [
                  0x105402b17c908104502f206e0448392a180489f8aab9045e5b6d8204,
                  0x75016b01f4e5280364f102])
                (.branch 16
                (.leaf [
                  0xa028ea037cb17e03f8b9aa5004e549586d046b89570c046ef12f2004,
                  0xe301af0185640275f2ec03])
                (.branch 102
                (.branch 40
                (.leaf [
                  0x9d019001f12f023993025550857c04])
                (.leaf [
                  0xf15520038190937e042f5085032dea190a0446afa0160473826d7c04,
                  0x9d01f4e502c33c392a04])
                )
                (.branch 129
                (.branch 110
                (.leaf [
                  0xec019d015b0119ab0243c3750348461603])
                (.leaf [
                  0xc3547503f4e519036b57483904f12f2043042a0c1bec04af46a01604,
                  0x85015b01ab9d022d5002])
                )
                (.branch 117
                (.leaf [
                  0xb19085033c2dea28049d206b03467cafa0046482190a04182f506e04,
                  0x3901f4e50255f10248e302])
                (.branch 80
                (.branch 40
                (.leaf [
                  0xf101c001899d029390b103968443036b57f2e304])
                (.branch 242
                (.leaf [
                  0xab9d0296844303e5490a1904c346a01604])
                (.branch 73
                (.leaf [
                  0xf401ea01e30196012a8402c3b19003a09d6b8904])
                (.branch 195
                (.leaf [
                  0xf101ab9d02e5f40289576be304960a1903])
                (.leaf [
                  0xc09d4303ea0ae5039684ab03b1937e9004546b895704f119a01604,
                  0xe3012a01f44602])
                )
                )
                )
                )
                (.branch 144
                (.branch 110
                (.leaf [
                  0xec019d015516028489024843022849ab03])
                (.leaf [
                  0x55ab0254896b0357484943043c1b2a390428afa016040cec2f2004,
                  0xf1019d01f88402e5f402])
                )
                (.branch 40
                (.leaf [
                  0x64554396041bf2e3c0048493857c042f89b90c043918485704,
                  0xec01f8aa02b19d02f16e6b03])
                (.branch 110
                (.leaf [
                  0xf2ece38904494643580416969303b1c048ab04550a5b7e04,
                  0xaa019d01c38402ea64195e04])
                (.branch 177
                (.leaf [
                  0x49460282e5a003ec3c2d9604aa6b89540464730a190443f12f2004,
                  0xf401ea015501841bf803])
                (.branch 107
                (.leaf [
                  0xab3cec0343c049037e93c31b04166455960446587c5b042dea0a1904,
                  0xf40184012f015ee502])
                (.branch 150
                (.branch 47
                (.leaf [
                  0xf401ea019d017e01e3e502c339c0035442f203])
                (.leaf [
                  0x54420285f4e5032a39c3039d8920a00458495b4604e3c01bf204,
                  0xf101af017e01ea1802])
                )
                (.branch 10
                (.leaf [
                  0x85164603b9f88403439dc003a02f208904aa39574804932aec1b04,
                  0xc3015e01f4f202abe302])
                (.branch 22
                (.leaf [
                  0x58f402e3c0f8f204e57c5e6d04b93cecab0473432f20047e0c898404,
                  0xea018201aa5402])
                (.branch 47
                (.leaf [
                  0xf8c0e30393c38403ea3c19ab04575442f2049d6d5e7c047eaa483904,
                  0x5501f4e502])
                (.branch 124
                (.leaf [
                  0x544202f164432004ec3ceac30457e389f20418aa4839042d1b0cb904,
                  0xf801ab012a01])
                (.branch 195
                (.leaf [
                  0x2d4202f2f1e30385735503188920035748aab9045e19495804,
                  0xab9d02f4e55b03])
                (.branch 32
                (.leaf [
                  0xe3c0ab0385f446032dea3c19042a9384035b6de55e045742483904,
                  0xaf017e015401])
                (.branch 171
                (.leaf [
                  0x542d02574302e5aff40393855e032a8918036d5b6446041b7e0cf204,
                  0xf801f101])
                (.branch 27
                (.leaf [
                  0xea730254490285f402488957aa045b82a003586d5ee5044364554604,
                  0xf101af9d02])
                (.branch 87
                (.leaf [
                  0xaf9d029385840319f4e5033c2d2aec04465b6da0048273645e04,
                  0xf101f8ea02])
                (.branch 94
                (.leaf [
                  0x1801548402e3f1f203434602b9423c2d04f8aa394804ec2a0c8904,
                  0xf401a0017e01])
                (.branch 132
                (.leaf [
                  0x4201a09d0249e502f4f2ecf1041848c003645546af043c2dea1904,
                  0xaa017301])
                (.branch 72
                (.leaf [
                  0x54f202af9da0033c2d0cec046d5b82f404857364550458e5ea1904,
                  0xf101])
                (.branch 25
                (.leaf [
                  0x85016d015401b9f802439dc003932a39aa047e5b554604f2ec0c8904,
                  0xe301af01])
                (.branch 236
                (.leaf [
                  0x7e01544202afa09d0349584303f818aa0373826de5045b64554604,
                  0x8501])
                (.branch 70
                (.leaf [
                  0xea019d019301c0180282e57303b9423c390489f8e3f2042daa2a0c04,
                  0xf101])
                (.branch 170
                (.leaf [
                  0x85019d5802f2e3c003a082f1033c42ea037364554304495be56d04])
                (.branch 229
                (.leaf [
                  0x9d017e015489023c422d03f164554304f8c03918042a930cf204])
                (.branch 242
                (.leaf [
                  0x858202b93902af9da0032d183c0358495b6d044373645504])
                (.branch 85
                (.leaf [
                  0xea01e301b90149019d8902934202f4826d033918f8c0043c2d2a0c04])
                (.branch 109
                (.leaf [
                  0xe301b901af0185017e01540143f1022a39930318f88903423c2d0c04])
                (.leaf [
                  0x937e5b03b93c422d048582736404f8c01839045849f143042a0c8903,
                  0xf401ea01e3015401af9da003])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c187 :
    checkPm1HalfCert 250
      0x11614280020020902128c01a04902365028785069b1034c1280a5210b411410 11
      t_Table2Half_c187 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_187`. -/
theorem Table2Half_250_chunk_187 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x11614280020020902128c01a04902365028785069b1034c1280a5210b411410 11 c = true :=
  ⟨t_Table2Half_c187, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c187⟩

private def t_Table2Half_c188 : NatCert :=
  (.branch 107
    (.leaf [
      0x9895a70364502f0304b4d57504ea288bd0041c7c9f7e043ebb495804,
      0xec01b101e5a402dec94c03])
    (.branch 152
      (.leaf [
        0xa4d4c5da045d4904d5046e5c768504ea288b9f048e587c6d04,
        0xec01e5df02b1b402643b50034c1cdec904])
      (.branch 110
        (.branch 117
          (.leaf [
            0x9f018e0164012601c9bb025d28ea03dac5b1e304])
          (.branch 159
            (.leaf [
              0xc5018e01640126ec02c9bb58035dda897a04])
            (.branch 126
              (.leaf [
                0xea01e301cb26028e0402bbd55803c57adaec04])
              (.branch 213
                (.leaf [
                  0xaa012601c94c1c038e7a8903c5b6a7cb04])
                (.branch 236
                (.leaf [
                  0xd401bb01aa0164011c4c02b18e58035d28490404])
                (.leaf [
                  0xf2e3d42604eab4280404c5b6cbb1041c4cdec9047a89da5d04,
                  0xbb016401aaa7028e584903])
                )))))
        (.branch 167
          (.branch 124
            (.leaf [
              0xea01e301d401c9018f016c01640157012801])
            (.branch 109
              (.leaf [
                0xd5018f01c9b4028526027a57e3d404])
              (.leaf [
                0xdec94c03b16ce303a0b404d504657ad45704768b1c85042826495804,
                0xeae502a38e8f033b645003])))
          (.branch 122
            (.branch 159
              (.leaf [
                0x6401cec902df950258e526030c3e504d04])
              (.leaf [
                0xded5f803a4b695031c7ec94c048b04647604bc0cb1b404e5286d5804,
                0xce01eadfa003492602503e4d03]))
            (.branch 187
              (.branch 12
                (.leaf [
                  0x9f0164ea02a38e1c03dac595f804afe528a004])
                (.leaf [
                  0x64504daf04eccb26f204a028b49f04c5dad4950457cee36c04,
                  0xeae502b1a38e03aa75f8035d7e1c03]))
              (.branch 212
                (.branch 109
                (.leaf [
                  0x8501ecb402c4af3e03aa20bcb904])
                (.leaf [
                  0x851c8ea3047664ea04045828d020044c3eafc40468e57c8b04,
                  0xde01a001aa5002496c02bcb4b9ec04])
                )
                (.branch 32
                (.branch 159
                (.leaf [
                  0xc90195017501e568028ec4025d57025c4d3baf04])
                (.branch 124
                (.leaf [
                  0xea01e3014d01cba49503c4c902a15d5c0375576cb604])
                (.leaf [
                  0x851cdec904ea04d55d0468e56d8b043b4d8eaf047e576cb604,
                  0xc401b1015ca102a495e30375b4cb03])
                )
                )
                (.branch 159
                (.branch 101
                (.leaf [
                  0xda01c901a3013b01758f02dfd04d5804])
                (.branch 143
                (.leaf [
                  0xec01df01c901af01640158014d0147013b01])
                (.branch 77
                (.leaf [
                  0xf101c9019501e5680275ec025d8957ce04])
                (.branch 62
                (.leaf [
                  0xc9018e0175016401e568df039526a3035d57ce03])
                (.branch 88
                (.leaf [
                  0x6801c4af02dac59503ce0cec8904645c4703])
                (.leaf [
                  0xf1a38e03685dda03e5c44726045cd0dfc5042f6450af0457ce0c8904,
                  0xc901953b0275ec02])
                )
                )
                )
                )
                )
                (.branch 208
                (.branch 137
                (.leaf [
                  0xa10195016401c91c02b4b17c034cc44703])
                (.leaf [
                  0xc94c1cc404f2eca17504955ddae3047c264765046c0c577e04,
                  0xb40168018eb102642fa303f8aa3b03])
                )
                (.branch 101
                (.leaf [
                  0x3b4d02b9b1bcda048bde1c850404a0eab404497e6c7504762858d504,
                  0xf8e302dfcb024cc902a3a18f03])
                (.branch 88
                (.branch 170
                (.leaf [
                  0xf2018564024c1c02b4a00403c5e3ec03b68f6803])
                (.branch 182
                (.leaf [
                  0xf801ce018501afa0024c1c020464020cf2e38904])
                (.branch 185
                (.leaf [
                  0x8501f2e302afa0027e4c1c03046402c58fa15c04])
                (.leaf [
                  0x46402eccbb403a1a047c4048fdaa49504e30c89f204bccec55c04,
                  0xf801af018568027e4c1c03])
                )
                )
                )
                (.branch 137
                (.branch 196
                (.leaf [
                  0xf1015c01ead502a495cb036d4902b4b17c0404])
                (.leaf [
                  0xdec98503e54749030428ea760495cbc5b604644d50af041c4c6d7c04,
                  0xf101a401d5b4b1035ca102])
                )
                (.branch 143
                (.leaf [
                  0x853b644d04ea0428df04497e4cc904bcb9b1b4041c6d8b7c04,
                  0xcb017601afa00247aa02ece3ded504])
                (.branch 203
                (.leaf [
                  0x474c02f8e3d5de04f18ea3a004045d284904c4504d64041c8b6d7c04,
                  0xea01afa102853b027e7602])
                (.branch 124
                (.leaf [
                  0xeac9f20328c4024d3e2f0c04aa95daf804ece3cebc04576ca1b604,
                  0xf16402a4c50275b9025d5c02])
                (.branch 196
                (.leaf [
                  0x75ecce03df686d03a495da038bead5b4040449575d040cf2e36c04,
                  0xb17e02f12f02f85c3b03])
                (.branch 227
                (.leaf [
                  0xa08bb403a3a150038576df68044c1c7e75048eaf4d2f04ea28046d04,
                  0xb60164014901aab902])
                (.branch 77
                (.branch 108
                (.leaf [
                  0xf101aa01c91c02e568b903b404ea8b04])
                (.leaf [
                  0xde1cc903f8955d0328e58b6d04f1ecceb90404ead5b404a17e577504,
                  0xb10168014901aaa402])
                )
                (.branch 236
                (.leaf [
                  0x1c5d02a3a495034c49577e0464855c3b0428a0dfaf0404768b6d04,
                  0xf8aa02b18e02e56802])
                (.branch 109
                (.leaf [
                  0xf1bcc50385262f037ec9b40357f20cce04da95aab9043e5ca1b604,
                  0x4701afa402f8d55d03])
                (.branch 92
                (.leaf [
                  0x75de1c03f12fa3038bb404d5045095dab904e528494c04f20c6c7e04,
                  0xb101a4016801eac902])
                (.branch 126
                (.leaf [
                  0xcebcc503af3e3b03ea04df03f850b9da04a38ef12f0447e58ba004,
                  0xd501a4016801268502])
                (.branch 160
                (.leaf [
                  0xb9aa5003761c85035d496c03b1bcb6da04f2263bf804ce0c755704,
                  0x6401c5a402de4c02])
                (.branch 185
                (.leaf [
                  0xf2c9de033e4caf035d6ca103263b4903768b1c8504ead5042804,
                  0x6401dfc502a38e02])
                (.branch 73
                (.leaf [
                  0x68b602eab4f803afaaa4a104ceb10cf2041c85768b04dabc95df04,
                  0xde01c501645002])
                (.branch 175
                (.leaf [
                  0xea0402ce472603c5bcdab604761c850375d5f8f2046c0c575d04,
                  0xde016801f1a302])
                (.branch 242
                (.leaf [
                  0xaa018e013e4c47035d042803a364502f041c85768b04b695dadf04,
                  0xe501c501b401])
                (.branch 182
                (.leaf [
                  0x64f1a303dec94c03f8aa503b0426ce0c03d50428ea04768b1c8504,
                  0xe5018e01])
                (.branch 12
                (.leaf [
                  0xf83b02f1df8e03d564a3034ce528ea04a4dac595046885768b04,
                  0x1c01a14702])
                (.branch 133
                (.leaf [
                  0xf1bc02ce75aa03473e4c032804d5b404a495c5da04a1576c5d04,
                  0xf8ea02])
                (.branch 218
                (.leaf [
                  0xa16c028e3b0276c9024726ce03a32f6403de4c1c750428ea048b04,
                  0xb401])
                (.branch 108
                (.leaf [
                  0xdfbc02c91c0204eab403503baa034c3e4703a38ef12f0468e5768b04,
                  0x2601])
                (.branch 139
                (.leaf [
                  0xb1015d0126013ec502a3a4a103dfbcf12f04aa7557ce0450f83b9504,
                  0xc901])
                (.branch 223
                (.leaf [
                  0xc901a4015d1c02473ea103263bf803b1b4ce036450a3034c577503,
                  0xd501])
                (.leaf [
                  0x26f83b9504ea76d504043e2f50a1041cdec94c04b4b1bcce04,
                  0x8e01c5a4025d2802aa75570364f1a303e5684703])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c188 :
    checkPm1HalfCert 250
      0x1061428c4314a301a52849b8120ca2054607930318132804800814110001010 11
      t_Table2Half_c188 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_188`. -/
theorem Table2Half_250_chunk_188 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1061428c4314a301a52849b8120ca2054607930318132804800814110001010 11 c = true :=
  ⟨t_Table2Half_c188, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c188⟩

private def t_Table2Half_c189 : NatCert :=
  (.branch 107
    (.leaf [
      0xe1c0ec0398959a034c1cd6033c2d049f04c37e931b04f0401f9604,
      0xed01b401a7a402641602])
    (.branch 152
      (.leaf [
        0xd4c5c048046e85735c04b42d0416042a3ce1c3041ff0409f04,
        0x6401edec02a4da028270024c1cd603])
      (.branch 27
        (.branch 214
          (.leaf [
            0xc5019a019601110189480282706803549f4003])
          (.leaf [
            0xeb68a09a04a4d4c595041185827304dcb589aa04961ff04004,
            0xf7019f540264c40248bc0270af4c03]))
        (.branch 72
          (.leaf [
            0x3c2d0cec04b5c46485048fa495b604afa0b4c3048273686e04,
            0xf2019a01dcd6eb037011f703549f4c03])
          (.branch 159
            (.leaf [
              0x16932a39040c11ecce04b5af64c404da68897a04425c476504,
              0xeb01c50170f702e1dcd6038f6e9503])
            (.branch 92
              (.branch 150
                (.leaf [
                  0x9a01f2c0027ec302eb896803d6c41ced04])
                (.leaf [
                  0xe1ecc0031604ed03a42db9da041f1c937e04f0c4d6eb043c0cb4c304,
                  0x9501824c02409a02f2896803]))
              (.branch 101
                (.branch 147
                (.leaf [
                  0xf001e301a00402b91102b54cc0038f18daf804])
                (.branch 180
                (.leaf [
                  0x85014c01f0ed02daa702a18f02e3e1c0031f111c03])
                (.branch 195
                (.leaf [
                  0xe3018501f0ed028f1802b9a7bc03a196021f1c1103])
                (.branch 150
                (.leaf [
                  0xc001a0017e0111e3028f180285b502bc2aa70354ed1c03])
                (.branch 28
                (.leaf [
                  0xf001a10104a002cbbcb9a704e3c0e1038f18f8da04])
                (.branch 218
                (.leaf [
                  0xed01a10111018540024cb502e11ff07e04a0041603])
                (.leaf [
                  0xf8e31103ed544003c04cb50318041603cbbcb9a7042a1ff0e104,
                  0xa0018f0185017ea102])
                )
                )
                )
                )
                )
                )
                (.branch 170
                (.branch 112
                (.leaf [
                  0x8f011c01649a023c0402f2e3c0ec0442b6d4c504])
                (.branch 64
                (.leaf [
                  0xf201e101b6d4024c8202160402c5ece3036e3c688f04])
                (.leaf [
                  0x4c1c16036e68739a0482e1641f04c0e3d4f20404a0b4c304,
                  0x8f018501f0ed02423c02f7ecc5b604])
                )
                )
                (.branch 236
                (.branch 110
                (.leaf [
                  0x4001d47e02160402d6b54c1c04f01fdc6404])
                (.leaf [
                  0x7e4c1c03afa09a4004180416035442d495047368827004f064c4d604,
                  0xf801b58502a48f021fdc02])
                )
                (.branch 196
                (.branch 180
                (.leaf [
                  0xdca402c039028968f20395e3dad404])
                (.leaf [
                  0x3c049603cbc039037082680342549395042a2d18da04ce0cf2d404,
                  0x7e01dca4029a4002f8e38903])
                )
                (.branch 149
                (.branch 22
                (.leaf [
                  0xa17a02f04002b5e1c00373688203ce0c89f204])
                (.leaf [
                  0x89687af204b54cc3c0041fe164dc042db40c2a048573827004,
                  0xf001a101ce1102043902ed401c03])
                )
                (.branch 180
                (.leaf [
                  0xa78968eb04f7e31147048fa1a4f204dc641fd604dac5d47a04,
                  0xed01856e024c1c02f0e1c03904])
                (.branch 57
                (.leaf [
                  0xce3ce1104962da1a404738570400454a789680464d6b5eb04,
                  0xf701edf202dcda02a082024caf9a03])
                (.branch 110
                (.leaf [
                  0x897ae3da04d61c4cb504c5d4cbf704f01f64dc04a7f27e9304,
                  0xed01e101b61102c3c0400396160403])
                (.branch 195
                (.leaf [
                  0x8f182d03851cf71104a7bcf203ebdcd61f04b6d4a1a404b968897a04,
                  0xed01e3014247029673f003])
                (.branch 212
                (.branch 22
                (.leaf [
                  0xe101a7b5029a40f003bcb93c0382736803])
                (.leaf [
                  0x68a7b9034c1cb5039a40a0af042d182a3c04f064961f048573827004,
                  0xed01bc011101e10402])
                )
                (.branch 167
                (.branch 31
                (.leaf [
                  0xed018501e3c002a004028f7a18034c739a03])
                (.branch 22
                (.leaf [
                  0xf7d6028f3c02827a029a40f07304e3c0e103])
                (.branch 64
                (.leaf [
                  0x8f01e3e1024cd60282117a032d183c0404])
                (.leaf [
                  0x96e102f7e37a034c9a02422d3c0318c0f00385118270047364d60404,
                  0xa0018f01ed1c02])
                )
                )
                )
                (.branch 214
                (.leaf [
                  0x2d96021670110354424093043c6847032a0c89f204c58f18da04,
                  0x9a01b67e02827a02f8c0e303])
                (.branch 150
                (.branch 122
                (.leaf [
                  0xc0019a017e01bc2ab60354ed1c03a070b503])
                (.branch 137
                (.leaf [
                  0xc001af01ed1c02b642c503859a027047f703])
                (.branch 182
                (.leaf [
                  0xdc019a8502f2e3c0031ced02afa07003])
                (.branch 242
                (.leaf [
                  0xebdc0218c502479a02851c1103afa070b504])
                (.branch 112
                (.leaf [
                  0xc0014201ebdc028f9a021c5402bce3022a18c503])
                (.leaf [
                  0xed7e02bce302425402dcebb503f711851c0447a09a68042a18c503,
                  0xc001af018f01])
                )
                )
                )
                )
                )
                (.branch 242
                (.leaf [
                  0xe1a0b5031f1c400347b92d3c0404ebdc034caf7016041182736404,
                  0x9a8502dac5b61804])
                (.branch 17
                (.leaf [
                  0xc04cb5037ea12d039a68a0eb0442935440042af0e1038f18dac504,
                  0xed01bc01dca4023c0402])
                (.branch 218
                (.leaf [
                  0x4c7e02ce420c0385931c1604e1a082b504479a7364041ff0407004,
                  0xafa102ed04eb03])
                (.branch 235
                (.branch 147
                (.leaf [
                  0xf701c0f802afa402474c023c2d8f1804])
                (.leaf [
                  0x474202f8c0e103f7851c4004af164c7004a418cbc5042a3c0c2d04,
                  0xbc018f017e015401])
                )
                (.branch 71
                (.leaf [
                  0x8582b503dc0416037e0c8903f8c0f0e104a48fc51804401f1c9304,
                  0xed01bc01af01cb5402])
                (.branch 147
                (.leaf [
                  0xf7e3ce039aaf4c03b92da403f018f8c0048f687a8904047364dc04,
                  0x3c01b5a08203])
                (.branch 240
                (.leaf [
                  0x851c023cb9cebc044c82b5032d041603b6a4c5f7048f89687a04,
                  0xe301cb01a1a002])
                (.branch 197
                (.leaf [
                  0xb98968034c7e02043c2d0c041f1c1603739a406404a0b5827004,
                  0xed018501e1af02])
                (.branch 137
                (.leaf [
                  0x1c4c023c04e103a1b6a4f7049a64af03422d1f16047385704004,
                  0xed018201cbc002])
                (.branch 225
                (.leaf [
                  0xed16024c739a037aa14203f71c4085042da4188f04bc0cb9cb04,
                  0xce01b66802])
                (.branch 22
                (.leaf [
                  0xf8c00282b5027ea1029a7340037af7e303ce3c0c8f0468b9cbb604,
                  0xbc01a4015401])
                (.branch 64
                (.leaf [
                  0x7e012a1802e3cebc03b5824c03cbb9687a04a48fa1b604043c2d0c04,
                  0xf801])
                (.branch 45
                (.leaf [
                  0xa001dc7a02c0f80264af021cf702bccee3039a857368044c8270b504,
                  0xed01b601])
                (.branch 104
                (.leaf [
                  0xf8ed02cec002a142021804022abc0c034cafb5031f1c7e03a4e3f703,
                  0x6401])
                (.branch 181
                (.leaf [
                  0x7e01f8e3022abc0204730254421f03cba4f7037a8f1803b9ce3c0c04,
                  0x9a01])
                (.branch 247
                (.leaf [
                  0xc001bc018f01ed5402a082022a180264af9a037e734c0342b93c0c04,
                  0xdc01])
                (.branch 12
                (.leaf [
                  0xdc01a001c0f80285649a031f541c03b6a418037aa1af034c73708204,
                  0xed01])
                (.leaf [
                  0x7e704c033cbcb9ce0485826473042a1c1f03b6a48f180442a17a03,
                  0xdc01cb5402afa09a03f8e3c00304ed02])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c189 :
    checkPm1HalfCert 250
      0x185380a14504839127084938568822444094930101011851200240099421010 11
      t_Table2Half_c189 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_189`. -/
theorem Table2Half_250_chunk_189 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x185380a14504839127084938568822444094930101011851200240099421010 11 c = true :=
  ⟨t_Table2Half_c189, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c189⟩

private def t_Table2Half_c190 : NatCert :=
  (.branch 4
    (.leaf [
      0xc9c0abec04a77e989504b8401ff0042f5b4c460461931cde04,
      0xf6013101c7a4023e5002f4e59a03])
    (.branch 31
      (.leaf [
        0xd5c07c0398a7950361078403ed9a8bd004b4c3ec1b045b49374c04,
        0xf401a401eac902503e2f03])
      (.branch 76
        (.leaf [
          0x50d002640a40f004b42d3cd5042234e13104a7ec1b930495b8c7a904,
          0xed01a4019801b1f602])
        (.branch 213
          (.leaf [
            0x503e0231409a0381989503342f5b460407190af004ed1c937e04,
            0xe101f4e502c9ab02a7a402])
          (.branch 91
            (.leaf [
              0xa4958103c34f31b8041b98a703224340c004c92d3c9604d6c7ea1904,
              0xd001f00702ecab02])
            (.branch 64
              (.leaf [
                0x7cf402bba72f03ea28d6d0049895907e0416c91b2d0434e1ab3c04,
                0xa401ec5002f6250703])
              (.branch 34
                (.leaf [
                  0xdec907ed0464c3f61604504f5ed6043e2fec1b040af0907e04,
                  0xe501b8019801b1ab02a7a49503])
                (.branch 126
                (.leaf [
                  0xa4e502c0abec03312f43bb04c75e4fd6043c963719048b9aa9d004,
                  0xf4011601eab802503e02])
                (.branch 49
                (.branch 25
                (.leaf [
                  0xed01a7a402c02502503eec0398819503])
                (.leaf [
                  0xabeac90398a79503c0499f8104503eec1b04c75ee5d00425162d9604,
                  0xf401a401ed07f603])
                )
                (.branch 150
                (.leaf [
                  0x1cf4029abb4903501b3e2f0407edde0d0428e5d6d004c3b84fa904,
                  0xa7014601eac702c0b102])
                (.branch 25
                (.leaf [
                  0xb1c3c003503e2fec049895810361758493044625344304ed9aa9bb04,
                  0xb85502de0d02a7a402])
                (.branch 195
                (.leaf [
                  0xab553403490a8103a7983e2f04de071c0d04505ec7d004f0e5d67c04,
                  0xf401ed012d01a49502])
                (.branch 73
                (.leaf [
                  0x50c75503611cde03a7a49503ec3c2db404ed0d071b04e164ea9004,
                  0xf0b102f48b02988402])
                (.branch 94
                (.leaf [
                  0xa495a7030a3c2d03f48b1c03983e2fbb044634f62504ed07c91b04,
                  0x9a011601ecab02438402])
                (.branch 237
                (.leaf [
                  0xa7a402b42d28033c50950346433e2f04ab553734040ae1908104,
                  0xf4019801c0b102c76402])
                (.branch 180
                (.leaf [
                  0xdec00d03a4e5d0031c4fb803f625644604983ea7bb04e10ac7d604,
                  0xf001f495022f5002])
                (.branch 225
                (.leaf [
                  0xf4d03703751c02502f2d03bb3e98a7042825071604e50d7c9a04,
                  0x9f01c9840295a402])
                (.branch 13
                (.leaf [
                  0x614f02ec502f032d3c2803a495b8d604a7983ed0042564554604,
                  0x8b017501f0b10237c902])
                (.branch 208
                (.leaf [
                  0xf625ab039f901c0381644f5504ecc92d3c0484071b93047cf0b1c004,
                  0x75012f01b89502])
                (.branch 240
                (.leaf [
                  0x98a79503614f84032d253c033746f4a9041c167593043e2fec1b04,
                  0xa4018b0150013401])
                (.branch 70
                (.leaf [
                  0xbb989a03c0b18103d6c75095042d3cea0a0484ab61de04a71b759304,
                  0xec011c01e5a402])
                (.branch 147
                (.leaf [
                  0x9f2da40364505503bb433e2f043c28ab2504f437a99a04c7d60aea04,
                  0xe501c0b802])
                (.branch 192
                (.leaf [
                  0x1cf402a7982f3e0416073703d6c7a495049a556450042d28ea0a04,
                  0xe50184013c01])
                (.branch 85
                (.leaf [
                  0xbb612f03e5d6f4039095a403283cea2d04de1ca903751b98a704,
                  0xec01b10184f602])
                (.branch 28
                (.leaf [
                  0xf6b13403ec2dea038195a4039a50640398a73e2f0428ab373c04,
                  0xbb018401e5c702])
                (.branch 234
                (.leaf [
                  0x98a79503de617503b125341604507c9a031bf6078404433e2fbb04,
                  0xf401a401])
                (.branch 222
                (.leaf [
                  0xf4e502502d0264f602a7a49503983e2f1b0428810a4f043437253c04,
                  0xb801b101])
                (.branch 55
                (.leaf [
                  0xa01a495b8038b9f02ec502d0361433ebb04d6c7644f04751b98a704,
                  0xb1018401])
                (.branch 100
                (.leaf [
                  0xb8a49503b17c9f0375ab8403f4e52803bb3e98a7042d3cec1b04,
                  0xc90702])
                (.branch 60
                (.leaf [
                  0x2f01b11602a4e5d60398a790036143847504c7b8a94f047c8b9abb04,
                  0xf401])
                (.branch 187
                (.leaf [
                  0xf4e5029f9002ab25b103c7d69503ec502d03f607841b04814f0a2804,
                  0x7501])
                (.branch 40
                (.leaf [
                  0xb801907c02ec3e5003f634b103a4a995c70475618443042f1b98a704,
                  0xc901])
                (.branch 132
                (.leaf [
                  0xb801f48b02b1341603ec3e2f03c70ae5d604a49f902d049aa9955004])
                (.branch 27
                (.leaf [
                  0x9f01614302a9f4029081a495043425abb104e59a8b7c04c7b80a4f04,
                  0xd601])
                (.branch 79
                (.leaf [
                  0x9501ecc9ab03e58b7c0343347503a49f2d0307f62516043e2f98a704])
                (.branch 124
                (.leaf [
                  0x614302ec2dc903b8a995a4043475ab0398a73e2f04f625071604])
                (.leaf [
                  0xb1819f9004e5d6c70a04503e2fec0434f6251604b8a9a49504,
                  0xab012d01a7980207c902f48b9a0343617503])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c190 :
    checkPm1HalfCert 250
      0x5134224061028909120a908569081250200012482192495092a1249a402490 11
      t_Table2Half_c190 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_190`. -/
theorem Table2Half_250_chunk_190 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x5134224061028909120a908569081250200012482192495092a1249a402490 11 c = true :=
  ⟨t_Table2Half_c190, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c190⟩

end ForbiddenDifferences
