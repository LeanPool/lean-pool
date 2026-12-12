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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 22)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c94 : NatCert :=
  (.branch 115
    (.leaf [
      0xc7b9a403af46a0b5044d2658033c2d188f04da7a57890437dff1d004,
      0xca019d01e3cec003])
    (.branch 208
      (.leaf [
        0xab254c03dcb8f003a32fb564042d3c654704da1857c0043b26896b04,
        0xc4016801e39f02])
      (.branch 163
        (.leaf [
          0xf018ea9f0465ce5703af3b3e5c04da68dce50428042d3c04,
          0xe301df01b947024c37254604])
        (.branch 220
          (.branch 40
            (.leaf [0x8f014701e3c057034d3b6e1804])
            (.branch 24
              (.leaf [
                0xe301c4a00258ab029aaf4c0346114703])
              (.branch 71
                (.leaf [
                  0x8f5702af3b02d59fc003ab195803])
                (.branch 76
                (.leaf [
                  0xe31102a0d5028f6e3c2d0458263b03])
                (.branch 110
                (.leaf [
                  0x4601261102ab195803d59fc0e304])
                (.branch 160
                (.leaf [
                  0x11018f3c2d03e3c05703583b2603])
                (.leaf [
                  0x9a0157011901e3c0ab03208f0246af11033c2dd59f04584d3b2604,
                  0xc401])
                )
                )
                ))))
          (.branch 160
            (.branch 87
              (.leaf [
                0xe201ca01a40164012611020ab802503c2d3b04])
              (.leaf [
                0xf00a64038fda7a03c04c254304b911cee204583b26b804503c2d1804,
                0xe301ca0165a402]))
            (.branch 101
              (.branch 40
                (.leaf [
                  0xca01b9018f01e3c0023b43024d18da03])
                (.branch 25
                (.leaf [
                  0xe301ca01b9018f01463b024dda02c0d5254304])
                (.branch 67
                (.leaf [
                  0xe3018f010a01b99f02ea37ab034dda1803])
                (.branch 234
                (.leaf [
                  0xca01b9018f013b4d0246251103e3c0da03])
                (.branch 37
                (.leaf [
                  0xe301b501f00a028fda02b99f023b4d1803])
                (.branch 24
                (.leaf [
                  0xe301cab502b911024cab02df58374604])
                (.leaf [
                  0xcab502da8f0211b9020a04024cab023b4d02e3d59fc004df46375804,
                  0xf001])
                )
                )
                )
                )
                ))
              (.branch 110
                (.leaf [
                  0x9fe3c003463758a9042689119d04432504d5044cea192804,
                  0xab01cab502da7a02f00ad66404])
                (.branch 40
                (.leaf [
                  0xe3ce57c00450dab9034d5c3e3b04caa9c74704897a6b8f04,
                  0xb8019d680218a402f164432f04])
                (.branch 71
                (.branch 24
                (.leaf [
                  0xf101af01ab016dd602b5438203df58253704])
                (.branch 88
                (.leaf [
                  0x890182010401d6afb503da8fa403f0c09f03])
                (.branch 223
                (.leaf [
                  0xb501ab018f010a013ba402d59f820357f0c003])
                (.leaf [
                  0xb52faf036dc09f03898fda035704254304ab19823704ead60af004,
                  0xf101d501a43b02])
                )
                )
                )
                (.branch 88
                (.leaf [
                  0xb9ce8903b54cc0038f3c68da0464c4afd604042d189f045c117a6b04,
                  0x8201e3a402f09a02])
                (.branch 175
                (.leaf [
                  0xca43d5036d68c703ce57e3c00426208f89049f198203043c2d1804,
                  0xeaab02f1dab903])
                (.branch 130
                (.branch 24
                (.leaf [
                  0xca01e3ce029d9a02d6b9c4034625df03])
                (.branch 143
                (.leaf [
                  0xf001ca01b9013b01e3c002462502df04ead604])
                (.branch 59
                (.leaf [
                  0xda01ce01f0ea02c4b902ca04df0325c05703])
                (.leaf [
                  0x4601a4e3da03c4f0d6039d5c2603ca9adf03ceb95789043c2d042504,
                  0xea01c001])
                )
                )
                )
                (.branch 143
                (.branch 100
                (.leaf [
                  0xb901dfca02e3c09f03374cab03])
                (.leaf [
                  0x3b4d02114602d59fc0e304f00ad66d04ca042543043719ea4c04,
                  0xdf01b501b9ab02])
                )
                (.branch 100
                (.branch 218
                (.leaf [
                  0xce01ca0137ab02b826029f9d4c03])
                (.branch 137
                (.leaf [
                  0xe501c001b8a4023c2d9f03ab374c03])
                (.branch 185
                (.leaf [
                  0xca01e3c00237df022618029d4c3e03])
                (.branch 227
                (.leaf [
                  0xb8019d01374c0268cadf032d183c03])
                (.branch 107
                (.leaf [
                  0xe501c0013e01b8a4023c2d9f03ab374c03])
                (.leaf [
                  0xb8013e017a570268dfca03a42d180326cee50337ab3c039fc04c9d04,
                  0xe201])
                )
                )
                )
                )
                )
                (.branch 223
                (.branch 24
                (.leaf [
                  0xc7b502e3ab0211ceb9039d4c3ec404])
                (.leaf [
                  0xa49fb903b53e4c03f00ac70357cee3c0043b502d3c042611c49d04,
                  0xd501ab017a01])
                )
                (.branch 24
                (.leaf [
                  0xabe3029d9a6803b8d66dc704433eb5ca0411e2ceb9044625374c04,
                  0xf101a901e5c402])
                (.branch 157
                (.branch 185
                (.leaf [
                  0xe301b5014dca02a93746030a19ea03])
                (.leaf [
                  0xf1ce02a4b80257e3da033746a903ea0a2d3c044dca2f0319e5d6c704,
                  0xb5015001])
                )
                (.branch 185
                (.leaf [
                  0xe3c002caa99a03ea19b5034d5c3b2604466d374c0404d5254304,
                  0x3e01f00a02])
                (.branch 76
                (.leaf [
                  0x897a68030a04025cce11e204503c2dda04cab8a9c704266be33b04,
                  0xf001d501a401])
                (.branch 59
                (.leaf [
                  0x9fd5022fb5ca0319f00ae5042557c0031120f1e204a904ea3704,
                  0xc401ceab02da6802])
                (.branch 107
                (.leaf [
                  0xf0c09f0337e59a0346433e2f043c04d52504a4c7b8a904d60a19ea04,
                  0xab01502d02])
                (.branch 229
                (.branch 37
                (.leaf [
                  0x9f018901b8a9025c7a02504d3e2f04])
                (.branch 47
                (.leaf [
                  0xab015c57029f3c0403d5b8a9c004])
                (.leaf [
                  0x4601578902504d025c7a11039f3c2d0404c0d5b8a904f143203e04,
                  0xca01ab01])
                )
                )
                (.branch 234
                (.branch 17
                (.leaf [
                  0xa401c05702ca9a68034d3eda03])
                (.branch 62
                (.leaf [
                  0xce01a4017a68029a260225c05703])
                (.branch 38
                (.leaf [
                  0xf101c001a4015001460168ca02577ada03])
                (.leaf [
                  0xa40146019a68022025025ce3ce03c44d5003f1432fca0457897ada04,
                  0xc001])
                )
                )
                )
                (.branch 17
                (.leaf [
                  0xab37024d3eda03ca689aa9049f6df0c0042d3cd504040ad6c7b804,
                  0xb501a4015701])
                (.branch 202
                (.leaf [
                  0x7a5702463702f0c09f6d040a2d3c1904e22050da04265ccee304,
                  0xab01d6a402])
                (.branch 218
                (.leaf [
                  0xa9ab029f9a022fb5026db846032543260319043703f0c70ad604,
                  0xc401ce5c02])
                (.branch 240
                (.branch 47
                (.leaf [
                  0xa40168a902ce5ce303d525043c04])
                (.leaf [
                  0xe3a402687a02502d024637a903ce262089044d5c3e03d525043c04,
                  0xb501])
                )
                (.branch 37
                (.leaf [
                  0xce89029fa40219b50268a99a037a5ce303504d2f3e046d0ad6c704,
                  0xc401b801])
                (.branch 47
                (.leaf [
                  0xc001a401680119ab025c57cee3049ab8a9033c04d59f046d0ad6c704,
                  0xc401])
                (.branch 227
                (.leaf [
                  0x4d012d019a68022043020ac402a946b8033c190437046dd6c75004,
                  0xb501])
                (.branch 169
                (.leaf [
                  0xf101d6014dc4029f6d025c577a038920e2ce043c2d190a0443b53e03])
                (.branch 214
                (.leaf [
                  0xe2019a014d01c0ab028968024637025c7a57039f2d3c03f143203e04])
                (.branch 60
                (.leaf [
                  0xf1019a01c7a40289e202c06d024dc4025c577a0346b8b50343202603])
                (.branch 32
                (.branch 159
                (.leaf [
                  0xab0168015701c4b5024d5c02b80ac703])
                (.branch 184
                (.leaf [
                  0xc401ab01680157015c4d022d190403])
                (.branch 199
                (.leaf [
                  0x9a0146012d01c0ab025c4d02045702])
                (.branch 4
                (.leaf [
                  0xc401a401c0ab029a68025c4d0246b502])
                (.branch 181
                (.leaf [
                  0xd501ab01a4019a0157014d016d68020a2d02])
                (.branch 10
                (.leaf [
                  0xd501ab01a40146019a68025c4d0257c002])
                (.branch 192
                (.leaf [
                  0xc401a40146019a68025c4d02192d02])
                (.branch 45
                (.leaf [
                  0xc401ab019a01570146016d68025c4d02])
                (.leaf [
                  0xd501c401a4019a0157014601ab19026d68025c4d02])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 109
                (.branch 92
                (.leaf [
                  0xf101c401ab01a4019a018901d543022d1902])
                (.branch 137
                (.leaf [
                  0xf101ab01a4019a01c44d02d543022d1902])
                (.leaf [
                  0xd501ab01a4019a017a5702192d02c44d2603f1e2ce03b53e4303])
                )
                )
                (.branch 181
                (.leaf [
                  0xa40168010a01504d02ab3702577a02269a02f1e2ce03d59f2d0404])
                (.branch 196
                (.branch 159
                (.leaf [
                  0xb801ab01896802f143025c57ce03])
                (.branch 67
                (.leaf [
                  0xab01a4019ab8028968022d19025cce02])
                (.leaf [
                  0xf101ab01a4019a0146018968022d041903d5c0b8035c57ce03])
                )
                )
                (.leaf [
                  0x89687a03ab3702269a0246433e03a4c7b8035c57ce030a2d190404,
                  0xf1e202d5c09f034d5002])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c94 :
    checkPm1HalfCert 244
      0x3042c9461449103208a19a400820404086930118130c85880a16103020410 10
      t_Table2Half_c94 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_94`. -/
theorem Table2Half_244_chunk_94 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3042c9461449103208a19a400820404086930118130c85880a16103020410 10 c = true :=
  ⟨t_Table2Half_c94, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c94⟩

private def t_Table2Half_c95 : NatCert :=
  (.branch 88
    (.branch 150
      (.leaf [0xd601c001a7019ac302ed1c7e1b04])
      (.branch 159
        (.leaf [0xec01989502e164d60316101b03])
        (.leaf [
          0xd61c4c03a7a49503b42d0416049a4010ed04f0641f7e043ce1c31b04,
          0x9801ecc002])))
    (.branch 4
      (.leaf [
        0x503e2fec044631b81004a77e9895041c615b4c04401ff0de04,
        0x9a01c9c0ab03e5a4c703])
      (.branch 16
        (.leaf [
          0x645002de1cc903a7983e2f04b4d575ec04ea8b28d0044c7c9f7e04,
          0xb101e5490295a402])
        (.branch 64
          (.leaf [
            0xeceae1ab04982fa70350d6d00325165b4c04c9071b7e0428d52d3c04,
            0x7c013401a49502])
          (.branch 76
            (.leaf [
              0xb4b1d50398a795030af0e131043422d003ec1b2d3c041fb8c7a904,
              0xed01a401645002])
            (.branch 213
              (.leaf [
                0x31e13403ede59a03819895031c07c91904463e2f5b041ff00a7e04,
                0xab015001a7a402])
              (.branch 31
                (.leaf [
                  0x492f02edea8b03b484076104a7983ed004379a7c5b04c3c9ec1b04,
                  0xc001a401509502])
                (.branch 180
                (.leaf [
                  0x98a795034fc0b8032f506403de0d1ced0449463ed004e10ac7d604,
                  0xf0012501a4e502])
                (.branch 225
                (.leaf [
                  0x758402a49f2d0325071c16043e2f98a7049a7c0ded04d028374904,
                  0xe501c901955002])
                (.branch 73
                (.leaf [
                  0xb1f002a7a49503c38bea6404de1c613104ec3c2d96040d07841b04,
                  0xed019801c75002])
                (.branch 91
                (.leaf [
                  0xd0a7a4032243310398958103ec1bc3c004c92d963c04d6c719ea04,
                  0xab01b84f0207f002])
                (.branch 34
                (.leaf [
                  0x509502deabec030ab84f03a73e2f1b0464f05ed604ed07c97e04,
                  0x9801e5a402c3b11603])
                (.branch 126
                (.leaf [
                  0xd6c7a4039a8b3103ec3e2f5004ab3c3796045eb84fa904ea19e5d004,
                  0x1601c04302])
                (.branch 49
                (.leaf [
                  0xa7a49f03ed0725032deaec03e55ec7d00498958196041b16c91904,
                  0xc0ab02503e02])
                (.branch 150
                (.leaf [
                  0xea2802463e2f03edde9a031c070d1b04e5c7d6d004c3b84fa904,
                  0xa7015001c0b102])
                (.branch 234
                (.leaf [
                  0xc0b134033e2fa7037c9a500307251646041cde6143049884751b04,
                  0xa49502])
                (.branch 208
                (.branch 192
                (.leaf [
                  0x9501840164013c012f012d011c010701])
                (.leaf [
                  0xec2f2d034fb8022564028475ab030d071c03b19f7c81043cc91bc304,
                  0xf0019501])
                )
                (.branch 192
                (.leaf [
                  0x2da402e59a3703ed1c1607046450c7d604a7983e2f043c280a1904,
                  0x950184014601])
                (.branch 237
                (.leaf [
                  0x2d01ab34b103c7506403a7a49503375e810346433e2f040a19283c04,
                  0xc3019801])
                (.branch 25
                (.leaf [
                  0xecde02a48102340d024625c30398a73e2f0450959aa9048475614304,
                  0xb801b101])
                (.branch 195
                (.leaf [
                  0xab3402502d021c07029581a403a7983e2f04def05ed604c70a7c0d04,
                  0xe501])
                (.branch 222
                (.leaf [
                  0xb101a7018195a40350644f033734254604981b3e2f042d0a283c04,
                  0xe501b801])
                (.branch 40
                (.leaf [
                  0xb101643402847c0d03ec3e5003a495a9c7041c756143042f98a71b04,
                  0xc901b801])
                (.branch 100
                (.leaf [
                  0x75012dec02b895a4031c7c9f033e98a70337abc93c040d07841b04,
                  0xe501b101])
                (.branch 13
                (.leaf [
                  0x7501b1f002614f02a495b8d6042537460350ec2d3c0498a73e2f04,
                  0xc9018b01])
                (.branch 28
                (.leaf [
                  0x4601ec2d02e5c7a403b181f05e049a955003ab3c34370498a73e2f04,
                  0x8401])
                (.branch 55
                (.leaf [
                  0xf0b1029895024f5002a42d9f0361433e030ab8c7d60484751ba704,
                  0xec018b01])
                (.branch 240
                (.leaf [
                  0x8b01987502503c2d034f6184034634251604a7a495a9043e2fec1b04])
                (.branch 60
                (.leaf [
                  0xb101d6c7a403461602a7982f0361438475049ae58b7c04b8a95e4f04])
                (.branch 70
                (.leaf [
                  0xec01e59a0261ab02a7a4020a2d02b1815e03981b847504d6c7955004])
                (.branch 80
                (.leaf [
                  0xb801ab01a79802e58b02819fa403c9070a03163425b1044361758404])
                (.branch 132
                (.leaf [
                  0x3e01341602e5d60a03a99a8b03ec2f2d039f5eb103b895c7a404])
                (.branch 94
                (.leaf [
                  0xa4018b0143010701ecab029a989503163425030a2dc903a73e2f1b04])
                (.branch 10
                (.leaf [
                  0xec01a49f02614302989502b125ab038ba99a03163475033e2f1ba704])
                (.branch 27
                (.leaf [
                  0x9f8102ab610243342503e5d68b7c04c7b895a404b14fa99a04])
                (.leaf [
                  0xe5d68b7c0434ab75032507160398a73e2f04c7b895a404b14fa99a04,
                  0x9f8102614302ecc92d03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c95 :
    checkPm1HalfCert 244
      0x134224061028901120a908560081250200012490192495092a1249a412490 10
      t_Table2Half_c95 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_95`. -/
theorem Table2Half_244_chunk_95 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x134224061028901120a908560081250200012490192495092a1249a412490 10 c = true :=
  ⟨t_Table2Half_c95, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c95⟩

private def t_Table2Half_c96 : NatCert :=
  (.branch 126
    (.branch 16
      (.leaf [
        0x68013b01ece3da03a38e2f03c465472604])
      (.branch 38
        (.leaf [
          0xdc6802c0b50242540296ab8e032a3cda03])
        (.branch 142
          (.leaf [
            0xb80168014201315402ece3470318da2a3c04])
          (.branch 60
            (.leaf [
              0xe301dc01c40188015401a3b52f034f40c0b804])
            (.leaf [
              0x3b1802544202c4b5a3032a470288652f03e3c0ecda04314f40b804,
              0xab9602dc6802])))))
    (.branch 192
      (.branch 45
        (.leaf [
          0x9501736402840702263102dc6889031c5bc403])
        (.branch 60
          (.leaf [
            0x2601aaa102845489031c5bc403dc73642f04])
          (.branch 101
            (.leaf [
              0x96015b013b016ca10254311f1c042a07b48404])
            (.leaf [
              0x42a1023baa95035b26c44704311c1f5404dc2f73640407842a0c04,
              0x6c01b49602688902]))))
      (.branch 16
        (.branch 137
          (.leaf [
            0xa10195016401c91c02b4b17c9f044cc44703])
          (.branch 212
            (.leaf [
              0xaa016801ecb402646c024cc402a38e1c7c04])
            (.leaf [
              0xa38eb1033baa9503c94cc41c04f2ec75a104e36c570c047c47266504,
              0xb49f02642f02da685d03])))
        (.branch 177
          (.leaf [
            0x642fdc7304ecc93c2d0484a17596041c07c4b5041b26476504,
            0x4c0d02b8aa953b0489685d5404])
          (.branch 60
            (.branch 64
              (.leaf [
                0x88017c01c4aaa103f2e3d489045b4cb52f04])
              (.leaf [
                0xf0dc8e7c04b8b5aaa104882f6473040d5b4c1c04f257d48904,
                0x7501e348024f548403c4a32603]))
            (.branch 64
              (.branch 71
                (.leaf [
                  0xf201e101da180225ab02b507c9030c2f8903])
                (.branch 27
                (.leaf [
                  0xd4017c01aa95028825ab03688902c4b55b4c04])
                (.branch 42
                (.leaf [
                  0x95018801c4b55b4c047c686503e3d4abc904])
                (.leaf [
                  0xf2a1ec0325073903c4b55b4c042dda18aa04d4e3abc9042f0c896504,
                  0x9501e188027c6802])
                )
                ))
              (.branch 137
                (.branch 31
                (.leaf [
                  0xc301a1019501730107c9b41b045b7c4c4704])
                (.leaf [
                  0xab392503b4c90703472d1b42044f31e1c3047c9673f0045b0d1c4c04,
                  0xb89502c464029fa102])
                )
                (.branch 150
                (.branch 27
                (.leaf [
                  0xdc6802c45b023bd402b8a3b5035d54314f04])
                (.branch 38
                (.leaf [
                  0xdc016c0142012a01c3b502685d54031c070d3904])
                (.branch 57
                (.leaf [
                  0xe301c4a3026854f203dcb84f035b2fb503])
                (.branch 93
                (.leaf [
                  0xf201dc01c30147c4020d42023bb8022fa3b503])
                (.branch 28
                (.leaf [
                  0xc3016c01dc6802182f023be3f203474265d404])
                (.branch 71
                (.leaf [
                  0xdc016c011801c354023bf202a3312f030d07b503])
                (.leaf [
                  0x5b013be302dc686503c3314fb8042a182f035442d4f204c4b5070d04,
                  0xa3016c01])
                )
                )
                )
                )
                )
                )
                (.branch 27
                (.branch 31
                (.leaf [
                  0xaa01a30168015b4cb503d4955d033b737c03])
                (.branch 115
                (.leaf [
                  0x95013101b58e5b0348aa0257d4545d04])
                (.leaf [
                  0xc4a3b564044f57545d04b83b95aa049f7c5b4c044831f003,
                  0xdc680281d402ab888e2504])
                )
                )
                (.branch 93
                (.branch 115
                (.leaf [
                  0xaa01f2ec26031f0d4203e1c38eb504])
                (.leaf [
                  0x9f0d4c03b47542033bb82603641f8803f0dc8e7c04e1c3c4b504,
                  0xaa4702a32f02f2c9ec03])
                )
                (.branch 31
                (.branch 12
                (.leaf [
                  0xda01736802b5a1a3033b1895035b4c7c4704])
                (.leaf [
                  0xaa18da035b7c4c03f2e3d43b04b5a3a12f0484c3b4c9049565472604,
                  0x701ec6c02736802])
                )
                (.branch 71
                (.leaf [
                  0x1c25029f0d811804c9b4ab840407a3b58e046c57750c043154e1f004,
                  0xf23b02dc2f02c3da02])
                (.branch 240
                (.branch 38
                (.leaf [
                  0xb401aa0168da021c0db5036ca12d034cc3847504])
                (.branch 117
                (.leaf [
                  0xa3014f01da68028825020db5023be39503652f2d03])
                (.branch 45
                (.leaf [
                  0x88016801b5a302e3d49503c34f84031c5b0d4c04])
                (.leaf [
                  0x6c4f021c0d02686502b4c3ec03a32fa1b5043be3d495045b254c8404,
                  0x8801daaa02])
                )
                )
                )
                (.branch 101
                (.branch 132
                (.leaf [
                  0xe101b501a3019f016c013b011c011801])
                (.branch 28
                (.leaf [
                  0xda01a101e1ab02b4c3023b18026ce38103])
                (.branch 76
                (.leaf [
                  0xe101da01a16c02a331023be302b4182a03])
                (.branch 180
                (.leaf [
                  0xda012501a3a102e14f023be3020d6c02])
                (.branch 195
                (.leaf [
                  0xa1015b01e3ab02183b0207a302816c0d03])
                (.branch 13
                (.leaf [
                  0xda01c901a301250175a1023be302e14f5403])
                (.leaf [
                  0xc9ab025b75023b1802a3a1b50325072a039f816ce30454314fe104,
                  0xda01])
                )
                )
                )
                )
                )
                )
                (.branch 132
                (.leaf [
                  0xdc687303485742d4042d6c9f03c4b564e104953bb8aa0418262f03,
                  0x8801f2ec02a31c8e03])
                (.branch 28
                (.branch 212
                (.leaf [
                  0xaa016c016801e1c3ec0373886403182db403])
                (.leaf [
                  0xb4c302f26c5703a1422d03882f736404aa18958104e3260cec04,
                  0x3b01e1ab02da68dc03])
                )
                (.branch 87
                (.branch 115
                (.leaf [
                  0x95015b012d0107b58e03312602ec2ac303])
                (.leaf [
                  0xdc68022d2aec03953b26b80407c4b58e0431a3642f045b7c9fb404,
                  0xc3018101ab8802])
                )
                (.branch 180
                (.leaf [
                  0x68da024c0dc403253948032fa3a10364e14fdc04d4953b2604,
                  0x8e01b8aa02f2e36c03])
                (.branch 170
                (.leaf [
                  0xece36c030d5b7c03c34f64e104074c250342d4f2c904a3312f2604,
                  0x8e8802687302])
                (.branch 195
                (.branch 212
                (.leaf [
                  0x88016c01a30702182d026873027c5b0d03])
                (.leaf [
                  0xa30702dc68022da142035b0d7c0388732f03ab48e36c0418953b2604,
                  0xf28102])
                )
                (.branch 212
                (.branch 100
                (.leaf [
                  0xec01b8018e016801182d024c7c022a070d03])
                (.leaf [
                  0x1801888e02ec6c2d032a072503b8314fe1047ca37303b55b4c0d04,
                  0xc4016801])
                )
                (.branch 115
                (.leaf [
                  0xa16c025b26020d07b5035442f20318da9503e1313948040c2dec2a04,
                  0xe3018e01])
                (.branch 225
                (.leaf [
                  0xa32f02250702f2756ca1049f7c0d4c0495183b2604c9420c2d04,
                  0xda6802])
                (.branch 38
                (.leaf [
                  0xdc8e02816402482a025468da03c94cb50704a16c9f2d0442ab390d04,
                  0x7501])
                (.branch 13
                (.leaf [
                  0x4801a395b803f2c9e303888e25036854da03644f3b03a12fec2d04,
                  0xdc017501])
                (.branch 47
                (.leaf [
                  0x4801f27502c9c407034fb83b03da6854039f816ce3043925ab4204,
                  0x95017c01])
                (.branch 108
                (.leaf [
                  0x88012a180242c9023bb8025468da035b4c2503a3317c0307c4b58e04,
                  0xdc01])
                (.branch 37
                (.leaf [
                  0x6801ec75023b7c02da95811804b8b5a3a1044f315403c90ce3f204,
                  0xc4019f01])
                (.branch 242
                (.leaf [
                  0xc401950188b8024839ab037c5b4c032dda1803644f3103b507a38e04,
                  0xdc01])
                (.branch 76
                (.leaf [
                  0x68018e88020cec0264dc0239484203e3953b0331a3b8032d2a18da04,
                  0xa101])
                (.branch 45
                (.leaf [
                  0xb88802755b02e3819503dc687c033948ab03644f3103b507a38e04,
                  0xc401])
                (.branch 142
                (.leaf [
                  0x6401ecc9026854029fa1023931029581e303482a18da040c754203,
                  0xb801])
                (.branch 66
                (.leaf [
                  0x701ece302dc6802889f023b4fb803182ada03a3317c035bc4b56404])
                (.branch 100
                (.leaf [
                  0xab010701b895029f7c0275a10268da54030cc9ece3043918482a04])
                (.branch 218
                (.leaf [
                  0xc40188014f3b0275ab029f7c5b033931020c07c903b8a1b5a304])
                (.branch 161
                (.leaf [
                  0x5b01ab88029581e30354314f03070cc903dc687c0339183b03])
                (.leaf [
                  0xc4a3b5033b95b8035b9f7c0348392a0704544f3103ecc9abe304,
                  0x8801dc6802811802750c02])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c96 :
    checkPm1HalfCert 244
      0x5100a1410021901320c0a8060431250281130289091851a02a46099013080 10
      t_Table2Half_c96 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_96`. -/
theorem Table2Half_244_chunk_96 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5100a1410021901320c0a8060431250281130289091851a02a46099013080 10 c = true :=
  ⟨t_Table2Half_c96, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c96⟩

end ForbiddenDifferences
