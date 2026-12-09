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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 49)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c220 : NatCert :=
  (.branch 152
    (.leaf [
      0xb8a4026450c703b148d4c5040dde1ced04f63443c0046e3b708504,
      0xec018e016101])
    (.branch 101
      (.leaf [
        0x8fa102f63443033b854d03cb18c0b104de1c0dca04b996f88404,
        0xe301ed6102a7bc02])
      (.branch 197
        (.leaf [
          0x6e501b039d896803de611ced04968e344304aab9570c04f60d708504,
          0xf201b8016401])
        (.branch 185
          (.leaf [
            0x8ef7023e6102f2d4a18f041c0dedca043b4d70850434c09d4304,
            0xe301f6640218de02])
          (.branch 242
            (.leaf [
              0xd1c023e9ddc038584706104186e5003b695b8ca046434f64304,
              0xc7018e01aa489603])
            (.branch 72
              (.leaf [
                0xde846103b8b6a4f704689ddc030c1bec3e040dca70850495c76e8f04,
                0xf18e02643b02])
              (.branch 143
                (.leaf [
                  0xc0b1e3039661023b4d857004bca7eccb04644334f604de1c0dca04,
                  0xf701ed01dcaa02])
                (.branch 202
                (.leaf [
                  0xecc0029d8e7af7046434960350aa183b046ece0c1b04b157d4e304,
                  0xa401f88402])
                (.branch 27
                (.leaf [
                  0x966402689d0289d45703f7b8c70361708503aaa4953b048e3443dc04,
                  0xf101de01b1bc02])
                (.branch 59
                (.leaf [
                  0x965702f7f1ec03611cedde0484a7a1b604c00d34f604bc0ccbce04,
                  0xb101dc6802])
                (.branch 220
                (.leaf [
                  0xed1c0d036e95f803854d706104eca1b6f704cbb1571804e3bc0c8404,
                  0xc0019601])
                (.branch 247
                (.leaf [
                  0x68a7026434026e503e4d04de0dc01804968461430489aa570c04,
                  0xed01bcb102])
                (.branch 12
                (.leaf [
                  0xc76802ed1c02c018f8039d8e7a03b695a4b80464f634430461708503,
                  0xf101a101])
                (.branch 87
                (.leaf [
                  0x8e1c023e9d02f8f684ed04b8a4c79504f1ecbca704614d708504,
                  0x6801645002])
                (.branch 132
                (.leaf [
                  0x1c01644d02f17ad403503eec03b19d348e04b8a4c76e0495aa18cb04,
                  0xc0016801])
                (.branch 192
                (.leaf [
                  0x7001b6a1021ced0296640289bc02857a6803a495aaa7044d3e506e04,
                  0xf101c701])
                (.branch 62
                (.leaf [
                  0x9601680164c702187a02bcceb103ed1c8e03b8a495aa040df6348504,
                  0xde01d401])
                (.leaf [
                  0x64f63443046e5018f804ecbccef104cbaaa49504614d708504,
                  0xc7b802968e02e3d4b103a7b6a103de0ded1c04689d897a04])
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

private theorem ok_Table2Half_c220 :
    checkPm1HalfCert 250
      0x1c6300850104ca1134204922160c23004014132008121084810000019003000 11
      t_Table2Half_c220 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_220`. -/
theorem Table2Half_250_chunk_220 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1c6300850104ca1134204922160c23004014132008121084810000019003000 11 c = true :=
  ⟨t_Table2Half_c220, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c220⟩

private def t_Table2Half_c221 : NatCert :=
  (.branch 13
    (.leaf [
      0x8b8e02502d6e03d4c5b14804373cc303196473880449464f3b04,
      0xf001ec016101a4b802])
    (.branch 79
      (.leaf [
        0xecab02df4302a4d4c5038b6ee5031688de03223c343704482a07f604,
        0xf0015b012d01])
      (.branch 22
        (.leaf [
          0xf48be503ec3c5003df43312204d4c5abc004a46ec73b040af073ea04,
          0xb85e02])
        (.branch 246
          (.leaf [
            0x885002d4c5a4030a04ea2d04de614c5e0422311c8b046e3bb8c704,
            0xec01e5018e01])
          (.branch 31
            (.leaf [
              0x736102ed07df03ecc5c3c004503b856e04495b374c04d5ea047604,
              0xd4a402f48b02])
            (.branch 234
              (.leaf [
                0xf45b0250856e03d4c0c5b10407de611c04493b8e70044643344804,
                0xa40131012a01])
              (.branch 133
                (.leaf [
                  0xc7a4025b4c02ed07f0032dec2a034943d503190a3c0404c5abc04804,
                  0xd401c33102])
                (.branch 4
                (.leaf [
                  0x8850027031f00346f45b03d4c5abc004a43bc76e041c4c61de04,
                  0xe501b801ec2a02])
                (.branch 192
                (.leaf [
                  0x3c2a02eddf7003644631035bf437e5042d503b6e041c070a1904,
                  0x7301c7a402])
                (.branch 25
                (.leaf [
                  0x8e3402ecded503b8a46e3b0470615bed042ac548b104464331c304,
                  0xd40176015001])
                (.branch 49
                (.leaf [
                  0x5ed502ed078e032aec02c7a4c5037388ab03495b4ce5042d6e503b04,
                  0xf401d401])
                (.branch 213
                (.leaf [
                  0xdf46022ac502f00ae50334ab02503b6e03ed07708e04f44c1c5b04,
                  0xa4018801])
                (.branch 91
                (.leaf [
                  0xecc302df07028876734304d4c548ab04222d3c2a04b8a43b6e04,
                  0xf0c702])
                (.branch 67
                (.leaf [
                  0x500137f402b8a40207ed02c5abec03b1705e030ac7e5032a3c2d6e04,
                  0xd4018b01])
                (.branch 115
                (.leaf [
                  0x4901c7a4028e8b02ec3c2d03f44637df04b1c52ac30448ed1c0704,
                  0xde01d401])
                (.branch 7
                (.leaf [
                  0x64c302a42d0288b80234224903d4c5b1ab04f4e58b6e045e50c73b04,
                  0xec01])
                (.branch 171
                (.leaf [
                  0xe55e022d50021c2a02eddf700364c70a038b46f42204b8a43b6e04,
                  0xc301])
                (.branch 59
                (.leaf [
                  0x880134010a01c3ec02226102f048b12a0476e5df3704de4c8b1c04,
                  0xf401ed01])
                (.branch 34
                (.leaf [
                  0xd44802b8a402640a02ecc5c303e576ed0350886e03b18e5ef004,
                  0xde4c02])
                (.leaf [
                  0xde611ced043734464904b1c52ac304888b766e0464c7f05e04,
                  0xa01d44802b8a402f44ce503ec503c2d048e70df03])
                )
                )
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

private theorem ok_Table2Half_c221 :
    checkPm1HalfCert 250
      0x513420c03000a9010208100000492000494012480193481892240492402490 11
      t_Table2Half_c221 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_221`. -/
theorem Table2Half_250_chunk_221 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x513420c03000a9010208100000492000494012480193481892240492402490 11 c = true :=
  ⟨t_Table2Half_c221, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c221⟩

private def t_Table2Half_c222 : NatCert :=
  (.branch 101
    (.leaf [
      0x4d3b0261de02cbb9bca7045422311c04ea0a041804815e4c4f04,
      0x8b01a18f02e31102])
    (.branch 143
      (.leaf [
        0x88110242de024d3b028b2204ea04a7cbb9ec040a3154031c614c4f04,
        0xe3015e01aabc02])
      (.branch 12
        (.leaf [
          0xc73bb8039ae568038e8b8803541c31220418c5a495044cea5e4f04,
          0x6101b681027aa102])
        (.branch 110
          (.leaf [
            0xde4c5e03c5b6a703e3d4897a042261311c042611cbec044f04ea8104,
            0xf201aa018e010a01])
          (.branch 137
            (.leaf [
              0x2d040a03de9a4c035095c703611c312204b6a4a14204b8ea5e4f04,
              0xe5cb024dc502])
            (.branch 203
              (.leaf [
                0xb8a102048e0220614c03ea0a4203509a880322311c8b04c73b5e4f04,
                0x4d01e3de02])
              (.branch 59
                (.leaf [
                  0xa15742034c8be503ec2011ce0454311cde0481ea042204bca7b6b904,
                  0x68010a01886102])
                (.branch 185
                (.leaf [
                  0x8e8802a1c53e035431de03ea04228b04f2d44d26041c614c4f04,
                  0xe3019a015e01180a02])
                (.branch 197
                (.leaf [
                  0x4c57020ae502502daa032688110322611c0331de8b9a0404ea5e4f04,
                  0xb8018e01f26802])
                (.branch 242
                (.leaf [
                  0xaa11029ab895038e8b88030a042d18046122311c0450c75e4f04,
                  0xe501b6014c3e02])
                (.branch 79
                (.leaf [
                  0xd4954203de888b0318a42d03e5cebce304aa20117a043ea1a7b604,
                  0xec0168012201])
                (.branch 170
                (.branch 139
                (.leaf [
                  0x5e010a013e6102ece32603d442b64d04])
                (.leaf [
                  0x42b6025e8e02e5689a034c4d3e03d4e326030a04ea03311c61de04,
                  0xec0188012201])
                )
                (.branch 182
                (.leaf [
                  0xce26e3032d0a0403c7508803612220034ceae55e0431de9a8b04,
                  0x7a011c8e02])
                (.branch 38
                (.leaf [
                  0x8e8b02a7a4027a6802503ea103611cde4c0481ea042204540a2d4204,
                  0x5701c7bc02])
                (.branch 66
                (.leaf [
                  0x1804028e8811035eb8c7036122311c043ea7ec20044ce59a8b04,
                  0x6801e3bc02])
                (.branch 76
                (.leaf [
                  0x31220250a102cebca7ec04180a042d04c7b8a495048e88117a04,
                  0x6801e3d402])
                (.branch 24
                (.leaf [
                  0xbce3ce03c7b85e038e118803a13ea7ec045422311c049a8b68e504,
                  0xd4016101])
                (.branch 34
                (.leaf [
                  0x680195d4028e5e020ae502883e5003b8a4a1034dbca7037a11ece304,
                  0xde01ce01])
                (.branch 227
                (.leaf [
                  0x8b0120014d8e02615e026854a7032dea04039a885003311c0ab804,
                  0xc701a101])
                (.branch 80
                (.leaf [
                  0x6101b8a402e5688b03d4577a03a7bcce0354de311c048104ea0a04,
                  0x8e01])
                (.leaf [
                  0xb8c75e0354311c03d4577aa1042d04ea0a04ce20bca704de9a8b8804,
                  0xec01e568028e11029581a403614d3e03])
                )
                )
                )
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

private theorem ok_Table2Half_c222 :
    checkPm1HalfCert 250
      0x41428401048a0134004920420cb02040041224091b0044802204511021410 11
      t_Table2Half_c222 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_222`. -/
theorem Table2Half_250_chunk_222 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x41428401048a0134004920420cb02040041224091b0044802204511021410 11 c = true :=
  ⟨t_Table2Half_c222, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c222⟩

private def t_Table2Half_c223 : NatCert :=
  (.branch 101
    (.leaf [
      0xa18f0254f002e311f80361a0c303cbbcb9a704371996033b49464f04,
      0xb1018b014d01])
    (.branch 137
      (.leaf [
        0x736e500346374903cbc5b1c3042d3c199604b695a4b8044d61644f04,
        0xf001f7a102])
      (.branch 32
        (.leaf [
          0xf0dcb803cb6854b604464802c34f8eb1043b95a4d4043c2d199604,
          0xe301a1014d018b8802])
        (.branch 203
          (.leaf [
            0x614d02f0dc7303a08b9d8e048849371904b8a18f6e0450644f3b04,
            0x46013c01f8e302])
          (.branch 59
            (.leaf [
              0xf7ec110354a7680361a0c30337961988048fe2a1b604bc48b9ce04,
              0xf0b1028bdc02])
            (.branch 185
              (.leaf [
                0x9d8b02e3d4f726044946375404c5a18f3e0473641988044d8ea04f04,
                0xf2f002c36102])
              (.branch 197
                (.leaf [
                  0x7350029d8ef0036e688ba0043c2d960326b8494f046419118804,
                  0xf201aa016101463702])
                (.branch 110
                (.leaf [
                  0xb6eca70349193703b19d8ef0047aaa480346c3644f04e326f71104,
                  0xf201966102dcd402])
                (.branch 247
                (.leaf [
                  0x502d8f3c04bca7aa4804c346375404a0614d3e041996736404,
                  0xf0b1028b68dc03])
                (.branch 143
                (.leaf [
                  0xece3110361960254494f0337a046c3044da7bc48048819736404,
                  0xaa01f0b1028bdc02])
                (.branch 150
                (.leaf [
                  0xb84902e250dc037af2e3d40426119d033ea74db60454c3464f04,
                  0xbcb102a06802])
                (.branch 220
                (.leaf [
                  0x48b1022da102f8269503a0614d035446c3031988491104f2e3bcec04,
                  0xb6013c01])
                (.branch 17
                (.leaf [
                  0x4f012da1023c37c30395a4b803bc48b1033e4d61a004a768f25404,
                  0xf001d4018b01])
                (.branch 62
                (.leaf [
                  0xb8f0022da4022695d4038b641903b18ec34f04cebc48aa0468f25403,
                  0xe2017a013701])
                (.branch 79
                (.leaf [
                  0x95f802cee202378802a4a1b6032dec3c037af2e3d404bc48aaa704,
                  0xf0018b6802])
                (.branch 242
                (.leaf [
                  0xc36102b8b6022daa029d8e8ba0043c509503374946031964738804,
                  0xe2014801])
                (.branch 72
                (.leaf [
                  0x6101375402269d02ec2d3c03b8a4b695048e8ba0c3041964738804,
                  0xe2016801])
                (.branch 136
                (.leaf [
                  0x68014d01f8e3d403aa2da1a404c346a0033cecbcce045495b6a704,
                  0xf001])
                (.branch 149
                (.leaf [
                  0x68012d018eb102614d02eca17a03f0e27303493719038b6446c304,
                  0xce01])
                (.branch 195
                (.leaf [
                  0x4901a42d029d7a6803e3d42603f0731903bc4da7b604aa50a1e204])
                (.branch 161
                (.leaf [
                  0xb1016801614d023cbc0254494637048b9d8e03cee32603736419f004,
                  0xf801])
                (.branch 170
                (.leaf [
                  0x494602b6ec02f08eb1036173640326d44d033c371903689d8ba004,
                  0xe301])
                (.branch 182
                (.leaf [
                  0x61012d01f8f002494602cee32603a08b9d8e04507364033c371903,
                  0x7a01])
                (.branch 212
                (.leaf [
                  0x61012d01f08e02bca7ec03b8464903689d8ba004507364033c371903])
                (.branch 240
                (.branch 236
                (.leaf [
                  0xa401a0018b01680161014d01490146013701])
                (.leaf [
                  0xa4018b01610149017a6802ce26e3034dbca7033746a003502d3c03])
                )
                (.leaf [
                  0x19730264614d03ec3c2d50045437464904b1bccee304689d8ba004,
                  0xf801e2018e7a02a4a702b82602])
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c223 :
    checkPm1HalfCert 250
      0x185100c10104828134204932060cb00040841320011a3405880204102020000 11
      t_Table2Half_c223 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_223`. -/
theorem Table2Half_250_chunk_223 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x185100c10104828134204932060cb00040841320011a3405880204102020000 11 c = true :=
  ⟨t_Table2Half_c223, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c223⟩

private def t_Table2Half_c224 : NatCert :=
  (.branch 137
    (.leaf [
      0x224302cb95b6c50407def0035b16343704a1a42d96041b6e3c4204,
      0xf101e501ab01])
    (.branch 12
      (.leaf [
        0xab48027af18803a4e5a10322df43ca045b371634041895b6c504,
        0xf801e201b5018b6802])
      (.branch 197
        (.leaf [
          0x884302e58b68035b1611031b3cb96e04f07e07de043734229604,
          0xf201b5012daa02])
        (.branch 185
          (.leaf [
            0x2a1802df43220365f2d4035b34371604cab5a13e04f07e07de04,
            0xe3018f018b8802])
          (.branch 27
            (.branch 223
              (.leaf [
                0xf001b501a4018b8802115b023448ab9604])
              (.leaf [
                0x6801228b02aaa49503375be503f18811e204deb543ca043448ab9604,
                0xf001d401bc01]))
            (.branch 241
              (.leaf [
                0xb507028b68e5032d222a3c047e5bde0318a495b604a19648aa04,
                0xf801cb01ab4202])
              (.branch 72
                (.leaf [
                  0xb53e0295a402de8b880311ec200337e55b0368dfcab6042d3c8f6e04,
                  0xf201e2012201])
                (.branch 182
                (.leaf [
                  0x3c2d028b5be503887a0207160220ce6e03f8f2f0de043734229604,
                  0xe301aa014301])
                (.branch 110
                (.leaf [
                  0xf2eca703d4abe30343b5ca031696373404aacb7a1104077ef0de04,
                  0x5b012201])
                (.branch 170
                (.leaf [
                  0xece302ca5b028b68e50342d4f20388433e032237343c040716de03,
                  0xf0018f01])
                (.branch 242
                (.leaf [
                  0x701e58b022d18024322df038811e21604ca3eb55b043c96343704,
                  0xab019501])
                (.branch 60
                (.leaf [
                  0x8b88027ef002cba4e503df20a703a17ad4035b1611e204b5ca43de04,
                  0xf8e302])
                (.branch 203
                (.leaf [
                  0x8b22027ea1026588022a0702f88f20035b163437044342f0de04,
                  0xb501e3ab02])
                (.branch 32
                (.leaf [
                  0xe3ab0268e502169688037ed495032a07f00342a42da1048bca5bde04,
                  0xb501])
                (.branch 222
                (.leaf [
                  0x110195bc027a680296372234043e2aa703e2ced465042da4a18f04,
                  0xe501])
                (.branch 150
                (.leaf [
                  0x7e01180111e3028f3e02072a0268dfcaa7046542d47a045be5e203,
                  0xbc01b501])
                (.branch 161
                (.leaf [
                  0x701ceab02686502438802f818f003bce395033722df035b34161104,
                  0x8b01])
                (.branch 226
                (.leaf [
                  0x8b017e01ab37027a6802f81895034322ca032da44203ec2a3ea704,
                  0xbc01b501])
                (.branch 66
                (.leaf [
                  0x8801b55b028f18027e0702f8e3110322dfca038b68e503ec2aa73e04,
                  0xbc01])
                (.branch 167
                (.leaf [
                  0xe501abe302228b028f182d034311880307f00265d47a035b34371604])
                (.branch 229
                (.leaf [
                  0xf801ab0107017aec02223402ca433e037e95d403182d2a0316881103])
                (.branch 62
                (.leaf [
                  0xbc018b2202ceab027a6802a42d18030737df03113416037e95d403,
                  0xf001])
                (.branch 149
                (.leaf [
                  0x8b01ecce02f043027a6802b50702ab3788032d2a22035b34161104])
                (.branch 17
                (.leaf [
                  0xbc01b5017e018b6802ab370265d4022af0070322cadf03a48f182d04])
                (.leaf [
                  0xf07e0703687a650337345b034322dfca042a16182d04ceabe3d404,
                  0xf801b501ecbc028b8802a48f02])
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c224 :
    checkPm1HalfCert 250
      0x107102cc0104c2012600c9200608b00440041200800010c5090240509421080 11
      t_Table2Half_c224 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_224`. -/
theorem Table2Half_250_chunk_224 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x107102cc0104c2012600c9200608b00440041200800010c5090240509421080 11 c = true :=
  ⟨t_Table2Half_c224, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c224⟩

private def t_Table2Half_c225 : NatCert :=
  (.branch 67
    (.leaf [
      0xed165b0389aaa7030a077e035eea371904e37af2ec04b6d4b18104,
      0xab01f7cbc503])
    (.branch 72
      (.leaf [
        0x9d260237228103decab5dc04f7ec11b604190a64ea04614c5e5b04,
        0xf2018e0184c302])
      (.branch 126
        (.leaf [
          0x16d5025ef726033122ca03abc5ecc0047a118e9d049619370404,
          0xe301cb01eadcb503])
        (.branch 4
          (.leaf [
            0xaaa702461f31031c5bb503c5d47acb048926ec11044cabc0de04,
            0xf001b6016101e3f202])
          (.branch 22
            (.leaf [
              0xaf0ea03cacbb60384223103aab589a704e326f2ec04c5d4c08104,
              0xab017a015ef702])
            (.branch 129
              (.leaf [
                0x4631027adc02269d3403d5c3ec031907b5035bca61de041cf7118e04,
                0xed01ab01a701])
              (.branch 171
                (.leaf [
                  0x110122d5020a07027a89dc0326f7cbf204c346316404cab51c5b04,
                  0xed01a7015e01])
                (.branch 91
                (.leaf [
                  0x70131c3029d89dc03c0d522037af2e3d404961f19f004a7c5cbec04,
                  0xea01b601aa01])
                (.branch 192
                (.leaf [
                  0xcab60226f7028407ed0396640a0337463103aaa789dc041c191f1104,
                  0xea017a01])
                (.branch 220
                (.leaf [
                  0x2601ed1c02c3463103495e1903f2e3d5b1040784614c0411f7cbec04,
                  0xb6019601])
                (.branch 17
                (.leaf [
                  0x310a02cab5a703c5d4b103ea4c37c30407eddef004228461d504,
                  0xf201965e02])
                (.branch 213
                (.leaf [
                  0xed8e024c4602263402aaa78903f00a311f047ac5cbf704191c07b504,
                  0xb601])
                (.branch 49
                (.leaf [
                  0xedea02e3d402aa9602498e5e03c5b6a7cb044c1907b504897af2ec04,
                  0x9d01])
                (.branch 94
                (.leaf [
                  0xc3840246342203d4f27ae3040a1c0703cab6cbc504aab5a78904,
                  0xedec02])
                (.branch 181
                (.leaf [
                  0x37018461020a4902b19df003d47ae3c5041f34229604cbf226f704,
                  0xec01])
                (.branch 150
                (.leaf [
                  0xb101f7490246c302edde1c0704897a9d03caa7b6c50426d4e3f204,
                  0xea01])
                (.branch 236
                (.leaf [
                  0xaa01840137010a4902646102b19d8ef00422461f34041c194c0704,
                  0xd401ca01])
                (.branch 142
                (.leaf [
                  0xca01aa01f2e3d4260446372203640a19ea04c5b6a7cb04de4c618404])
                (.branch 242
                (.leaf [
                  0xaa019d010a0149340284c5b60364c361034637074c041f1c192204,
                  0xca01])
                (.leaf [
                  0xe3de840346343722049d7a8903190a641f04d4b6cbc504611c074c04,
                  0xca01c3b102aaa702f7492603f0edea03])
                )
                )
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

private theorem ok_Table2Half_c225 :
    checkPm1HalfCert 250
      0x85340850300c2900620c802040421244000012480013480092004492420490 11
      t_Table2Half_c225 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_225`. -/
theorem Table2Half_250_chunk_225 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x85340850300c2900620c802040421244000012480013480092004492420490 11 c = true :=
  ⟨t_Table2Half_c225, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c225⟩

private def t_Table2Half_c226 : NatCert :=
  (.branch 133
    (.leaf [
      0xec3cc3035ba002b6a48195044cf13e032d190aea04200c1b8f04,
      0xc701f25402e29ddc03])
    (.branch 234
      (.leaf [
        0x841b0c03deca9a032011f7f1046854b6033e61705b0495269d8f04,
        0xf401a4018e3b02])
      (.branch 154
        (.leaf [
          0xb58edc03b681a40361705e033c2d190a040c1bec3e0420e211f704,
          0xc701f2f102845402])
        (.branch 32
          (.leaf [
            0xa49581036854b6035e3b8e70042d190a3c04deca8b5b04b5dcb8c704,
            0x8801f4e502c38402])
          (.branch 91
            (.leaf [
              0xdfdcf1033bc7b8039d766803192273030c1b2d3c04b6a4958f04,
              0x88018101ecc30254f202])
            (.branch 25
              (.leaf [
                0xc38454033ba4b803689ddc030cec26f204763e6170049581b68f04,
                0xe201deca028ef702])
              (.branch 112
                (.leaf [
                  0x54f202de9d8b0388f137032d1b0cec0464c7dc0a04b695a48f04,
                  0xb801f4e502813c02])
                (.branch 143
                (.leaf [
                  0x5e3b02cab5028811f703c3a08b03544cde03dcdf2237047661736404,
                  0xa01f4ec02])
                (.branch 220
                (.leaf [
                  0xf4f2025e81022d3b028811f72604c3844c610454b695033c1b0cec04,
                  0xa0017601])
                (.branch 136
                (.leaf [
                  0x5e3b02a0df680322845403b54cf4e504a48195b6041b0c2d3c04,
                  0xf201ca010a01c3ec02])
                (.branch 229
                (.leaf [
                  0x81f202c36102f1116403b8b695ca04228454033e9d3b033c1b0cec04,
                  0xde018e012d01])
                (.branch 182
                (.leaf [
                  0xf4f1f203c38ea0032d0a0c033c223703de4c9d8b0473643b5e04,
                  0xc7012601617602])
                (.branch 76
                (.leaf [
                  0xca2202640a028ef711033c2d3b037668df03261bec0c04a4b895c704,
                  0xf201e201a001])
                (.branch 199
                (.leaf [
                  0x8e8b02f28102613e73035484c30326119d0337f4dff1043c1b0cec04,
                  0xe2012d01])
                (.branch 157
                (.leaf [
                  0x73646103542d0a03b5cab803f2ecf4f1041b0c84c304813c372204,
                  0xdf01a401])
                (.branch 195
                (.leaf [
                  0x3e015ede02766802e2f1f4032da43b031126f70322cadf030a817303,
                  0xf2019501])
                (.branch 241
                (.leaf [
                  0xa495028b68021b0c2d03de845403736176035e26b83b043c812203,
                  0xb501])
                (.branch 115
                (.leaf [
                  0x3701cab5028e8b023c2d02f7f2f4038454de03261b0cec04a0df9503,
                  0xa401])
                (.branch 60
                (.leaf [
                  0xf2a402845402f4dfe203b5a08e038b647603b85e26f70461cade03,
                  0x1101])
                (.branch 223
                (.leaf [
                  0x8b018401f71102613e02f2a481032d0a54033b5e640326ec1b0c04,
                  0xb501])
                (.leaf [
                  0x8e11f703a0688b036164760354372203b8263b5e041b0cecf204,
                  0xf4e202de84022d0a023ecab503a4958103])
                )
                )
                )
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

private theorem ok_Table2Half_c226 :
    checkPm1HalfCert 250
      0x961424d0000488016000112420c9320049011248101000588020450a021400 11
      t_Table2Half_c226 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_226`. -/
theorem Table2Half_250_chunk_226 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x961424d0000488016000112420c9320049011248101000588020450a021400 11 c = true :=
  ⟨t_Table2Half_c226, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c226⟩

private def t_Table2Half_c227 : NatCert :=
  (.branch 222
    (.leaf [
      0xf468e50346b8c3038e704d3b042ab6a1039581a4cb04190a043c04,
      0xea01d4b102962d02])
    (.branch 177
      (.leaf [
        0x46f402ed845403c7a4953b04963c2d0a0419ea8be5041ccab8b504,
        0xa1014d010701dc6802])
      (.branch 184
        (.leaf [
          0x5b4d8e032d2a3c038b68f4e5045754d4420407707e84041916049604,
          0xe3ab02cb8102])
        (.branch 240
          (.leaf [
            0x3c2d02cb68b60316c304d504f4b5468504d4a4953b045b1c8bca04,
            0xe30188014d01a18402])
          (.branch 139
            (.leaf [
              0x5e8102162a02cb545703c73ba40370077e84043c0a2d039542d4b604,
              0x4d01e3ab02b5a102])
            (.branch 22
              (.branch 149
                (.leaf [
                  0xab0168014d01b5a1025ec0023184020aeae503])
                (.branch 182
                (.leaf [
                  0xf401e3015ec002319a023c3b020aeac7e504])
                (.leaf [
                  0xe3abc0039a68ca033c3b0254318403cba481d4040aeac7e504,
                  0x7e015e014d01f4b5a103])
                ))
              (.branch 181
                (.branch 150
                (.leaf [
                  0xe3017e0142012a019a68023154024d3bd403])
                (.branch 212
                (.leaf [
                  0x880168015e01842a02319a022d040a3c04])
                (.branch 60
                (.leaf [
                  0x5e014d01e3a4029a88027e8402cb545703])
                (.branch 45
                (.leaf [
                  0x950168015e0157014d01ab8802319a028481e303])
                (.branch 129
                (.leaf [
                  0xd50168013b01ab88025754022a4d02319a02])
                (.leaf [
                  0xab8802cb68024d2a027e5702319a02e3a4953b0404d584030a425403,
                  0x5e01])
                )
                )
                )
                )
                )
                (.branch 132
                (.leaf [
                  0x1cf4029a68ca035ec08e033c2dea1904d4a4953b040adce5c704,
                  0x88014601cb57024d4202])
                (.branch 10
                (.branch 212
                (.leaf [
                  0xf401ed0188012a01c346025e708e03ca9a688504])
                (.leaf [
                  0xc3460257e3024d2a02f4959a035ed5c00368cbcab6048e703b8504,
                  0xed01a4a102ab8802])
                )
                (.branch 202
                (.leaf [
                  0x2d5402815e96033bd4e3a40407467e03ab888ec004423cea1904,
                  0x5701f4e502c32a02])
                (.branch 212
                (.leaf [
                  0x9688023cc331032a1c07035e5b708e049a68f485042d04ea1904,
                  0xed014601c7e502])
                (.branch 60
                (.leaf [
                  0x889a025ec002467e021cf48503cb54b657044d8e705b04dcc7a4e504,
                  0xed01e301a101])
                (.branch 142
                (.leaf [
                  0xc7d5022aa102314602cb5457039af468e504ea19422d04b6a4819504,
                  0xe3017e01])
                (.branch 229
                (.leaf [
                  0xab88c003704d3b034631c303d52d0496045754b642041c077e03,
                  0x2a01958102])
                (.branch 45
                (.leaf [
                  0xc34631039581b603ed1c07035ec70257e3c003f468859a044d5b7003,
                  0xdc01ab8802])
                (.branch 149
                (.leaf [
                  0xa15702856802c3314603ab88c0032a071c035b4d7003195eea0404,
                  0xed01dc01d501])
                (.branch 94
                (.leaf [
                  0x4d2a0288ab02f4cb6803a1a402c3319a03ed7e071c04545742b604,
                  0xe301dc014601])
                (.branch 182
                (.leaf [
                  0xe3c002319a0296880207ed700346853b0319f41c03d5c3ea0404,
                  0x5b01dcc702])
                (.branch 195
                (.leaf [
                  0x4d010701e38102f4856803a1574203ed5b1c03c73ba403ab96881904,
                  0xdc01])
                (.leaf [
                  0x465bf40354425703704d853b04cb9681a404077eed1c04ab88ea1904,
                  0x4019a3102a12a02dcc76803e3c0d503])
                )
                )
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

private theorem ok_Table2Half_c227 :
    checkPm1HalfCert 250
      0x11242850300c89016208120460493240010100489020441802240012400490 11
      t_Table2Half_c227 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_227`. -/
theorem Table2Half_250_chunk_227 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x11242850300c89016208120460493240010100489020441802240012400490 11 c = true :=
  ⟨t_Table2Half_c227, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c227⟩

private def t_Table2Half_c228 : NatCert :=
  (.branch 27
    (.leaf [
      0x57b102768861ab04544631033b9a9503f7117085045e5b4c4904,
      0xa001f4bc02968102])
    (.branch 132
      (.leaf [
        0x5ec0029a95f403f24d3b03423c2d1904b157cb18044911f72604,
        0xec0188011c01a04602])
      (.branch 177
        (.leaf [
          0x8f3c02764d610311494603962da1ec043b26f89504071c4c1904,
          0xa001f7f402ed5402])
        (.branch 242
          (.leaf [
            0x969502071c760311498803c3a0314604182d3c19045b4c706104,
            0x9a01b6ab025e8502])
          (.branch 38
            (.leaf [
              0x46c3a0039657a103ed1c540381c0760342192d3c04077e614c04,
              0xf401d501ab01bc2ab603])
            (.branch 76
              (.leaf [
                0x763102f8e3d503a1422d03888511f7043c8f1895042abc0cec04,
                0xed01a0013b01cbb602])
              (.branch 60
                (.branch 91
                (.leaf [
                  0xa1018501f8e3028876c003cb54b65704])
                (.branch 247
                (.leaf [
                  0xc0019a014d0154570246a002ed7e617604])
                (.leaf [
                  0xa04602889a02b6a17e03f8e3c003545749031c8511034d70766104,
                  0xed015e01f4cb02])
                )
                )
                (.branch 97
                (.branch 149
                (.leaf [
                  0x4601a15702191149032d2aec0c04])
                (.leaf [
                  0x2abc02f7a1f403f8818f0342570c03463b490319182d0311eccbb604,
                  0xe3019a015401])
                )
                (.branch 73
                (.leaf [
                  0xa031c30342a102bc2a4d03ed07761c048f18b695042dcbec0c04,
                  0xe301f4850296f802])
                (.branch 149
                (.leaf [
                  0x8588025b4d02c33146035ed5c003191c11032d2a0cec04ed07707604,
                  0xab01a15702])
                (.branch 236
                (.leaf [
                  0x5e3b02425702a09a5b03f88f188104543146031c071903704d857604,
                  0x88017e01])
                (.branch 118
                (.leaf [
                  0xc3a0025e5b022aa102191802f8e311f704544257b6042d960ccb04,
                  0x8f013b01f4bc02])
                (.branch 182
                (.leaf [
                  0xc0702889a02f8e3d5c004ed1c5b03463b85032d961903c331a07004,
                  0xf4015e01])
                (.branch 12
                (.leaf [
                  0x54019a5bed03ab19880381f818c0043b705e034631a003f41c85f704,
                  0xd501a101])
                (.branch 112
                (.leaf [
                  0x5446022a1c02ab968803cbbcf40381f8e3c00442a15703192d1803,
                  0xd5019a8f02])
                (.branch 24
                (.leaf [
                  0xe3bc0296ab02ed7e070342a10288859a035431c3460411f75b1c04,
                  0xf401a0015e01])
                (.branch 28
                (.leaf [
                  0xcbbc02d55e029a88024257024d3b0246c3a00381f8e3c004a12d9603,
                  0xab018f01])
                (.branch 45
                (.leaf [
                  0xab8802ed07024dbc025ef78503c3a0319a04f881e3c00411465b03,
                  0xf4015701])
                (.branch 70
                (.leaf [
                  0xf7cb028f9a02d55e024d2abc034257a103f8e3c08104ab88199604,
                  0xed01])
                (.branch 247
                (.leaf [
                  0x8f01ab96023b9a027e8102bc2a4d03d5c0c303544257030719a003,
                  0xed01])
                (.branch 150
                (.leaf [
                  0xc0018f0142013be302ed7e0703118502c3315403bc2a4d03a05b9a03,
                  0xf401])
                (.branch 154
                (.leaf [
                  0xab01a17e02d55e02cb1102bc4d2a030719025457420381f8e3c004])
                (.branch 192
                (.leaf [
                  0xf4018f013b0154310242a102118502ed7e5b03a0071903bc2a4d03])
                (.branch 160
                (.leaf [
                  0xe3012a01ed7e025e3b02f4cbbc0388118503425457038ff88103])
                (.branch 227
                (.leaf [
                  0x8f0188015e014201f4cb022aa1024d8502ed7e5b0331c35403071902])
                (.branch 25
                (.leaf [
                  0xd501cb01ed5b02853b028f81f803a1577e03bc2a4d033154c303])
                (.leaf [
                  0xa142023b5e02881185038f81f803bc2a4d035754cb0307ed7e03,
                  0xd501ab01f45b0231c302])
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c228 :
    checkPm1HalfCert 250
      0x19430080020080910420803046081324041000248903244180224401b021080 11
      t_Table2Half_c228 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_228`. -/
theorem Table2Half_250_chunk_228 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x19430080020080910420803046081324041000248903244180224401b021080 11 c = true :=
  ⟨t_Table2Half_c228, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c228⟩

private def t_Table2Half_c229 : NatCert :=
  (.branch 22
    (.leaf [
      0x3c0143b5029a8b312204b9b6ab84040ae5c7033e507303dfca95b804,
      0xc501aa015e01])
    (.branch 25
      (.leaf [
        0x9a50029d34e203aab9b8950484767085044643c331045b613eca04,
        0x8e01c5b602])
      (.branch 67
        (.leaf [
          0x85b85e03abc5b603a00770032d183c0a049a375be504b9aa955004,
          0xe201c7018b01])
        (.branch 91
          (.leaf [
            0x311f02df07040318b6c5038573887604b9aa95b804222d963c04,
            0xc701c301ab9d02])
          (.branch 133
            (.leaf [
              0xe20702311f02493e4c0318b6c5039d95a003b9aa96ab042d040a3c04,
              0xc701c301])
            (.branch 4
              (.leaf [
                0x706102b9b6ab031c311f03463eb54c04885011e20495aac7b804,
                0xc501e59a02])
              (.branch 49
                (.leaf [
                  0x3e9d02e5c7b5039518c5b604ab8e49880496735e4c0411b9aa5004,
                  0x2d01e20702])
                (.branch 150
                (.leaf [
                  0xe5c70218c502509a02704911e204463ea003b8b6cadf041c0776b504,
                  0xc3019d01])
                (.branch 112
                (.leaf [
                  0x2d011cb802c5b618039d889a8b04ab3c34370464c70a03b9aa509504,
                  0xe5014601])
                (.branch 70
                (.leaf [
                  0x1c019ae5029d8e5e03b6c5ca033c2d180a04736188ab04b9aa955004,
                  0xc7018401])
                (.branch 136
                (.leaf [
                  0xe55e02c3a00284b902342202c5b695df041c074cb504180a2d3c04,
                  0xca01aa01])
                (.branch 154
                (.leaf [
                  0xe234023ec502076102c7aab503b9b684ab042d180a3c041c118e1f04,
                  0x5e01])
                (.branch 171
                (.leaf [
                  0x1801c38b023eb5022d22025ee502116450031c07e20a0495cab8c704,
                  0xdf01])
                (.branch 199
                (.leaf [
                  0x84017301c337023eb6029d8b8e032d183c0349e21134041c07614c04,
                  0xdf01])
                (.leaf [
                  0x3e73617604180a2d3c04cab8b695044c071cb504493411e204,
                  0xe501c5c38403aa50b9032237df039d8e8ba004641f5e03])
                )
                )
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c229 :
    checkPm1HalfCert 250
      0x24800004a803600c012460493000490012480112485092200493420490 11
      t_Table2Half_c229 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_229`. -/
theorem Table2Half_250_chunk_229 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x24800004a803600c012460493000490012480112485092200493420490 11 c = true :=
  ⟨t_Table2Half_c229, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c229⟩

end ForbiddenDifferences
