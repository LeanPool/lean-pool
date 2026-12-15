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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 29)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c121 : NatCert :=
  (.branch 218
    (.leaf [
      0x8b5b28036ca16e031f118e0304220d340431b8269a04615e4f6404,
      0xa30165013b01])
    (.branch 110
      (.leaf [
        0x2261d503aaa748038e7adc0328265b1104815e4f04040d31341f04,
        0x6401c5b6b103])
      (.branch 197
        (.leaf [
          0xaa50b903a326b8030de55b031f8e3411042822319a04d5644f5e04,
          0x68016101048b02])
        (.branch 32
          (.branch 79
            (.leaf [
              0x4801a495028b68022aa1b6030d5be503])
            (.branch 177
              (.leaf [
                0xa10154014d010d01dc8b68e504953bb8a404])
              (.branch 13
                (.leaf [
                  0x5401a14802dc8b68034d3b8e03b8a495b604])
                (.branch 182
                (.leaf [
                  0xd5019a3b02483102e55b5e03dc8e048b04])
                (.leaf [
                  0x68dc02a16c023154024d2a4803953ba4b8045be59a8b0481045e03,
                  0xd5018e01])
                ))))
          (.branch 220
            (.branch 177
              (.leaf [
                0xa101610154010d01958f021128024d3b2603])
              (.branch 38
                (.leaf [
                  0x810161015401bc4802a12ab6030dd56c03])
                (.branch 108
                (.leaf [
                  0xbc0154013b015b1102a3319a032a184d03])
                (.leaf [
                  0x54013b95020dd55e03bc4d482a04319aa303115b28038f81b61804,
                  0xa1016101])
                )))
            (.branch 182
              (.branch 94
                (.leaf [
                  0xf13402aa7a48039a8b223104])
                (.leaf [
                  0x48d502aa503b03f1a38e7a04220d04340428e59a5b041f314f6404,
                  0x8b0161012601]))
              (.branch 100
                (.branch 170
                (.leaf [
                  0x68013e012801b18e020d220226e58f03])
                (.leaf [
                  0x5468020d2202bcb995a70418b1482a04e228e5df04b8a4a18f04,
                  0x3e0126018e7a02])
                )
                (.branch 40
                (.branch 170
                (.leaf [
                  0xf10d02688f02614d3e03b134a38e04])
                (.leaf [
                  0x613e020d3402f18e7a65044d50183b04a7bcb94804a4a1a38f04,
                  0xb1016801b89502])
                )
                (.branch 163
                (.branch 170
                (.leaf [
                  0x6c011f4f028b68e503613e5b0304220d03])
                (.branch 13
                (.leaf [
                  0x8b016501614f025468023b3e02bc48b9a704])
                (.branch 34
                (.leaf [
                  0x4f015b3e02e5686503183b02bcb9a74804])
                (.branch 72
                (.leaf [
                  0xdf01810154018be56803613e5b033b4f02])
                (.branch 229
                (.leaf [
                  0x54013b01a72a3e0381041803616c4f03])
                (.branch 79
                (.leaf [
                  0xdf01b9018b0118013e5b026568022abca703])
                (.branch 167
                (.leaf [
                  0x8b016c0165013b011f01615b0218048103])
                (.branch 62
                (.leaf [
                  0xdf018b016c011f01b9bc0254680218048103])
                (.branch 104
                (.leaf [
                  0xbc016c013b015b61021f2a0281041803])
                (.branch 129
                (.leaf [
                  0xdf018b01650154013b012abc02615b02])
                (.branch 4
                (.leaf [
                  0x6c01650154013b01bcb9025b61022a1f02])
                (.leaf [
                  0xdf018b016c0165013b01541f02b9bc02615b02182a02])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 170
                (.leaf [
                  0xd56c02318b0226e59a8f04613e4d5b0404b15e4f041f34220d04,
                  0x6801f18e02])
                (.branch 72
                (.leaf [
                  0x8b6802a4958103118e025422023ef18f03e50d5e5b043bb8269a04,
                  0xe2df02614f02])
                (.branch 79
                (.leaf [
                  0x3e01a418950334115b037a6865032a220d03b9bca7f104a18fe2e504,
                  0xdf018b01])
                (.branch 143
                (.leaf [
                  0xd58b02b91102543102615e5b03dfbca74d042a1fb10334040d2204,
                  0x65013b01])
                (.branch 13
                (.branch 185
                (.leaf [
                  0xa101610154018e8b022665023b4d3e03])
                (.leaf [
                  0x8b016101bcb102a4a1027a118e036854a703503b3e4d0426b8956504,
                  0xe201])
                )
                (.branch 149
                (.leaf [
                  0xa17a02d55e04034d3e028b68e503312261032ab11f0311348e5b04,
                  0xf1e202])
                (.branch 177
                (.leaf [
                  0x61018b6802a43bb803e250a103542202f1117a034d3ea70326e56503,
                  0xdf01])
                (.branch 229
                (.leaf [
                  0x7a018104025431023e2aa703348e11f104504d3b1804d5616c2204,
                  0xb801])
                (.branch 34
                (.leaf [
                  0xbc01680118018e5e5b03a4a1a70326b865037a11f1b9043b4d3e5004,
                  0xe201])
                (.branch 142
                (.leaf [
                  0xe201bc016854021850026c61d503b89a26310481a4b903a72a3ea104])
                (.branch 80
                (.branch 49
                (.leaf [
                  0xf101d50402687a02a4816c032abca703])
                (.leaf [
                  0x8b017a01b8260281a4025468023404022a1f02d5616c03f1dfbca704])
                )
                (.branch 184
                (.leaf [
                  0x8b01f1bc026c6102546802810402187a025be21134043ea72a4d04])
                (.branch 167
                (.leaf [
                  0xe2013b011f017a65028b319a0381041803d5616c5e0434115b2604])
                (.branch 38
                (.leaf [
                  0xe201bc01d56102688b021f540204df02a13e2a0381a46c037af1b903])
                (.branch 241
                (.leaf [
                  0xa1015b016854023ba4022a4d02318b9a03d56c5e610481041803])
                (.branch 91
                (.leaf [
                  0xdf01d501b9013b012abc0254311f03a16ca40365687a0381041803])
                (.branch 24
                (.leaf [
                  0x8b015401dfbc02a13e026c5e6103b911e203659a6803341f3103])
                (.branch 108
                (.leaf [
                  0xbc0165013b011f018b0402e2b911035468023e4d2a03319adf03])
                (.branch 31
                (.leaf [
                  0xbc01e2a102d561029a8b02a4b90204df023b3e4d037a686503])
                (.branch 104
                (.leaf [
                  0xd501bc01a1013ba402316102e211340381045e032a4d3e03])
                (.branch 4
                (.leaf [
                  0xe201bc0161013b01a4a1029a6502543102b9117a032a4d3e03])
                (.branch 49
                (.leaf [
                  0xd501bc01a10165e202815e023ba4024d2a3e037a11b903])
                (.leaf [
                  0xdfbc02a48102a12a02659a02d5615e0334e2027a11b9034d3e3b03,
                  0x8b015401])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c121 :
    checkPm1HalfCert 244
      0x20024942000201342049a0420c802040051324811a1004812054581022010 10
      t_Table2Half_c121 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_121`. -/
theorem Table2Half_244_chunk_121 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x20024942000201342049a0420c802040051324811a1004812054581022010 10 c = true :=
  ⟨t_Table2Half_c121, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c121⟩

private def t_Table2Half_c122 : NatCert :=
  (.branch 218
    (.leaf [
      0x7061ed03643b02c7de0dca04ce0c6e65049d8e344304b81c85a304,
      0xf2a102])
    (.branch 101
      (.leaf [
        0xed6102e33b02349602bca74d03cb18c0b1041cca85a304430dde8404,
        0xb901a18f02])
      (.branch 197
        (.leaf [
          0x8e9d02706802646102b9aa0c031b0d1ced045796344304506ea38504,
          0xb801f2de02])
        (.branch 185
          (.leaf [
            0x188f0285646103f2e3d4c0043e704d3b04ca1c0dde0443348ea304,
            0xed01a1019d01])
          (.branch 143
            (.leaf [
              0xed0dca03cbb1c003966434033b4d7085041cde614304aaa7bc4804,
              0xdc01ece302])
            (.branch 163
              (.leaf [
                0x619602d43be3030dde840318aa4857043e1bb6a704f2cbce0c04,
                0xecbc02dc6802])
              (.branch 203
                (.leaf [
                  0xc7640284706103a1b86e031ced0dde048edc344304504d3b8504,
                  0x9d01f1e302])
                (.branch 59
                (.leaf [
                  0x96ec0268dcca03b157483404841bb6a1041cedde0d040ccebca704,
                  0xf101c06102])
                (.branch 202
                (.leaf [
                  0xaaa4029d8e026e50180364349603d4f27a03e31bce0c04c0b1485704,
                  0xec018401])
                (.branch 12
                (.branch 142
                (.leaf [
                  0xb8016801610148a10264c70218b695a404])
                (.branch 184
                (.leaf [
                  0x9d01610170680248187a03f164344304])
                (.branch 67
                (.leaf [
                  0xed01c701a17a02b61895a40470856803])
                (.leaf [
                  0xc701a101ed7002f1346403b695a4031c85610318c04803dc9d687a04])
                )
                )
                )
                (.branch 72
                (.leaf [
                  0xf2f1029d8e02706802c764dc03b61bec3e0485840dde04a495b86e04,
                  0x6101])
                (.branch 27
                (.leaf [
                  0xde9d02c7bc02706802d457b10364618503b8aaa495048e3443dc04,
                  0xf1019601])
                (.branch 220
                (.leaf [
                  0xa1019596024d6e02ed1c0d03bce3f2ec048570618404b6b1185704,
                  0xc001])
                (.branch 87
                (.leaf [
                  0x50018e1c023e9d02b8a4c7950484ed7003f1ecbca70464614d8504,
                  0x6801])
                (.branch 133
                (.leaf [
                  0xc7019601f1e3d403c09d4303b6a1a73e0418aaa49504bccef2ec04,
                  0xed01])
                (.branch 242
                (.leaf [
                  0x9d016401b684021c0d02c7aab8033e7061036e50189504968e344304])
                (.branch 110
                (.leaf [
                  0x1c01aaa702b6d4b103966461037ae3ec030dedde84049d8e344304,
                  0xc001])
                (.branch 182
                (.leaf [
                  0xf1019601aa7a02706102c0e3ce03c7506403ed1cde0d049d8e344304])
                (.branch 192
                (.leaf [
                  0xa401f17a02ed1c02c76402706802504d3e038496a103aa95bca704])
                (.branch 241
                (.leaf [
                  0xc701b101a196021cde02689d02504d180370ed846104b8a4aa9504])
                (.branch 132
                (.leaf [
                  0xec01d40164011c01687a023e4d02b8a4c703b1349d8e04aa95185004])
                (.branch 149
                (.leaf [
                  0xed01ce0168016401b18e3403eca17a03613e4d70040dde1c4304])
                (.branch 170
                (.leaf [
                  0x68016401edec02d4e3029d8e34b104613e4d70040dde1c4304])
                (.branch 236
                (.leaf [
                  0x1c01d4b102687002c7b8a403180d0264614d039d8e344304])
                (.leaf [
                  0x18a402e3cebcb104a1d47a03de0dc70370613e4d04968e344304,
                  0xa7016450029d6802edb81c03])
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c122 :
    checkPm1HalfCert 244
      0x6300854104ca11342049a2060c03004014132008121084810000019003000 10
      t_Table2Half_c122 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_122`. -/
theorem Table2Half_244_chunk_122 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6300854104ca11342049a2060c03004014132008121084810000019003000 10 c = true :=
  ⟨t_Table2Half_c122, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c122⟩

private def t_Table2Half_c123 : NatCert :=
  (.branch 13
    (.leaf [
      0x61013701ce6526f2043b466403a3a16eb8049d8e4fa0041949118804,
      0xf0018b01])
    (.branch 100
      (.leaf [
        0x2201b8a1029d2602ab4c3749046e0cce4204edca1cde04a08e077004,
        0xf201])
      (.branch 79
        (.leaf [
          0x701b5a1028b5bca03ab883703341143a3046e65ce42047e0cf0de04,
          0xf2012201])
        (.branch 163
          (.leaf [
            0x3b0165ce0288766103f01f42035b4c8b46042204ea3704f20c7ede04,
            0x6c01])
          (.branch 222
            (.branch 73
              (.leaf [
                0xea01ce01a101a00176016e016501])
              (.branch 4
                (.leaf [
                  0xce01a1014611023bb86e0370652603])
                (.leaf [
                  0xce01a10176018e650246a0020ab80226341103ea192237043b6e7003])))
            (.branch 112
              (.leaf [
                0x4601a16c029a8b880342ce0cf2041c0ab8039d04344304ab37ea1904,
                0xc701])
              (.branch 67
                (.leaf [
                  0xf2a102abce02855e02ed8b5b030c0a077e049ab8656e0437ea19a004,
                  0xc701])
                (.branch 25
                (.leaf [
                  0xf2ed02caa102858e02317661036ece0c650446345b7e043bb89a2604,
                  0x9d01])
                (.branch 184
                (.leaf [
                  0x6c019d11027e0776035b8ba08e0442f2ce0c044c61ab030422373404])
                (.branch 142
                (.leaf [
                  0xca9a02614c02f2ce2603eac77603a1426e0346373122040a7e0c6c04])
                (.branch 55
                (.leaf [
                  0x8b013b6e02119d02f27ea103f01f0ac70461caed1c046526ce0c04,
                  0xb501])
                (.branch 118
                (.branch 38
                (.leaf [
                  0xa0014c01ca22026ca102f0421f0a04])
                (.leaf [
                  0x4c013b01ca2202a0a1020a6c02f01f5e0334115b490465f20c4204,
                  0xce01])
                )
                (.branch 91
                (.leaf [
                  0x70402a16c02f0c7ea039d88ab03853b6e03311f2203650cf24204,
                  0xce01])
                (.branch 154
                (.leaf [
                  0xf2ce02b5a102045e02611c0703ab42ea034611341f040a0c6c7e04,
                  0xc701])
                (.branch 126
                (.leaf [
                  0xab015e3b0231ca026e65ce420422eac7039d048ba0048811268504,
                  0xb501])
                (.branch 234
                (.leaf [
                  0x9d011f010701a16c02853b460331ca611c0465ce0c6e044934261104])
                (.branch 133
                (.leaf [
                  0xed01c701a16c029d65024c49ab030704a00342f2ce0c04311f0af004])
                (.branch 31
                (.leaf [
                  0x6501493b02edcab503a16c6e034c07610326ce0cf204a09d8b0404])
                (.branch 73
                (.leaf [
                  0xce01c701a1019d6502ed07b50331611cca04f2420cf0048b6ea003])
                (.branch 157
                (.leaf [
                  0xed01c701a16cf203310a024607b5036ece420c0422ca611c04])
                (.leaf [
                  0x8b886e03310af00334112603b50746a00422ca1c61044265ce0c04,
                  0xab4c02ed0402f2a16c03c73b5e03])
                )
                )
                )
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

private theorem ok_Table2Half_c123 :
    checkPm1HalfCert 244
      0x52400400044800120080b24004920404150324800924c0892004492023490 10
      t_Table2Half_c123 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_123`. -/
theorem Table2Half_244_chunk_123 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x52400400044800120080b24004920404150324800924c0892004492023490 10 c = true :=
  ⟨t_Table2Half_c123, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c123⟩

private def t_Table2Half_c124 : NatCert :=
  (.branch 101
    (.leaf [
      0xe31102a18fa303a75402614da003cbb9bcb104371996033b49464f04,
      0xf001c38b02])
    (.branch 203
      (.leaf [
        0x614d02f0dc9d8e048b881964043720a0038f506ea30449463b4f04,
        0xe3013c01b8a102])
      (.branch 32
        (.leaf [
          0xb8a1b603e3b148038b888e033c2d1996045446c34f04d4a4953b04,
          0xf0014d0168dc02])
        (.branch 59
          (.leaf [
            0xa3110254a7680361a0c3033796881904e28fa1b604bc48ceb904,
            0xec01f0b1028bdc02])
          (.branch 143
            (.leaf [
              0xa0614d03493702ecb996035446c34f04aaa7bc48048b88196404,
              0x1101f0dc02e3b102])
            (.branch 185
              (.leaf [
                0xa39d02f2e3d426048b46c36404a1c53e0349371988044d8e4fa004,
                0x6101f05402])
              (.branch 161
                (.leaf [
                  0xdc688b03193c02e3bcb1ce04495446370411888e9d044d61644f04,
                  0xf001c301952602])
                (.branch 220
                (.leaf [
                  0x962dec03c346540348e3b10361a04d038849261104bc3c6e9504,
                  0xf201b601a31902])
                (.branch 136
                (.branch 84
                (.leaf [
                  0xa401ec3c02a04da30348e3cebc04])
                (.leaf [
                  0x6801ec3c2d034df202a395a403c3464fa00448d4e3ce04b6c5bca704,
                  0xf001aa01])
                )
                (.branch 149
                (.branch 70
                (.leaf [
                  0xecce02614d02192d02f0b18e03687af203])
                (.leaf [
                  0xec2d028b640248ce023e614d03687af20349191103c3b14f8e04,
                  0x3701f0e202])
                )
                (.branch 77
                (.leaf [
                  0xf0b102a4e30249b8027a689d03543746c3042d3c199604aacee21104,
                  0xec018b01])
                (.branch 206
                (.branch 79
                (.leaf [
                  0xf001a3018b013701b63e022da4027a6802])
                (.leaf [
                  0x61012d017a8e02b8b6a403503e021964a3035437464904689d8ba004,
                  0xf001])
                )
                (.branch 17
                (.branch 84
                (.leaf [
                  0x8b01b8a402bcb14803613ea0033c9602])
                (.leaf [
                  0xf0b8028b6802379602a7f2a403614fc3a004bcc548b1042d3c6e03,
                  0xd4013e01])
                )
                (.branch 84
                (.leaf [
                  0xa401a0610226b802ec503c3e04b148bce3048b641996047a8e9da304,
                  0xe201])
                (.branch 163
                (.leaf [
                  0xf2f0028b68023e6102e3d4c5480437c346033c2d9603b6a7bcec04,
                  0xaa014f01])
                (.branch 236
                (.leaf [
                  0x6101b148d403b8a4aa038b686e036419f003374946039d8ea04f04,
                  0xe201])
                (.branch 72
                (.branch 160
                (.leaf [
                  0xe20164013c2d02f22602b8b6a403])
                (.leaf [
                  0x8e013e01f22602371902b8a4b603688b9d032d3c6e036461c34f04,
                  0xe201])
                )
                (.branch 79
                (.leaf [
                  0x3e01f0e2028b6802bcaa02379602f27ad4e3042d6e3c03c5b6a7a404])
                (.branch 62
                (.leaf [
                  0xbc0137017a6802b8f002c3b18e032da4aa0326d4f2038b64199604,
                  0xe201])
                (.branch 150
                (.leaf [
                  0xb801a701a0c302506e02f2e3d426049d7a68034946e203bcb6b1c504])
                (.branch 195
                (.leaf [
                  0xf001bc017a9d02491902a42daa0368b6a70326d4e3f2046e50e203])
                (.branch 226
                (.leaf [
                  0x7a01bcb102646102b826022da402a08b8e033c37190368a7f203])
                (.branch 164
                (.leaf [
                  0xf001610150017a6802492602bcb1024664023c371903a08b8e9d04])
                (.leaf [
                  0x7a9d8e03502daa03f2e3d426043c371903b6c5bcb104a08b6e6804,
                  0xf001a701616402b8494603])
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c124 :
    checkPm1HalfCert 244
      0x5100c101048281342049b2060c900040041320011a3405880204102020000 10
      t_Table2Half_c124 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_124`. -/
theorem Table2Half_244_chunk_124 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5100c101048281342049b2060c900040041320011a3405880204102020000 10 c = true :=
  ⟨t_Table2Half_c124, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c124⟩

private def t_Table2Half_c125 : NatCert :=
  (.branch 67
    (.leaf [
      0xabe302aaa7024f0a0207ed7e03cb7ac5ec045e3719ea04b6d4b18104,
      0xf2015b01])
    (.branch 79
      (.leaf [
        0x223702c5e3d403cab6b5a70407f0de7e0411ec7acb043496ab4804,
        0xf201aa015b01])
      (.branch 126
        (.leaf [
          0xeccb2603dcb5ca03195e96039d8e7a1104e3c5abc004ea37220404,
          0xd5013101])
        (.branch 171
          (.leaf [
            0xed07025ed502117a022231460326f2cb03b55b1cca04810a046404,
            0xc301dca702])
          (.branch 4
            (.leaf [
              0x6101aa7a02a7b6c503461f31031c5b4cb50426eccb1104e3f2c0de04,
              0xf001d401])
            (.branch 192
              (.leaf [
                0xcaed02263102aa7adc03b6a78403074637031c115b03191f640a04,
                0xea019601])
              (.branch 129
                (.leaf [
                  0xa7ec0248463103dc9d8e7a04ca61ded504265b341104b507ed1c04,
                  0xc3011901])
                (.branch 72
                (.leaf [
                  0xc38e02b68402f2ecde03371922039d261103ea64b5dc04614c5e5b04,
                  0xca010a01])
                (.branch 91
                (.leaf [
                  0x701c331029ddc02f2e3d47a0422ead503961f19f004a7c5cbec04,
                  0xb601aa01])
                (.branch 213
                (.leaf [
                  0xaa01342602f00a3103c5b6a7cb048e7adc034c4607b504191c1f1104,
                  0xed01])
                (.branch 220
                (.leaf [
                  0x96014601f2e3021ced02495e1903c331b103cbec2611040784614c04,
                  0xb601])
                (.branch 17
                (.leaf [
                  0xa01965e02a7cab503c3b1c50337223103f2edf0ea04074c846104,
                  0xde01d401])
                (.branch 49
                (.leaf [
                  0x9d01f2ea02aa9602edb5078e04c5e3d47a04495e194c04b6a7cbec04])
                (.branch 150
                (.leaf [
                  0xa70149019d7a02c3ea02074602b6b1c50326e3d4f204de1ccab504,
                  0xed01])
                (.branch 181
                (.leaf [
                  0x9d0137010a0184612203f2ece37a041ff05e0349342603cbc5d4b104])
                (.branch 94
                (.leaf [
                  0xca01aa010a0184c30246342203d4f2e37a041c07ed03a7b6cbc504,
                  0xec01])
                (.branch 222
                (.leaf [
                  0xaaa702c34602d426028e7a02190aea64043722344904b6b1c5cb04])
                (.branch 177
                (.leaf [
                  0x26010a01aa7a0284a702646102edeaec0349463722041c194c0704,
                  0xca01])
                (.branch 7
                (.leaf [
                  0xca01aa01490164eac3039d7a021f342203d4f2e32604a7b6c5cb04,
                  0xec01])
                (.branch 34
                (.leaf [
                  0xed01b601aa012601c34c020a64029d8ef003f2e3d47a04a7c5eccb04])
                (.branch 195
                (.leaf [
                  0x4901f0ed02aa7a02cab6a703349d021c1f190a0426e3d4f204])
                (.branch 203
                (.leaf [
                  0xf0ea02e38402349d8e03611ced034946374c04641f0a1904])
                (.leaf [
                  0x9d8e7a03ca611ced044946374c0426e3f2ec04641f0a1904,
                  0xd401aa013401f0ea02c5b684a704])
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c125 :
    checkPm1HalfCert 244
      0x5340850300c2900620c802040401244000012480093480092004492020490 10
      t_Table2Half_c125 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_125`. -/
theorem Table2Half_244_chunk_125 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5340850300c2900620c802040401244000012480093480092004492020490 10 c = true :=
  ⟨t_Table2Half_c125, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c125⟩

private def t_Table2Half_c126 : NatCert :=
  (.branch 182
    (.branch 229
      (.leaf [0xf2014f01aa7a020770023c502d0c04])
      (.leaf [
        0x7aaa02ed700703f2e3ce0c04379a5ba004855e4f50042d0a19ea04,
        0xc7018b013c01]))
    (.branch 229
      (.branch 12
        (.leaf [
          0xb801ab017a017001544f02958118c504])
        (.leaf [
          0x3c07027af2ec03504f4d03b1abd4c504817eaa95042d1b2a1804,
          0xb8017001a75402]))
      (.branch 242
        (.leaf [
          0xe20702abc50270855e4f049a5b37a004183c0a1904b9aa955004,
          0x8b012d01c7b802])
        (.branch 170
          (.leaf [
            0xea3702edec1b03e3b1d4c504a08b5b9a040a07193c045e85704f04,
            0x4d018f6802])
          (.branch 197
            (.leaf [
              0x375e02a08b6803ed7e705b043c0c1b0704504f859a042d0aea1904,
              0xb9b802])
            (.branch 27
              (.leaf [
                0x8b01abb102546802c7b80aea049a5b37a004d481a4950470855e4f04,
                0xe201bc01])
              (.branch 60
                (.branch 79
                (.leaf [
                  0x8b01e3e202cba7a4037e5b027aa1d403])
                (.branch 91
                (.leaf [
                  0xe301c701540185b802cbd47a03a7a1a403])
                (.leaf [
                  0x7e01c7b8027ae3024da0028b9aed03a7a4a103b15e85700454cbd403,
                  0xe201])
                )
                )
                (.branch 12
                (.leaf [
                  0x7aa1025468029a8b5bed048118a4950470855e4f0437ea19a004,
                  0xe201ab01c7b802])
                (.branch 149
                (.leaf [
                  0x7a6802370702ceb1ab03eca12a038bed5b035e854f70042d0a19ea04,
                  0xe2014d01])
                (.branch 177
                (.leaf [
                  0x4d01ed8b020ae20703a7546803b8a4a18f04ec2d50650437a019ea04,
                  0xc7017a01])
                (.branch 234
                (.branch 167
                (.leaf [
                  0xe3018f01850107700265d47a035b9a5003])
                (.leaf [
                  0xe3a4029a85022a07025b504d03cbb9cebc0470656803a18f7ad404,
                  0x7e015401])
                )
                (.branch 80
                (.leaf [
                  0xceab02b80a022abc027e70ed03a481e3d404a0371907046854a7cb04,
                  0x8b017a01])
                (.branch 185
                (.branch 79
                (.leaf [
                  0xe3018b0165018f1802375b022a07027ea1d403])
                (.branch 91
                (.leaf [
                  0xe3018501650154012a1802190702a18fd403])
                (.branch 7
                (.leaf [
                  0xe30165015e0154014d18029a8b8503a18fd403])
                (.branch 112
                (.leaf [
                  0xe3012a019a8b02543702a18fd403190a1803])
                (.branch 154
                (.leaf [
                  0xe3015e0154014d2a02190a1803a17ed403])
                (.branch 212
                (.leaf [
                  0xed01a0012a010a1802858b025e371903])
                (.leaf [
                  0xe301a0016501ed54028fa102858b020a7e024d2a18035e371903])
                )
                )
                )
                )
                )
                )
                (.branch 212
                (.leaf [
                  0x8b6802ed077003ecbca72a04375ba003b84f859a042d180a1904,
                  0xc75e02])
                (.branch 79
                (.branch 236
                (.leaf [
                  0xe2018b68027e0702a4188f03375b02])
                (.branch 203
                (.leaf [
                  0x8f018b016501e3ab027ea102375b022a0702])
                (.branch 143
                (.leaf [
                  0xbc018b016501abe3027ea702375b022a0702])
                (.leaf [
                  0xbc018b01a41802e207027ea7027a686503375b02abe3ce032a2da103])
                )
                )
                )
                (.branch 45
                (.leaf [
                  0xbca702c7b85e03e207ed037a6802abcee3034d857003379a5ba004,
                  0x8b018101])
                (.branch 104
                (.leaf [
                  0xbc01b8a4a10381375e034d2a18037eed5b03abeccee30419070a03,
                  0xe201])
                (.branch 91
                (.branch 164
                (.leaf [
                  0x5401ceab02857a020719022abcec03])
                (.leaf [
                  0x5401e3ab02a12a02cb8102190702c765b8038f187a03a7bcceec04,
                  0x8501])
                )
                (.branch 236
                (.leaf [
                  0x7e015401c7b8028b9a02704da0038118a48f04375e850319070a03,
                  0xe201])
                (.branch 143
                (.branch 7
                (.leaf [
                  0x8b016501e3ab02cb54025e85024dbca703])
                (.branch 112
                (.leaf [
                  0xe301cb018b010a54022abca703ab371903])
                (.leaf [
                  0xe301cb018b0165017eed025e85020a54024d2abca704aba0371904])
                )
                )
                (.branch 160
                (.leaf [
                  0xe2017e012a01a4e30254ed027a6502855eb80318810a03cebca7cb04])
                (.branch 10
                (.leaf [
                  0xcba402ed9a8b03a17a02ceabe3037065024d2abca7045e378503])
                (.branch 164
                (.leaf [
                  0xe2017a015401abce024d2abc039a8b85035e1937037eed700704])
                (.branch 55
                (.leaf [
                  0xe301c7018b01a1b8027e70ed03cb187a0365cee2034d2abca704])
                (.branch 112
                (.leaf [
                  0xab0181015401c7b8028b9a027ae3022aa102191802cebca7cb04])
                (.leaf [
                  0x817e02ceabe303ed07e2037a18cb03c75e1903659ab8034d2abca704,
                  0xa10154018b8502])
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c126 :
    checkPm1HalfCert 244
      0x4342c001048a013420c9304208822440101204811a000108024000b001480 10
      t_Table2Half_c126 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_126`. -/
theorem Table2Half_244_chunk_126 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4342c001048a013420c9304208822440101204811a000108024000b001480 10 c = true :=
  ⟨t_Table2Half_c126, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c126⟩

private def t_Table2Half_c127 : NatCert :=
  (.branch 203
    (.leaf [
      0xb5a1028b5b022a2202658802f1208fa304f07e07de04423c373404,
      0xe3ab02])
    (.branch 12
      (.leaf [
        0xab480268df02f1887a038b5be50322343703cab5a1a3041895b6c504,
        0xe201a401])
      (.branch 182
        (.leaf [
          0xf2f002e5e302073702aace48035b8bde03a37a20f104343c229604,
          0x88012d01])
        (.branch 197
          (.leaf [
            0xa3b5028b680288110237e55b031b2db90307f0de7e04343c229604,
            0xf201aa01])
          (.branch 241
            (.leaf [
              0x2201a49518038b68e503ab4842037e5bde03072a1b3c0496aaa12d04,
              0xb501])
            (.branch 161
              (.leaf [
                0xf01802df0702656802e3ce1103343722200488abde0395bcb93c04,
                0x8b5b02])
              (.branch 32
                (.leaf [
                  0x7e0188ab0268e5022d963c0342d4a495042a07f048048bca5bde04,
                  0xe301b501])
                (.branch 60
                (.leaf [
                  0xdf01a37a02b5e502f2d4e3a4048811e2037e48a7aa048bca5bde04,
                  0xf001])
                (.branch 170
                (.leaf [
                  0x8801a30702e5688f03ca5b8b0322343703ece31b3e04f042f2de04,
                  0xd401])
                (.branch 72
                (.leaf [
                  0x68f202228b02e21188032d1bec0337e5df033ecab55b04a395a48f04,
                  0xde01])
                (.branch 242
                (.leaf [
                  0xb9ab023e8802182d02b507028be502a395ca035b11e2032296343704,
                  0xdf01])
                (.branch 185
                (.leaf [
                  0xdf01a38f028b88022a180265d40234372203cab55b3e04f07e07de04,
                  0xe301])
                (.branch 27
                (.leaf [
                  0xb501a4a3028b68e50388deab035b11e2032296373404bc95dfca04,
                  0xf001d401])
                (.branch 149
                (.leaf [
                  0x8b6802cee20234ab023e88022d2a2203b507de037a11ec0337e55b03,
                  0xf001])
                (.branch 222
                (.leaf [
                  0xbc0168e502a3117a033e2aa7039637223404d465e2ce042da48f03])
                (.branch 226
                (.leaf [
                  0xbc01b50196017e017a680242ab3703228bca0318a42d03ec2a3ea704])
                (.branch 229
                (.leaf [
                  0xd4011801caa3027e070296222d0388117a0342ab3403a73e2aec04])
                (.branch 236
                (.leaf [
                  0x8801b5a302df680242d40218a48f03f07e07038b5bca0322343703])
                (.branch 66
                (.leaf [
                  0x7e01e3bc02188f02968b2203881102072a02b55b3e0368dfa7ca04,
                  0xa301])
                (.leaf [
                  0xf07e070365a4d4032d182a0388117a0368dfcaa7043437ab9604,
                  0xa38f028b2202e3bcce03b55b3e03])
                )
                )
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

private theorem ok_Table2Half_c127 :
    checkPm1HalfCert 244
      0x7102cc0104c2012600c9a0060890044000120080001045090240509021080 10
      t_Table2Half_c127 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_127`. -/
theorem Table2Half_244_chunk_127 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7102cc0104c2012600c9a0060890044000120080001045090240509021080 10 c = true :=
  ⟨t_Table2Half_c127, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c127⟩

private def t_Table2Half_c128 : NatCert :=
  (.branch 12
    (.leaf [
      0x3b01dc6802886102b68118c5045b4ce58b045446221f04df76ea3704,
      0x4801])
    (.branch 203
      (.leaf [
        0xe33b02468b02423c6503846176032af01f0337ea0422045b4c7ede04,
        0xdc018801])
      (.branch 60
        (.leaf [
          0xe5e302468b7603d4c5dfdc04b684a75404615b4cde04aa48577e04,
          0x8801f2f002])
        (.branch 87
          (.leaf [
            0x81c502465b022d3b02dc68e58b041bc38403dfea377604ec2aa73e04,
            0xbc01886102])
          (.branch 129
            (.leaf [
              0x3b2d0248bc02de886103a7685403e5dcce6504465b8b032aec1b3e04,
              0xdf01c301])
            (.branch 132
              (.leaf [
                0xdfd402883e026c3702aa3b182d04481f4603f2f042ea04e568dc6504,
                0xec018b01])
              (.branch 72
                (.branch 234
                (.leaf [
                  0x3b01685402615bde03b61b3e03])
                (.leaf [
                  0xf23b0288de022d1bec0322dc8b03b66854035b4c613e0476dfe53704,
                  0xc301])
                )
                (.branch 220
                (.branch 27
                (.leaf [
                  0xbc0196015b013b0176886103544c4603])
                (.leaf [
                  0x968802e36c02764602f24254033b182d03b6bc2aec045b4c617e04,
                  0xc301])
                )
                (.branch 236
                (.leaf [
                  0x880104df02f0421f03aa3b1803615b4c7e04e5688b76045422463704,
                  0xd401])
                (.branch 84
                (.branch 27
                (.leaf [
                  0x96013b015b6102dfbce503888bea7604])
                (.branch 229
                (.leaf [
                  0x96013b012a017e6c020418023e886103])
                (.branch 62
                (.leaf [
                  0x8b01dfbc027e6c0296b9ce0318ea0403])
                (.leaf [
                  0xdf01e36c02886502183b022abc025b7e610396b9ce038b04ea7604])
                )
                )
                )
                (.branch 126
                (.leaf [
                  0x42012a1802ceb9bc038b889603372204ea046568e503e33b3ec504,
                  0xdf01])
                (.branch 27
                (.leaf [
                  0xf0ea02bcaa02de618803d4c53b03221f9603465b4c8b04e57637df04,
                  0x6801])
                (.branch 197
                (.leaf [
                  0x6101f2f002b96802881fde03ea3776e5042d04229604465b4c8b04,
                  0xaa01])
                (.branch 229
                (.leaf [
                  0x8801c34602f2d44203aa183b036c61de039622042d04b63ea72a04])
                (.branch 234
                (.leaf [
                  0xbc016c01686502461f02d43be3035b61de0396b9aace04a72ab63e04])
                (.branch 150
                (.branch 182
                (.leaf [
                  0xf201e301de01c30176015b0146013b01])
                (.leaf [
                  0xc3016c0165420218de02bca72a037668df035b463e03d43be3f204])
                )
                (.branch 222
                (.leaf [
                  0xc301bc0168b902764602d465ce03220437033baa2d033eb6a72a04])
                (.branch 42
                (.leaf [
                  0xdf018801e33b02b968026c6102d46542ce04048b76035b4c463704])
                (.branch 55
                (.leaf [
                  0xb9016101e3d402f01f028b68023e65b6033b18aa2d04a7bccef204])
                (.branch 62
                (.leaf [
                  0xdf01c3016c011f0118f0028b6802b9bcaa03d442f2ce0404222d03])
                (.branch 206
                (.leaf [
                  0xf01f02dfb668033b1802886176032d2204035b4c8b4604])
                (.leaf [
                  0x88766103df042203d46542f204b9a768b6045b4c468b043b18aa2d04,
                  0xc301bc01f01f026ce302])
                )
                )
                )
                )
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

private theorem ok_Table2Half_c128 :
    checkPm1HalfCert 244
      0x51428d0104828124004800040091240401122089011445880240489001010 10
      t_Table2Half_c128 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_128`. -/
theorem Table2Half_244_chunk_128 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x51428d0104828124004800040091240401122089011445880240489001010 10 c = true :=
  ⟨t_Table2Half_c128, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c128⟩

end ForbiddenDifferences
