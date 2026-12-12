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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 31)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c138 : NatCert :=
  (.branch 32
    (.leaf [
      0x688b02cb816c034d5b8e03575442d40407707e8404042d193c04,
      0xe3012a0196ab02])
    (.branch 60
      (.leaf [
        0xcb54a7039d8ba08e04847e7603f1e3e211047a57f2d40470615b4c04,
        0x4d01])
      (.branch 76
        (.branch 203
          (.leaf [
            0xe301a00176012a01504202348e0403])
          (.leaf [
            0xe2500276680242d4ce032a182d03348e040311e37a03a7bcf2ec04,
            0xa0016c01]))
        (.branch 203
          (.leaf [
            0x7e0119f1022a8402504d5b03ab4237340407706176048b048ea004,
            0xe3019d01])
          (.branch 242
            (.leaf [
              0xa001768b022d185003ab84960311348e9d043e61705b040737190404,
              0xe201])
            (.branch 132
              (.leaf [
                0xec6c028b68024d3e0242573403182d5003f1a03719049d8e117a04,
                0xe2d402])
              (.branch 160
                (.leaf [
                  0xbca702e25002768102346c7e032a182d0311e3ceec045442d45704,
                  0x96017a01])
                (.branch 52
                (.branch 77
                (.leaf [
                  0xce0181018b68022d54020719027aece303])
                (.leaf [
                  0x81015001cebc025468027ae3d403192d180361077076043ea72aec04,
                  0x8b01])
                )
                (.branch 236
                (.leaf [
                  0x8e01817e02191802689d8b03575442d40461705b4d040737047604,
                  0xe201])
                (.branch 77
                (.branch 25
                (.leaf [
                  0xce01817e029de2025468027ae35703])
                (.leaf [
                  0xf1018b68027e0702abce02542d02e2119d0381379604047a57e36c04])
                )
                (.branch 4
                (.leaf [
                  0x7e0168015011027a6c02bc2aa70354d4420370615b3e04e2f1e3ce04,
                  0xab01])
                (.branch 171
                (.leaf [
                  0x8101f1bc02077e027a6802545702502d18033e2aa703e211705b04,
                  0x8b01])
                (.branch 241
                (.leaf [
                  0x96015b50026c8102575442039d76688b042a182d030770617e04])
                (.branch 126
                (.leaf [
                  0xbc015401503e02968e8b03182a027a689d0342371903e3cee21104])
                (.branch 17
                (.leaf [
                  0xbc0196016c01688b02182d0276076103d45457033ea72a0342813703])
                (.leaf [
                  0x7a689d036ce3ce0307377603182d190370615b3e045457d44204,
                  0x8101e25002bca72a038e8b9603])
                )
                )
                )
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c138 :
    checkPm1HalfCert 244
      0x6100c00104800100008812040481244411102089130045090240103020090 10
      t_Table2Half_c138 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_138`. -/
theorem Table2Half_244_chunk_138 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6100c00104800100008812040481244411102089130045090240103020090 10 c = true :=
  ⟨t_Table2Half_c138, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c138⟩

private def t_Table2Half_c139 : NatCert :=
  (.branch 91
    (.leaf [
      0xf0dcc703cbb6540320f1df03c09d887604a1a4aaa70457f2d47a04,
      0xe3018501])
    (.branch 112
      (.leaf [
        0xdcc702e3c00220f102cbb654039a889d8b04a1a4aaa70457f2d47a04,
        0x46011c01])
      (.branch 142
        (.leaf [
          0xa4c70284b60246760226f2e3034c612003aa54cba704d457a17e04,
          0xe201ca9a02])
        (.branch 226
          (.branch 76
            (.leaf [
              0xca01a0017a01f2a4a70376c702268502])
            (.leaf [
              0xa4017a01265e02ca9a8b03a0b5c703847ea7035457f2034d61768504,
              0xc001]))
          (.branch 76
            (.leaf [
              0xa001dcf002e32611038876c70385cadf03a1f2d47a04aaa4a7cb04,
              0xed01b601])
            (.branch 118
              (.leaf [
                0xa001dcca025ef00211492603aaa4a7a104e3d47af1045754b6cb04,
                0xf201])
              (.branch 242
                (.leaf [
                  0x5e01dfa00284b60249114603dcaac7b504889a8b9d04611cca8504])
                (.branch 202
                (.leaf [
                  0xa0018801aaa402847e02544602f05ec09d047ae3d457042026114904])
                (.branch 212
                (.leaf [
                  0xb5018801494602aaa72003f05ec703ed8461039d9a8ba004111c8503])
                (.branch 17
                (.leaf [
                  0xdf01b5015ec0028b9aed03a4c7dc03614da0035754f003847ea1a704])
                (.branch 167
                (.leaf [
                  0xc7016101490146a002e37a5703ed1c8b03f09d5ec004269a858804])
                (.branch 133
                (.leaf [
                  0xed01a001e3c002c7a4027eb6a103f12049039ddcf003aacb545704])
                (.branch 160
                (.leaf [
                  0xf001a401880184b6027adc0226e3025e49c0031ced7e03aacb545704])
                (.branch 170
                (.leaf [
                  0x4d01f1e3028b4602b68402f05e9dc0041ced61039a26498804])
                (.branch 73
                (.branch 220
                (.leaf [
                  0xe301cb01a1011c014db602ed618403])
                (.branch 182
                (.leaf [
                  0xe3018b01f0c7027a9d02611ced03])
                (.leaf [
                  0xf001cb018b01e384024ddf02b5c702a1a4029d7a02611ced03])
                )
                )
                (.branch 240
                (.leaf [
                  0xe301b501df4d02cba402887a028b4602611c0220260284a1b603])
                (.branch 182
                (.leaf [
                  0x4601dcc702e3c002265e0220f17a03ed1c61039a8b9d8804])
                (.branch 97
                (.leaf [
                  0xe301c7b502dff1029a2602a1a4028b46025754cb039d7adc03])
                (.branch 122
                (.leaf [
                  0xdf01b5018401a4c7028b9a025ec0024d26027e4602541ced03])
                (.branch 38
                (.leaf [
                  0x8401f1df02c08b02a17e5703544602c7a4dc03ed1cb503])
                (.leaf [
                  0x544602dcc7a403a17e840320f1df03cbc05703ed1cb5039a889d8b04,
                  0xe3015e014d01])
                )
                )
                )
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

private theorem ok_Table2Half_c139 :
    checkPm1HalfCert 244
      0x7200c90100c81006004932400493044410002489032400000004110020000 10
      t_Table2Half_c139 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_139`. -/
theorem Table2Half_244_chunk_139 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7200c90100c81006004932400493044410002489032400000004110020000 10 c = true :=
  ⟨t_Table2Half_c139, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c139⟩

private def t_Table2Half_c140 : NatCert :=
  (.branch 182
    (.leaf [
      0x9a01e3d502614c02c7aa5003190aea2d044631763704f226ce2004])
    (.branch 203
      (.leaf [
        0xe3019a01a12a02c7d502205002ea190a4204847e614c044631377604])
      (.branch 242
        (.leaf [
          0xe201c70184019aca023e614c032d18190a04463776310495b9aa5004])
        (.branch 149
          (.leaf [
            0x6801d5840257ce02190aea033e20614c04a12a2dec044631377604,
            0xe201])
          (.branch 170
            (.leaf [
              0x8401d42602ca689a03ea190a42043e614c03ec6ce3d5044631763704])
            (.branch 45
              (.leaf [
                0x81015701bca784039a68ca033e20614c0426d4e3ce044637317604,
                0xe201c701])
              (.branch 132
                (.leaf [
                  0xc70126016ca402463702ca689a035742d403ec3e205004ea190a1804,
                  0xe201])
                (.branch 32
                (.leaf [
                  0x2a01d5c70254463103a481e36c049a68ca03a17e57d40442ea190a04])
                (.branch 66
                (.leaf [
                  0xc7017e012618029aca68032abca703d56ce3ec04463176034c613e03,
                  0xe201])
                (.branch 108
                (.leaf [
                  0x7601e2d4022abc0218ea029a31260350b9c70354a768034c463e03,
                  0xca01])
                (.branch 118
                (.leaf [
                  0xa4012601cabc02544c02e250b903190a1803e3d4ce5704ec2aa7a104])
                (.branch 167
                (.leaf [
                  0xe20181015701d5c7023161029a500226e3d403464c370319180aea04])
                (.branch 76
                (.leaf [
                  0xd50131012a01e2500226e30268cac703a4d4a1030a1802b9cebcec04])
                (.branch 212
                (.leaf [
                  0x9a6802ecbc2a03ea190a1804613eca034637310350b9c703])
                (.branch 236
                (.leaf [
                  0xe201c701610181a402577e029a68ca03544637310419180a03])
                (.branch 24
                (.leaf [
                  0x7e019a6802e3e2ce033ea102c7bcb903543746036131ca03])
                (.branch 199
                (.leaf [
                  0xe2019a0181016101577e023e2aa10326cee3035446373104])
                (.branch 227
                (.leaf [
                  0x7e6102b95002ca9a6803ea190a032aa1025446373104])
                (.branch 49
                (.leaf [
                  0xd501bc01a4016801e250027e810219ea022a3ea10357ceb903])
                (.branch 161
                (.leaf [
                  0x810168014601d56102269a020a5402cebcb90319ea3703])
                (.branch 185
                (.leaf [
                  0xd5012a017e46029a2602540a02ca613e0319ea3703])
                (.branch 55
                (.leaf [
                  0xa40168015701e25002bc2a027e0a0226ce02ca613e03])
                (.branch 10
                (.leaf [
                  0xd501a401680150014601ce57022abc02269a023e61ca03])
                (.branch 202
                (.leaf [
                  0xa40150012a01ce2602ea19027e810254570246e202])
                (.branch 62
                (.leaf [
                  0xe201d501bc01a4019a68027e810257540219ea0226ce02])
                (.leaf [
                  0xe2016801a48102d56102bc2a025754029a500219ea0226ce02467e02])
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c140 :
    checkPm1HalfCert 244
      0x4140c00304c80124004920420001240401102009110444082244103000400 10
      t_Table2Half_c140 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_140`. -/
theorem Table2Half_244_chunk_140 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4140c00304c80124004920420001240401102009110444082244103000400 10 c = true :=
  ⟨t_Table2Half_c140, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c140⟩

private def t_Table2Half_c141 : NatCert :=
  (.branch 25
    (.leaf [
      0xc3019d950285463403b9b68403aa50dce20476319a0370615b3e04,
      0xca01])
    (.branch 91
      (.leaf [
        0xc7018501c331029ddc02b6189503ab881f032d96b9aa04df07760404])
      (.branch 118
        (.leaf [
          0xdcca02c3a0025e4c0218b69503341149032d0a961f04e2b9aa5004])
        (.branch 4
          (.leaf [
            0xab019a8802b6b99503b54685031c311f0361703e4c04aa50e21104,
            0xc701])
          (.branch 76
            (.leaf [
              0xdc011801a0310288e202851134032d0a1f03b695cadf04c7b9aa5004])
            (.branch 112
              (.leaf [
                0xdc0146011c01b695022d180a039a889d8b04c7b9aa50043437ab9604])
              (.branch 55
                (.leaf [
                  0xc7012d018461028b9d021895021c1f0a03b63eb5ca0411b9aa5004,
                  0xe201])
                (.branch 226
                (.leaf [
                  0xc701ab018b011801855e023eb5ca032d961f039a95a003c331846104])
                (.branch 133
                (.leaf [
                  0xdc010701c33102b6180249ab0295c7b9aa043e9da003962d1f0a04])
                (.branch 160
                (.leaf [
                  0xca0188015e0134dc0284b6021850020a4902b9aa2d96041c1f1103])
                (.branch 31
                (.leaf [
                  0xdf01c301b9014901076184039d8b9a03b6b53eca0418aa509504])
                (.branch 80
                (.leaf [
                  0xc3010a01dfb6029d8b029684024934ab03b507460361ca1c3104])
                (.leaf [
                  0x95c7b9aa04c3318b9a04071c0a03b63eb5ca048461ab9604,
                  0x8801dfdc022d18025e9d024946341104])
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c141 :
    checkPm1HalfCert 244
      0x49000048802600c012460093000410002480112404092200093020490 10
      t_Table2Half_c141 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_141`. -/
theorem Table2Half_244_chunk_141 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x49000048802600c012460093000410002480112404092200093020490 10 c = true :=
  ⟨t_Table2Half_c141, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c141⟩

private def t_Table2Half_c142 : NatCert :=
  (.branch 55
    (.leaf [
      0x7a0170011ced6103e3ce26039d8bc003c70a1ff0042d50aa3b04])
    (.branch 139
      (.leaf [
        0xce017ae302f0c70a03617007032d50aa0349265e3b041f34f12004])
      (.branch 94
        (.leaf [
          0xe3ce029a88022d0a02dcaa7a031c07ed7604c3a04631043420f103])
        (.branch 118
          (.leaf [
            0xe301a0014cc302dc7a0296ce025b49342604502daa3b041f0a19f104,
            0xf001])
          (.branch 73
            (.leaf [
              0xe3019d0196ce02857a0231c3a003502daa03ed071c61041ff0c7dc04,
              0xea01])
            (.branch 160
              (.leaf [
                0xed01dcf0028850024c1c02e3cec003aa3b7a03342685032d0a1f9604])
              (.branch 31
                (.leaf [
                  0xce015b017ae30207ed0250aa029dd50403c3c0614c04853b269a04,
                  0xea01])
                (.branch 76
                (.leaf [
                  0xed01d501ce01880131f0027a3be3030a2d040334852603c750aadc04])
                (.branch 240
                (.leaf [
                  0xe301c3ce02887a023446022dd504035b1c610350aa2003263b8503])
                (.branch 97
                (.leaf [
                  0xce019a014601c719027ae3f103349d26032daa503b04ea0a04dc04])
                (.leaf [
                  0xcec0e3034631c303c750dcaa04209d3403853b9a2604190aea0404,
                  0x705b02d5962d03f17a88031c07ed03])
                )
                )
                ))))))))

private theorem ok_Table2Half_c142 :
    checkPm1HalfCert 244
      0x3240810204089000004012440092004410002480112400892204192000490 10
      t_Table2Half_c142 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_142`. -/
theorem Table2Half_244_chunk_142 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3240810204089000004012440092004410002480112400892204192000490 10 c = true :=
  ⟨t_Table2Half_c142, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c142⟩

private def t_Table2Half_c143 : NatCert :=
  (.branch 170
    (.leaf [
      0x8f8402f01f0a03ece3c0031ced02689d8b034dd426033eca617004])
    (.branch 203
      (.branch 112
        (.leaf [
          0xe301c7012a019d8b020a1c02a1508f03])
        (.branch 28
          (.leaf [
            0xf001e3014d01659d02a18f84033bc75003])
          (.branch 199
            (.leaf [
              0xe301a1019d8b024d2a02ed617e8404])
            (.leaf [
              0xe301b5018f018b012aa1020af01f03659d024d3b5003ed61847e04]))))
      (.branch 143
        (.branch 112
          (.leaf [
            0xe301b9018bc0020a1c022aa7bcec04])
          (.leaf [
            0xb50165014d3b02b911028bc002f07e0a1f042aa7bcec0461caed1c04,
            0xe301]))
        (.branch 101
          (.leaf [
            0x7e1f028bc0023b4d0211e3020af01803a184a72a0461caed1c04,
            0xb501bcb902])
          (.branch 112
            (.leaf [
              0x9d7a021c8b022aa10250c79503c057e3d4040a2d1803bca7ecb904,
              0xce01a401])
            (.branch 161
              (.leaf [
                0xe3c0024dbc02ed1c6103689d8b03c71f0af004b9ce110318953b2604])
              (.branch 185
                (.leaf [
                  0xb501e3d4022a3e027e0af01f048b9dc0033b264d180461caed1c04])
                (.branch 227
                (.leaf [
                  0xc701a7b502504d029d8b68032d2a18037e1f0af00461caed1c04])
                (.branch 24
                (.leaf [
                  0xd401c7018b6802613e021f7e02e2119d03cebc84a704ed1cb5ca04,
                  0xec01])
                (.branch 167
                (.leaf [
                  0xe201c08b023b2d500361ed1c037a57d403c71f0af00426119d03])
                (.branch 28
                (.leaf [
                  0xa4017a01bc84023e4d0268c702cec057d4042d50ec039d26953b04,
                  0xf001])
                (.branch 59
                (.leaf [
                  0xb501e21102bc2aec038b68ca030af01f03ce57c003847e61ed04])
                (.branch 236
                (.leaf [
                  0xe201b501840157018b9d024d6102a495d40368c7ca030af01f7e04])
                (.branch 126
                (.leaf [
                  0xb501a4017a01e25002bcce028bc0022a4d3e0368c7ca0326119d03])
                (.branch 157
                (.leaf [
                  0xa4015001ce57d403ed6184031f0a2d034dbc2a03b5cac703])
                (.branch 199
                (.leaf [
                  0xe2018b017a012d012611028461ed034d3e2a03c057d4ce04])
                (.branch 202
                (.leaf [
                  0xf001a4017a012601842a022d0a1f03e2501103c057d4ce04])
                (.branch 212
                (.leaf [
                  0xbc01b50111018b6802f00a02503e028461ed032d1f2a03])
                (.branch 42
                (.leaf [
                  0xb501a4018b01e20a027a680295500261ed0257c00226ce1103])
                (.branch 206
                (.leaf [
                  0xf001b5018b01a495027a680261ed02504d3e031f0a2d03])
                (.leaf [
                  0xc0b502bc84027a5702269502688b020a1ff0034d3e6103e2115003,
                  0xed01a42d02])
                )
                )
                )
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

private theorem ok_Table2Half_c143 :
    checkPm1HalfCert 244
      0x1300c00104c81122004922020881044010122008120004800244091020400 10
      t_Table2Half_c143 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_143`. -/
theorem Table2Half_244_chunk_143 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x1300c00104c81122004922020881044010122008120004800244091020400 10 c = true :=
  ⟨t_Table2Half_c143, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c143⟩

private def t_Table2Half_c144 : NatCert :=
  (.branch 97
    (.leaf [
      0xf0016801ece302d44202494634038b04ea039d9a8f26041f190af104])
    (.branch 139
      (.leaf [
        0x8f014234020784026c490a034dd42603f01f5e7004ece33ef104])
      (.branch 112
        (.leaf [
          0x46011c01f188026cec029d9a8f03423402d4e3d5c00404ea0a1904])
        (.branch 118
          (.leaf [
            0xca018f01c3a0025e4c02d44202ece36c03345b4926041f0a19f104,
            0xf001])
          (.branch 73
            (.leaf [
              0xf001ece302ca8502a0c3ea038f9d6803d4424d03ed0784031f1c3103])
            (.branch 76
              (.leaf [
                0xa0018801d48f02856802f0420a1f04edca0403ec6ce3d50431342603])
              (.branch 160
                (.leaf [
                  0xec0188018f84025e6c02ca1ced03d4e3c003f0420a1f0434852603])
                (.branch 38
                (.leaf [
                  0x680146011c01ea4202c0d5c303f13eca03ed078404041ff0190a04,
                  0x6c01])
                (.branch 240
                (.leaf [
                  0xd40188011c01688f02c304840346348503ec6ce3d504ca4d5b3e04])
                (.branch 4
                (.leaf [
                  0xc088028f6c025b46024d42d4031c311f03689a8503ece3f13e04])
                (.branch 91
                (.leaf [
                  0x85016c01420131010701eceac3039d8f6803f1881f1904d4e3c0d504])
                (.leaf [
                  0xc3ecea034631340388f13e03ca689a85041c1f0a1904d4e3c0d504,
                  0x9d8f024d42026c5e02ed078403])
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c144 :
    checkPm1HalfCert 244
      0x3340800300409000000012400893000411102480032444012004092000490 10
      t_Table2Half_c144 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_144`. -/
theorem Table2Half_244_chunk_144 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3340800300409000000012400893000411102480032444012004092000490 10 c = true :=
  ⟨t_Table2Half_c144, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c144⟩

private def t_Table2Half_c145 : NatCert :=
  (.branch 149
    (.leaf [
      0xce01680134e2dc03d5760403887a851104a12a2dec0431f00a1f04,
      0xed01])
    (.branch 220
      (.branch 236
        (.leaf [0x8f014201a031023b180288857603])
        (.leaf [
          0x4201cbbc02d5a0023be302317602a18f6c032a182d038885112604,
          0xed01]))
      (.branch 45
        (.leaf [
          0xf0ed02bca702d47a028876c70334263103e3ce11e2048568cadf04,
          0xa001])
        (.branch 122
          (.leaf [
            0xa0015001ce260234e2022abca703ed04cadf04f00a1f310476d5c703,
            0xa401])
          (.branch 199
            (.branch 38
              (.leaf [
                0xe2016c01420104eddf03a72aa103])
              (.branch 203
                (.leaf [
                  0xed01e3018501420131012aa102043402])
                (.leaf [
                  0xed0185016c011801d4420231df02043402a72aeca104e211e3ce04])))
            (.branch 226
              (.leaf [
                0xa0016c0142a402311f02ecbca72a047604d503263b18038568ca03])
              (.branch 236
                (.leaf [
                  0xca01a0018f0188014234021804023bd4a40376df688504f00a1f3104])
                (.branch 38
                (.leaf [
                  0xa0016c01bc2a0250b9020a1ff003d576040368a7cadf0442a4a103,
                  0xed01])
                (.branch 164
                (.leaf [
                  0xce013401d5a0022abc027668028850118504f00a311f04ed04cadf04])
                (.branch 223
                (.leaf [
                  0xd501b90134013be30265ce022a1802a18f6c0388115003f00a1f4204])
                (.branch 206
                (.leaf [
                  0xa00188013401edca022aa1027668023b508503f00a1f310418d50403])
                (.branch 80
                (.leaf [
                  0xed01d401a0013401bc2a026ce302f00a311f04d576040368cba7ca04])
                (.branch 202
                (.leaf [
                  0xb901a00176018f6c026588022a1802e33bd403341102f00a421f04])
                (.branch 24
                (.leaf [
                  0xed01e36c02886502a03102b9a7bc03d442a10385766803341f1103])
                (.branch 31
                (.leaf [
                  0xed01bc01a001850165018f6ca103d57604033be3d403cbb9a76804])
                (.branch 104
                (.leaf [
                  0xed01bc014201d56c028811022aa10204340231f00a033bd4e303])
                (.branch 212
                (.leaf [
                  0xb901a00188016c012abca703f0310a0334851103ed760403])
                (.branch 108
                (.leaf [
                  0x3b01654202a031022af00288118503bca7b903ed047603])
                (.leaf [
                  0xe33b02a031022aa102cbb9bca704f00a420334851103d5760403,
                  0xed018f01886502])
                )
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

private theorem ok_Table2Half_c145 :
    checkPm1HalfCert 244
      0x1300c90304c80120000930020812004401120000100040812244081020410 10
      t_Table2Half_c145 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_145`. -/
theorem Table2Half_244_chunk_145 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x1300c90304c80120000930020812004401120000100040812244081020410 10 c = true :=
  ⟨t_Table2Half_c145, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c145⟩

private def t_Table2Half_c146 : NatCert :=
  (.branch 241
    (.leaf [
      0x96016c015b01c32a025457023b505e032618cb950442a1a42d04])
    (.branch 203
      (.leaf [
        0xe301dc01a0018f015e3b022aa102345b490365425003190af01f04])
      (.branch 149
        (.leaf [
          0xc301dc7a025e5b0257ce02a12d2aec044934e21104190af01f04])
        (.branch 45
          (.leaf [
            0xe201bc017a015e01c3a00257f002caa7dc033411495b0426d4e3ce04])
          (.branch 87
            (.leaf [
              0xca01c3a002a4dc025e263b030a1902ec2abca704e250115b04])
            (.branch 206
              (.branch 24
                (.leaf [
                  0xca015e01a0a102541f0234495b03])
                (.leaf [
                  0xca01a401a0017a0154015e503b032aa10234495b03190af01f04]))
              (.branch 161
                (.leaf [
                  0xe30165015e01c35402b9bc0234dc02183b02190af01f04115b492604])
                (.branch 220
                (.leaf [
                  0xe30196018f01c3a0024254023b1802bc2aec036c5e19035b49112604])
                (.branch 236
                (.leaf [
                  0xca01a0015e015442028f18023bd4a403e2345b49041f19f00a04])
                (.branch 66
                (.leaf [
                  0xe301ca0196011801c3a0028f6c02e2115b03bca72a035e493b2604])
                (.branch 226
                (.leaf [
                  0xca01a401a00154c3027a6c022abca703961f5e1904263b1803])
                (.branch 38
                (.leaf [
                  0xf001ca01a401a0017a6c02c3540250b9022abca703961f190a04])
                (.branch 25
                (.leaf [
                  0xca01b9018f013401c35402657a025b50022abca703e33bd4a404])
                (.branch 164
                (.leaf [
                  0xca017a01c3a0025e5002bc2a02540af01f043411495b04])
                (.branch 122
                (.leaf [
                  0xca019601c3a002505e02bca72a0334495b03540af01f04])
                (.branch 10
                (.leaf [
                  0xca018f0165015e013401c3a002e33bd4032aa7bc03b9115003])
                (.branch 80
                (.leaf [
                  0xca019601e3d402c3a0026c4934032aa7bc03f01f5403])
                (.branch 31
                (.leaf [
                  0xca016c016501c3a002188f02b9bca703495b02e3d43b03])
                (.branch 73
                (.leaf [
                  0xe301ca0196018f01c3a00265d402b9a7bc03f0182a03])
                (.branch 42
                (.leaf [
                  0xca01a0018f0165015401b996026c5e02e33bd40334115b03])
                (.leaf [
                  0xa0016c01650154c302188f02965ef003b9bca703e33bd40334115b03,
                  0xca01])
                )
                )
                )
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

private theorem ok_Table2Half_c146 :
    checkPm1HalfCert 244
      0x3100c10104c08120000930060800004001020489102040810244083020400 10
      t_Table2Half_c146 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_146`. -/
theorem Table2Half_244_chunk_146 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3100c10104c08120000930060800004001020489102040810244083020400 10 c = true :=
  ⟨t_Table2Half_c146, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c146⟩

private def t_Table2Half_c147 : NatCert :=
  (.branch 149
    (.leaf [
      0xecab02571f024d3e2a037a6885035ed5c0032d04190331c3846104,
      0xb5018b01])
    (.branch 97
      (.leaf [
        0xc7b50281a4027a68029a263b0357541f4204ecbc2aa70419042d1804,
        0x8b01])
      (.branch 45
        (.leaf [
          0x7a57029a2602bca74d03c0815e03c33184033eb5a0038b8568ca04,
          0xc701ab01])
        (.branch 132
          (.leaf [
            0xa46c02cab53e03427a5703a09a8b68044d263b18045e1fc71904,
            0xecc002])
          (.branch 160
            (.leaf [
              0xc0017e01a496027a8502263b18036c815e03bca72aec0454421f5704,
              0xca01])
            (.branch 202
              (.leaf [
                0x7e017a01a496022ac3ec035457025e816c03263b1803ab19421f04,
                0xc001])
              (.branch 24
                (.leaf [
                  0x7e01ab9602b5850268c7026c5e02c3319a8b043ea7ec0354421f03,
                  0xbc01])
                (.branch 31
                (.leaf [
                  0xbc01a40104017a6c029a8b6803b53ea7034d263b8504c3c0d5ec04])
                (.branch 236
                (.leaf [
                  0xb5013101a4c7027e81029a8b6803575442035e0419034d3b8503])
                (.branch 94
                (.leaf [
                  0xbc01b501ab01a4017e017a6802545742039a8b31c3043e4d2aa704])
                (.branch 139
                (.leaf [
                  0xbc01b501ab017a012601c7a43b037e816c03545742033e4d2aa704])
                (.branch 167
                (.leaf [
                  0xc701ab013101814202d5c3c0037a576c039a26853b0419960403])
                (.branch 195
                (.leaf [
                  0xbc013e0168c7029681a4037a576c03ab19420385264d3b04])
                (.branch 59
                (.leaf [
                  0xd5017e016801bc2a02b5c002428102315402ab196c0396045703])
                (.branch 66
                (.leaf [
                  0xc00131017e6c02c768022abc023eb502269a85039604d503])
                (.branch 108
                (.leaf [
                  0x5401c7bc02960402c0b5022631029a8568033e2a4d03])
                (.branch 150
                (.leaf [
                  0xc701c0017e017a019a31022abc023eb5025468024d268503])
                (.branch 133
                (.leaf [
                  0xd501bc01ab01817e025431023e2a02a4c70257c002190402])
                (.branch 199
                (.leaf [
                  0x7a015401c0ab027e81024d3e2a039a312603045702])
                (.branch 87
                (.leaf [
                  0xd501bc01b5016801a48102ab190231269a033e2a4d03])
                (.branch 77
                (.leaf [
                  0xd501a4017e017a019a3102b51902abc002546802048102])
                (.branch 129
                (.leaf [
                  0xd501bc01b5017a015468023e2a02ab19029a263103])
                (.branch 25
                (.leaf [
                  0xbc01a4017e017a01d5c0025468023e2a029a263103])
                (.leaf [
                  0xbc01b501a4017e017a01d504025468023e2a02abc0029a263103])
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c147 :
    checkPm1HalfCert 244
      0x100000200489102008910460083244001102409020044802244083000010 10
      t_Table2Half_c147 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_147`. -/
theorem Table2Half_244_chunk_147 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x100000200489102008910460083244001102409020044802244083000010 10 c = true :=
  ⟨t_Table2Half_c147, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c147⟩

private def t_Table2Half_c148 : NatCert :=
  (.branch 31
    (.leaf [
      0xce016801c0b5024d8502a17aec03495b3e0304d5c38b0407ed846104,
      0xea01])
    (.branch 73
      (.leaf [
        0xce014d01b5ed027a6885032da1ec038beadc03846131c3041c072a03,
        0xf001])
      (.branch 97
        (.branch 220
          (.leaf [
            0xec01a101570146012d012a0119011101])
          (.leaf [
            0xf001ce01b50168018b4602a12d2a033457027af111ec040a04ea1904]))
        (.branch 139
          (.branch 236
            (.leaf [
              0xb5015e014d015734020af00284077003])
            (.leaf [
              0x5e01ceab027a57024d3e020af0022d2aa103341120f10484077003,
              0xb501]))
          (.branch 236
            (.branch 112
              (.leaf [
                0xdc01880157011c01463402190a0403])
              (.branch 133
                (.leaf [
                  0xdc015b0131015704021907f00a04])
                (.branch 4
                (.leaf [
                  0xf001880168014d014631021cb55b03])
                (.branch 91
                (.leaf [
                  0xf001dc01880168015701310119010701])
                (.leaf [
                  0xb501880184015e014d0157f00268dc02463431031c0a190704])
                )
                )))
            (.branch 112
              (.leaf [
                0x46011c01dcce0288ab02a12d2a0320f17a0357c03403190aea0404,
                0xd501])
              (.branch 4
                (.leaf [
                  0x68014d013101f1ce20031c2a02c0abf003b5465b3e0485887a1104,
                  0xa101])
                (.branch 181
                (.leaf [
                  0x880168014d01d55e022d2a02577a02ceab8403310af003342011f104])
                (.branch 240
                (.leaf [
                  0xd501880168011c01a12d02cec38403207a025b4d3e034634851104])
                (.branch 17
                (.branch 132
                (.leaf [
                  0x68015e012d014d3e0257c002ea0adc03])
                (.branch 234
                (.leaf [
                  0xc001680131010701a157024d3e2a03])
                (.leaf [
                  0xed01ab015701dc6802c331022da102070a025ed5c0034d3e2a03])
                )
                )
                (.branch 132
                (.branch 241
                (.leaf [
                  0x680157014d0146011c01ea2d02c05e02])
                (.leaf [
                  0x88015e014d0146011c01dc687a03203e02c05734032d0aea1904])
                )
                (.branch 52
                (.leaf [
                  0xa1018801d55e02cec302ed1c0703687a024d3e2a032d0a19ea04])
                (.branch 234
                (.leaf [
                  0xa1015b01856802cec05703314602071c02f1207a034d2a3e03])
                (.branch 62
                (.leaf [
                  0xed01ab015e01c331022dd5027a68850357cec0031c070a1904])
                (.branch 10
                (.leaf [
                  0xed01a1012001ab8802d55e0246c3024d2a02687a850357cec003])
                (.branch 122
                (.leaf [
                  0xed01ab014d013101d55e022d2a02465b02cec0c30319071c03])
                (.branch 25
                (.leaf [
                  0xdc01d5012001ed5b02a157028568022a4d02314602cec0c303])
                (.branch 192
                (.leaf [
                  0xed01dc01a12d0220f1028568025b4d023146022a071c03])
                (.branch 28
                (.leaf [
                  0x5e014d01ab8802dc6802a15702c346022dd50220f1ce03])
                (.leaf [
                  0xab8802dc6802ed07025e5b024d8502c3314603a12d2a0320f1ce03,
                  0xd5015701])
                )
                )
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

private theorem ok_Table2Half_c148 :
    checkPm1HalfCert 244
      0x3340010204009002008020000093004010102488022404012240192020490 10
      t_Table2Half_c148 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_148`. -/
theorem Table2Half_244_chunk_148 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3340010204009002008020000093004010102488022404012240192020490 10 c = true :=
  ⟨t_Table2Half_c148, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c148⟩

private def t_Table2Half_c149 : NatCert :=
  (.branch 112
    (.leaf [
      0x4601dcc7021c5402574234039a889d8b04d481a48f0419180a0404])
    (.branch 4
      (.leaf [
        0xf07e02889a02d4a442034d615b03688fc703463b85031c31541f04,
        0xb501])
      (.branch 31
        (.leaf [
          0x4901dfd402b5ca029d8f0284070218a43b03a0615b4d04858b689a04])
        (.branch 91
          (.leaf [
            0xdf01c788025431023b85028f5718039ddc68034281a4d4040719f003])
          (.branch 133
            (.leaf [
              0xc7017e49029ddc0231a002a48f188104575442d40407190af004])
            (.branch 240
              (.branch 70
                (.leaf [
                  0x8801840168014d01d4a48f031cca6103])
                (.leaf [
                  0xdf01b501a4018801848f023449024d3bd4038b68a003611cca03]))
              (.branch 25
                (.leaf [
                  0xdc013b01847e02575402ca4d61039d9a6803344631038f81a4d404])
                (.branch 49
                (.leaf [
                  0x5701dcb502889d024d18027e0702495e3b038f68c7034281a4d404])
                (.branch 73
                (.leaf [
                  0xdf018401a4188f031c61070342d44d03dcc7b5ca049d8b68a004])
                (.branch 160
                (.leaf [
                  0xca01880184015e3b0234dc021c0a7e03d45742540418a48f8104])
                (.branch 212
                (.leaf [
                  0x880184011801463402cac7b5035e61020a1c07039d689a8b04])
                (.branch 199
                (.leaf [
                  0xdf018481024d18029d8b9a03544602345742031c61077e04])
                (.branch 126
                (.leaf [
                  0xdf0188015e01a48f02544202b5cadc033b184d039d8b9a6804])
                (.branch 157
                (.leaf [
                  0xdf018401b54602a418810361ca4d03575442030a1c0703])
                (.branch 202
                (.leaf [
                  0x880184015e3b025734020746020a425403a48f188104])
                (.branch 7
                (.leaf [
                  0xdc0188015e0154014d3b029a8b680334574203a4818f1804])
                (.branch 24
                (.leaf [
                  0xdf01880184015e01b5dc024254021c61023446029a688b03])
                (.branch 66
                (.leaf [
                  0xdf0188015e018f8402b5dc023b46021c61029a688b03])
                (.branch 220
                (.leaf [
                  0x5e014d019a880257540284818f03463b021c6102])
                (.branch 70
                (.leaf [
                  0xa40188015e0157014d010a01689a021c610284818f03])
                (.leaf [
                  0xb501a40188015734025e61024d3b028b689a03540a1c0384818f03,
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
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c149 :
    checkPm1HalfCert 244
      0x1000090100480002000112400893240010102489022440812000093000490 10
      t_Table2Half_c149 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_149`. -/
theorem Table2Half_244_chunk_149 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x1000090100480002000112400893240010102489022440812000093000490 10 c = true :=
  ⟨t_Table2Half_c149, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c149⟩

end ForbiddenDifferences
