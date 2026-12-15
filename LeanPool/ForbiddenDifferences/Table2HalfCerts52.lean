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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 52)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c251 : NatCert :=
  (.branch 76
    (.branch 12
      (.leaf [
        0xa4016801d5f80231a00285348e037ac51803881f64c704b6a1cab804,
        0xed01])
      (.branch 197
        (.leaf [
          0xd501ed8e02b9aa500368a00234311f6404888526b8040a042d3c04])
        (.branch 60
          (.leaf [
            0xed01a00164c702e3d426f804cba7aaa4048e88857a04b6a1cab804])
          (.branch 184
            (.leaf [
              0x8e01f85002cee30268a0022a2d180342d47a0364340403bca7eccb04])
            (.branch 45
              (.leaf [
                0xbc01f8ed02a0c70264343103887a858e04b6a768ca04cee3d42604])
              (.branch 122
                (.leaf [
                  0xce01a401a00150f80234312603d5ca04032abcb6a7041f0a64c704,
                  0xed01])
                (.branch 182
                (.leaf [
                  0xed01ceaa02e3d5f803a08e04038850c70334852603310a1f6404])
                (.branch 199
                (.leaf [
                  0xed01e30185014201310118f802a7a12aec04048e3403d4cecb2604])
                (.branch 38
                (.leaf [
                  0xbc01a401a0010a0168ca021f8e0250b9420364d504032aaaa7a104,
                  0xed01])
                (.branch 167
                (.leaf [
                  0xed01a0014201888502e3d5d4038f18500334048e030a311f6404])
                (.branch 80
                (.leaf [
                  0xed01ce01d5a0022abc02310a1f03a4d4e30368cbca03348e0403])
                (.branch 203
                (.leaf [
                  0xed018f01888502420a022aa102e3d5f803a0048e036431341f04])
                (.leaf [
                  0x8f680234858e03aab9cebc040a31641f0442d4a4a10418d50403,
                  0xa0018801f8e302caed022aec02])
                )
                )
                )
                )
                )
                )))))))
    (.branch 184
      (.branch 12
        (.leaf [
          0xab018b015468026461027a18c50343349d03f43719f104705b8ea004,
          0xf801])
        (.branch 197
          (.leaf [
            0x8e01617002503c2d03574302a09d8b6804347e645b043707190404,
            0xf401])
          (.branch 60
            (.leaf [
              0xf4017ea702436402cb545703a09d8e8b04e3d47af10470614d5b04,
              0xf801])
            (.branch 241
              (.leaf [
                0xab017e01f850022a07029d8b68035754420370615b4d04042d1803,
                0xcb01])
              (.branch 4
                (.leaf [
                  0x7e012a01f850027ae30254680270614d5b04ceab42d404cbecbca704,
                  0xf401])
                (.branch 66
                (.leaf [
                  0xf4016401f8e3028e0702cb18022aa7ecbc04a09d8b68047e70615b04])
                (.branch 77
                (.leaf [
                  0xce0168012d01439d02077e02f48b19037ae3ec033734ab0354cb5703,
                  0xf801])
                (.leaf [
                  0x438e9d037a57e3d404192d1803617007a004347e645b04a7bceccb04,
                  0x2a01ceab02f85002f48b6803543702])
                )
                ))))))
      (.branch 100
        (.branch 203
          (.leaf [
            0xed01a1014901e3f8022a1c029d8f02423c37ab04a070078e04])
          (.branch 197
            (.leaf [
              0xed0137019d6802aa57022649021cf4023c2db90c04a0708e0704])
            (.branch 236
              (.leaf [
                0xf8aa02493702ca1c029d6802a4188f03a070078e04d442575404])
              (.branch 143
                (.leaf [
                  0xf401ca01b901e3c002a0700254490207ed1c032aaaa7bc044237ab03])
                (.branch 170
                (.leaf [
                  0x9d01ed1c0249c002423c3703cab6680326e3d403a0078e7004])
                (.branch 66
                (.leaf [
                  0xf401e3019d680249c002edca1c032aa7bc032618f803a0078e7004])
                (.leaf [
                  0x37ab49037a57b9033c2a2d1804a070078e04d4e3ce0c045468a7b604,
                  0xf8c002f4bc02a4a1029d2602ed1cca03])
                )
                )))))
        (.branch 60
          (.branch 202
            (.leaf [
              0xa401a00173019d7a88037e46025457aa03f826e3d4045e8ec04904,
              0xf401])
            (.branch 142
              (.leaf [
                0xcb019a0161730246f402f8e32603c7a4c5037ea1a7aa045457b6d404])
              (.branch 91
                (.leaf [
                  0xf101c701857302a4e30254a702c09d438804aaa1577a04b6cbd4c504,
                  0xf801])
                (.branch 212
                (.leaf [
                  0xed01c701a07002a7aa02494602889d9a8b04431cb5035e73618504,
                  0xf401])
                (.branch 133
                (.leaf [
                  0xc701f8ed02f1e302a17e029da002cb54aa03c043495704a4b6a7c504])
                (.branch 181
                (.leaf [
                  0xa4017e014d019d8b02cb5457035e736103f17ae3c5049a88492604,
                  0xf801])
                (.branch 197
                (.leaf [
                  0xed015e014601aa57021cf402a09d9a8b047370617e044926884304])
                (.branch 73
                (.leaf [
                  0xf401c7017301f8e302b64d027acb029d8ba003ed1c6103a7a4a1aa04])
                (.branch 97
                (.leaf [
                  0xf801c701f48b4603f17ae3039d9a2603b6a7a4a1045754cbaa04])
                (.leaf [
                  0xf8c0e3035e737003a09a8b0354cbb6a70443889d26047a57a1aa04,
                  0xf1014d01c7a40246f402ed7e1c03])
                )
                )
                )
                )
                )
                ))))
          (.branch 142
            (.branch 203
              (.leaf [
                0xc7019a012a017e6102f8e3d503a142500346313703ea190a7304])
              (.branch 170
                (.leaf [
                  0x68014601ece30261ca02190a7303d442c5b604269a310337ead503])
                (.branch 66
                (.leaf [
                  0xf401c701314602f8182603a72abc0373617e03ece3d5039a68ca03])
                (.branch 236
                (.leaf [
                  0xf801ca6102a4c7027e57d403739a6803544637310418190a03])
                (.branch 167
                (.leaf [
                  0xf401c701610157019a5002e3d42603190a7303463731032d18ead504])
                (.branch 24
                (.leaf [
                  0xf401e301c70161ca02d47ea1035446373104b9ce0cbc04739a6803])
                (.branch 212
                (.leaf [
                  0xf401ca61022abc024637310373689a032d0aea190450b9c703])
                (.branch 45
                (.leaf [
                  0xf401c701736102b65702f8260246373103e3cec5bc049a68ca03])
                (.leaf [
                  0xd561ca0326ce0ce304ea190a7304544637310450b9c7032ac5a1b604,
                  0xf801bc01a4017e57029a68f403])
                )
                )
                )
                )
                )
                )))
            (.branch 197
              (.branch 4
                (.leaf [
                  0xf4b502706802b950aa03311f46037e611c5b0426889a8504])
                (.leaf [
                  0x4334311f04611c077e04689a8ba00450888573045e26495b04,
                  0x9d01ed700237d502f446b503b9570caa04ea190a2d04]))
              (.branch 202
                (.branch 171
                (.leaf [
                  0xf801f401a4012a017a57025446025e26027e0a070c04502d8f1804])
                (.branch 12
                (.leaf [
                  0xf401a401a0017301544902f8c018037a9d88031f4634035eea371904])
                (.branch 45
                (.leaf [
                  0xf401f8e302735e029d887a0334492603a007463704d4ce57c004])
                (.branch 87
                (.leaf [
                  0xf801f401a4010a012aec027350029d882603a04607035eea371904])
                (.branch 25
                (.leaf [
                  0xc001a40154012aec029d8f7a037e463403f850b9aa04ce26e3d404])
                (.branch 38
                (.leaf [
                  0xea01c001a4017a012a017e7302a03746070450b9aa03541f0a4204,
                  0xf401])
                (.leaf [
                  0x5eea73037ab9aa038f18f85004a007463704d4cee3c0041f0a544204,
                  0xf401a4019d88022aec027e493403])
                )
                )
                )
                )
                )
                )
                (.branch 12
                (.branch 160
                (.leaf [
                  0xf401f8ed02887a021f541c03b6a418035e738503c049344304])
                (.branch 136
                (.leaf [
                  0xf8d502f4a102705e025468023446310318a4b603ed1cb55b04])
                (.branch 55
                (.leaf [
                  0xa101f8ed02c71f02c08b0273706103b6a418037a9d6803431cb503])
                (.branch 139
                (.leaf [
                  0xf801ab01c7b5025449027a18027361705e04a4a1b603f143341f04])
                (.branch 181
                (.leaf [
                  0xf801f1019a3102a418025449027a9d680373615ed5041fab3403])
                (.leaf [
                  0xf49a85680454311f1c04c0f8d518047370615e044643344904,
                  0xf101c701ed5b02b6a1a4039d7a02abea1903])
                )
                )
                )
                )
                )
                (.branch 25
                (.branch 38
                (.leaf [
                  0xbc01a4015001d5c0027a6802465402ed7e610357b9b6032aa7a1aa04])
                (.branch 87
                (.leaf [
                  0xed01a401d59d0246310250f802bca72aec0485689a0370615b4d04])
                (.branch 167
                (.leaf [
                  0xe3d5024631029a5085038fd47a0334c0439d04ed5b706104])
                (.branch 212
                (.leaf [
                  0x9d01ecbc2a03859a6803aab9500346314334047061ed5b04])
                (.leaf [
                  0xf8e3d5c0042aa1aa037a9d688f047e5b706104bccbb9ec04,
                  0xce01a401ed9a02b6540285504d034334463104])
                )
                )
                )
                )
                (.branch 38
                (.branch 170
                (.leaf [
                  0xf101c0014601b64202736802076102edea8b031c1f0a03d50437a004])
                (.branch 66
                (.leaf [
                  0xc701c001f4f1027368022aa7bc03ed7e611c04d5048b03b54607a004])
                (.branch 160
                (.leaf [
                  0xed01c0017a01f4bc027350025457022a2d02a4a7b6b9041c1f0a7e04])
                (.branch 126
                (.leaf [
                  0xb501a4015401f17a02abc0022abc028b68f403d504ea370450c7b903])
                (.branch 185
                (.leaf [
                  0x7301c0b5022aa102541f0a038bf4460337d504ea0461ed071c04])
                (.branch 84
                (.leaf [
                  0xa4018b010701f17a0250c7022abc02c0ab6103f4b5a1037304ead504])
                (.branch 181
                (.leaf [
                  0xa4018b01570150013701bc2a027a6802ab617303f10a1f032dd50403])
                (.branch 4
                (.leaf [
                  0xa40146017a6802c0ab6103f1bcf40350c7021c1f022ab6a7a104])
                (.branch 31
                (.leaf [
                  0xc001bc017a015001edea02370702b6a7a4a10473d56103f48b6803])
                (.branch 161
                (.leaf [
                  0xf1016801c0ab02c7bc02468b02730a02ed1c07610437d5ea03])
                (.leaf [
                  0x7a5702463702730a02bc2aa7b604f48b6803ed611c07042dd5ea03,
                  0xf101a401c0ab0250c702])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 87
                (.branch 160
                (.leaf [
                  0xf4018801f8ed02a42d020a1c02bca72aec045e85735004])
                (.branch 133
                (.leaf [
                  0xf801f1013101c7a402ab9d025bed022abca703070a02d52deaec04])
                (.branch 91
                (.leaf [
                  0xf801f10131010701c7a4029d680273ab88032abca703ec2dd5ea04])
                (.branch 234
                (.leaf [
                  0xa40170015001f4f1024607029d9a68031c613103bca72a4d04])
                (.branch 97
                (.leaf [
                  0xf801f101b501a401502d029d8b689a040ac7022aecbca7044637f403])
                (.branch 55
                (.leaf [
                  0xf801b501a4019d010ac70273706803ec2d50038b1ced034dbc2aa704])
                (.branch 139
                (.leaf [
                  0xf801f101ab01c7a40270b5022dec02070a02735e50034d2abca704])
                (.branch 236
                (.leaf [
                  0xf801a40188014d014631021cb50703689d9a030ac7025e737003])
                (.leaf [
                  0x3146027068022d0a02d55ec7031ced07b5044d2abca7049a88507304,
                  0xf801a401f4f102ab9d02])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 160
                (.branch 170
                (.leaf [
                  0xed01e3ec0288857303d48fb6030a1c025e49c003421f344304])
                (.branch 203
                (.leaf [
                  0xed01e3012a018849028ff802423443035e857350047e0a1c1f04])
                (.branch 66
                (.leaf [
                  0xf401e3018f18f80388738503ed7e1c03a72abcec045e49c003])
                (.branch 236
                (.leaf [
                  0xf8018885027ed4025e4902a4188f0343347303540a1c1f04])
                (.branch 126
                (.leaf [
                  0xf4015e0154012a01e3a40243c002887a8503b9cebc03f8508f1804])
                (.leaf [
                  0x7ad4e3035e738503540a1f1c04a4b9b6a704344349c004502d8f1804,
                  0xf401ce018801f8ed022abc02])
                )
                )
                )
                )
                )
                (.branch 170
                (.leaf [
                  0x73045ed504311c1f430485689a8b044d5b7061044634493704,
                  0xed0702f1e3ec039d88c003420aea03b68fd403])
                (.branch 236
                (.branch 91
                (.leaf [
                  0xf801c7019d88020704025442d4038573680318a48f03311f4303])
                (.branch 133
                (.leaf [
                  0xf801c7019d017e070242d4024943040318a48f0331541f0a04])
                (.branch 31
                (.leaf [
                  0xb50173014901f8d402614d029d8b689a04a4188f0307370403])
                (.leaf [
                  0xa48fc703d4424d0346315437048b9d9a68047e071c0a044904344304,
                  0xb5018801f81802705e736104])
                )
                )
                )
                (.branch 55
                (.branch 182
                (.leaf [
                  0xf801ce01c70173019d8b0270ed027ae3022d50021c1f0a036143c003])
                (.branch 143
                (.leaf [
                  0xe30173012a01ed8b02b543c003cbb9bca7044d7061037e0a1f1c04])
                (.branch 167
                (.leaf [
                  0xed01c7019d8b02737002e3d47a032d1850031c1f0a036143c003])
                (.branch 192
                (.leaf [
                  0xed01a4017a01bc4d027368021c0a021f7e700350b9c7032aa12d03])
                (.leaf [
                  0x6170ed03c7b95003bc2a4d039d7a68037e0a1f1c04cba4182d04,
                  0xf8018b01b5a102734302cee3d403])
                )
                )
                )
                )
                (.branch 31
                (.branch 24
                (.leaf [
                  0xe3019d0173014901d4a102076102b9a7cebc04ed5bb50385688b9a04,
                  0xf401])
                (.branch 104
                (.leaf [
                  0xf80161014901cebc02b5ea02a4a102504d5b030407ed03e3d4d5c004])
                (.branch 212
                (.leaf [
                  0x9d0150014901610702bca7b903f4b58503ea730403ed8b5b9a04])
                (.leaf [
                  0x9d8f7a03ea730403504d8503f8e3d5c004b9a4b6a704ed5b9a8b04,
                  0x4901610702cecbbc03b5a1f403])
                )
                )
                )
                (.branch 182
                (.branch 136
                (.leaf [
                  0xf801f4015e01cee302ed077003343146032dd504030a1c5b03])
                (.branch 213
                (.leaf [
                  0xf401ce015001ed7007037af102319a02344685030a1c5b03])
                (.leaf [
                  0xcec0e303311c4303f4859a8b04735e7061042d0aea04044634495b04,
                  0xf801f10107ed029d7a02c75002])
                )
                )
                (.branch 192
                (.leaf [
                  0xea04ed03f17a8f034d2abca7047073856804a1422d5004077e1c0a04,
                  0xc7b9a403f49a5b0354314603])
                (.branch 91
                (.branch 122
                (.leaf [
                  0xf801ce0154010701c7a40273ab024331022abca7032d04ead504])
                (.branch 45
                (.leaf [
                  0xf801c7019d0131010701f1bca703856802abd4e3ce0473438803])
                (.branch 212
                (.leaf [
                  0xbc019d01850131011801072a02eac78803a7b9680373430403])
                (.branch 167
                (.leaf [
                  0xe3018501420131010701c78f0218ea029dab8803734304d504])
                (.branch 185
                (.leaf [
                  0xea01e301a10107015431029d8f028588022a18027343d50404])
                (.branch 143
                (.leaf [
                  0xe301cb018501420107012abc02315402d5044303eaab887304])
                (.branch 213
                (.leaf [
                  0xf101ab0168012a0702315402858802cbcebc03a4a14203])
                (.leaf [
                  0x856802072a02315402f1e3cebc049d044303cb18a403eaab738804,
                  0xf801c701a14202])
                )
                )
                )
                )
                )
                )
                )
                (.branch 115
                (.branch 167
                (.leaf [
                  0xf401ed01c7019d014901e3d4022d4202074602311c8b03188f7a03])
                (.leaf [
                  0x49f10254314603a42d188f04b507ed1c04cbceb9bc047aa142d404,
                  0xf401c701f8e3024d2a029d8b02])
                )
                (.branch 45
                (.branch 133
                (.leaf [
                  0xf801c7019d01490107ed02314302e3d4ab03a7bccef104])
                (.leaf [
                  0xf41cb5037ae3d40331344643049a8b889d04ed07706104a7cebcf104,
                  0xf801ab014d01c768025e4902])
                )
                (.branch 133
                (.branch 212
                (.leaf [
                  0x9d014901c7b902ed07023143022aa7bc03ea180a0404])
                (.branch 10
                (.leaf [
                  0x2a01f8ed02ceabe3039d43d503a4a18f03bccbb9a704])
                (.branch 167
                (.leaf [
                  0xe301c7019d013101ed0702188f02ab42ea034943d50404])
                (.leaf [
                  0xa12a02f1e3027e07ed03ab42ea0318a48f03494304d504cbbcceb904,
                  0xf801c7019d01543102])
                )
                )
                )
                (.branch 212
                (.leaf [
                  0x2abca7035e50c70331344643049d9a8b680461ed071c04180aea0404,
                  0xb9018801f4b502704902])
                (.branch 73
                (.leaf [
                  0xeac7b5039d688b037aa1420361ed071c04f850188f04bccbb9a704,
                  0xf401ce0131014d2a02a4e302])
                (.branch 167
                (.leaf [
                  0x889a02427a021c318b035ec75003ed07706104180aea03439dd50404,
                  0xf4018f01e3ab02463402])
                (.branch 66
                (.branch 139
                (.leaf [
                  0xcb01b5012a015ec702f88f1803f1e3bc037e61700704])
                (.branch 7
                (.leaf [
                  0x88013101f4cb025ec702f818d503e3f1bc039d9a688f04])
                (.leaf [
                  0x3146022a1c02f88f1803f1e3bc039d5e04d5049a68f403ed7e706104,
                  0xcb01b50188c702])
                )
                )
                (.branch 24
                (.leaf [
                  0x705e02f4a1b503b9cef1bc049d9a8b680443343146046107ed1c04,
                  0xe301c7017e015401ab8802])
                (.branch 28
                (.leaf [
                  0xa1a402ab88ea03f1bccee3049d045ed5047a68cbb9049a508f03,
                  0xf801c701704d02463402])
                (.branch 157
                (.leaf [
                  0x4d5002a4e3022aa1020a315403c7eab50370617e0704cbceb9bc04,
                  0xf101f8ed0246f402])
                (.branch 199
                (.leaf [
                  0xcb54024d2a02a17a029a8bf403abcee3034631433404706107ed04,
                  0xf801f1017e010401])
                (.branch 97
                (.leaf [
                  0x34012aa1020a04ea038bf44603e3cebcf1047a68cbb9049a508f03,
                  0xf801b501a4015401])
                (.branch 241
                (.leaf [
                  0x5e01cba4029a68022aa102463154034d5002ead5048b047e7007ed04,
                  0xf801b501ab01])
                (.branch 139
                (.branch 185
                (.leaf [
                  0xe301b5018f015e014d01540a023443022aa1027e700703])
                (.branch 161
                (.leaf [
                  0xf8015e014d01540a02abe302433402077002cbcebc03])
                (.leaf [
                  0x7a015e010a01344302bc4d2a0354cb02f88f50037e700703abcee303,
                  0xb501a401])
                )
                )
                (.leaf [
                  0x4d2abc037e7007ed04508fa1034334314604d55e04ea047a68cbb904,
                  0xf801a401f4b502540a02889a02ceabe303])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c251 :
    checkPm1HalfCert 250
      0x112340800304ca113600c932400c920440901124891324c1092244093001490 12
      t_Table2Half_c251 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_251`. -/
theorem Table2Half_250_chunk_251 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112340800304ca113600c932400c920440901124891324c1092244093001490 12 c = true :=
  ⟨t_Table2Half_c251, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c251⟩

end ForbiddenDifferences
