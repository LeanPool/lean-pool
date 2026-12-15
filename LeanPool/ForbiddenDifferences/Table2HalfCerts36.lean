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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 36)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c167 : NatCert :=
  (.branch 166
    (.branch 238
      (.leaf [0xf2756603e2d3b23a043c2d960c04])
      (.leaf [
        0xd02811033e3b020c2d3c036be2dfbe046466961304d33ae8b204,
        0xf6019501f275027c6802]))
    (.branch 178
      (.branch 52
        (.leaf [0xf201dff4022d650c0347ca4d6b04])
        (.leaf [
          0xdfdcee03f2660c65045b3df4033c2d96130455be463704cacd4d6b04,
          0xeb017501471102]))
      (.branch 205
        (.leaf [
          0x3a37023e8f91030db5d96704f275660c04e8f72665043c0a193d04,
          0xde011101e56802962d02])
        (.branch 238
          (.leaf [
            0xdecf0dc404f275660c0419d6b5d30473912065045be23a3d04,
            0xea01960189014d8202473c2d03])
          (.branch 101
            (.branch 91
              (.leaf [
                0xea01df01d00196018f013b0119011301])
              (.branch 61
                (.leaf [
                  0xf601df01de01d301d0018f0155014d011301])
                (.leaf [
                  0xa9602decf7503eadf3a035546373404ca0db5d304192813d004,
                  0x8f011101f6f4024d3b02])))
            (.branch 196
              (.branch 223
                (.leaf [
                  0x8201f23b02756634033c2d0c9604])
                (.leaf [
                  0x3c953b03f120d003660c89f2047c6882dc042d96191304462f346704,
                  0x75015c01eab8a903]))
              (.branch 208
                (.branch 59
                (.leaf [
                  0xdc2f024768029675660c04f6b50d5b04])
                (.leaf [
                  0x64554703f60de8b5043c2d0c960468ebdc7304262f5b3d04,
                  0x7c0175013a01b895026bf2896604])
                )
                (.branch 91
                (.leaf [
                  0xc7d967d60489200c8f042d13ea1904b8956e3b047a68dceb04,
                  0x7301f2f198033c9602afdf6b03])
                (.branch 223
                (.leaf [
                  0xf7d3117a043eebb582042d3c504704f28f0c98047364343d04,
                  0xcf013b26020ac70296756603])
                (.branch 235
                (.leaf [
                  0xda9022d283c0a0467de75660455beaf3704d3f726110420f28f0c04,
                  0xcf0196015c47023a2f02])
                (.branch 61
                (.branch 143
                (.leaf [
                  0xf601de01dc01be01670155014d0147011301])
                (.leaf [
                  0x6bf2026755b803f6d3e8f1040c6e504d048968bbdc047a5cbe4704,
                  0x9101dea9022d1302989502])
                )
                (.branch 211
                (.leaf [
                  0xa995b803982f3e0c047c68bb0375663467042d0a139604c7916e3b04,
                  0xcf0155013c28026bf202])
                (.branch 145
                (.branch 52
                (.leaf [
                  0xe501de012d0198ca026bf20c03a995e8f704])
                (.branch 13
                (.leaf [
                  0x75013a016bf2022d3c026455be039598f72604])
                (.branch 38
                (.leaf [
                  0xf601750155be022d3c02debbcacf0464661303])
                (.leaf [
                  0x98bb022d0c026be8f7035564be033c3a1303f2de75660495a9d9ca04,
                  0xe5016701f6cf02])
                )
                )
                )
                (.branch 190
                (.leaf [
                  0xde0dcad904cff275660426d6677c043a280a13042d2f8f0c04,
                  0xe80198f7028296026e503c03])
                (.branch 220
                (.branch 38
                (.leaf [
                  0x750146013c01f4af6e030dcf66032d19961304])
                (.leaf [
                  0xe8203a03f2cf7566049547f7f404674d3b032d8f0c6e041911281304,
                  0xd01af4602963c02])
                )
                (.branch 71
                (.leaf [
                  0x898f2f03ea0de8030c7566f2048237f634043a280a130419d6b56704,
                  0xf1019601decf02af3b02])
                (.branch 103
                (.leaf [
                  0x138202af987a030c2d3c96043aa9e8f704730ae5e2046b89208f04,
                  0xf601f201956e02bbcf02])
                (.branch 130
                (.leaf [
                  0x5546af03ea3c3a03cad99503bb0dcfde040c89988f04d6e8263b04,
                  0x2d01f75c027566f203])
                (.branch 143
                (.leaf [
                  0xea283ad60411345564047caf463704cfca0db50473190a1304,
                  0xde0196014d3b02f7f4f603])
                (.branch 115
                (.leaf [
                  0xdecfbb033c2d0c03f13af4370495d9e82604c7ca0db50466f27a9804,
                  0xf70189014d0146af02])
                (.branch 175
                (.leaf [
                  0xf7f1e803decf756604963c19f604263a340320890cf204c7d9ca0d04,
                  0xbb6802ea2d02])
                (.branch 181
                (.leaf [
                  0x4d0c02f7a995260468667af2042d0a1396043c3b506e042011343a04,
                  0x7501f1e2027c3702])
                (.branch 59
                (.leaf [
                  0xea28e20368caa903960c75660419f4f1f60420112f9804e50a130d04,
                  0xf701decf02373402])
                (.branch 226
                (.leaf [
                  0x64d6023e4d02b89526a9041913963c047566f20c040dcac77c04,
                  0x37012d01decf027a6802])
                (.branch 19
                (.branch 32
                (.leaf [
                  0xf6015c4d02decf02f495d60368a9c703])
                (.leaf [
                  0xd695f4037af2f103a9dec703896b68e804502f3e6e04980c4d2604,
                  0x5c015501f6cf02])
                )
                (.branch 241
                (.leaf [
                  0x504d02ded9a903ea283c2d04e5687cc7048975660c04b895d62604,
                  0xcf0196015c014601])
                (.branch 38
                (.leaf [
                  0x3e55027a756603f6f4463704bbcacf0d046e502d3c0419640ac704,
                  0xea01de0196016801])
                (.branch 199
                (.leaf [
                  0x4d012d28027566f203463e2f035c116b7a043cf63734042089980c04,
                  0xf401bb019601])
                (.branch 32
                (.leaf [
                  0x7566de03f63c960368e5f403b895a9d9042dea0a1904cfca7c0d04,
                  0xd60146015c4d02])
                (.branch 217
                (.leaf [
                  0x3c3a02f2cf75032f502d6e0455467c3704896b660c0428ea190a04,
                  0xf4e502966402])
                (.branch 12
                (.leaf [
                  0xcfcaf603ea283ad6047a68bb03554637340419e5f47c0495e8b8a904,
                  0xf701645c02])
                (.branch 124
                (.leaf [
                  0xb895a9036bf289033a3466032d3c28ea044d983e2f045c11f7e804,
                  0x7501f66402])
                (.branch 47
                (.leaf [
                  0x5c6b02f6963c030de5f403cf75f26604ea28190a0495b8a9e804,
                  0x68015501ded602])
                (.branch 232
                (.leaf [
                  0x644602decfbb032d280a190455503e037af27566043c37349604,
                  0x9801f46e02])
                (.branch 60
                (.leaf [
                  0x4d980255b80264a946036b5c11f704de0dbbca047a7566f204,
                  0xcf018901f4e5d603])
                (.branch 100
                (.leaf [
                  0x2d01f73a020ddecf03b8956e03686b7af2043728e5f4049889bbca04,
                  0x75013e01])
                (.branch 244
                (.leaf [
                  0xde013475026b5c11032d0a9603b8cacfbb044d3e505504667a899804,
                  0xea01])
                (.branch 102
                (.leaf [
                  0x2d01e5d602f64637035c11f70355504d3e040aea281904ca95a9b804,
                  0xbb01])
                (.branch 202
                (.leaf [
                  0x9601f75c026e502d0375f27a034655373404e5d6ea0a0428193a1104])
                (.leaf [
                  0xbb688998045546373404ea28190a04f795b8a9045c6b7a1104,
                  0xf601d63a022d9602e50d02f275decf044d3e6e5004])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c167 :
    checkPm1HalfCert 250
      0xd64d24d249a4904924824001628204142849f0182120c07c90a141020a3400 11
      t_Table2Half_c167 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_167`. -/
theorem Table2Half_250_chunk_167 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0xd64d24d249a4904924824001628204142849f0182120c07c90a141020a3400 11 c = true :=
  ⟨t_Table2Half_c167, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c167⟩

private def t_Table2Half_c168 : NatCert :=
  (.branch 223
    (.branch 27
      (.leaf [0xd301b201ab01a401a30179015d014901])
      (.leaf [
        0xf8d5e3f204b9ceab840418397a9804502dec47048f5d6c7b04,
        0x1001a4a1027965020c2a02d349b2a304]))
    (.branch 143
      (.leaf [
        0x4904226704e3e1deab044d2aa74704d5257658045510dcbe04,
        0xecbc02f68502796502311302cbb9aacd04])
      (.branch 238
        (.branch 27
          (.leaf [
            0xded3029a79029189b2035d25ab5804])
          (.branch 93
            (.leaf [
              0xf201b29102e110029ade02794d47d304])
            (.branch 123
              (.leaf [
                0xb201e11002a1d3029a659103394d4703])
              (.branch 132
                (.leaf [
                  0xf201e101b2d3022d6c02184d029a91654704])
                (.branch 57
                (.leaf [
                  0xf201d3b2029a91022da1025879020ccea78904])
                (.leaf [
                  0x9a796503d5b20491042558ab03890cf26c044d47a7d30418102d2a04,
                  0xce01a101f8e1de03])
                )))))
        (.branch 107
          (.leaf [
            0x502dec1b04b8315510046758847b04bba9d0b204132204d504,
            0x9101a7a402e1ded3039a9895034925f6ab04])
          (.branch 92
            (.branch 123
              (.leaf [
                0x1301f6f10268b902e155b8100450a3a99a04])
              (.branch 213
                (.leaf [
                  0xf101a4016801e1ab0250950231109a030c8998b904])
                (.leaf [
                  0x50a35503890cf26c042decdab90410319aa904f625495804,
                  0xf101e1deab03689802b8a495032213048404])))
            (.branch 213
              (.branch 101
                (.leaf [
                  0xcb01a1018501abb90231e11003bc4da72a04])
                (.branch 167
                (.leaf [
                  0xab017a016e850231e1100367509a7904])
                (.branch 185
                (.leaf [
                  0xe1018501c5a12a0379674d0331109ae804])
                (.branch 152
                (.leaf [
                  0xab013101856e02c5a4e803795067032ae11003])
                (.leaf [
                  0x31e110037af1dc039a688567042a0c89aa047950476e04b6c5bce804,
                  0xa1014d01ceab02cb95a403])
                )
                )
                ))
              (.branch 122
                (.branch 132
                (.leaf [
                  0xe801e10149016e2da40355504d03a9959ab804])
                (.leaf [
                  0x4925f6ab04f850956e044d556758041322102a04e8319aa904,
                  0x7601e1de02b6a4b8032d0402cebca70c04])
                )
                (.branch 167
                (.branch 85
                (.leaf [
                  0xf601de019101d4e3021349022d65026e183903])
                (.branch 154
                (.leaf [
                  0xe101d40158016ce3022d18040325f6ab3904])
                (.leaf [
                  0xde6c675804e1390422042d656e5004cd10b831044925f6ab04,
                  0x79011801e3d402a394910313857603])
                )
                )
                (.branch 80
                (.branch 123
                (.leaf [
                  0xf601e3011301bbf102cbb668e804e110b8be04])
                (.branch 132
                (.leaf [
                  0xf2f102e1b8026c490268bebb03e8d4cba404])
                (.branch 232
                (.leaf [
                  0xf201be01bb98022a2502e1abde03135d496c04])
                (.leaf [
                  0x25041376042a2210e104bc9889f204a4b6bebb0449ab6c5d04,
                  0xde01f6f102cb6802b83102e3d4cec504])
                )
                )
                )
                (.branch 123
                (.branch 184
                (.leaf [
                  0xf601f101e301d301d001cb0168014d013901])
                (.branch 205
                (.leaf [
                  0xe301653902a385e803b294916804])
                (.branch 190
                (.leaf [
                  0x9401e8e30239cb021385026e91b2a304])
                (.leaf [
                  0xe110dc5504aacbb939041385bbd0049a68654704f6e8a3d304,
                  0xe3019401b64d02a9a102f1b2916e04])
                )
                )
                )
                (.branch 101
                (.branch 132
                (.leaf [
                  0xe101cb18026c5502b2a39449044dcdd0d304])
                (.branch 37
                (.leaf [
                  0xe101d001a101a33102184d026ce3f8de04cbb9bcda04])
                (.branch 208
                (.leaf [
                  0xe301a1019431a303da182a03f86cf603e11055ab04])
                (.branch 246
                (.leaf [
                  0xa101e3de02553102cbb9bc03130422034dda1803])
                (.leaf [
                  0xcbb9cd03181304034d2abcda0458ab6cde044994a3d3041031225504,
                  0xb201a101857602f8e3e103])
                )
                )
                )
                )
                (.branch 132
                (.branch 164
                (.leaf [
                  0xf101e1ec024d55029449d30391689a4704])
                (.leaf [
                  0xd0916e4d04aa1895cb0468dcbea904d3a3b2f104cdb89a4704,
                  0xf201e15502e8d402bb4994032dec6c03])
                )
                (.branch 205
                (.leaf [
                  0x2d1b0c2a047967584904857668e804ece3de6c040418395d04,
                  0xb2012201f2bc02daf8d403aba3949104])
                (.branch 108
                (.branch 169
                (.leaf [
                  0xd40191012501bcb9d3f104182ada4d04])
                (.leaf [
                  0xb20491d00418da2a4d04769468bb04a3e8f1d30410b8dcbe04,
                  0xd401e13102852502bcb9aa039a794703])
                )
                (.branch 169
                (.branch 27
                (.leaf [
                  0xd401670191890255255d03bcc5d3f104])
                (.leaf [
                  0x13255d03eccbb92d04d3d44d03dac5e3f1042a18b63904890ccebc04,
                  0xf601916e02675502f298f803])
                )
                (.branch 184
                (.branch 57
                (.leaf [
                  0xf201da2d02766802d3d0f103e30cce8904])
                (.leaf [
                  0x4dd09803222d0425042ada181b04d3ced4c50489bcf20c04,
                  0xf101cb01766802f85df603ecdee3ab04])
                )
                (.branch 211
                (.leaf [
                  0x1304bb036ef839036755587604f2e30c1b041022319a042d2a185d04,
                  0x9801ecab02916802a495da03])
                (.branch 57
                (.branch 241
                (.leaf [
                  0x9501890c02139a02a4a12d038576689404])
                (.leaf [
                  0xdcbe79550413d0495804dae895a4049194b289046885769a04,
                  0xbb01a30167012da102f2e3ce0c04])
                )
                (.branch 241
                (.leaf [
                  0xe1deab0322133103cba495aa0468859a94040c042d5d04102a1b1804,
                  0xa1017601f889024db64703])
                (.branch 77
                (.leaf [
                  0xb2688903e3deabe104319abb9404cba4aab9040449255d04,
                  0xf601eca10295f802dcce022d13221004])
                (.branch 93
                (.leaf [
                  0x1b984703e1ecde03b9aaa4cb04916ea3b2042210bedc04d076859a04,
                  0xf201e8c502bb9402677902])
                (.branch 187
                (.leaf [
                  0xf6e87903daaaf803ec0ccecb0495c5d4e304251055ab04182d2a1b04,
                  0xf201e1016701a3916e03])
                (.branch 232
                (.leaf [
                  0x13d04903bea14703dce1de030cb9aa9804582555ab046e2d2a1b04,
                  0x6701949102f81802ecf202])
                (.branch 27
                (.leaf [
                  0xd4c5a495048522d0032576ab036889bedc04674958b20455319a9404,
                  0xde017901bcaa02a39102])
                (.branch 171
                (.leaf [
                  0xf20ccbbc04a1472d2a04859a132204b289689804a418956e04,
                  0xf8013101dcda02d004be03])
                (.branch 190
                (.leaf [
                  0x6e910267768503d4c5f8e3045849a3b204132d2a1804cbcef20c04,
                  0x9801ecda0294de02])
                (.branch 110
                (.branch 220
                (.leaf [
                  0x9401f2e302674902b6cbec0313583103])
                (.leaf [
                  0xc5b6d4036758de03aa98cb030413254904da89ece3041031552204,
                  0xf201e10194f602])
                )
                (.branch 152
                (.leaf [
                  0x44902d4a4dac50491319403f62a10e10458677655042d13252204,
                  0xec01790185de02])
                (.branch 42
                (.leaf [
                  0xf8e3de0376550403cba495d40468b9dc03b25867d00431a3949a04,
                  0xce0191018501794902])
                (.branch 208
                (.leaf [
                  0xece10231a39403d4f20ce30425dc105504aa2da1470418f8da8904,
                  0x95016801f67902])
                (.branch 220
                (.leaf [
                  0xa3948503472da1036758b24904e3bc0cec041376319a0418cbb69504,
                  0xf8f202])
                (.branch 137
                (.leaf [
                  0x10e13103c5b6a49504584979f6042da147037667559a040425132204,
                  0xcb01de8502])
                (.branch 149
                (.leaf [
                  0xa12d02857668031079f603cef20cec0455315867041325042204,
                  0x91014901e1de02])
                (.branch 154
                (.leaf [
                  0xe10402a1aa2d03f658b22504c5d4e3f8040ccebcec0418a4dacb04,
                  0xf201b9b602])
                (.branch 45
                (.leaf [
                  0xd4c5b603856802dee1f803bccef2e304585576670449b2a39404,
                  0xf67902913102])
                (.branch 85
                (.leaf [
                  0x916802a1d402ecbcb903f649b20318a4aa03ce0ce3f204c5b6dacb04,
                  0x1301f8de02])
                (.branch 203
                (.leaf [
                  0x401a14702f8e3e103a394b291046731de03797658f6044925132204,
                  0x85011001])
                (.branch 178
                (.leaf [
                  0x850179760218f802a1b647033122131004e3dac5d4040ccebcec04,
                  0xf201e101b901])
                (.branch 227
                (.leaf [
                  0xaab902f6791003a3a1020418028594680331586776044925132204,
                  0xb6019101])
                (.branch 34
                (.leaf [
                  0xa30168b902f6797603de18f803aaa14703bcce0cf204a4c5dab604,
                  0xec01d401])
                (.branch 236
                (.leaf [
                  0xf8d402791002856802a4aa18033158670349f694a3040413257604,
                  0x9101])
                (.branch 118
                (.leaf [
                  0xf2ce02a39102e1de02494702dac518f8040cbcb9aa04b6d4a1a404,
                  0x1001])
                (.branch 24
                (.leaf [
                  0x8501f2d4a103796702a3943103b9bcce0c04255849f60491684703,
                  0xe101])
                (.branch 71
                (.leaf [
                  0xa301f8e102bcf2021310020c0402dac5a403948525f604675831de04])
                (.branch 246
                (.leaf [
                  0x9101f2a102130402de673103dab96803d4c5b6a404aabcce0c04])
                (.leaf [
                  0xdac5f8038594680349041325040cbcaab904b6d4a1a404de67583104,
                  0xe101f2ce02a39102791002])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c168 :
    checkPm1HalfCert 250
      0x146510ad43968205b440e9a053282300e4059a0312122800202242409091010 11
      t_Table2Half_c168 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_168`. -/
theorem Table2Half_250_chunk_168 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x146510ad43968205b440e9a053282300e4059a0312122800202242409091010 11 c = true :=
  ⟨t_Table2Half_c168, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c168⟩

private def t_Table2Half_c169 : NatCert :=
  (.branch 108
    (.branch 166
      (.leaf [
        0xed011801b2e802967c02d44254032a84da03])
      (.leaf [
        0x8576941c049682b48404eb911f2e0426f7e8d90450a3d67c04,
        0xda01b201edca0242d454032a182f03]))
    (.branch 123
      (.branch 166
        (.leaf [
          0xe301cb0113960242399303e8b22b4004])
        (.leaf [
          0x2fa385ca04cbb4969304b226d6d9046e50829104e82b0d4004,
          0xf79402eb1302cfe30242392e1f04]))
      (.branch 132
        (.branch 31
          (.leaf [
            0xca01f2ec02e8d4024994026e50b2a30418cb262f04])
          (.branch 163
            (.leaf [
              0xf7014801ebec029f90180342283c2d0457f2d4cb04])
            (.leaf [
              0x94a6d91c04574818b1043c2d280a04912f6e5004f726d4cb04,
              0xec019f01e8caeb034290f20349b2d603])))
        (.branch 28
          (.branch 12
            (.leaf [
              0xf801eb01b29182035849ab2804dac5188104])
            (.branch 129
              (.leaf [
                0xeb01b201ab0157012d0126ecce03912f506e04])
              (.leaf [
                0xf2e398570482b428ab042f26cbec042d50188f0442b1d4ce04,
                0xeb01f8c5025849023c96da03b2916e03])))
          (.branch 177
            (.branch 47
              (.leaf [
                0xeb01f89602760d0254de75033c5d280a04e8d6d9ed04])
              (.branch 67
                (.leaf [
                  0xf86e02ecf702d6ed028f98d903280a54033c2d501b04])
                (.leaf [
                  0x918261960426d6e8d9042d5d280a046e501b8f045475deed04,
                  0xf801ec3c02760d0249f702ebca9803])))
            (.branch 222
              (.branch 143
                (.leaf [
                  0xeb0176012a01f74902b48202cb9648033a0a281304])
                (.leaf [
                  0xcec5d4e804b4829681042a2d1b3c04cbf7262f045d0a281304,
                  0xda017601eb9802493a4803a3916e5004]))
              (.branch 13
                (.branch 206
                (.leaf [
                  0xf8019161022dda02493a5428048250a32f04])
                (.branch 47
                (.leaf [
                  0xf201c5013c01ebd602b49675035d285403e3da48f804])
                (.leaf [
                  0xf7f298e30491826e500426493a28049675eccb04dad48ff804,
                  0xeb6102c54802a3d602b454025d3c2d03])
                )
                )
                (.branch 147
                (.branch 38
                (.leaf [
                  0xab019f01ebca020a8202da5766cf046e502d3c04])
                (.branch 163
                (.leaf [
                  0x3c01f8f702ebe3ce032e2d289f04576618da04])
                (.leaf [
                  0x82eba6033cceab03b2e8d9f704574358cf0450186e8f042d0a282e04,
                  0xd601ca2f029f2b02da66f8e304])
                )
                )
                (.branch 207
                (.branch 38
                (.leaf [
                  0xeb01c5019401b45402396e5003130a3c2d049661918204])
                (.branch 45
                (.leaf [
                  0xc501eb980267d6023a3902949182610440f7e8d904])
                (.leaf [
                  0x94968291041b0c98cb043a13280a048f6e502f04e82b406104,
                  0xeb01f7c502b4540267d6d903393c2e03])
                )
                )
                (.branch 38
                (.leaf [
                  0x819f767e0482ab94610457546642042d2a5d1304900a961f04,
                  0x910175b402dac54803ebcaed033c396e5004])
                (.branch 43
                (.branch 27
                (.leaf [
                  0xd601c5d402ca58670396918290041feba64304])
                (.branch 102
                (.leaf [
                  0x908202d6ced4033c5002cacb2f031f91a6eb04])
                (.leaf [
                  0xdac5f81804431fa6eb04f20ccecb0491829690048f6e502f04,
                  0xd40167d602ecb43c0398e3021358ca03])
                )
                )
                (.branch 102
                (.leaf [
                  0xf7d4cb2f04767e909f04ced6e8d9048250a3850481280a1f04,
                  0x3901eb7c022d3c2a0394a6ca0340b29103])
                (.branch 129
                (.branch 47
                (.leaf [
                  0xeb0194ed02ab3948037554571304e8d9d6ce04])
                (.leaf [
                  0xcaa3d9ed040c75ecce042d1b2a130491a66e5004b261433a04,
                  0xeb015401ab940257483903e8d6f78504])
                )
                (.branch 19
                (.branch 143
                (.leaf [
                  0xe301d6cb027eed6703b4abec0340421f2e04])
                (.branch 80
                (.leaf [
                  0xe301b4011fab02f2987e03ede8402e04c5d4cbce04])
                (.leaf [
                  0x2e40ed03cbce0cf204b2a3d6e8046e91a62f041f3942ab04,
                  0x9401f89802ecb402677e02d4dac5e304])
                )
                )
                (.branch 180
                (.leaf [
                  0xd67667ed041f48395704580a493a04c5d4e8d9046e502fa304,
                  0xeb019485ca03da5d8f03f7f2e39804])
                (.branch 47
                (.branch 31
                (.leaf [
                  0x9401f8f202ce5d027c76ed03e8dac5e304])
                (.leaf [
                  0x54dac5030a7c909604283cab4204d94076ed04e357485d04,
                  0xf83902949f0275f27e03ebe8d6ce04])
                )
                (.branch 31
                (.branch 143
                (.leaf [
                  0xe301ca0176ed02cbec023a85610349587c6704])
                (.leaf [
                  0xd4cbc5da04587ca3ca04f20ccee304853a61e804181b6e5004,
                  0xec0198015df802b29449036776ed03])
                )
                (.branch 143
                (.branch 64
                (.leaf [
                  0xe3017e01d6cb022aec02827ceb0358ab2803])
                (.branch 40
                (.leaf [
                  0xf701ed01857c02e3480296cbec0343eb61ca04])
                (.branch 124
                (.leaf [
                  0xf70161012a0154cb02abe3ec034348423a04])
                (.branch 58
                (.leaf [
                  0xe301cb017667022aec02eb2eca0382969f03])
                (.branch 97
                (.leaf [
                  0xec0142019fe3022a4802d6f7cb03540a4903])
                (.leaf [
                  0x96820a03e3ebec035843ca0349f7d603422eab48047e76679f04,
                  0xed0185012a01cb5402])
                )
                )
                )
                )
                )
                (.branch 58
                (.leaf [
                  0x2d1b2aec04d9caa69804e3d4f89f0491826e5004750ccecb04,
                  0xf2019601766702c518da03eb2e7c03])
                (.branch 64
                (.branch 27
                (.leaf [
                  0xc5012801ebd6d40390587c03ab94a68204])
                (.leaf [
                  0x9482a6033c28ab03907ef298042d2aec0c04dac5e3d40439186e5004,
                  0xf801eb01587c02cbced603])
                )
                (.branch 80
                (.leaf [
                  0xf27e909f04d9e87661040a5d492804c5cee3d404cb98577504,
                  0xf7012a01ab9602ed540243ca2e03])
                (.branch 171
                (.leaf [
                  0x907e2d9f04e8d9f7da04b20ad67c042a1b186e040cf2cb9804,
                  0x8501f8ed0257540243ebca03])
                (.branch 152
                (.leaf [
                  0x48d4c5039f94ed035d3c2ada049182614304857c6776042d2e0a2804,
                  0xec016e01e8d602584902])
                (.branch 159
                (.leaf [
                  0xad6b2a3045d48392a04d9f7dac504a661584304421b0cce04,
                  0xec75026e5702e8caeb03])
                (.branch 10
                (.leaf [
                  0x7667430357396e032a1bf27504e8f7dae304cad961ed04c5d4cecb04,
                  0x8501eceb02f84802])
                (.branch 212
                (.leaf [
                  0x96918203ec1bed03495867032a3c2d28046eb2a37c0494a6614304,
                  0x1801ca2e02768502])
                (.branch 67
                (.leaf [
                  0xd9d6cb036e857c033c282d03f8f7e3f2042a18c5da04ce0cec1b04,
                  0x9001ed5402397e02])
                (.branch 110
                (.leaf [
                  0xe8d62e03ec7596037e5d9003f7c5dacb045867284904d9ca61ed04,
                  0xf201940148e302])
                (.branch 203
                (.leaf [
                  0x7eed022a3c0285a302a6eb2e03949182610458495d28049076677c04,
                  0xb2014201f8e302])
                (.branch 237
                (.leaf [
                  0x584902a685f703b22891820418c5da900442ce0c57042d2a3c5d04,
                  0xe30196013901])
                (.branch 93
                (.leaf [
                  0xf7c5ec03eb2eca0342f21b7504b2d6e8d904a382917c048594a66104,
                  0x9601766702])
                (.branch 97
                (.leaf [
                  0x54f2023c282d03a37cd64904ecf7e3c5040cce5742041b2a18da04,
                  0x9001f8483903])
                (.branch 144
                (.leaf [
                  0xebcae803575475032a483903a394a6d90428d6b249041b0cecce04,
                  0x3c01f8f702])
                (.branch 206
                (.leaf [
                  0x7e0154012e390276a68594042a18da2d049182a37c045867492804,
                  0xf801ca01b201])
                (.branch 218
                (.leaf [
                  0x587602ebca2e0342f20c7504b282912804a38594a6044967d67c04,
                  0x7e3902])
                (.branch 40
                (.leaf [
                  0x7ceb0296577503f7c5e8d904483918f8049485a3ca040cf2ece304,
                  0xa6011b01])
                (.branch 117
                (.leaf [
                  0xa6013c2d027c8202f7e8d9b204391848c50494ca85a30491d6eb2e04,
                  0xe301])
                (.branch 124
                (.leaf [
                  0xf801e8e302544257032a3c2d03a694d9f704ec1b0cf204184839c504])
                (.branch 166
                (.leaf [
                  0xb2012a01ec96027e4902e8e302544257f204c5183948043c2d0c1b04,
                  0xf801])
                (.branch 87
                (.leaf [
                  0x3c0191eb02766702f8f7c5032d1b2aec0482a3948504b2d6e8d904,
                  0xca01])
                (.branch 197
                (.leaf [
                  0xa38502f27e02eb2e0258760296949182043c2d1b0c04b24967d604])
                (.leaf [
                  0xecf7e3f20482a38594042a18394804b2d9e8d6043c2d0c1b04,
                  0xca01f896027e760254420291eb2e0349586703])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c169 :
    checkPm1HalfCert 250
      0x18439084650cc2000160848815b8036586050c22191030d1600ed4099083400 11
      t_Table2Half_c169 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_169`. -/
theorem Table2Half_250_chunk_169 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x18439084650cc2000160848815b8036586050c22191030d1600ed4099083400 11 c = true :=
  ⟨t_Table2Half_c169, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c169⟩

end ForbiddenDifferences
