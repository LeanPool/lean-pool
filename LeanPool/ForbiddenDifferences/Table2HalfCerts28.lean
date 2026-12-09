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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 28)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c115 : NatCert :=
  (.branch 143
    (.branch 214
      (.leaf [0xec01e301c901a701610154014d010d01])
      (.leaf [
        0xa0d02ece3c9034d4f3b03cbb9a7bc04b5a019ea04f05431de04,
        0x8b01aa6502615e02]))
    (.branch 149
      (.branch 242
        (.leaf [
          0x8b015e0d02b53e5c03314f61030ae51903])
        (.branch 12
          (.leaf [
            0xb5018b6802614f31037aa15c035eea19e504])
          (.leaf [
            0x615e4f03eccec9037a688903310dde034d3e5c1b04f019eae504,
            0x8b010a01b5a102])))
      (.branch 152
        (.leaf [
          0x50ec02d4c5da030da931de04b86e3ba40419f00aea044fd65ec704,
          0xc901e58b02615c02])
        (.branch 199
          (.branch 27
            (.leaf [
              0xd4019a018b0189018101610154013101])
            (.leaf [
              0x1881029a8b3103a17a6cf204613e4d5c0454dab6cb040cece38904,
              0xd401a7ce02]))
          (.branch 203
            (.leaf [
              0x6e6502614d020dde02ea198b03b8a1b5a304503b4f5e04a031a99a04,
              0xe38902f00a02])
            (.branch 137
              (.leaf [
                0x4f6102c5b65c4d04b8f00a03501b6ea1040da9319a0419ead65e04,
                0xdec902e5a402])
              (.branch 214
                (.leaf [
                  0x6e6c0218810d03f2a7546804613e5c034ddac5b604e3ec0c1b04,
                  0xc9017a01a99a02])
                (.branch 110
                (.branch 129
                (.leaf [
                  0xec7a02b519c903a9a7026131de03])
                (.branch 222
                (.leaf [
                  0xd401aa7a02ea4f190a04a7b6c5da04])
                (.leaf [
                  0xec01b5aa02a95e0d03d4f2e37a04614f3103dac5b6a704c90a19ea04,
                  0xf001])
                )
                )
                (.branch 242
                (.branch 160
                (.leaf [
                  0xc5015e010a0d02b9b6b803aa50da1804])
                (.leaf [
                  0x6101a98b020d0ae503b5b65c3e04194f5e03aa50da18049a31a3b804,
                  0xc501b901])
                )
                (.branch 92
                (.leaf [
                  0xe58b68034f50020d6cde0c0481a4dab904b831a99a0419f0ea0a04,
                  0xa301ecc902])
                (.branch 182
                (.leaf [
                  0xa06102a37a02190aeae504e3de0cc9048ba99a31043b504f5e04,
                  0xf0010d01ceaa02])
                (.branch 12
                (.leaf [
                  0x7a3b02b8b5a3a10454da68038118c5a40419ea4f5e04319aa9a004,
                  0x6101e58b02])
                (.branch 218
                (.branch 169
                (.leaf [
                  0xce01b5013b01616c02f0c90a1904])
                (.branch 184
                (.leaf [
                  0x6101cec9028b19a0030dde6c03])
                (.leaf [
                  0x3b01a3a102ce6502f0c90a036c614f5e040dde9a3104b5a0ea1904,
                  0x8b01])
                )
                )
                (.branch 169
                (.branch 197
                (.leaf [
                  0x6101e5b5021bb902f00ac91904])
                (.branch 227
                (.leaf [
                  0xb901b5015401614d021918f00a04])
                (.leaf [
                  0x7a015401c9b502613e02e5bcb9034d3bd4031819f00a046cceec1b04,
                  0x8101])
                )
                )
                (.branch 229
                (.leaf [
                  0xde6102d4c902aa8102a73ec5034f3154031b7aec6c0418503b4d04,
                  0xb8a302])
                (.branch 197
                (.leaf [
                  0x61018b6802f0c90a031bb950030dde5e034fb89a3104b5a0ea1904,
                  0xaa01a301])
                (.branch 27
                (.leaf [
                  0x6101b5a30254de02a43baa03a0688b9a04ea81f05e04310a4fb804,
                  0xd401bc01])
                (.branch 79
                (.branch 236
                (.leaf [
                  0xf001d401a3018b68020db502aaa41803])
                (.leaf [
                  0xce018b68023ee3020d1802a3a1a403b5c9de0365d47a03bcb9a7aa04,
                  0xf001])
                )
                (.branch 170
                (.leaf [
                  0x6801d4c9020d0a02613e4d03ece3de6c04f0ea195e04319a8ba004,
                  0xa301])
                (.branch 222
                (.leaf [
                  0xa001d48102687a6503190aea03cebca7b904503b3e4d04b8a4a3a104])
                (.branch 160
                (.leaf [
                  0x54017a1802b85ef003506502bca7ecb904e3d4a43b040a0d6c8104,
                  0xce01])
                (.branch 184
                (.leaf [
                  0xbc0161017ad4028b1902a7546803810d1803503e4d036cceece304,
                  0xc901])
                (.branch 236
                (.leaf [
                  0xb5018b018101a4a302546802615e024d3bd4030d9a31031918f00a04])
                (.branch 10
                (.leaf [
                  0xe301b5019a8b02615e02d4a4a1037a686503cebcb9a7044d3e503b04])
                (.branch 164
                (.leaf [
                  0xf0018b017a01cebc02615e02546802503e4d030d9a3103b5c919ea04])
                (.branch 80
                (.leaf [
                  0xd40161018b68020d8102cebca703f0543103b5c919ea047ae36c03])
                (.branch 122
                (.leaf [
                  0x8b0161015401cebc02f0815e033e4da7030d9a3103b5c919ea04])
                (.branch 25
                (.leaf [
                  0xa1016501e38102546802613e029a0d31034d3bd403cebcb9a704])
                (.branch 129
                (.leaf [
                  0xc901bc01a301610168540265ce023b4d028b319a03b5a13ea704])
                (.branch 167
                (.leaf [
                  0xa301650161013b01f0ea1803e3d4c9038b319a036c0d5e03])
                (.leaf [
                  0xb5a3a103f018ea035468026c615e033b4d3e03e3c9ced4040d319a03,
                  0x8b016501bcb902])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c115 :
    checkPm1HalfCert 244
      0x5142844504aa01360069b05208a02040051225011a000480200000b003400 10
      t_Table2Half_c115 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_115`. -/
theorem Table2Half_244_chunk_115 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5142844504aa01360069b05208a02040051225011a000480200000b003400 10 c = true :=
  ⟨t_Table2Half_c115, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c115⟩

private def t_Table2Half_c116 : NatCert :=
  (.branch 12
    (.branch 92
      (.leaf [0xe501f143340381da02d628194c04])
      (.leaf [
        0xe5d60270610254b602f134e203439d3b8e044818dac504b519284c04,
        0x81017a01]))
    (.branch 137
      (.leaf [
        0x96433403c5b6cb0361704d5c0407c90af004d628194c043c2d1b4204,
        0xf101e56e02])
      (.branch 203
        (.branch 7
          (.leaf [0x4201f1e3023b4d6e039d20344304])
          (.leaf [
            0xf1e302423c022a84029d8e34036e704d3b0428190af00461204c4304,
            0xb5017e01]))
        (.branch 27
          (.branch 240
            (.leaf [
              0xbc01b501341102614c02d43bc503])
            (.branch 76
              (.leaf [
                0xbc4802e20a028e1134033bd4c503])
              (.branch 67
                (.leaf [
                  0xbc018101e2700254d4c503d6e5280a04])
                (.leaf [
                  0x5401f1bc02b58e700357489603e5d6280a043bc5d4039d3411e204,
                  0x81016101]))))
          (.branch 66
            (.leaf [
              0x968e022a8402e5d6b503183b029de2112004ece3bcda040770614c04,
              0x7e6c02f13e02])
            (.branch 218
              (.leaf [
                0xc9b5026e3b5c0328f00a1904f298ce6c04119d8e43047e4c077004,
                0xd60161013401])
              (.branch 92
                (.leaf [
                  0x986c024334f12004817ef2f004ec2d96b90407c9844c043c28190a04,
                  0xe5d602])
                (.branch 152
                (.leaf [
                  0xec2ac50361700248344303e5d6284c043c2d6e3b04190af00704,
                  0x8e01d4c902])
                (.branch 240
                (.leaf [
                  0xb5b60284614c032d3c6c032011ecb9046e3b4d3e04bccee3c504,
                  0x3401d47a02])
                (.branch 76
                (.leaf [
                  0x8e3402f2d47a3b042abc4803b6e2b91104182d6e3c04e3c5ec6c04,
                  0xce010a01])
                (.branch 206
                (.leaf [
                  0x3401b53e02542d0270617e034d2a18b604439d8e3b04190a280704,
                  0x81017a01])
                (.branch 108
                (.leaf [
                  0x3e2a0254d4029d11e203c9968403184d3b03f120bcb9048eb5077004,
                  0xe5d602])
                (.branch 185
                (.leaf [
                  0xb570022a28029d348e03f2d47e0361433e03190a07c90418c54d3b04,
                  0xe3015401])
                (.branch 197
                (.leaf [
                  0x6e01d6b5e503617002f27e57033c2d2803118e433404190a07c904,
                  0x9d019601])
                (.branch 201
                (.branch 32
                (.leaf [
                  0x8101e5d60254b6028e3b02482a4d03])
                (.branch 77
                (.leaf [
                  0x81017a015401e5d60234f10211e22803])
                (.leaf [
                  0x61015401bc48028e3b7a033eb602e5d62803f134e21104182a6e03,
                  0x8101])
                )
                )
                (.branch 241
                (.leaf [
                  0xb681022d5402e5d6b503964857033b4d18037061847e043c2a072804,
                  0x9d01])
                (.branch 40
                (.leaf [
                  0xb618029d348e03f2e3ecbc049643618404d47a4857043e6e4d3b04,
                  0x7001])
                (.branch 59
                (.leaf [
                  0x81015401e5b502619602e21120037e5748340419070a03bc2a84b604,
                  0xec01])
                (.branch 182
                (.leaf [
                  0xd6018e01e5e3026170022d6e029d7a20033c190a07044843349604,
                  0xf201])
                (.branch 32
                (.leaf [
                  0x2a01968102e5d6b5034d8e02e35748d4043c2d190a04847e700704,
                  0x5401])
                (.branch 60
                (.leaf [
                  0x5401e3e2024d4802d6b5e5038e439d1104847e6170047af257d404])
                (.branch 72
                (.leaf [
                  0xe201b501f2ec028481026e2d54038e9d1103e5d6190a04613e7003])
                (.leaf [
                  0x3e4d2a6e0411348e43047e61077004182d190a04577af2e304,
                  0xecbc02e29d0254d402b5e5d60396818403])
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c116 :
    checkPm1HalfCert 244
      0x7102c04504a201260000021404212440150021090310c581025010b021480 10
      t_Table2Half_c116 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_116`. -/
theorem Table2Half_244_chunk_116 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7102c04504a201260000021404212440150021090310c581025010b021480 10 c = true :=
  ⟨t_Table2Half_c116, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c116⟩

private def t_Table2Half_c117 : NatCert :=
  (.branch 27
    (.leaf [
      0x579602689d890370615bca04c5ab48b10454463722048e11433404,
      0x9a018101f1e202])
    (.branch 152
      (.branch 192
        (.leaf [0x70012d01465b022a6e5c033c370703])
        (.leaf [
          0x8e07024637c9c304c548b1ab040d22433404615c5b7004da2d3c2a04,
          0xec016e01]))
      (.branch 218
        (.leaf [
          0x6e9a02ab423703ca614303115c705b040c7e07c904226c340d04,
          0xf20146019d8e02])
        (.branch 12
          (.leaf [
            0x81b6027a689d0370615bca0454463722044818c55c048ec0433404,
            0xab019a01f1e202])
          (.branch 197
            (.leaf [
              0x9a6e6803465b029d898e1104963c37c9040d7e0770045722433404,
              0xf20161012d01])
            (.branch 137
              (.leaf [
                0x7c946032d6e02220dc04304b6b1ab42045b4d617004963c373404,
                0xf1015c01c39a02])
              (.branch 52
                (.branch 42
                (.leaf [
                  0xc9019a01540181e3026170ca037a8f6803])
                (.leaf [
                  0xca9a6803076102f2e3ecc9046e2d188f04a754b68404704d3e5c04,
                  0xc30181017a01])
                )
                (.branch 92
                (.leaf [
                  0xca9a6803f12037037eb1f2032d963cec046c0d8122044643c3c904,
                  0xc0ab02078402])
                (.branch 67
                (.branch 182
                (.leaf [
                  0x9a01f2e37a03705b022d6e023c073703])
                (.branch 242
                (.leaf [
                  0xab01e27007039a5b37036e2d183c04])
                (.branch 60
                (.leaf [
                  0xe2019a0154017ae3024da702b17e705b04])
                (.branch 110
                (.leaf [
                  0xab01a70181010737027aece3035bb17e03])
                (.branch 177
                (.leaf [
                  0xe2014d01ec7a023707022d8f02a7685403])
                (.leaf [
                  0xab0181016854027e0770037aece3034d2aa7039a5b37032d188f03,
                  0xe201])
                )
                )
                )
                )
                )
                (.branch 182
                (.branch 201
                (.leaf [
                  0x8e01612202487a029a0d5b036ef12003])
                (.leaf [
                  0x6e2d0246c3025b0d9a03f2f17a200448e3c00307708e03963c372204,
                  0x9d016101])
                )
                (.branch 201
                (.leaf [
                  0x8e7a1103a7546803816c0d2204482a18b104613e4d5b04f1208f6e04,
                  0xe2019a01])
                (.branch 34
                (.leaf [
                  0x8e0702f2a77e035b3e4d0311ece3f10442ab48b1049d688f7a04,
                  0xe201c301186e02])
                (.branch 143
                (.leaf [
                  0x42017ea702e311ec032a070d03c3544637044d61705b04c0abb14804,
                  0xca019601])
                (.branch 177
                (.leaf [
                  0xe24602962d020d84026e68540361ca4d3e043c37070311ec20f104,
                  0xa7017a01])
                (.branch 13
                (.leaf [
                  0x966102e2e3024d48022d3c6e039d8e117a04c346375404eca73e2004,
                  0xf26802])
                (.branch 110
                (.leaf [
                  0xc301968102f2a7ec035b4637039d8e7a110448e3abc0040761847e04,
                  0xca01])
                (.branch 236
                (.leaf [
                  0xca018e018481025718029a689d03374254037e484607044d61705b04,
                  0xe201])
                (.branch 72
                (.leaf [
                  0xf18e028481029aca02f2685403e220119d043cc337033e61705b04,
                  0x2d01])
                (.branch 242
                (.leaf [
                  0xca0184012d1802c39a029d118e03e2460703ab963c37043e61705b04])
                (.branch 55
                (.leaf [
                  0xe3e202ca68027e2d0218c057032a84a7039d8e117a044d3e617004])
                (.branch 97
                (.leaf [
                  0xa701810146019a6802f1e3e203574254032d2a183c049d8e117a04])
                (.branch 60
                (.leaf [
                  0xf101c0017e46029aca025484a7037ae357038e4d705b049d20e21104])
                (.branch 112
                (.leaf [
                  0x9a014601968102f1a72003425402c0ab9d032d2a1803e36c7a5704])
                (.branch 122
                (.leaf [
                  0xe201ab0181c0022d9602ca9a5b03c35446032aa74d3e04077e8403])
                (.branch 132
                (.leaf [
                  0x6c014601f18e029a6802422d02c0185703ca3e4d03e220119d04])
                (.branch 62
                (.leaf [
                  0xc301110107e202689a02816c7e03ab968e0354422d03c0185703])
                (.branch 142
                (.leaf [
                  0xe301a701460120e2029aca6803816c7e03574254032a182d03])
                (.branch 126
                (.leaf [
                  0xf1019601544202ca9a6803e3c0ab032a184d03e220119d04])
                (.branch 226
                (.leaf [
                  0xc3c002a74d0296ab026c81029a68ca03575442032d2a1803])
                (.branch 24
                (.leaf [
                  0xc30196010701f1caa703425402e36cab039d9a68035b461103])
                (.branch 84
                (.leaf [
                  0xf101c0019a012a070296ab024d5bca0320119d03816ce303])
                (.branch 227
                (.leaf [
                  0xc30196012001ca5b02422d020746029d689a03a74d2a03])
                (.branch 157
                (.leaf [
                  0xf101c3019681025bca026c5702074602422d02a74d2a03])
                (.leaf [
                  0x96ab025b9a026c81020746024257022a2d02f12011034dcaa703,
                  0x6801c3c002])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c117 :
    checkPm1HalfCert 244
      0x6100c04000629004208802540c212440151021890214c5090240509023080 10
      t_Table2Half_c117 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_117`. -/
theorem Table2Half_244_chunk_117 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6100c04000629004208802540c212440151021890214c5090240509023080 10 c = true :=
  ⟨t_Table2Half_c117, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c117⟩

private def t_Table2Half_c118 : NatCert :=
  (.branch 13
    (.branch 185
      (.leaf [
        0xa3018b01f2f0c9034fc346033749281904])
      (.leaf [
        0x4f491903f0b1f2039550da03372846c304a398892004c9962d3c04,
        0xec01b8a4028b6802]))
    (.branch 40
      (.branch 163
        (.leaf [0xf268029684dab904ecdec90c04])
        (.branch 185
          (.leaf [0xf2ed024334c003ca1cdec904])
          (.leaf [
            0xc0b1f20396433403b895c7ca04840c89980450ecda031ceddec904,
            0xf101a4016801])))
      (.branch 201
        (.leaf [
          0x986802d5048b033422311f048920dab904b14f6c810450959aa304,
          0xf101e501b8a402])
        (.branch 34
          (.leaf [
            0xe50a02c34f4c03896898f204a495b8a30407f00c7e0450ecdab904,
            0xf101edde02b1ab02])
          (.branch 163
            (.branch 129
              (.leaf [
                0xde01e568022dec0c03c3468b03])
              (.leaf [
                0xe58b68034f04ea031ff07ede04dab99684043746c34c042d3cec0c04,
                0xf26c02]))
            (.branch 60
              (.branch 76
                (.leaf [
                  0xed01a401988902c7b8ca03b1f0f203])
                (.leaf [
                  0xe5c7a4039889f203ca9a8b031cb84f03f120434904f07eedde04,
                  0x84014601c0b102]))
              (.branch 76
                (.branch 185
                (.leaf [
                  0xf2ed02346c02311f0af004d5ca0403])
                (.leaf [
                  0x98950234b13103d504ca0350ec2dda041f0ac7b80489f20c6c04,
                  0xa4016801f0ed02])
                )
                (.branch 240
                (.branch 213
                (.leaf [
                  0xa40168011c01463402509502208998b904])
                (.leaf [
                  0x1c01a42d029895028b8968ca044937346c04844fc30404ec50dab904,
                  0x46012001])
                )
                (.branch 79
                (.leaf [
                  0xf1430207de022da4026898ca0389f20c7e04ab3734960420ecdab904,
                  0x9501e58b02])
                (.branch 108
                (.branch 139
                (.leaf [
                  0xf101840702c7b81f035020dab904])
                (.leaf [
                  0x9601eae5c70346c302ca9a6803ed078404045020b9da041f1c31b804,
                  0xf101c001])
                )
                (.branch 150
                (.branch 154
                (.leaf [
                  0xf101c0014601eac7021c7e07038920f203])
                (.leaf [
                  0x5001edeae503c04902ca68c7038920f2034631c3b804de1c077e04,
                  0xf101b101])
                )
                (.branch 126
                (.branch 185
                (.leaf [
                  0xc0019a01433102ea193703cad5048b04])
                (.leaf [
                  0x6801b8a40243c00219e5c7035020ecda048b9a31ca043704ead504,
                  0xf101ab01])
                )
                (.branch 185
                (.leaf [
                  0xaea0246344903ca9adeed04c0d5c38b041c1f4331040719370404,
                  0xf201])
                (.branch 4
                (.leaf [
                  0x4601e59a02c0abde0395a4c703896898f2045020ecda04b81c311f04,
                  0xf101])
                (.branch 31
                (.leaf [
                  0x4901509502073702f2edecea048498890c048b68ca9a04dac0c3d504,
                  0xa401])
                (.branch 213
                (.leaf [
                  0xed01ab015001a48195034631340368e59a03200c8998041c07190a04,
                  0xf101])
                (.branch 154
                (.leaf [
                  0xc0ab02c7a4021c0702898481da04463443032dea190a040c20f2ec04,
                  0xf101])
                (.branch 218
                (.leaf [
                  0xab018b014301f2980c0307ed023734494604c70a19ea0431ca1cde04,
                  0xb801])
                (.branch 222
                (.leaf [
                  0xb1015001e5a402896802c346b803989581032d19ea0a042034493704,
                  0xf101])
                (.branch 234
                (.leaf [
                  0xa4016801c0b102460702509502311cca03840c8998042049344304,
                  0xf101])
                (.branch 73
                (.leaf [
                  0xc3b102c7a49503ed078403988968f204311c8bca04502dec0c04])
                (.branch 12
                (.leaf [
                  0xf101ed01c0810246340268e58b03c7a495b804ab19370343311cca04])
                (.leaf [
                  0xf120433404190ae5c704988981f2048bed1cca043746c33104,
                  0x6801840702b8a49503ec502d03b1c0ab03])
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c118 :
    checkPm1HalfCert 244
      0x73420442006890302081805600a1240001100000192481092210592003490 10
      t_Table2Half_c118 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_118`. -/
theorem Table2Half_244_chunk_118 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x73420442006890302081805600a1240001100000192481092210592003490 10 c = true :=
  ⟨t_Table2Half_c118, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c118⟩

private def t_Table2Half_c119 : NatCert :=
  (.branch 13
    (.leaf [
      0x374902614d6403a12d6e5004c5b695a4042846c34f043cc9199604,
      0xf0b802cbb102])
    (.branch 79
      (.leaf [
        0xf14302cb95b6c50407def0032d6ea1a40437342296041bc93c4204,
        0xab01e55b02])
      (.branch 201
        (.leaf [
          0xf13402c5b6a4a104d55e04b1043122281f049a956eb8044d505b6404,
          0xe5016101])
        (.branch 31
          (.leaf [
            0xb6a10276d5c06104a495cbc504506e854d04494c379a04ed07041b04,
            0x5b01eac302])
          (.branch 55
            (.leaf [
              0x1c0a02cbc5b6b10464614d03c043def004a1502d1b04956ea4b804,
              0xc701ed7002])
            (.branch 40
              (.branch 110
                (.leaf [
                  0xed01b60196643403cbc5c0b1041cde614304])
                (.branch 97
                (.leaf [
                  0xf101cb01c7b802b13402a1501b03c595a4b604])
                (.branch 197
                (.leaf [
                  0xde01700150011bed029664344304b81c8503])
                (.leaf [
                  0x7001dec702cbc0b103ed1c1b0396344303b695a4b80464504d8504,
                  0xf101a101])
                )
                ))
              (.branch 100
                (.leaf [
                  0x22700295cb02de1c07ed04c0ab494c043c6e2d1b04a4c5b64204,
                  0xe501b101b8a102])
                (.branch 66
                (.leaf [
                  0x9a85e50346c3021c312203c05e49b8040407ed76045b4c706104,
                  0xf101d5c702cb9602])
                (.branch 76
                (.leaf [
                  0x857602cbc5b6a40450a11b033431b103d52d3c0404956ec7b804,
                  0xed0122010af002])
                (.branch 184
                (.branch 4
                (.leaf [
                  0xf101de015001e5cb02abc50270614d5b04])
                (.branch 97
                (.leaf [
                  0xe5015001f13402cbc5b1033c2d1b1904])
                (.leaf [
                  0xe5011b01de4302c5b1cb03767007039634ab03504d5b03222d3c1904,
                  0xf101])
                )
                )
                (.branch 34
                (.leaf [
                  0x5e01ab7602cbc3b103ed07def0044d6e501b040a5be50395a4b6c504,
                  0xf101a101])
                (.branch 118
                (.leaf [
                  0xa10195a402de5ef0035b3449033c1b5003b6cbc5b104190a2d9604,
                  0xf101c301])
                (.branch 240
                (.leaf [
                  0xa1011c01d5c361034946345b0495b6a4c504856e504d04043c2d1b04,
                  0xcb01])
                (.branch 4
                (.branch 110
                (.leaf [
                  0xcbc0025b4602b6abc503311cde6104])
                (.branch 197
                (.leaf [
                  0xe5017001463102509a8503de1c615b04])
                (.branch 91
                (.leaf [
                  0xf101c701a10185013101c0ab02cbb695a404])
                (.branch 133
                (.leaf [
                  0xf101c701a1013101c0ab02cbb695a404])
                (.branch 97
                (.leaf [
                  0xf101c7014601a1e5029a5002cbb6a49504])
                (.branch 149
                (.leaf [
                  0xf1014601c0ab02e5a102704d02de1c3103])
                (.branch 222
                (.leaf [
                  0xf10170014601e5cb02504d02b6a4a103])
                (.branch 164
                (.leaf [
                  0xf1019a0170014601c0ab02504d021c3102])
                (.branch 49
                (.leaf [
                  0xf101cb01c75002abc002a1e5024db602])
                (.branch 80
                (.leaf [
                  0xf101e501700146011c01c0ab02b6cb02])
                (.branch 182
                (.leaf [
                  0xf101e501c701c0019a01700146011c01])
                (.leaf [
                  0xf101cb01c701a10146011c01704d02abc0029ae502])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 97
                (.leaf [
                  0xa101ea3c029ab1024649340395a4b6c504c7190ae5042d1b506e04,
                  0xf101cb01])
                (.branch 27
                (.leaf [
                  0xea01de9a0296ab02c7c5a49504b170855e0446314334040ae55b4904,
                  0xf101])
                (.branch 60
                (.branch 91
                (.leaf [
                  0xf101cb01c7018501c04302a1b6a4c504])
                (.leaf [
                  0xc7014d01cbc0029ae5021cedde0346494303a1b6a4c504b1705e8504,
                  0xf101])
                )
                (.branch 73
                (.leaf [
                  0xeac702cb9602854d0231c3b103ed071cde046e50a12d04b6c595a404])
                (.branch 177
                (.leaf [
                  0xf1014d01ede5024607029695a403de1c4303a12d506e04c7ea190a04])
                (.branch 222
                (.leaf [
                  0xf1017001b69502463402eae5190a04cbc5c303504d6e03a1a4962d04])
                (.branch 229
                (.leaf [
                  0xf101c37002955002abc0021c0702d52d96034db6c5034631344304])
                (.leaf [
                  0xcbb695c5041c070a1904464331c3044d505b03a1a42d9604,
                  0xf101ed9a0270856e03c0ab3403eac7d55e04])
                )
                )
                )
                )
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

private theorem ok_Table2Half_c119 :
    checkPm1HalfCert 244
      0x3242040200aa90142081204600020004140124801b24c109221049a002490 10
      t_Table2Half_c119 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_119`. -/
theorem Table2Half_244_chunk_119 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3242040200aa90142081204600020004140124801b24c109221049a002490 10 c = true :=
  ⟨t_Table2Half_c119, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c119⟩

private def t_Table2Half_c120 : NatCert :=
  (.branch 31
    (.leaf [
      0xa4d4c5035b494c036107ed0385506e3b04dad5c3c00437ea047604,
      0xdf018b01ecc902])
    (.branch 234
      (.leaf [
        0xd4a4da038e700703464334490431de611c04506e853b04c5c0b14804,
        0x5b012a01])
      (.branch 192
        (.leaf [
          0xc7a4e503314664031ced5b033c506e3b042d04190a0407df372804,
          0x2a01857002])
        (.branch 40
          (.leaf [
            0xda50ec03b8a4c70364344303d4c5b148040ddeed1c046e3b708504,
            0xc9018e016101])
          (.branch 133
            (.leaf [
              0xc7d502dad4a4c5044c4919ab043143c3030a042d3c042a07f04804,
              0xec015bed02])
            (.branch 4
              (.leaf [
                0x88500270615b03ec2ac5da041cb831034cdeabc904a43b6ec704,
                0xd4014601f0e502])
              (.branch 49
                (.leaf [
                  0xc5a4d40307ed8e03c91988ab04506e3bc7042aecda2d04e54c5e4904,
                  0xd5015b01])
                (.branch 201
                (.leaf [
                  0xa4b802482adac5048be56e03b18e345b040d22d503503b4f5e04,
                  0xdf01646102])
                (.branch 213
                (.branch 7
                (.leaf [
                  0x8801e55b02c5a40234ab02503b6e03])
                (.leaf [
                  0x8801df70024c46022ac50234ab02f00ae51904503b6e03ed8e1c5b04,
                  0xa401])
                )
                (.branch 25
                (.leaf [
                  0x766102ec50da034846344304b8a46e3b040d705bed04c52ab1c304,
                  0xde01d4018e01])
                (.branch 91
                (.branch 42
                (.leaf [
                  0xdf014f01abd40288437603c7b8a43b04])
                (.leaf [
                  0xc34f02df070222c70288764303ecda2d3c04d4c548ab04b86ea43b04,
                  0xf001])
                )
                (.branch 67
                (.leaf [
                  0x37015e5002ed700703d4b1c5ab048b6ee5030a4fb8c704da2a2d3c04,
                  0xec01a401])
                (.branch 79
                (.leaf [
                  0xa4018801342237038b6ee503df0d07de04d4c548ab04da2d3c2a04,
                  0xf001ec01])
                (.branch 7
                (.leaf [
                  0xb801d4ab028b6488032da46e0322344903c3b1c5da045e50c73b04,
                  0xec01e501])
                (.branch 171
                (.leaf [
                  0xed70022d0a02c3468b03dae5df035e50c764042a1c2203b8a43b6e04])
                (.branch 94
                (.leaf [
                  0xa4010a01ecc302886e023422460348d4c503ed1c768b04da2d3c2a04,
                  0xdf01])
                (.branch 195
                (.leaf [
                  0xa42d0288de0248d402f00ae5032234490376ed1c0d04503b6ec704,
                  0xdf01])
                (.branch 199
                (.leaf [
                  0x3401dfd402617002ec2d3c038b1c8eed044937464c042adab14804])
                (.branch 223
                (.leaf [
                  0xec01a4018b013401493b02611c4c030a3c2d03f0b1482a0450886403])
                (.branch 28
                (.leaf [
                  0xec01f07002a4e502886450034634374904dad4c5b1043c2d6e3b04])
                (.branch 59
                (.leaf [
                  0xec018b8802f00a0237342203614cde03dab1482a04ed76e50d04])
                (.leaf [
                  0xe50d0a038b76886e0448c52ada048e70f0ed042246374904,
                  0xd4b102b8a402643402de4c6103ec503c2d04])
                )
                )
                )
                )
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

private theorem ok_Table2Half_c120 :
    checkPm1HalfCert 244
      0x13420c43002a9010208100000492000414012480193481892250492002490 10
      t_Table2Half_c120 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_120`. -/
theorem Table2Half_244_chunk_120 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x13420c43002a9010208100000492000414012480193481892250492002490 10 c = true :=
  ⟨t_Table2Half_c120, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c120⟩

end ForbiddenDifferences
