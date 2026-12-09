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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 48)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c212 : NatCert :=
  (.branch 203
    (.leaf [
      0x4265025b468b038461764f043c2a221f044c0d7ede040437ea2804,
      0x8801f0dc02e33bf803])
    (.branch 218
      (.leaf [
        0x6c614f03220d1f03655cce42048b5b4c4604f20c7ede0404ea372804,
        0xf0013b018876c903])
      (.branch 12
        (.branch 40
          (.leaf [
            0xf701dc01610148013b01b66802f818c55c04])
          (.branch 92
            (.leaf [
              0x4f01e58b680322461f038137ea4c04])
            (.leaf [
              0x68b6026122025b4ce58b043bf818c50454464f1f04df7637ea04,
              0xdc0181014801f78802])))
        (.branch 92
          (.leaf [
            0x4fc34603def01f03376c8103ec2d963c040d7e844c042204ea2804,
            0xb901f2c9028be56803])
          (.branch 129
            (.leaf [
              0x8b5b023b2d0248bca7036188de0354c346033e2a1bec04dce5ce6504,
              0xf701df6802c95702])
            (.branch 87
              (.leaf [
                0x2d3b0284615b038bdc68e504ec3c1bc304763728ea042ac5a73e04,
                0xf801bc0188f70246df02])
              (.branch 132
                (.branch 101
                (.leaf [
                  0x8b016c013b011f01f0ea180346df372804])
                (.leaf [
                  0x463e026cf2ec038be568dc04aa2d183b044842f01f043c3728ea04,
                  0xf78802dfd402])
                )
                (.branch 40
                (.leaf [
                  0xdc68a703e33b3e03180dde03b9aa48f804b665d4c5041bf2ecce04,
                  0xf701c901bc01619602])
                (.branch 60
                (.leaf [
                  0xf7e3f203aaa748f8048bdce5034f46760354b6d4c5045b4cde7e04,
                  0xf001886102df0d02])
                (.branch 197
                (.leaf [
                  0xb92d1b038b76e5680446375b4c041f8896030d2204ea04f0dec97e04,
                  0xf201aa01614f02])
                (.branch 234
                (.leaf [
                  0xf7d4650354461f033e3be3035b61de7e042a1ba7b604b9aace4804,
                  0xbc0196016c016801])
                (.branch 27
                (.leaf [
                  0x3bd4029648aa034f6176035b4c8be5045422374604dedcf01f04,
                  0xbc01f7880268df02])
                (.branch 222
                (.leaf [
                  0x7668e5033b4f46033ea72a03f7d465b6049622370404b9ceaa4804,
                  0xc301bc012d01])
                (.branch 72
                (.leaf [
                  0x22df024ff7022dc9ec038bdc68030d5be503613e88760454c34c3704,
                  0xb601f23b02])
                (.branch 242
                (.leaf [
                  0x1f8802c3614f03b9aa2d9604df0de57604463e5b4c04dc37220404,
                  0x8b01b61802])
                (.branch 220
                (.leaf [
                  0xf75b0288766103420d023bf8e303182ab603c996ec2d04c3464c7e04,
                  0xbc016c015401])
                (.branch 45
                (.leaf [
                  0x688b02614fc303b6a73e03cee3d4f704df374676040d4c5be504,
                  0xbc018801f8f002])
                (.branch 182
                (.leaf [
                  0xe3ce02615b02aa3bf8038876c9031f0de5034fc34c46043704229604,
                  0xf0018b01])
                (.branch 229
                (.leaf [
                  0xd442c903aa18f83b046c617e03ec2aa73e0404229603544f46c304,
                  0x8801])
                (.branch 70
                (.leaf [
                  0x6801bcaa2a038861960342650204180d03f7d4e3f804a7b9ecce04,
                  0xf0016c01])
                (.branch 150
                (.leaf [
                  0x1801f765026ce302df7668033b4f02a72a3e035442d4035b7e0d03,
                  0xc301bc01])
                (.branch 126
                (.leaf [
                  0x8b68022a1802425402f7886503f8e33b3e04df37220404b9bcceec04,
                  0x4f01])
                (.branch 206
                (.leaf [
                  0x8b68023788024f3b022af0180322541f035b4c613e040ddf047604,
                  0xf801])
                (.branch 55
                (.leaf [
                  0xec0161018b68024f1f02aabcb9a704d4f765030d182a033ee33bf804,
                  0xf001])
                (.leaf [
                  0xf0421f5404df0d7604042aa7bcec04aa183bf8045b4c613e04,
                  0xb901e3d4c9038b68024fc302226c028865f703])
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c212 :
    checkPm1HalfCert 250
      0x1851428d4104a28124004800040091240401122189091445880250489003010 11
      t_Table2Half_c212 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_212`. -/
theorem Table2Half_250_chunk_212 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1851428d4104a28124004800040091240401122189091445880250489003010 11 c = true :=
  ⟨t_Table2Half_c212, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c212⟩

private def t_Table2Half_c213 : NatCert :=
  (.branch 218
    (.leaf [
      0x70076103b8a9ea4f045ca1b503f634ab6c040ccec942046411161f04,
      0x4301f29802288802])
    (.branch 92
      (.leaf [
        0xf2ecc90c04281f162d04b998f12004a94feac30434ab3c6c04,
        0x8901430107f602b8a49503])
      (.branch 108
        (.leaf [
          0x72a02f1b9e2034dd4420370c9b5c3041188f71f0420bca7aa04,
          0x54013e011801b8a9ea03])
        (.branch 152
          (.leaf [
            0xd4c5a4038864614304282a0703ec3cc9ab04a94feac30434f6161f04,
            0xb801700148012d01])
          (.branch 197
            (.leaf [
              0x614388032d28ea03b9aa895704f67007b5043c1b0cc9046411161f04,
              0xf2013401b8a94f03])
            (.branch 12
              (.leaf [
                0x436102b5a1b6034f28ea03164834f60495a4b8f704f164881f04,
                0x5401aba902e27002f81802])
              (.branch 27
                (.branch 31
                (.leaf [
                  0xbc016101eae202d4a49503b589aa03])
                (.leaf [
                  0x54280234644303f7a4d49504eab8a94f04574889aa04f1e2118804,
                  0xbc01b501ab01706102])
                )
                (.branch 31
                (.leaf [
                  0x4d1802bccee303eab5c9c3043eeccbb604898fd4f20495b9aaa704,
                  0xf801e201a4a102610702])
                (.branch 170
                (.leaf [
                  0x4f28027007f6034db63e0316c3646104f2e3f7f1043cea42c904,
                  0xec018801d48f02344302])
                (.branch 182
                (.leaf [
                  0xf2f802ce48e389043c2deac9044334f120046170071604a94f64c304,
                  0xf601882802])
                (.branch 206
                (.leaf [
                  0x544f022d18ea03704d613e0495a4a9b80434f6436404282a071604,
                  0xf8018801b5a102])
                (.branch 242
                (.leaf [
                  0x2d1802b5700703c34fa9b8048864436104ab34f63c042811e21604,
                  0x95013e0148b902])
                (.branch 72
                (.leaf [
                  0x542802b8a4958f043e618803ecc93c2d04f711f12004a94feac304,
                  0xe2016401b57002])
                (.branch 195
                (.leaf [
                  0xbca74d0357423403883ef103a42da18f0495f7e3d40411b9208904,
                  0xab011801e20702])
                (.branch 226
                (.leaf [
                  0xabec02544f570361644303b8a9a495042d3cc942044d2a3ea704,
                  0xbc01b501f81802])
                (.branch 62
                (.leaf [
                  0xea180207f60264341103d4c9ab034f545703a9b8a4950416282d4204,
                  0xf701bcb902])
                (.branch 66
                (.leaf [
                  0x88b8a903f67007b5042abca703614f640318f8208904f1ec11f704,
                  0xe301cb018f01])
                (.branch 236
                (.leaf [
                  0x57d40288b8024d180228544f03a9a4958f0434f64364046170071604,
                  0xf801b501])
                (.branch 247
                (.leaf [
                  0x6101eac9ab034dbca7032816070334436403548957032a182d3c04,
                  0xb901b5018f01])
                (.branch 22
                (.leaf [
                  0xcb540243b5023cbc024fb8ea03abe3d403b92089a704a98fa49504,
                  0xf801a1014d01])
                (.branch 137
                (.leaf [
                  0xa1014f4d02cbc92d03b8a995a40461077003f13443640428eaab3c04,
                  0xf601])
                (.branch 60
                (.leaf [
                  0xb50120f80288b802cb5457d40470614d4f04a9a4a1a704f111436404,
                  0xe301])
                (.branch 167
                (.leaf [
                  0xe3d402b84f022d2802617007036443341104188f5703ea88abc904,
                  0xf601])
                (.branch 100
                (.leaf [
                  0x70015401b8a102abe3022db902072a2803cb57d4c904188fa49504,
                  0xf801bc01])
                (.branch 212
                (.leaf [
                  0xbcb902886102182a024fa9b803f6b570070443341120042dea2803])
                (.branch 185
                (.leaf [
                  0xe3016101a18f02ea88a903f63443034d2a180354284f03c97007b504])
                (.leaf [
                  0xcb57c903a9b8a10370614d4f0411f1344304ab88ea2804a4958f1804,
                  0xb501f8e302542d02bc2002f6072a03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c213 :
    checkPm1HalfCert 250
      0x1c6140c04104a2813600e9201208300000110121090a10c5010250189421080 11
      t_Table2Half_c213 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_213`. -/
theorem Table2Half_250_chunk_213 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1c6140c04104a2813600e9201208300000110121090a10c5010250189421080 11 c = true :=
  ⟨t_Table2Half_c213, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c213⟩

private def t_Table2Half_c214 : NatCert :=
  (.branch 27
    (.branch 240
      (.leaf [0xb501c5bc02341102614c02d43b8903])
      (.leaf [
        0xb58e700348bcc503e5d6280a049d3411e2043bd489035796434c04,
        0xf101810161015401]))
    (.branch 137
      (.leaf [
        0x614d02f634964304c5b65ccb046e2d3c420470074c160428f00a1904,
        0xf101c901e5d602])
      (.branch 12
        (.branch 92
          (.leaf [
            0xe501430181da0216f634f104d628194c04])
          (.leaf [
            0x706102b68102439d8e3b044818dac504b519284c04e234f61604,
            0xf8015401e5d602f17a02]))
        (.branch 92
          (.leaf [
            0x849802f643f003074c2819040a817e6c04dab920f104c92d3c9604,
            0xf2ec02e5d602341602])
          (.branch 152
            (.leaf [
              0xd4c5026e703b03f648344304d6280af004da2a2d3c04194c160704,
              0xe5018e016101ecc902])
            (.branch 218
              (.leaf [
                0xd6f0026ece4203c9b57003280a6c7e04118e9d4304194c071604,
                0x6101f23b02f63402])
              (.branch 240
                (.leaf [
                  0x84b60216614c03b97a2011042dcbec6c046e3b4d3e04bccee3c504,
                  0xd401b5013c3402])
                (.branch 108
                (.leaf [
                  0xf1e21103c99684034d42d403e5d6bcb9048eb50770049d203e4c04,
                  0x54013b012a1802])
                (.branch 66
                (.leaf [
                  0x968e02f8183b03e5d6cbbc04e2f111e3047e7007f604614c203e04,
                  0xec01b5019d01842a02])
                (.branch 76
                (.leaf [
                  0xec2a02f8d43b03bccee3f204e2b6b911046e182d3c047acb48c504,
                  0xf6010a018e3402])
                (.branch 203
                (.leaf [
                  0x2a4d02f8e38403f1206e033c0a1928049d348e43047e7007f604,
                  0xb5013b01611602])
                (.branch 241
                (.leaf [
                  0xb68102e5d6b5039d3b02c95796033c2d2803484d2a18048470077e04,
                  0xf80161015401])
                (.branch 60
                (.leaf [
                  0xd6b5e503168e02b6545703847e61700443209d1104e348c5d404,
                  0xf801e2017a014df202])
                (.branch 72
                (.leaf [
                  0x9d8e028454026120022decc903e211b6036e3b3e7004d6190a2804,
                  0xe5b502f28102])
                (.branch 32
                (.leaf [
                  0xad6e503f62a84038e4d3b035754d4b6042d191696047e7007c904,
                  0xb501e38102])
                (.branch 132
                (.leaf [
                  0xec2d023eb502d457f27a04d6190a28049d34161104186e4d3b04,
                  0x8e01e5e202])
                (.branch 22
                (.leaf [
                  0xf86e0243b502540a027e81f2034db63e03e5cebcb9043be3d4c504,
                  0xd601ec7a02])
                (.branch 59
                (.leaf [
                  0x5401e5b502ec2abc03f6347e03cec9579604e211b9b60419070a2804,
                  0x81016101])
                (.branch 182
                (.leaf [
                  0x9d0161012d280270f602f2e37a03e5ce6e03190a07c9048e34439604,
                  0xf801d601])
                (.branch 201
                (.leaf [
                  0x810161015401f6e23403d6e528033ef8c5037a11b903184d2a6e04,
                  0xbc018e01])
                (.branch 226
                (.leaf [
                  0x5401d6b5027e81028e7a02613e022d191803574396034dbc2af204,
                  0xf801ec01])
                (.branch 150
                (.leaf [
                  0x3e0154f202119d027e077003e5d6b52804c5d47ae304186e4d2a04,
                  0xbc01])
                (.leaf [
                  0xd62819b50457e3f2d4046170077e042d2a186e04b9ec7a1104,
                  0xf60181f802e5cebc03540a028e9d4334044d3ec503])
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c214 :
    checkPm1HalfCert 250
      0x147102c04504a201260000021404212440150021090310c581025010b421480 11
      t_Table2Half_c214 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_214`. -/
theorem Table2Half_250_chunk_214 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x147102c04504a201260000021404212440150021090310c581025010b421480 11 c = true :=
  ⟨t_Table2Half_c214, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c214⟩

private def t_Table2Half_c215 : NatCert :=
  (.branch 13
    (.leaf [
      0x504f02a4959603c93746c304982089f20449d61928042d3cdab904,
      0xec01b8018b6802b1f002])
    (.branch 40
      (.leaf [
        0x689802b8a4c703c04334f604890cecf204dec91cca049596dab904,
        0xf101b1015001ed8402])
      (.branch 150
        (.leaf [
          0xde07ed03f1204903ca68c703c3b1319a04896c7ef2041cd6b84f04,
          0xc0015001f44602eae502])
        (.branch 201
          (.leaf [
            0xd504d60389982003f6b1346c04689af48b04b84f311f049581dab904,
            0xf10150012201e5a402])
          (.branch 31
            (.leaf [
              0xc0ecf20307374c039550b9da04ca688b9a046c0c988904ea04c3d504,
              0xf401a4014901ed8402])
            (.branch 108
              (.leaf [
                0x1cca02f0eae5c704840704ed045020dab904c39a31b804d6f44c8b04,
                0xf101c00168014601])
              (.branch 76
                (.leaf [
                  0xa4dab903f00a3103986889f20404d5b10395c7b8ca04500c2d3c04,
                  0xf601eced02223402])
                (.branch 213
                (.leaf [
                  0xa481950346343103ab19f003f468e59a04208998b9040c0a077e04,
                  0xf1015001ed1c02])
                (.branch 4
                (.leaf [
                  0x50c795031c31b803f289987e04e59a68f404abc0def004ec20dab904,
                  0xf101a40146f602])
                (.branch 240
                (.leaf [
                  0xa42d024f1cf4031646c303ca689889044934372204503cb9da04,
                  0x95018b018401ec2002])
                (.branch 185
                (.leaf [
                  0x7ef202c08b02191649f6044f9a31c304344637220407edde1c04,
                  0xf401ca4302ea0a02])
                (.branch 34
                (.branch 126
                (.leaf [
                  0xb8a402f11602abec02504fd60368e5da03])
                (.leaf [
                  0xe5a402b1ab02986802ed07f616045095da030a4fb8d60489f2ec0c04,
                  0xf101de01c301])
                )
                (.branch 73
                (.leaf [
                  0xb131c303ed078403988968f2045095da03de1cca8b042d3cec0c04,
                  0xf401ea01a4c702])
                (.branch 195
                (.leaf [
                  0x68f402ab3402eddeca03a4819503071c1903208998f2040ae5c7d604,
                  0xf101502d02])
                (.branch 222
                (.leaf [
                  0xb895a4032089980346f63403ea0a4f8104f1f41937042d503cda04,
                  0xb101e56802])
                (.branch 25
                (.leaf [
                  0x847e025020ec03edb8ca9a044634433104a49581da040c9889f204,
                  0x6801c0b102])
                (.branch 60
                (.leaf [
                  0xd6c7a403467e02f1ca43039ae5f48b04892098f2044fb81ced04,
                  0xc001840116b102])
                (.branch 79
                (.leaf [
                  0xe58b02abec021607f60395daa4037e0c2d03ca98688904373420f104,
                  0xf2014301])
                (.branch 126
                (.leaf [
                  0x9a01c0ab0243ca31035020daec0416f13703a4d6c7b8048b68f4e504,
                  0xea01])
                (.branch 218
                (.leaf [
                  0x701433402f2980c03d6c7ea034616f63704ca9a8bed040ab81c3104,
                  0xab01])
                (.branch 55
                (.leaf [
                  0x4301b80a02ec502d03b1f2c003a495d6c7048498890c048bed1cca04,
                  0x6801])
                (.branch 202
                (.leaf [
                  0x8401a42d0234ab0207461603e5d6ea0a04c0b1f281045020ec0c04,
                  0xf401])
                (.branch 242
                (.leaf [
                  0x2d01e58b02ab8402b8c70243340250959a030716f646040ad61c3104])
                (.leaf [
                  0x2dea02898498810468e59a8b0450200cec04461634f6041c0ab8d604,
                  0xf4f102ed0702c0b1ab03c7a49503314302])
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c215 :
    checkPm1HalfCert 250
      0x573420446006890302081005600a1240001100000192481092210592403490 11
      t_Table2Half_c215 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_215`. -/
theorem Table2Half_250_chunk_215 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x573420446006890302081005600a1240001100000192481092210592403490 11 c = true :=
  ⟨t_Table2Half_c215, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c215⟩

private def t_Table2Half_c216 : NatCert :=
  (.branch 27
    (.leaf [
      0x579602689d890370615bca04c5ab48b10454463722048e11433404,
      0x9a018101f1e202])
    (.branch 108
      (.branch 218
        (.leaf [
          0xca0142019d9a024607c9038e70115b04])
        (.branch 112
          (.leaf [
            0xc001960146019a9d024254022a1802f1a72003])
          (.branch 62
            (.leaf [
              0x96019a6802c01802e2110242c902078e025484c303])
            (.branch 142
              (.leaf [
                0xca9a02e24602842a0220180242c9026854a703])
              (.branch 201
                (.leaf [
                  0x9a015468024d2a1803e2115b03f120a703])
                (.leaf [
                  0x68014201c018025b9a02c3465403072a84039d2011e2044dcaa703,
                  0xf1019601]))))))
      (.branch 218
        (.leaf [
          0x6e42027061ca2204f2980c7e049d8e114304371607c9045b34f60d04,
          0xab019a014601])
        (.branch 152
          (.leaf [
            0x8e705b032decc9032ac548b1043c223734046143c0c3040d07f61604,
            0xab016e014601])
          (.branch 12
            (.leaf [
              0x9d7a8e03b65468039a5b3703436122ca04c04818c504461634f604,
              0xf101ab01f8810270e202])
            (.branch 22
              (.leaf [
                0xece3ab033c6e6803c04322038ff8818404207af289043ea7b6c504,
                0x9a017e0154014dca02])
              (.branch 197
                (.leaf [
                  0x9a6e6803465b028e11899d04963cf637040d7e0770045722433404,
                  0xf20161012dc902])
                (.branch 137
                (.leaf [
                  0x96ab02c39ab103422dc9035b4d617004c043220d043c3734f604,
                  0xb601f16e02460702])
                (.branch 246
                (.leaf [
                  0x9a680281e302b6a73e03542d2203207a11ec044d42f2036e57188f04,
                  0xc9018e016101])
                (.branch 52
                (.leaf [
                  0x5468027aece303ca3eb6032d6e188f044d2aa7f2046170c38404,
                  0x9a01f88102c90702])
                (.branch 132
                (.leaf [
                  0x4237024d3eca03e2114603c0b18e9d04ec20f27a043c2d186e04,
                  0xf1019a6802574802])
                (.branch 62
                (.leaf [
                  0x2dc9027a118e030d7e070381229637044818b1c00454f2425704,
                  0xe201c301ab01689a02])
                (.branch 201
                (.leaf [
                  0xb19a5b03b6a7546804810d2203f17a8e1104e2206e8f04484d2a1804,
                  0xf8016101])
                (.branch 177
                (.leaf [
                  0x4d010dca02374607035468a7032d3c8f6e0496614322047a11f12004,
                  0xf801ec01e201])
                (.branch 34
                (.leaf [
                  0xabec026e4202078e02b6a77e03f1e3e21104184d48039d688f7a04,
                  0xf2015b01c3f802])
                (.branch 143
                (.leaf [
                  0x11017ea7022a070d03c354374604e3c0abec044d5b70610442434803,
                  0xca019601])
                (.branch 72
                (.leaf [
                  0xc361022dec02ca0d9a0381373c03b6546803e26ef120048e115b7004,
                  0xf2019d01])
                (.branch 242
                (.leaf [
                  0x9d01ca0d9a036e2d18034607e203c3614303ab96373c048e11705b04,
                  0xb601])
                (.branch 13
                (.leaf [
                  0xf8e302e26e02614d024637c303ec2d3c9604b6a76854049d7a201104,
                  0x8e01])
                (.branch 110
                (.leaf [
                  0x7a01968102caa7b6035b463703e3c0abec04077e6103119d438e04,
                  0xc301])
                (.branch 182
                (.leaf [
                  0x9a01962d0246c302f1e37a0320f8025b706103073c37039dc0438e04])
                (.branch 195
                (.leaf [
                  0x68015b010701811802579602f1e2e3034da7ca032d42029d20117a04,
                  0xab01])
                (.branch 17
                (.leaf [
                  0x7e0702542d02ca9a6803c01857032a4da70396ab61038142373c04])
                (.branch 55
                (.leaf [
                  0xf801ca6802ec2d02e2e30218577a037e6170034d2aa7039d8e43c004])
                (.leaf [
                  0x544257039d9a6803f881c0e3045b4d708e04182a2d3c0420614303,
                  0xe201caa702ab96027e4607037af1ec03])
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c216 :
    checkPm1HalfCert 250
      0x146100c04000629004208802540c212440151020890214c5090240509423080 11
      t_Table2Half_c216 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_216`. -/
theorem Table2Half_250_chunk_216 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x146100c04000629004208802540c212440151020890214c5090240509423080 11 c = true :=
  ⟨t_Table2Half_c216, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c216⟩

private def t_Table2Half_c217 : NatCert :=
  (.branch 112
    (.branch 218
      (.leaf [
        0x460142011c010401eac7b8039d9a888b04])
      (.branch 170
        (.leaf [
          0xf101e501c00146011c0104ea0242d4029a9d888b04])
        (.leaf [
          0xb8c0025446022a1c021804ea03f120a7bc0450c7dcb9049a9d888b04,
          0x9601f4e502d44202])))
    (.branch 223
      (.leaf [
        0x5b1c1103c32a84035442f01f04733e3b5004c0b5c94c04f7269d8804,
        0xb901180165c7028b9602])
      (.branch 220
        (.branch 76
          (.leaf [
            0xf701ed01bc01a00142013b012a18027631028811852604])
          (.branch 118
            (.leaf [
              0x96013b01f4bc02c3a002425402182a02f75b112604])
            (.branch 133
              (.leaf [
                0xc00196015b01544202bc2a0207ed02201802c331a003])
              (.branch 91
                (.leaf [
                  0xc001bc0142013b01072a025431c3032018029688c903])
                (.leaf [
                  0xc088029684023b9a022a184d03544631c3042011f726041ced07c904,
                  0xa0014201f4bc02])))))
        (.branch 118
          (.branch 241
            (.leaf [
              0xb80196015442025b26022ac302503b18aa04])
            (.branch 170
              (.leaf [
                0xca01c34c02f7d42603f0421f03a08e5b03])
              (.leaf [
                0xf45b4c03bca72a03d4425403183b2603f7111f8e04e250b9da04,
                0xca01c3a002f0960265b802])))
          (.branch 76
            (.branch 184
              (.leaf [
                0x68011801d44202a08e0403e2115003bca72ada04])
              (.branch 199
                (.leaf [
                  0xe201a701310142d4028e04ed03182ada0385112603])
                (.branch 247
                (.leaf [
                  0xf001caed02b94202a068022abca703503b18aa04])
                (.leaf [
                  0xa0040231f0023bd42603da2a18038568ca031f11888e04b9e2aa5004,
                  0xed01bca702654202])
                )))
            (.branch 142
              (.leaf [
                0x185002b8c7ea03842aa7bc0454314603e5689a7304b920aada04,
                0x2601f4e202ca3e02c942d403])
              (.branch 184
                (.leaf [
                  0xd44254030784c9035b3e4d03502011e204048b9da0042abca7da04,
                  0xf10196011801e568f403])
                (.branch 218
                (.leaf [
                  0x46311f039d04a00342eaf00385261188045bca8b9a041c07b5c904,
                  0xed01c76502733b02])
                (.branch 226
                (.leaf [
                  0x421f023b261803c9b5a0c7043ea72a4d04543184c3048b6885ca04,
                  0xc001bc019a01960402])
                (.branch 201
                (.leaf [
                  0x5468023126f7033e4d2aa7043b1850aa048b5be59a041f11f12004,
                  0xf40165010401b9bc02])
                (.branch 139
                (.leaf [
                  0x183b02bcb9840326f765d404f01fc7033ea74d2a04aa50112004,
                  0xf1017301544202b50702])
                (.branch 154
                (.leaf [
                  0xd4425403ea0418038496b9031c07b5034d2abca70420f7111f04,
                  0xf101c001c7aa02463e02])
                (.branch 181
                (.leaf [
                  0x473029684b903503b184d043154f0039d268865041ff7112004,
                  0xf101680142d4022abc02])
                (.branch 247
                (.leaf [
                  0xa0460703aa96b90373503b3e04c384540318eaf0034dbca72a04,
                  0xed01c001420168ca02])
                (.branch 240
                (.leaf [
                  0xca1c02463b0265680284c3040320bcb9a704505b4d3e042688118504,
                  0xd401a001f4aa02])
                (.branch 32
                (.leaf [
                  0xca5b1c03eac78803544631c3043bd44d03e568f48504ed07048404,
                  0xc001960142012a01])
                (.branch 62
                (.leaf [
                  0xf4e5680318ea0211852603ed07840404c7bcaab9041f1c315404,
                  0x9601d44202c3c002])
                (.branch 133
                (.branch 160
                (.leaf [
                  0xed01b99602d4650218c0021f5442032abca7aa04])
                (.branch 170
                (.leaf [
                  0xf1015b01c09d0207ed0242d402311f02c3ea0403])
                (.leaf [
                  0x9601ed5b029dc0022a0702d4426503f1a7bcb90431541f0318ea0403,
                  0xc701c301])
                )
                )
                (.branch 160
                (.leaf [
                  0x96738803d4426503bca72a8404183b26031f1c5403b91150aa04,
                  0xf401c001edca02])
                (.branch 170
                (.leaf [
                  0x46c30242d4029d6802ea7388035b4d26031c311f038407ed0404,
                  0xe501c001f1ca02])
                (.branch 31
                (.leaf [
                  0x7019dc002edca5b03bcb9a7840473656803d43b264d0418ea0403,
                  0xf401c3015001])
                (.branch 132
                (.leaf [
                  0xc09d0246f40242d4021c1102cac76803184d3b26047350886504,
                  0xf101eae502])
                (.branch 38
                (.leaf [
                  0x96012a01504202cac76803c346540307ed1c0373ea0403f1bca7b904,
                  0xf401c001])
                (.branch 80
                (.leaf [
                  0xd40196012a1c029dc002f4e5680307ed0403f1bca7ca04c346315404,
                  0xea01])
                (.branch 202
                (.leaf [
                  0xea01b99602c0c3023b9d0265e5020746022a180254d4420311887303,
                  0xf401])
                (.branch 229
                (.leaf [
                  0x960142011c01f1a7020704023bd4029d1188032a184d03c346315404,
                  0xc001])
                (.branch 84
                (.leaf [
                  0xc0019601f4f1023b9d025b1102070402c7bcb9032a4d180373658803,
                  0xea01])
                (.branch 136
                (.leaf [
                  0xd401f46802b94202183b02070402ed5b1c03c3314603bca72a4d04])
                (.branch 4
                (.leaf [
                  0xc0013b01f4f102c7b9680331460242d465031c5b1103bca72a4d04])
                (.branch 77
                (.leaf [
                  0xf4019601eac702c09d024631c303ed071c0373656803f1b91103])
                (.branch 185
                (.leaf [
                  0xf401ea01d4019dc002ed5b02736502c3314603183b022a071c03])
                (.leaf [
                  0xed0702c7ea0242d402c3314603183b02bca72a0373686503115b1c03,
                  0x9601f4f102c09d02])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c217 :
    checkPm1HalfCert 250
      0x93242494100689132004812440493000490120081130444802044191020090 11
      t_Table2Half_c217 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_217`. -/
theorem Table2Half_250_chunk_217 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x93242494100689132004812440493000490120081130444802044191020090 11 c = true :=
  ⟨t_Table2Half_c217, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c217⟩

private def t_Table2Half_c218 : NatCert :=
  (.branch 201
    (.leaf [
      0x8b2822033b6e021f118e03f60d345b0431b8269a04045e4f6404,
      0xa1016101659802])
    (.branch 40
      (.leaf [
        0xf66402611cdeed04c73b6eb8048e349d430498ce0c65040dca708504,
        0xf2a102])
      (.branch 13
        (.leaf [
          0x6ea1026173029826ce65049d8e8ba004b8494f3b046419118804,
          0xf2f002463702])
        (.branch 100
          (.leaf [
            0xa16e0226f202ab4c374904ed1ccab80498ce0c4204a08e077004,
            0x2201de9d02])
          (.branch 112
            (.leaf [
              0x46011c0104344303ce0cf29804eac70ab8048b9d88de041937ab4204,
              0xa1019a01])
            (.branch 222
              (.leaf [
                0x8e6502f646a00311ce2698043bb8736e0419ea044f042237344904,
                0xa10176010a01])
              (.branch 25
                (.leaf [
                  0x8eed026e8502433161760498ce0c650446345b7e043bb89a2604,
                  0xf2019d01caa102])
                (.branch 118
                (.leaf [
                  0xa0a102348e02b80af01f04ce65f242044c5e5b4904980c112604,
                  0x3b01ca2202])
                (.branch 142
                (.leaf [
                  0x6ea102ea0ac7034637220398ce0c4204614c737e04269a31b804,
                  0xf201f6ca02])
                (.branch 184
                (.leaf [
                  0x1101f6ab028b220242980cce04614c5b7e04049d433404a007371604,
                  0xf201])
                (.branch 67
                (.leaf [
                  0x855e02f2a1987e049a8bed5b040ac74fea04ce0c656e04071637a004,
                  0xab01])
                (.branch 154
                (.leaf [
                  0x6101f2a10211ce02045e021cb502ab42ea030c0a7e07044616341f04,
                  0xf601c701])
                (.branch 22
                (.leaf [
                  0x6ece027ea198038b3122ca045e4f3bc704650cf226040af0ea7304,
                  0xb501ab01])
                (.branch 79
                (.leaf [
                  0xf0ab02ca2202b507028b6e8803f27ea1980437345bf604ce650c4204,
                  0x1101])
                (.branch 91
                (.leaf [
                  0xf0c7020407029d9802853b6e03311f220388abea7304650cf24204,
                  0xce01a101])
                (.branch 115
                (.leaf [
                  0xc7019d014901421f020746370326f2ce0c04ca8b1c3104a0b5a19804,
                  0xed01])
                (.branch 55
                (.leaf [
                  0x6501f27ea103119d023b6e02f01f0ac70461caed1c04ce260c9804,
                  0xb5018b01])
                (.branch 126
                (.leaf [
                  0xab015e3b0231ca026e65ce420422eac7039d048ba0048811268504,
                  0xb501])
                (.branch 133
                (.leaf [
                  0xce01a101c7ea029d6502494cab030704a0030c98f24204311f0af004,
                  0xed01])
                (.branch 157
                (.leaf [
                  0xf201c7ea026107ed03494622036ece420c04a1cab503311c1f0a04])
                (.branch 234
                (.leaf [
                  0xa101f607023b4902611cca03ce656e03311f344604980c261104])
                (.leaf [
                  0x61311cca048811264904f607b5a004ce65420c042246341f04,
                  0x6e01ab4c02f298a1035e3b02ed048b030ac7f003])
                )
                )
                )
                )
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

private theorem ok_Table2Half_c218 :
    checkPm1HalfCert 250
      0x452400400046800120080325004920404940324800924c0892014492423490 11
      t_Table2Half_c218 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_218`. -/
theorem Table2Half_250_chunk_218 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x452400400046800120080325004920404940324800924c0892014492423490 11 c = true :=
  ⟨t_Table2Half_c218, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c218⟩

private def t_Table2Half_c219 : NatCert :=
  (.branch 32
    (.leaf [
      0x31b80268dc8b034d2a480381a495b6045be5f49a04b1045e4f04,
      0xa10154018e3b02f6d50d03])
    (.branch 220
      (.leaf [
        0x5431024d3b6e03815e0d03bc2a48b104115b2628048f95f81804,
        0xf49a02d56102b6f7a103])
      (.branch 110
        (.leaf [
          0xc5b6b103aaa7480364f65b03897a98110481044f5e040d34311f04,
          0x8e01610126f70228d52203])
        (.branch 152
          (.leaf [
            0xf422df03b1482af604b8a43b03e5288b5b0404d54f5e040d34311f04,
            0xc5018e016101506402])
          (.branch 197
            (.leaf [
              0x8b68f49a04b9aa89110428d50422041f31644f0426e55e5b04,
              0xb8018e0161015001f60d3403])
            (.branch 137
              (.branch 79
                (.leaf [
                  0xf101e50195012201b6a1a4035bf6340d04])
                (.leaf [
                  0x4d500204b1d503319a282204b6a4b8f704f11f3464040de55e5b04,
                  0xf601a101610195f402]))
              (.branch 247
                (.leaf [
                  0x613e02546802340d02503b6403b9bca7aa048b28229a044d2a481804,
                  0xdf01d5b1028f8102])
                (.branch 170
                (.leaf [
                  0x9a8f6803614d3e03b1348e0328d52204041f314f640426e55e5b04,
                  0xb6018b01f6f10d03])
                (.branch 154
                (.branch 72
                (.leaf [
                  0x8e015401a481023ef102615e02e211b603])
                (.branch 182
                (.leaf [
                  0x7a016101f8f602045ed503f1341f8e04])
                (.branch 241
                (.leaf [
                  0xf8015401a4a1024d2a02d55e610304811803])
                (.leaf [
                  0xe2f602a4a102615ed5037ab902048118038e1f3411044d3e2aa704,
                  0xf801bc015401])
                )
                )
                )
                (.branch 182
                (.leaf [
                  0x2631023b7a8e0350f848038be5285b04221f0d3404d5644f5e04,
                  0x61010401f6f4f103])
                (.branch 31
                (.leaf [
                  0xd58b0403a1a4a7035bf4e203657a68033b4d503e042618f89504,
                  0xdf018f016101b9bc02])
                (.branch 91
                (.leaf [
                  0x4f8102687a8f0354312203f1bcb9a70404d51848043bb8a49504,
                  0xf801df016501a12a02])
                (.branch 72
                (.leaf [
                  0x613e025468020d22026411f103263b5e4f0481a4958f04dff4e52804,
                  0xe201b8018e8b02])
                (.branch 79
                (.leaf [
                  0xf8f60222df02a13e8f03180d2a036568e503a4b995a7043411e2f104,
                  0xbc018b017a01])
                (.branch 223
                (.leaf [
                  0x61d5027a6502341102a12a3e03b981b103503b5e640426f88f1804,
                  0xa4018b015401])
                (.branch 143
                (.leaf [
                  0x3b01f48b0211b9020df63403a74dbc2a0454283122045e04d56404,
                  0xb10165016101])
                (.branch 100
                (.leaf [
                  0x8eb102a13e02b82602687a0228e2f4e504180d2a03a4a795b904,
                  0xf801bc01542202])
                (.branch 185
                (.leaf [
                  0xf4a102653e02343102d55e61034d183b26042af60d03048b282204,
                  0x8e015401])
                (.branch 24
                (.leaf [
                  0xb8018e01686502615e0254223103a13ea703288bf4e5041134e2f104,
                  0xf601bc01])
                (.branch 40
                (.leaf [
                  0xbc016101b8a1028eb102a4a79503687a6503f60d34f1044d3e503b04,
                  0xf801])
                (.branch 13
                (.leaf [
                  0x5401bcb102a4a1028b8e02e2501103687a65034d3ea703b826953b04,
                  0xf8016101])
                (.branch 101
                (.leaf [
                  0xf6f402a7a102615e023b4d0234310211f802bc2ab103d58b042204,
                  0x81015401])
                (.branch 59
                (.leaf [
                  0x81016101540168e5f40331b102a1a72a031134f1e204d58b042204,
                  0xf601bc01])
                (.branch 167
                (.leaf [
                  0xb80150018e7a0261d502e5f4e20331228b032611340381b1045e04,
                  0xf601])
                (.branch 34
                (.leaf [
                  0xbc016801e2f6025eb102b89526038e7af11104a4a1e5034d3e5003,
                  0xf801])
                (.branch 94
                (.leaf [
                  0xbc01a4013101f8f6027aa1025495024d3e2a038b68f4031134e2f104])
                (.branch 52
                (.leaf [
                  0xbc01b8017a01540161d502504d02f4e58b68042a3ea103a4819503,
                  0xf801])
                (.branch 149
                (.leaf [
                  0xe5a1026131027a6802f6d5b10311f1e2034d3e2a038b048e03])
                (.branch 161
                (.leaf [
                  0xbc01f6d5026854028ef102614d02318b02f82611038104b103])
                (.leaf [
                  0xf8f6d503b82631032a3e4d038b68f4e5048e7a11f1048104b103,
                  0xbc01a40161015401e25002])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c219 :
    checkPm1HalfCert 250
      0x1d2002490200020134204920520ca02040041324811a1004812054581022010 11
      t_Table2Half_c219 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_219`. -/
theorem Table2Half_250_chunk_219 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d2002490200020134204920520ca02040041324811a1004812054581022010 11 c = true :=
  ⟨t_Table2Half_c219, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c219⟩

end ForbiddenDifferences
