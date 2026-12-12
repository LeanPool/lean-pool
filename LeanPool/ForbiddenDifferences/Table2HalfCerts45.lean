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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 45)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c195 : NatCert :=
  (.branch 73
    (.branch 27
      (.leaf [0xde01afdf0296a402b1bcc50376859003])
      (.leaf [
        0x8fa42d18048576df5c0496b4840c04c33c2a3904dac5b19004,
        0xf8014201afe102cbbcf2031c0dde03]))
    (.branch 177
      (.leaf [
        0xdde1c4c04dfd02237041bf8758404280a3c2d04f711262004,
        0x4701c97602a496022f8f02545d5c03])
      (.branch 180
        (.branch 92
          (.leaf [
            0xe101dac0022f2002a46cf2031c0aa3034cde0d6d04])
          (.branch 192
            (.leaf [
              0x47012f011c0a02a48f6c03df85d003262011f704])
            (.leaf [
              0x5d0a02dac5a4f70476df85d0045748396c042f26208f044c0d6d1c04,
              0xf2014701e1de02a38e1103])))
        (.branch 13
          (.leaf [
            0xc937afc30447f7115c045d282d3c042f26208f0448dac5cb04,
            0xf801d0bc02a3a4025475f2038ee19603])
          (.branch 108
            (.branch 112
              (.leaf [
                0xbc019601c0a9025442022a1c022018da03])
              (.branch 92
                (.leaf [
                  0xe1012f2002dac3c0031ca9a3039684c94c04])
                (.branch 47
                (.leaf [
                  0xd001c001470196e10242c902da8454c3041c76a903])
                (.leaf [
                  0xbcd0022a18da03dfafe18e0484c94cc3044726112004761c85a904,
                  0x9601c0a302f75b02544202])
                )))
            (.branch 192
              (.leaf [
                0x7e5b1c03bc2a84038f26202f04f711705c040a3c2d0c04af16372804,
                0x5401a49602df85d003474202])
              (.branch 132
                (.leaf [
                  0xa3161c8e04a937dfaf045748cb1804280a2d42042026f71104,
                  0xe1012f01d05c02473c02f2a49f9004])
                (.branch 22
                (.branch 129
                (.leaf [
                  0xdfbc02aba902546602f7475c03260c2f2004])
                (.leaf [
                  0x2fdfcb03662254034026f7a9046d900ae10420f20cbc04f8c5da8f04,
                  0xa4015c47027e9f02ab5d3c03])
                )
                (.branch 144
                (.leaf [
                  0x7554576604a3267040042f2a0c1b04dfd0282204f711cb5c04,
                  0xafa902f82002c93cab0347483903])
                (.branch 92
                (.branch 150
                (.leaf [
                  0xf201a90128c302a32f20031cde7e03])
                (.leaf [
                  0x401ca9a304f2a4819f040cc97e0a044c6675de043c37282204,
                  0xab012f2002dad52d03e16dc303])
                )
                (.branch 28
                (.branch 60
                (.leaf [
                  0x5701dfaf702f04f8f2262004d0c5a4cb04])
                (.branch 203
                (.leaf [
                  0xd5014701e1af70038f20f803ab42372804])
                (.leaf [
                  0xdfbcc5032f2670035742f20c04a42d96da04d0af372804f8188f2004,
                  0xab014701d5c30281e102])
                )
                )
                (.branch 40
                (.leaf [
                  0xa3a4a90375579603bcc54839048e708540041bf20ccb0466da188f04,
                  0xc90147012ff702f8e1de03])
                (.branch 203
                (.branch 55
                (.leaf [
                  0xde01472a02a38e7003f8665d8f040a7ee103])
                (.leaf [
                  0x2a4702a38f2003ab66de4c040a3c5d0322a9854004706d5be104,
                  0x4201f8d502af8e027e7602])
                )
                (.branch 222
                (.branch 218
                (.leaf [
                  0x7601a30a02472602af2237038e2f117004])
                (.leaf [
                  0xbc5d48038fa4c503c3af8e700437229681041b2a2d3c041126202f04,
                  0x7601f74702a30a02])
                )
                (.branch 34
                (.branch 12
                (.leaf [
                  0xf801a40176014c01a38eab03475bf7034818dac504])
                (.leaf [
                  0xab8ea303c5a44203c34c7ec904bcda5d48042f5b11f704188f261b04,
                  0x760147010a01f8f202])
                )
                (.branch 143
                (.leaf [
                  0x472a0254420a0385409f7604e1ab96480411f75b7004afc34c3704,
                  0xd501bc01c97e026ddf02])
                (.branch 195
                (.leaf [
                  0x5b47f703df76d085049681a4032d185d0a0457664842042f11262004,
                  0xf2bc02aba302])
                (.branch 150
                (.leaf [
                  0x5dbc02c5425403f75b47a9041b182a390476d0857004112f262004,
                  0xa301dfaf02f27e02])
                (.branch 24
                (.leaf [
                  0x4cab02f20cc97e04afd011034054754204a9857637048e5b6d7004,
                  0xe101a301f74702bcdf02])
                (.branch 55
                (.leaf [
                  0xbc2ac5039f2da4030a7ee103472611700466da5d4804751bf20c04,
                  0x5701f8f702a38e02])
                (.branch 112
                (.leaf [
                  0xf820022dd51b03bc2ac53904a4819ff2040c0a3c42046648da5d04,
                  0xaba902575402])
                (.branch 27
                (.leaf [
                  0x540a02a3118e0357485d03f7a4d0c5049f4c5b6d0476a9854004,
                  0xbc01ab018101afdf02])
                (.branch 93
                (.leaf [
                  0x9ff20247a9022f8eaf03c542a403756d4c038576d0df04262011f704,
                  0xe101c901a301])
                (.branch 66
                (.leaf [
                  0xd5a3a9037e4c9f03bcda20038e6d5be1048576d0df04f726112f04,
                  0xf801af012a01])
                (.branch 225
                (.leaf [
                  0xc5bcd0034c2f02a4da2d038540769f04750cf266042611f72004,
                  0xc9014701d5a302])
                (.branch 242
                (.leaf [
                  0xabc548036d5b4c033c394703a3400a03dfd076a90485112f8e04,
                  0xaf01da2d02])
                (.branch 218
                (.leaf [
                  0x47a902c90c0a039f7e76038e2f11af0426a3408504756d4c5b04,
                  0xd001ab3902])
                (.branch 47
                (.leaf [
                  0xc97e0247a90254576603d06d0a033c819f03abc548390440757603,
                  0xa401f8d502])
                (.branch 64
                (.leaf [
                  0x1101df6d02ab66c903f8d53903475b4c032a0c3c2d04d020bcc504,
                  0xa4017e01])
                (.branch 76
                (.leaf [
                  0xa401dfbc028ea302f8f72611042d0a3c0c042a4839c5048576a9d004,
                  0xd501])
                (.branch 197
                (.leaf [
                  0xc976028eaf0247a902d59f3c2d042611a3850475577e0c040a6d5b03])
                (.leaf [
                  0x66545775042611f75b043948d5f8048576d0a9042d0ac90c04,
                  0xab01afa402bc20df037e819f03a38e6d03472a3c03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c195 :
    checkPm1HalfCert 250
      0x1840002c4210a2910128a188041c03240613040389013851280a54519423400 11
      t_Table2Half_c195 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_195`. -/
theorem Table2Half_250_chunk_195 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1840002c4210a2910128a188041c03240613040389013851280a54519423400 11 c = true :=
  ⟨t_Table2Half_c195, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c195⟩

private def t_Table2Half_c196 : NatCert :=
  (.branch 4
    (.leaf [
      0xabc0f603403baf0354cbdac5041cb585a3048f6c89f204311ff0de04,
      0xf801a401c97e02f1bc2f03])
    (.branch 222
      (.leaf [
        0xbcb1cbc504892fa38e0422b428af0434f62537045d8fda8104,
        0xf101c301a43b0276ea0296190a03])
      (.branch 240
        (.leaf [
          0x5d2502b51c0d7604bcdacbc5048fa32f890437341685047522d58404,
          0x6c01dfd002c3b4023ba402])
        (.branch 13
          (.branch 195
            (.leaf [
              0xf201dc019601d0bc025d19023bd6a403a38f2f8904])
            (.leaf [
              0xf27554033bd6a403c9b4199604252837af045df88f8904c5b1bccb04,
              0xe101d001dadc02a32f8e03]))
          (.branch 177
            (.branch 25
              (.leaf [
                0xf8017601a43b0254ed02dc2f43038f89847504])
              (.leaf [
                0xa43bd603c9963703b5dc2f89045d071c0a04d07628ea048475224304,
                0xf801df01f18f0254ed02]))
            (.branch 67
              (.branch 129
                (.leaf [
                  0xaf01ab01ed5402bc0c0285d60219160703])
                (.branch 144
                (.leaf [
                  0xf801ab01d6ed020ccb028954021607af2804])
                (.branch 159
                (.leaf [
                  0xda01d60a02abc5020c898f033716af0704])
                (.branch 40
                (.leaf [
                  0x8501f8ed02cba40289bc0cf204c5da188f04])
                (.branch 24
                (.leaf [
                  0xbc01ab0185017e0c026dd60254f2ed03af073703])
                (.leaf [
                  0x85016ded02a48f02af0716370454cbdac50419ea0ad6047e0c89f204,
                  0xf801bc01ab01])
                )
                )
                )
                ))
              (.branch 55
                (.leaf [
                  0xf29fa4cb040a5d0c7e04b5a3ed1c04da18f8c00457668f8904,
                  0x7501d63b02c5bc84038ee11f03])
                (.branch 93
                (.leaf [
                  0xa3852fb504d676d0df04969fa4cb04afb4c916041fe18e6d04,
                  0xc3013b012201f1dcc503f2ed7503])
                (.branch 180
                (.leaf [
                  0x8576f625046c8f895704d0c5f1df040a1cd6a304dce16d8e04,
                  0xed012f011f01dac002a43bf203])
                (.branch 34
                (.branch 163
                (.leaf [
                  0xbc017601f83b02cbc3027ec90cf20418dac59004])
                (.leaf [
                  0xcb2fbc03c9b5c3033ba4d603ed07168e048f18dac5047e890cf204,
                  0xf801f101900a02ab76f603])
                )
                (.branch 117
                (.branch 223
                (.leaf [
                  0xc9b502a43b020aa3029f90811804])
                (.branch 10
                (.leaf [
                  0xda01f625029fbc023bc5a403b52f8e8504])
                (.branch 25
                (.leaf [
                  0xdc01bc013b01af2f0281dac5a40485258e03])
                (.leaf [
                  0xa30702bc9f9003f625f1dc04d028afd6048118c5a404852f8eb504,
                  0xe101da013b01c9ea02])
                )
                )
                )
                (.branch 142
                (.leaf [
                  0xa41802ead0d57604c90c57cb0419d6280a04c5da668404819ff26c04,
                  0xf801bc015431027ef602])
                (.branch 10
                (.branch 192
                (.leaf [
                  0x8f01ed16023ba402858402dfbc2f8904])
                (.branch 132
                (.leaf [
                  0xdf01b5013b01571602342f02a49ff2cb04])
                (.branch 102
                (.leaf [
                  0xdf01c3013b01b52f02a49fcb0316f6768504])
                (.leaf [
                  0x578f02d5c39f0334852f033b89f8f204bccbc5da04761625f604,
                  0xdf01ab01a401b5ed02])
                )
                )
                )
                (.branch 118
                (.branch 137
                (.leaf [
                  0xc3af02f13402a4cbc50319e11f9604])
                (.leaf [
                  0xc354cb03af3ba403a3f12f0396341fe104570c66f2048f18dac504,
                  0xf801dc01bc01196c02])
                )
                (.branch 102
                (.leaf [
                  0xaf3ba4037ee1c303a3852fb5046d90819f0416f6191f0428d0dfd604,
                  0xf101ea01cb0140dc02])
                (.branch 159
                (.leaf [
                  0x5716023bd6af03f6ab34e104c90c0784048f892fa30425f1dcdf04,
                  0xda01b5013101d0c502])
                (.branch 132
                (.leaf [
                  0xdfd0af0357c0e103a32fb503f26ccba4041ff1341604ea28d61904,
                  0xdc01901c023b1802])
                (.branch 22
                (.leaf [
                  0x403b02df2f3103b5d6eae104bccbdac5047e0cf289046dc0908104,
                  0xf801ab015401a48f02])
                (.branch 144
                (.leaf [
                  0x548902af403b03cbc90c5704f134dc2f04d6edb5a304280725df04,
                  0xf801d001abf602])
                (.branch 223
                (.leaf [
                  0x541c023bf818037ec9c303401f968104ab34a3c0046c0cf25704,
                  0xd501b501a48f02])
                (.branch 163
                (.leaf [
                  0x96da02afd0023bf202541fe1037e25c32804c518f88104c90c57cb04,
                  0xbc016c01eadc02])
                (.branch 195
                (.leaf [
                  0x7ed02853b02f1bcd0039681a4036c5734032f188f8904d61c1f1904,
                  0xf201dc01ab01])
                (.branch 31
                (.leaf [
                  0x853b02cbbc0c2f04d5ead003af07b5c904daa4c51804896cf8f204,
                  0xed01c0018f01])
                (.branch 108
                (.leaf [
                  0xaf3b02c018da038525025431e103bcf12f03edead0d6041c07c9b504,
                  0xdc019601])
                (.branch 192
                (.leaf [
                  0xf1bc02543102eadc02af3ba4037e07ed1c048f0c892f041928d0d604,
                  0x96018501])
                (.branch 214
                (.leaf [
                  0xda014054022ff102c9077e03c518f881043425ab96040c8f895704,
                  0xf601f201])
                (.branch 150
                (.leaf [
                  0xeadc02853b02311c02d0bcf1c50454edf203b5af0728048f18892f04,
                  0x7e01])
                (.branch 242
                (.leaf [
                  0x40012f3102dac51803d0af2803e16ddc038525f634041c07b51904,
                  0xab01])
                (.branch 208
                (.leaf [
                  0x2f01f83b02c9570c0331544003257e071c04dcb5f6e10481da188904,
                  0xab01])
                (.branch 225
                (.leaf [
                  0xc901d52802cbc50285403b03890cbc2f04ed1c072504a48fda1804,
                  0xf101])
                (.branch 24
                (.leaf [
                  0x6d01f1bc02b5af028540027e0c0254312803c907ed1c04dc34f62504,
                  0xab01])
                (.branch 37
                (.leaf [
                  0xf8016d01cba402315402403b02c9b519ea04bc0c2f8904c58fda8104])
                (.branch 137
                (.leaf [
                  0xed01d501af01ab01314002cba4c5038534f6036dea2803c91c071904,
                  0xf101])
                (.leaf [
                  0x31544003ab19ea2804f1dc34f6048f81dac504b51c07c904,
                  0x8501f8d5027e57026ded02afa43b03bc2fcb0c04])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c196 :
    checkPm1HalfCert 250
      0x1472402d4610a29103288188041c23240603040209000090892812493403490 11
      t_Table2Half_c196 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_196`. -/
theorem Table2Half_250_chunk_196 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1472402d4610a29103288188041c23240603040209000090892812493403490 11 c = true :=
  ⟨t_Table2Half_c196, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c196⟩

private def t_Table2Half_c197 : NatCert :=
  (.branch 160
    (.leaf [
      0xe2cedc03b826f703503b393c04a4b6cbd40411738885047e2d0a1f04,
      0xf401ca012a0190817603])
    (.branch 175
      (.leaf [
        0xf1dcca03ea6d760319c7a303cbce26f7047390819f042a39f61f04,
        0x850120013c2d02d4b67e03])
      (.branch 133
        (.leaf [
          0xc7a49503392a3e03f1cee2dc04192d283c0481cbb6d4046de10a1f04,
          0xeac3029d2002a17e02])
        (.branch 208
          (.leaf [
            0x88909f03a39526b8043b408e032d2aa12f04817e7c730439f6e11f04,
            0x3c01dcd402c4c3b503])
          (.branch 31
            (.branch 47
              (.leaf [
                0xf401ea01a4015c01cec3029d953b03768b7c9a04])
              (.branch 92
                (.leaf [
                  0xca01f43702a49502eac38b0350a37c9a04])
                (.leaf [
                  0x73e202cab5a103df3776ea04d4b695cb04503b4d3e0426a37c9a04,
                  0xf401a401cec3029d8b02])))
            (.branch 115
              (.leaf [
                0x4d2602a1b5ca03df37f446048ef1f703392ac3e104d4b695cb04,
                0xc7a4029d8b02ce3c02162d02])
              (.branch 163
                (.leaf [
                  0x8bdce5033c3b3e032d7e909f042a39c3e1045cd4b6cb047637ea2804,
                  0xce018101df460288f702])
                (.branch 223
                (.branch 159
                (.leaf [
                  0xce01b5012a16020ac702503b3e3904f72611c404])
                (.leaf [
                  0xb53ea103908b8803810a40032a1639c304503b3c2d04269d11c404,
                  0xce017e01c7a4f703])
                )
                (.branch 118
                (.branch 47
                (.leaf [
                  0xf401ce0139c302b8a4953b04190ae13c04])
                (.branch 203
                (.leaf [
                  0xb801503b022aa102f18edc033c190ae104])
                (.leaf [
                  0xc32a390326953b03f1e2ce1104cab8e1dc04190a2d3c04a1b6d4f704,
                  0xf401a4018e015001])
                )
                )
                (.branch 220
                (.leaf [
                  0xf4c4a1033b9a95034d392ab604c346907e042011f72604193c9f2804,
                  0x8801810170012dcb02])
                (.branch 247
                (.leaf [
                  0x37ea027e8190e104503b9a7c044d3e2a3904190a2d3c049f46c32804,
                  0xb50116018bca02])
                (.branch 40
                (.branch 202
                (.leaf [
                  0xce01a4019d015001908e02d4395c3b04])
                (.leaf [
                  0x507c02a15cd40340c7b8a9042f708e03cbb6a49504394d3e3b04,
                  0x9001f1ce02f69de103])
                )
                (.branch 225
                (.leaf [
                  0xa19f2d035cce1103e57c37f404203e502f04a4d4b6cb04409a3b2604,
                  0x95014d01f11602])
                (.branch 195
                (.leaf [
                  0x8811f1e2047c3b9d2604a15cb6d4040a19c7d60420503e2f04,
                  0x2d01f4e502ca4d02a4819503])
                (.branch 59
                (.leaf [
                  0x2a16f6039f81cb03a9f43703c4b5b6a1048890ea1904f12f11e204,
                  0x7e01ca8b02ce20020ae502])
                (.branch 136
                (.leaf [
                  0x2da4cb037c6d0a03f6392a3c044070ca03b5a1f4e504817ed4b604,
                  0x95014601c44d02ce2002])
                (.branch 226
                (.leaf [
                  0x8e8b02d6a4c79504392a3e4d049f2d3c1904b8a99a400481906d7c04,
                  0x7e0137012601cab502])
                (.branch 55
                (.leaf [
                  0x9f9d8b030a7e2d038e704d03cecb261104b8a495d6045c3ea1b604,
                  0xd40150012a01cab5c703])
                (.branch 214
                (.leaf [
                  0x9d2002ca9aa94004705c8e11042d907e9f04392af61604b64d2f3e04,
                  0xf1014601813c02])
                (.branch 62
                (.leaf [
                  0x2d7e028e111603d4819fa404269aa99504c70aea1904908b6d7c04,
                  0xb801f6f402cee502])
                (.branch 159
                (.leaf [
                  0xb80a0250a995038e705c4d04392af616042f20112604cac7b5c404,
                  0xf4f102e5ce02])
                (.branch 38
                (.leaf [
                  0x50c7023c8102cab5b6a10490468b6d04392a16f6042d0aea1904,
                  0xf401a4017e018ef102])
                (.branch 202
                (.leaf [
                  0x502d0220ce027e81d40346f46d033c2a3903168e9d110419ea0a9004,
                  0x5c01e5a402])
                (.branch 25
                (.leaf [
                  0x7ea102708e6d039a95a9b804392a4d5c04202f500381cbd4b604,
                  0xce01a4014601c49d02])
                (.branch 182
                (.branch 109
                (.leaf [
                  0xce2002a99a40032d3c02f616f103])
                (.leaf [
                  0x9001c750a903f1ce200370408e0346f616033c2dea0a04e59a8b7c04,
                  0xf4019d01])
                )
                (.branch 80
                (.leaf [
                  0xeab8022a1602a4cbd403408be503708e5c037e90810a04f4b5f64604,
                  0x9d01f1ce02])
                (.branch 142
                (.leaf [
                  0xf63c0220ce02d47e3903a946f403b8c7ea0a042a2da103cb81a49504,
                  0xe59a02])
                (.branch 229
                (.leaf [
                  0x9d013c2d02b8a94603704d5c03907e819504f120112f04392af61604,
                  0xd401])
                (.branch 70
                (.leaf [
                  0x9d9a02a12a02f1ce20034dc40281a495032d3cea0a04395ccbd404,
                  0xc7017001])
                (.branch 10
                (.leaf [
                  0x9d0170b502cba495032a16f6032f2011038b9aa9f4044d39d45c04,
                  0xce01a101])
                (.branch 149
                (.leaf [
                  0x4001ea2d02c4b5a1037c6d8b034d705c03f616392a04f120112f04,
                  0xce01])
                (.branch 161
                (.leaf [
                  0x4d01eac7029d9a02814002f1ce2003f6393c0370161103908b7c6d04,
                  0xcb01])
                (.branch 212
                (.leaf [
                  0xa9012d0120017040023c2af6037c9a8bf4046dc7b8ea04c416119d04,
                  0xb501])
                (.leaf [
                  0xea3c2d034d705c0340c7b8a9042ff1201104908b7c6d04392a16f604,
                  0xce017e019d9a02f4b5c403a481cb03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c197 :
    checkPm1HalfCert 250
      0xd2042690514c980160821ba421492250492000100120415a80a54182420400 11
      t_Table2Half_c197 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_197`. -/
theorem Table2Half_250_chunk_197 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0xd2042690514c980160821ba421492250492000100120415a80a54182420400 11 c = true :=
  ⟨t_Table2Half_c197, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c197⟩

private def t_Table2Half_c198 : NatCert :=
  (.branch 93
    (.leaf [
      0x42b902c7caa3038576739f04c5f7f12004751bcbec040dde1f6d04,
      0xed01dc01960126f202])
    (.branch 117
      (.leaf [
        0xdcc7ca6804ea9f2d3c0419a3f1f604e3dac5bc040d81901804,
        0x850148390220f72603])
      (.branch 13
        (.leaf [
          0x3c2d961904cbb654680420f8f7c504f226d4ce04bcecb9da04,
          0x8f01dc730249a302e3488903])
        (.branch 159
          (.leaf [
            0xc768dcca048f841b390426a3433404482ada890420f1cec504,
            0xf601ecab0231f70257420c03])
          (.branch 72
            (.leaf [
              0x3cea2d190426f7f2ec04dcc7cade048176736d04200c1b8f04,
              0xf1a302905b02688502b6548403])
            (.branch 132
              (.leaf [
                0x6c3cec03cac768dc041cf71f0326d4f2cb0420a3493404422d901904,
                0xf101ea7302c0571803])
              (.branch 144
                (.leaf [
                  0x2a3c39035754cbb604a326208904f14334f604ce0c1bec04,
                  0xf701edf802ab4902dcca68c704])
                (.branch 27
                (.branch 31
                (.leaf [
                  0xea01d401a301bcc5025b4902857673036889ca03])
                (.branch 109
                (.leaf [
                  0xab018501895754d40431433403f1c5bcca04])
                (.leaf [
                  0x8957023154de0381ea767304f7f1c5d40449a343340468c7dcca04,
                  0xbc0185015b01ab9602])
                )
                )
                (.branch 236
                (.leaf [
                  0xf881188f04f65b7e4904311ccaa3047604736d044243341f04,
                  0x85011901d4575403dcc76803])
                (.branch 242
                (.leaf [
                  0xb63918c50496dab90376736d0331a31cca043c2d1904041fab34f604,
                  0x85015b01dcc702494302])
                (.branch 57
                (.leaf [
                  0x2d19ea03f7f1e3ce0485a3ca0354da68890443492026048176736d04,
                  0xdcc702ed5b02960c02])
                (.branch 218
                (.leaf [
                  0xf685ca037e0c6c0342ab191f0404ea737604ed5b1cde04a349433404,
                  0xce01c76d02312602])
                (.branch 246
                (.leaf [
                  0x6d68c7032dcbb903311cde540404185703d4c5b681042089ce0c04,
                  0xe3bc02ea42028f2602])
                (.branch 129
                (.branch 163
                (.leaf [
                  0xbc01dc6802f75b0254de0257ce022d2a0c03])
                (.leaf [
                  0xed5b02575402dc68c7032a0c2d03bcf1ce032620433404311ccade04,
                  0xd501f78502ab1902])
                )
                (.branch 222
                (.leaf [
                  0xea767303bc2a890368b9cbb6044934a3260419042d3c04c5cef12004,
                  0xf70196018fd402])
                (.branch 52
                (.branch 197
                (.leaf [
                  0xd50168010cb9890319ea2d031ced6d7604])
                (.leaf [
                  0x19182d03edca1c03d5e3d4f8046d76eac7045468cbb604bcce0c8904,
                  0xf701b9018f012a01])
                )
                (.branch 197
                (.branch 4
                (.leaf [
                  0xb9017e5b02856802a3268903311f1c03])
                (.leaf [
                  0xd5ea025b49260319963c2d046876736d04890c577e0443311ca304,
                  0xed01b90185011f01])
                )
                (.branch 87
                (.branch 163
                (.leaf [
                  0xf801bc01dc68025bf70276ea022d2a3c03])
                (.branch 118
                (.leaf [
                  0xf801dc012a01193c2d035bf72603bccaf103])
                (.leaf [
                  0x3101d5c7022abc02dc6d687304f82026f7042d3c19ea04ed5b1cca04,
                  0xf101ab018501])
                )
                )
                (.branch 60
                (.leaf [
                  0x7e737603cbb6f703c7dcca036d5bed1c04e32689d404492043a304,
                  0xf10185015401f8c002])
                (.branch 137
                (.leaf [
                  0xed5b02c7ea0296ab02d5c0434904311cf703422d191f047673046d04,
                  0xf1018501cbb602])
                (.branch 67
                (.leaf [
                  0xc78f02abe3d4035b6df7032d1819ea04b9bcce0c046854cbb604,
                  0xf80185012a017eed02])
                (.branch 247
                (.leaf [
                  0x2abc028fa302ea76ed0318c0d503b9dc68039619ab73047e6c0c2d04,
                  0xca01544202])
                (.branch 163
                (.leaf [
                  0xbc2a02f86ce3031f7e021804ea0342d4ce036854cbb604b9962d0c04,
                  0xdc0176015b01])
                (.branch 12
                (.leaf [
                  0xc7dc02f818c0d504b6546803ab191f03ed5b1cca0473ea766d04,
                  0x85013101f14902])
                (.branch 31
                (.leaf [
                  0x496c02ed5bca0318f8c003ced48f2604b968b6cb0473ea04d504,
                  0xe3bc02857602])
                (.branch 118
                (.leaf [
                  0xdcca02544202e36cf8035b49260318192d038ff1d4ce04b9bcb6cb04,
                  0x96012a01])
                (.branch 206
                (.leaf [
                  0x7e0154310273d5022ab60219490285ca68036d5bed1c042d18ea0404,
                  0xf801c701])
                (.branch 45
                (.leaf [
                  0xc70185013101b6bc0273dc6d680449262003abc0e3d404ed5b1cca04,
                  0xf801f101])
                (.branch 182
                (.leaf [
                  0x85013101eac702202602ed5b1c03f1491903e3c0d5f804dc73046d04,
                  0x9601])
                (.branch 73
                (.leaf [
                  0x3101857302bce30242ea0296cbb9032a1c028f18f803dcc768ca04,
                  0xed01d401])
                (.branch 202
                (.leaf [
                  0xb9018f017e012a01e3c0026d6c025442d403967319ab04262018f804,
                  0xea01])
                (.branch 212
                (.leaf [
                  0x85016c0131012a0120bc02ea19180368b9c703ed5b1c039673046d04])
                (.branch 109
                (.leaf [
                  0xf10185017e012a01543102ab421903f8d5e303cbbcb9038f20261804])
                (.branch 248
                (.leaf [
                  0xf101cb0185017e5b02ab42022abc02dcc7680354311c0304731903])
                (.branch 25
                (.leaf [
                  0xdc018501543102bc2a027e5bed03d5c0e303cbb968038f202603])
                (.branch 115
                (.leaf [
                  0xc00142012a01f18f02ed5b026ce302c7b9bc0331541c032618cb03])
                (.branch 185
                (.leaf [
                  0x850154012a01e3c0028f6c023126027e5bed1c04ea04d51804])
                (.branch 24
                (.leaf [
                  0x960185014201f1bc02315402e36cab03dcc768037e5bed1c04])
                (.branch 28
                (.leaf [
                  0xf101c001ea4202cbbc0268dcc7036ce3ab0326208f039604d503])
                (.branch 38
                (.leaf [
                  0xf101c0019601ed54022abc026c7e02dcc7680342ab02d504ea03])
                (.leaf [
                  0xed7e5b0342ea02f120bc033154026ce3ab038fc768039604d503,
                  0xdc0185012a01cbc002])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c198 :
    checkPm1HalfCert 250
      0x1c6340854304ca11240080880418232406831002890030c121224419b003010 11
      t_Table2Half_c198 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_198`. -/
theorem Table2Half_250_chunk_198 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1c6340854304ca11240080880418232406831002890030c121224419b003010 11 c = true :=
  ⟨t_Table2Half_c198, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c198⟩

private def t_Table2Half_c199 : NatCert :=
  (.branch 27
    (.leaf [
      0x5d3431036188ab035495d4c504f111254304574889aa049a4085ca04,
      0xe201bc01a9a402b5c402])
    (.branch 93
      (.leaf [
        0xa9a4aa03613e8803f226eccb044216c9b4044dca85c40420112f9804,
        0xc501b5019a01b9f1e203])
      (.branch 152
        (.leaf [
          0x348502daa4d4c504c91988ab04403143610416f6254804ec2d3cb404,
          0x5c01d5a902072a02])
        (.branch 72
          (.branch 47
            (.leaf [
              0xc401a40154f2029aa99503c93c19b404])
            (.leaf [
              0x3c9502e211f103a99a858804b53ec4b6042d19c9b404200c268f04,
              0xec01a401ca610254f202]))
          (.branch 47
            (.leaf [
              0xce5cc5e3047e07f6390454da95aa0419c93cb4042516574204,
              0xc401ab01a401f8d5f2039a40a903])
            (.branch 180
              (.leaf [
                0xa495dae3045ca1aa03252011e2044d3ec5a704577ad48f04,
                0xf10139018926f203c485f6ca04])
              (.branch 197
                (.branch 37
                (.leaf [
                  0xf2016101b519c903a99a314004b9aa890c04])
                (.leaf [
                  0x61d502b92d3c03a99a40850489570c7e044388112604161907c904,
                  0xf601f201aab502313402])
                )
                (.branch 170
                (.branch 38
                (.leaf [
                  0xf101b64202f6d53c03613eca03c907191604])
                (.leaf [
                  0x88859a034df2d4031916c94204ece33ef10407f6253c04406143ca04,
                  0xd501b68f02343102])
                )
                (.branch 182
                (.leaf [
                  0x4031614304a99a858804073c0cc90434f6251604f289202604,
                  0xce01f8d502192d027af1e303])
                (.branch 38
                (.branch 57
                (.leaf [
                  0xa4016101f1e202c9190254da2d03cab5a1a704])
                (.branch 218
                (.leaf [
                  0xf601617e0242ab02cab5a103160719c904])
                (.branch 22
                (.leaf [
                  0xa4017e017a015401cabc02ab3cb903b53ea1a704])
                (.branch 60
                (.leaf [
                  0xe201a4017e61027af102545702cab5a7a104])
                (.branch 161
                (.leaf [
                  0xd501c9015401f1bcb90361ab0207f61903])
                (.branch 167
                (.leaf [
                  0xd5017a5702ab6102e207f6032d42c91904])
                (.leaf [
                  0xab015401bc2a027af102c97e5703613eca03a42d42b904b51907f604,
                  0xe201d501])
                )
                )
                )
                )
                )
                )
                (.branch 57
                (.leaf [
                  0xc4b5a103e3da95a404cef111e2042d19c9039a4085ca040c2089a704,
                  0xa901f2540261438803])
                (.branch 137
                (.leaf [
                  0xcb95a403c407c90340319aa90434f6253c045c4d61850419162d4204,
                  0xf101ab01a101d54302])
                (.branch 167
                (.leaf [
                  0x9a858803f607e203188f577a0440314361043c1942c9041134251604,
                  0xd52d02abe3d403])
                (.branch 66
                (.branch 62
                (.leaf [
                  0xe201bc01d51802851102319aa9037e07f603])
                (.leaf [
                  0xbc2a02617e0703ece3d50388f1e21104188f20da04b5c485ca04,
                  0xcb01f8f602a99a3103])
                )
                (.branch 218
                (.leaf [
                  0x5ca102f63425ab046143403104c90c077e041916118804b5c4ca8504,
                  0xf2ce02a99a02])
                (.branch 92
                (.leaf [
                  0x347e02f120b90340319aa90419c9071604f62543ca040cec2d3c04,
                  0xc401ab01f2d50295a402])
                (.branch 201
                (.branch 32
                (.leaf [
                  0xf6d502a4a1025495024d2a0240319aa904])
                (.branch 143
                (.leaf [
                  0xd501bcb902614d02341102544031032af62503])
                (.branch 241
                (.leaf [
                  0xf801a101540161d5024d2a02a495180340319aa904])
                (.leaf [
                  0x540161d502e23425f604a99a4031044d3e2a037ab9110318a49503,
                  0xf801bc01a101])
                )
                )
                )
                (.branch 241
                (.leaf [
                  0xa4a10254cb95037e0c570340319aa904c44d8561042a3c2d1804,
                  0xab01f8d502b50702])
                (.branch 12
                (.branch 202
                (.leaf [
                  0xf801e201a4015401ab34027a880218191603])
                (.leaf [
                  0x7ac4a10388436103a495180319b5f60340319aa9043425168504,
                  0xe201ab015401f8d502])
                )
                (.branch 37
                (.leaf [
                  0xecb902a99a314004cebce3f204c44d613e0418cba49504d47aa18f04,
                  0xf8015401b51902])
                (.branch 143
                (.branch 97
                (.leaf [
                  0xe301540134012abc02b519f603cbb9ec1104])
                (.leaf [
                  0xe3d50288ab024d2abc0334850211cbb9ec04403143ca04190716f604,
                  0xb5017e015401])
                )
                (.branch 202
                (.branch 17
                (.leaf [
                  0xab01a4017e07025457f2d4043c2a182d04])
                (.branch 242
                (.leaf [
                  0xb901880107e20234ab3c032d18191604])
                (.leaf [
                  0x5401ab88022a0702e22034037a57e3d404192d1816043cecceb904,
                  0xf801a4017e01])
                )
                )
                (.branch 242
                (.leaf [
                  0x2d1802e2c4b903319aa90340433e610407f6193c043485111604,
                  0xb5019501ab8802])
                (.branch 17
                (.leaf [
                  0xab015495024d3e6103a42d180340319aa904a17e57d404f6072a3c04,
                  0xd501bc01b501])
                (.branch 60
                (.leaf [
                  0xc44d0243b502cba40220e202a99a40038816856104a17a57d404,
                  0x7e015401f8e302])
                (.branch 212
                (.leaf [
                  0x8801343102c4bcb903182d2a0340a99a85042061433e041907f61604,
                  0xec01b501])
                (.branch 22
                (.leaf [
                  0xbc4d02b543027aa102abcee303a99a403104cbb9a4950420ec3e03,
                  0xf8017e015401])
                (.branch 62
                (.branch 185
                (.leaf [
                  0x85015401d518027e3402a99a31031907f603])
                (.branch 246
                (.leaf [
                  0x7a012d01cebc02545702a99a310318a49503])
                (.leaf [
                  0xbc01a401857a02e20702abce025495027e573403319aa903192d1803,
                  0xd501])
                )
                )
                (.branch 185
                (.leaf [
                  0x5401e3d502347e024d2a1803a99a888504b51907f6044031436104,
                  0xa101])
                (.branch 246
                (.leaf [
                  0xa1018801549502614d02e3ce570320ec7a03a99a3140042da418cb04,
                  0xbc01])
                (.leaf [
                  0xb51907037ac4a103a99a888504abeccee3044031436104cba42d1804,
                  0xf8d5027e5702bc4d2a03549502e2342003])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c199 :
    checkPm1HalfCert 250
      0x146100c04304e3012700e9205208320440000023090210d5212a4610b421080 11
      t_Table2Half_c199 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_199`. -/
theorem Table2Half_250_chunk_199 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x146100c04304e3012700e9205208320440000023090210d5212a4610b421080 11 c = true :=
  ⟨t_Table2Half_c199, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c199⟩

end ForbiddenDifferences
