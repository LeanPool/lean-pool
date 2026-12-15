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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 21)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c91 : NatCert :=
  (.branch 180
    (.leaf [
      0xf2e3896b04c025103904e50a586d04492ff120046c5d574804,
      0xaa016e01460164855003])
    (.branch 213
      (.branch 12
        (.leaf [
          0xf101af0185018101ab19026d5be50354461003])
        (.branch 110
          (.leaf [
            0x93014601ab19c9030a5b100389aa817e04])
          (.branch 170
            (.leaf [
              0xf101e56d02c985025b2f46031042190a04])
            (.branch 10
              (.leaf [
                0xab01930157014685022a896b0350b9202f04])
              (.branch 66
                (.leaf [
                  0xf101af0185017e012a016de5022089025b462f03])
                (.branch 47
                (.leaf [
                  0xe5018101577e026b6d02ab19c90354931003])
                (.branch 107
                (.leaf [
                  0xe501500193817e03ab19c903465b1003])
                (.branch 16
                (.leaf [
                  0xf101af01890185016de5027e57c9035020b903])
                (.branch 185
                (.leaf [
                  0xaf018501540119016d5b022a93027ec94603])
                (.leaf [
                  0xaf018101f1200285e5022a9302ab1902575489036d5b50037e46c903])
                )
                )
                )
                ))))))
      (.branch 4
        (.branch 107
          (.leaf [
            0xe5017e015001109302c0abecc904582f465b04])
          (.branch 47
            (.leaf [
              0xe501aa0110016c7e02e3c9c0ab045442f29304])
            (.branch 236
              (.leaf [
                0xaf017e015801420154aa028582e56e04105b4603])
              (.branch 110
                (.leaf [
                  0xe301aa89025b58460310c0ab03937ef2c904])
                (.branch 242
                (.leaf [
                  0xe58502aab90246af02ab108203585b5003])
                (.leaf [
                  0x7e6c0250858203e3c0abc904b92089aa04465b58035442109304,
                  0xf1012a01e5af02])
                )))))
        (.branch 108
          (.branch 37
            (.leaf [
              0xb901eac90254aa02827ce5a004182f5003])
            (.branch 130
              (.leaf [
                0xea01c001b9014601544202aa2a1803af9dc903])
              (.branch 16
                (.leaf [
                  0xf101ea01aa0185c902502fb92004e57cafa004])
                (.branch 47
                (.leaf [
                  0xeae502aa9602544202c09d7c0384c3c903])
                (.branch 124
                (.leaf [
                  0x5401f1b9022ac302eac942032018aa03])
                (.branch 201
                (.leaf [
                  0xf1015b0154012a01e5b902502018aa04])
                (.branch 80
                (.leaf [
                  0xf1019601c09d022a8402eae5a0035446c303])
                (.branch 160
                (.leaf [
                  0xc001857302544202aa2a1803b9968403])
                (.branch 132
                (.leaf [
                  0xf1014201c09d02e573ea0346af02aa182003])
                (.branch 170
                (.leaf [
                  0xf1015b01c09d02ea420246c3028573e503])
                (.branch 195
                (.leaf [
                  0x9d0196015b0142011801e5857303f1b92003])
                (.branch 229
                (.leaf [
                  0xf101960146012a01c09d02425402201802])
                (.leaf [
                  0xc00196015b01ea4202af9d028573022a1802544602f1b92003])
                )
                )
                )
                )
                )
                )
                )
                )
                ))))
          (.branch 37
            (.leaf [
              0x502f6eb904c9ea19a004aa9f8118045e7c826d04f2ec1b0c04,
              0x9301e50a026be30289755403])
            (.branch 201
              (.branch 130
                (.leaf [
                  0x5d01b9b102aa755489043948182a04])
                (.branch 24
                (.leaf [
                  0x7c01f1640275b902285402e56d5e5b04])
                (.leaf [
                  0xe56e025d54280364502f20041048392a047c6d5e5b046b89aab904,
                  0xf1017501b19f8103])
                ))
              (.branch 93
                (.branch 130
                (.leaf [
                  0xf2ec02aab902af9db10316421b7504])
                (.leaf [
                  0x8573e56e04aa9675b9049d9f7c6d041b502f20044210371604,
                  0xb101a001f2ecf10364afc303])
                )
                (.branch 16
                (.branch 32
                (.leaf [
                  0xea01e301af017e75570385e5026d9f7cb104])
                (.leaf [
                  0xf1e3f2ec04856e502f047e7cb19f04e549586d046b89570c04,
                  0xea6402b9aa7503a028af03])
                )
                (.branch 159
                (.branch 12
                (.leaf [
                  0xe501ab480264af0258f1430339163703])
                (.branch 66
                (.leaf [
                  0xec01e50164af0284892a0358f1202f04])
                (.leaf [
                  0x1637020a64af038475ab5804486b576604931b2a390443f1202f04,
                  0xe501ec89026e5002])
                )
                )
                (.branch 55
                (.leaf [
                  0x736443032aaa896b04f2b1937e04186657480475ec1b0c04,
                  0xa01e384029dc002b96e502d04])
                (.branch 102
                (.branch 40
                (.leaf [
                  0xf1019d01930185017c01500139012f01])
                (.branch 124
                (.leaf [
                  0xf12f2003ea3c2d03c339162a04])
                (.leaf [
                  0x817e02502f20032ac3399304ea192d3c0446afa016046d0a738204,
                  0xf1019d01e58502])
                )
                )
                (.branch 117
                (.branch 110
                (.leaf [
                  0x9d014601196402e3b1480328ea0a8104])
                (.leaf [
                  0x3c2d5003e381b10346a0af7c043918486b0428ea190a04202f648204,
                  0xf1019d01e58502])
                )
                (.branch 40
                (.leaf [
                  0x6e857c036443f12f04aa489693045018391b046b57b90c04,
                  0xec019d01848902b1c0f2e304])
                (.branch 177
                (.leaf [
                  0xec3c1b50048489540373439603f1a06b6e042dea0a190464822f2004,
                  0xe501aa01464902])
                (.branch 80
                (.branch 73
                (.leaf [
                  0xe3019d01eac3a0039684022af26b8904])
                (.leaf [
                  0x96ab02c09d4303eae5190a047e81938404a01646c3046b5789f204,
                  0x54012a01f1e302])
                )
                (.branch 107
                (.leaf [
                  0xeceaab03815ec0032d193c96047e93c31b04165b4664040a7c584904,
                  0xe50184012f4302])
                (.branch 129
                (.branch 22
                (.leaf [
                  0xe50154014301ecab026e0c2f2004])
                (.branch 47
                (.leaf [
                  0xe5019d01c35402ab190257483903])
                (.branch 110
                (.leaf [
                  0x9d015b01ecc30219ab0248464303])
                (.branch 160
                (.leaf [
                  0x85014301542d02394857030cec1b2a04])
                (.branch 195
                (.leaf [
                  0xf101ab0185015be5025748029d20022d1902])
                (.branch 236
                (.leaf [
                  0x85015b01af9d0257540219e50248434603])
                (.branch 27
                (.leaf [
                  0xf101af018501575402ab9d025be50248434603])
                (.branch 67
                (.leaf [
                  0xaf0185015b015401ab390219e5022a0c2d03])
                (.branch 70
                (.leaf [
                  0xf101e5015739029d2002ab19022d2a0c03])
                (.leaf [
                  0xf101af0185015b015754029d200219e5024839ab032d2a0c03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 47
                (.leaf [
                  0xab96aa0354c38403e3c0f257049d7c5e6d04423c190a041648399304,
                  0x7e01eae502])
                (.branch 10
                (.leaf [
                  0x855e02438402c34616a0045748e3c004aab9208904932a1b3904,
                  0x6e01f2ec029dab02])
                (.branch 22
                (.leaf [
                  0x6e5402ea5ee50358432003b93cecab047c6d8273047e0c898404,
                  0xaa01f2e3c003])
                (.branch 110
                (.leaf [
                  0xaa930296195e03e389f2ec04584384035b7e46640449c048ab04,
                  0x9d01eac302])
                (.branch 132
                (.leaf [
                  0xe57302a09d0246490264af5e03aa18574804f2ecf120043c2dea1904,
                  0xc0014201])
                (.branch 25
                (.branch 137
                (.leaf [
                  0xc001af0185015b6d023993024346c303])
                (.branch 147
                (.leaf [
                  0xb901af016d4602e3c05703209d4303])
                (.branch 87
                (.leaf [
                  0xaf018501209d02ec2ac3035b6d4603])
                (.leaf [
                  0x7e015401af9d026d5b022a483903f2ece3c004b9200caa044346c303,
                  0x8501])
                )
                )
                )
                (.branch 147
                (.leaf [
                  0xaf4602c0e3023c2db90389571803589dab03eae56da0048264432004,
                  0xf1017301])
                (.branch 32
                (.branch 72
                (.leaf [
                  0xaf0185016d01542d023ceac3035b7ce55e04])
                (.leaf [
                  0xaf460285e5027e2d02e3c0ab03544257033c2a39c3045b6d5e7c04,
                  0xea019601])
                )
                (.branch 87
                (.leaf [
                  0x2d01ab9d025be502eac364032a1b3cec0446af7ca00482735e6d04,
                  0xf1018501])
                (.branch 171
                (.branch 70
                (.leaf [
                  0xf2f102e55e021889022d1b0c2a04])
                (.leaf [
                  0xaf017e01180143c30254f2890385e57c032d2a1b0c046d5b5e6404,
                  0xf101])
                )
                (.branch 195
                (.leaf [
                  0x9d019601f2f1e3038573025b5802422db90318aa89480449e57c5e04])
                (.branch 124
                (.leaf [
                  0xea01e301f14364035489f20339aa184804b93c2d42042a1b0cec04])
                (.branch 72
                (.leaf [
                  0x5b01ea3c0254f202af9da0032d1b0cec04857382640458e56d5e04,
                  0xf101])
                (.branch 94
                (.leaf [
                  0xa0017e015401434602b9394203f2e3ecf1042a18aa89043c2d1b0c04])
                (.branch 236
                (.leaf [
                  0xaf017e0154420285e50218aa029d6da00343827364045b58494604])
                (.branch 109
                (.leaf [
                  0xaf0185017e0154014301f1e3f203b93942032a18aa89043c2d1b0c04])
                (.branch 12
                (.leaf [
                  0xf101ea015401af9d02c03918035be5a00385738264044658494304])
                (.branch 27
                (.leaf [
                  0xf101ea019d0196018501aa548903e55b49580446afa0037343826404])
                (.branch 67
                (.leaf [
                  0xea01e301af0185017e390254f202b93c2d035ba0e5032a18aa8904])
                (.branch 229
                (.leaf [
                  0xf101c0019601899d023c39027e4664034254f2032a18aa2d04])
                (.branch 45
                (.leaf [
                  0xf101af013901f2e3c003a09d8903857382640458495b4604])
                (.branch 100
                (.leaf [
                  0xa001589d02544902f2e3c003b93c3942042a18aa8904])
                (.branch 137
                (.leaf [
                  0xf101ea01c001af0196018582730339423c035b58494604])
                (.leaf [
                  0xb996aa03af9da003858273035442f203585b4946043c2a183904,
                  0xf101ea017e01c0e302])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c91 :
    checkPm1HalfCert 244
      0x614280020020902128c01a0480236502878506991034c1280a5210b411410 10
      t_Table2Half_c91 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_91`. -/
theorem Table2Half_244_chunk_91 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x614280020020902128c01a0480236502878506991034c1280a5210b411410 10 c = true :=
  ⟨t_Table2Half_c91, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c91⟩

private def t_Table2Half_c92 : NatCert :=
  (.branch 160
    (.leaf [
      0xe2cedc032a3993033b26b88504881150730481d4cbb6043c2d0a1f04,
      0xca01a4017e7602])
    (.branch 175
      (.leaf [
        0x85caa303ce26cbd4047673819f043c392a4704eb19821f04,
        0x2d01f12002b6937e03eac76ddc04])
      (.branch 115
        (.branch 208
          (.leaf [
            0xa1019526d403c38eb5032d1f3c03e1392a9304])
          (.branch 225
            (.leaf [
              0x4d01a12d02cecb2603f137160395a4b6d404])
            (.branch 147
              (.leaf [
                0xc701f1ce0246b5022da4029d26023c37024ddfca03])
              (.leaf [
                0x9d26024ddf8e03a1b5ca033c3937c3042d2a1f160495cbd4b604,
                0xf1ce02c7a4028b4602]))))
        (.branch 208
          (.leaf [
            0x3c4702a3c4b58e049f817e7c043b9526b8042f2a2da1043993e11f04,
            0x8801c34002ebd4dc03])
          (.branch 31
            (.branch 71
              (.leaf [
                0xa301cbc3023ba40276eab503df372f8504])
              (.branch 47
                (.leaf [
                  0xce5c02ea8bc303a4953b03767c9d9a04])
                (.branch 92
                (.leaf [
                  0xca013701a49502eac38b0350a37c9a04])
                (.branch 154
                (.leaf [
                  0xeab502cecbe2034d3e02a4d4a1b604])
                (.branch 133
                (.leaf [
                  0xea01a401cec3023ea1029de20295d4b6cb04])
                (.leaf [
                  0x8bc3024d3eca03e250a3a104df37ea76043b269d7c04d4b6cb9504,
                  0xce01b501a401])
                )
                )
                )))
            (.branch 71
              (.leaf [
                0xebb5d6dc04e17e93c3042fa38e85040af11982047628ea6d04,
                0xdf01403b02163702cba49f8104])
              (.branch 130
                (.branch 59
                (.leaf [
                  0xea01ce017e01dfcacb03c41676032a93a1b604])
                (.branch 149
                (.leaf [
                  0xea01ce01a1018ec40246407603395c022d2a1603])
                (.branch 92
                (.leaf [
                  0xc401937e02a4d602461602ca9a4003ea3c2d03])
                (.branch 118
                (.leaf [
                  0xca018e01ce2602a4a1023c2a2d0339b6d4cb04])
                (.branch 182
                (.leaf [
                  0x4601d6ce02ea2d3c039d8e1603409a2603])
                (.leaf [
                  0x464002ce3c02c49d8e03ca9adf037ea12d0393392a160426d6d4cb04,
                  0xea01a401])
                )
                )
                )
                )
                )
                (.branch 118
                (.leaf [
                  0xe1c32a3904190a3c2d04ceebf1dc04263b95b804a311e22f04,
                  0x8e015001cbca02d4a4b6a104])
                (.branch 163
                (.branch 40
                (.leaf [
                  0xe101cedc02cb93023beb3e03b6395cd404])
                (.branch 57
                (.leaf [
                  0x88018101e5ce0246df022d9f02dceb8bea04])
                (.leaf [
                  0x3b2d022a93e103ebcee5dc049fc38b46045cd4b6cb04813c37ea04,
                  0xdf017e01883e02])
                )
                )
                (.branch 220
                (.branch 40
                (.leaf [
                  0xa101950185704d3b0439cbb69304])
                (.branch 159
                (.leaf [
                  0xc401959302703b022a394d0320112603])
                (.branch 147
                (.leaf [
                  0x9a0146011901c44d023c2d3b0320112603])
                (.leaf [
                  0xc4a102cb81029a3b9503c3467e03193c2d034d2a39b6047011852604,
                  0x88012001])
                )
                )
                )
                (.branch 133
                (.leaf [
                  0x9d203e037ea12d03f1cee2eb042a39c3e1048195d4b6040aea283c04,
                  0x6d01cba40219c702])
                (.branch 40
                (.branch 59
                (.leaf [
                  0xf1ce02e1a902cb9302a1b62fca04])
                (.leaf [
                  0xe19d0295a4b8a9044093708e047cc750eb045c39cbd404b62f3eca04,
                  0xa1014d01f1ce02])
                )
                (.branch 225
                (.leaf [
                  0xf1161103e5ceeb032da4cb039fa1b6d40420503e2f04409a3b2604,
                  0x95015c4d027c3702])
                (.branch 235
                (.branch 195
                (.leaf [
                  0xa48102df5c022d0a022611202f04])
                (.leaf [
                  0xa92640035c2a39033c2d0a032f20df3704cba49f810416118e7004,
                  0x6d01937e02])
                )
                (.branch 223
                (.branch 195
                (.leaf [
                  0xa13e02c70a0281a40226119d88042d503b03])
                (.leaf [
                  0x3c2a02c7b5c403810a400316119d88047ea12d9f043b39503e04,
                  0xa401938b02ce2602])
                )
                (.branch 59
                (.leaf [
                  0x3788a9037e819f03c4b5a1b6040aea19e5042a1693c304f12f11e204,
                  0xcb0120ce028bca02])
                (.branch 136
                (.leaf [
                  0x46b502a42da1034070ca037c6d0ae5043c2a39c304817ed4b604,
                  0xc44d02ce200295cb02])
                (.branch 195
                (.leaf [
                  0xe519022da1a403502011e2044d265cd4040a7cc7d604b6ca3e2f04,
                  0xf1019d01819502])
                (.branch 182
                (.leaf [
                  0x3c2d5003f120ce0346371603a99a402604c7ea0a19048e8b6d7c04,
                  0x9d017001e5d602])
                (.branch 38
                (.branch 234
                (.leaf [
                  0xa401f1ca027e4602503902938e16032aa13e03])
                (.leaf [
                  0xcab5c703938e8b03810a6d032a3c393e04f1193716047e9f2da104,
                  0xa401500146e202])
                )
                (.branch 161
                (.branch 55
                (.leaf [
                  0x8b014d01cecb02c70a029d9502708e1103])
                (.leaf [
                  0x4d3902f1ce200395813c03468b7c6d0440c7190a04708e161104,
                  0xea01cb019d9a02])
                )
                (.branch 124
                (.branch 62
                (.leaf [
                  0xd4ce02ea2d021611e203b8a995a404])
                (.branch 226
                (.leaf [
                  0xb5014d0140012d013c392a03a495a9b804])
                (.leaf [
                  0xd4cecb03167002ea3c2d03b8a9a495042a4d395c04f120112f04,
                  0x4001c4b502])
                )
                )
                (.branch 47
                (.branch 10
                (.leaf [
                  0xce5c02a9a49503931639039f8b9a9d04])
                (.branch 139
                (.leaf [
                  0xc4017e01ce5c02b8a4c7031639023c819503])
                (.leaf [
                  0xa99a4003937e3903c4169d0319d6e5033cea819f04c7b8a49504,
                  0x6d01ce5c02])
                )
                )
                (.branch 64
                (.leaf [
                  0x7ed402c49d1603503c2d03cba495d6045c4d2a3904ce2011e204,
                  0xf101b5016dea02])
                (.branch 203
                (.branch 55
                (.leaf [
                  0xb5017e0150012a019d8b020ab8c7034d708e03])
                (.leaf [
                  0xf12002704d0246b8b5032a16029aa950033cea190a049d8e8b6d04,
                  0x7e01c7c402])
                )
                (.branch 234
                (.branch 62
                (.leaf [
                  0xce01a4019a018e161103d4957e9304])
                (.leaf [
                  0x2a01cac402ce20f103937e7003509a95035c4d39d4049d8e161104,
                  0xa4014601])
                )
                (.branch 80
                (.branch 22
                (.leaf [
                  0xa4018b01ce5c02cab8b5030ae5027e9f81d404])
                (.branch 139
                (.leaf [
                  0xce0137012a01b8a4020af102b5705c037e81d403])
                (.leaf [
                  0x2a01caf102a4b8029d9f02374602e50a190393d47e81048e5c70b504,
                  0xce01])
                )
                )
                (.branch 22
                (.leaf [
                  0x7e013e20029f813c03e5d66d0a044d5cd403caa99a8b04c7b8a49504,
                  0xce01b501])
                (.branch 10
                (.leaf [
                  0x8e70b503a495a90339d49303ce2011039f9d9a8b042a4d3e5c04,
                  0xca01463702])
                (.branch 62
                (.leaf [
                  0x2d1902a99a3703e2ce1103d4817e9f04e5d66d8b04c7b8a49504,
                  0x938e02])
                (.branch 149
                (.leaf [
                  0x3901c4b5022d2a029f8b6d460437e519034d5c708e0420cee21104,
                  0xf101])
                (.branch 55
                (.leaf [
                  0xb5019f014dca022d2a028e9d8b03a4c7b8d604937ed40370e2115c04,
                  0xce01])
                (.branch 139
                (.leaf [
                  0xf101c4017e70023c2d02b8c7b503d481a403ce2011e2042a394d5c04])
                (.branch 212
                (.leaf [
                  0xe501a9012a0120019d9a023c2d1903b8466d03708e1103cac4c7b504])
                (.branch 17
                (.leaf [
                  0xb50193019aca022d7e026dd6e5034d392a033c819f03a9b8c7a404])
                (.leaf [
                  0x708e6d03f1ce20e204392a4d5c043c192d9f04e5d6c7b504,
                  0xa4014601c49d0293817e03ca9ab8a904])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c92 :
    checkPm1HalfCert 244
      0x20c2690514c980160821ba428492650492000100120c15a80a54182420400 10
      t_Table2Half_c92 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_92`. -/
theorem Table2Half_244_chunk_92 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x20c2690514c980160821ba428492650492000100120c15a80a54182420400 10 c = true :=
  ⟨t_Table2Half_c92, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c92⟩

private def t_Table2Half_c93 : NatCert :=
  (.branch 147
    (.branch 40
      (.leaf [0x47012f01dac002a4a9a3035c57188f04])
      (.leaf [
        0xd53c9f034726115c042f204c03abc0a9a304dfd03758042dda8f1804,
        0x5701afa4026d0a02]))
    (.branch 73
      (.branch 27
        (.leaf [0xde01af01c5bcb10396a4027685df03])
        (.branch 42
          (.leaf [
            0xaf018f01de42027685df03cb96a403])
          (.leaf [
            0x96a4cb03761c850d04e1afc3b1048fda84032d3cb40c04185cc53904,
            0xdfbc02f242de03])))
      (.branch 177
        (.branch 40
          (.leaf [
            0xc9012f015c4702a496020dde1c038f75841b04])
          (.branch 27
            (.leaf [
              0xde01a40176011101964c025d0a54032237dfd004])
            (.branch 34
              (.leaf [
                0xa40176015d0a022f8f02de4cc9034711265c04])
              (.leaf [
                0xd1c020ac996035c4726110420d0df76045d3c2d8f0454de844c04,
                0xa4017501372f02]))))
        (.branch 13
          (.branch 203
            (.leaf [
              0x5d01e1af02472002a38f8e0337283c03])
            (.branch 143
              (.leaf [
                0xbc015401c9af02471102e196480328c337b404])
              (.branch 32
                (.leaf [
                  0xc901a401750148015d5c5403e1c38eaf04b43c2d9604])
                (.branch 60
                (.leaf [
                  0x4801f2755403a32f2603d0c5a4038eaf115c04])
                (.branch 84
                (.leaf [
                  0xbc012601c99602d0afa403474802a38e2f1104])
                (.leaf [
                  0x75f202e18ec3035d48bc03daa42d96044726115c04b42837af04,
                  0xc901d0c502a32f02])
                )
                ))))
          (.branch 22
            (.branch 129
              (.leaf [
                0xab01540147a902dfbc5c03260c2f2004])
              (.branch 93
                (.leaf [
                  0xc501a94702f29fcba4042f2026036de122df04])
                (.branch 203
                (.leaf [
                  0xab018f017e0147200240a9020ae13c03846d582204])
                (.leaf [
                  0x7ef29f03e1aba9c0045cc5dfbc04400a540384586d22048f0c262004,
                  0x2f01daa402473c02])
                )))
            (.branch 34
              (.branch 12
                (.leaf [
                  0x7601daa4025b4c4703a38eab03c518485c04])
                (.branch 92
                (.leaf [
                  0xf2012f01abde02daa4020aa302c34c7ec904])
                (.branch 203
                (.leaf [
                  0x76014c4702a38f8e0342deab035d0a7e5b04])
                (.branch 24
                (.leaf [
                  0xbc01760142f202a38eab03475b1103c34c7ec904])
                (.branch 126
                (.leaf [
                  0xdabc02ab8e02471102a442c503262fa38f04])
                (.branch 66
                (.leaf [
                  0xbc017601c34c02a38e02da5d8f035b26112f04])
                (.leaf [
                  0xf2a402c38e020aa30247115b03bc48c5da04de4cc9ab042f261b8f04,
                  0x76015d01])
                )
                )
                )
                )
                ))
              (.branch 132
                (.branch 203
                (.leaf [
                  0xe101472002a31c8e0337afa903423c280a04])
                (.leaf [
                  0x1ca3a9035c425748042f202611040a3c2d1804dfd0372804,
                  0xc0014701afe18e03a46cf29f04])
                )
                (.branch 203
                (.branch 40
                (.leaf [
                  0x8f014701e1de02a38e700385401ca904])
                (.branch 169
                (.leaf [
                  0x8e017e0120012a5d026d704c03423c0a03])
                (.branch 28
                (.leaf [
                  0x8f01d55802e1af7003472002ab423c3704])
                (.branch 55
                (.leaf [
                  0xde018f5d02472a02a38e70030a7ee103])
                (.branch 112
                (.leaf [
                  0xd50142012a018f2002abde58030a5d3c03])
                (.branch 10
                (.leaf [
                  0xd5012a01abde028f8e028576024c472003])
                (.branch 222
                (.leaf [
                  0x76015d01af8e02473c2a0320a38f03])
                (.leaf [
                  0xaf018f01ab42027e5be1038540760320474c032a5d3c036d58a38e04,
                  0xd501])
                )
                )
                )
                )
                )
                )
                )
                (.branch 40
                (.branch 192
                (.leaf [
                  0xbc01a49602851c0247705c038f0c2f03])
                (.leaf [
                  0xe1dea9032f8e7003c5bc5c4804750c965704a3851c4004391b188f04,
                  0x4701f2c902daa402])
                )
                (.branch 222
                (.branch 60
                (.leaf [
                  0x7601afa402a3262003c5485c038e702f1104])
                (.branch 92
                (.leaf [
                  0xc3010a012f20a303daa42d03b437819604])
                (.branch 47
                (.leaf [
                  0xc50176015d0a02b4c302474802daa4968104])
                (.leaf [
                  0x5d0a02c3af8e70041b2d8f03968137b4044711262004482ac5da04,
                  0xbc017601a4a302])
                )
                )
                )
                (.branch 27
                (.leaf [
                  0xdfbcc5035d48ab031170afd0049f81964c045b0a6d58048576374004,
                  0x8e01575402a9a4a303])
                (.branch 55
                (.branch 24
                (.leaf [
                  0xe101bc0147011c01f20c757e04a38e117004])
                (.leaf [
                  0x70471126049f2da403a38ec0031c5d0a7e0475570c8f04bc5c482a04,
                  0xf201e101dac502])
                )
                (.branch 93
                (.leaf [
                  0x9fb4c303c5a4420396754c6d044711262004d07685a9042f8eaf7004,
                  0xa301e1df02f2c902])
                (.branch 117
                (.leaf [
                  0xd020bc03a3a4a903c90a2d3c042f8edfaf042685115c0481dac51804,
                  0xe1019f0147483903])
                (.branch 159
                (.leaf [
                  0xdac52a03c90a58038f570c03df8e70af04a32f2620044248395c04,
                  0xd001471102e1aba903])
                (.branch 92
                (.leaf [
                  0x582f20036d1c4c03d53c2d6c0440c0a9a304c90cb4c304e10a968104,
                  0xab01f27e02daa402])
                (.branch 10
                (.branch 192
                (.leaf [
                  0x4701a48f02bcb42a03df8570031126202f04])
                (.leaf [
                  0x8eab02dac5a48f044c70c303df8576a904bc2a48390411262f2004,
                  0x4701f25702b4d502])
                )
                (.branch 112
                (.branch 218
                (.leaf [
                  0x58011ca902f2420c0339ab6c03])
                (.branch 57
                (.leaf [
                  0xa95802542d02f2200c039681a403])
                (.leaf [
                  0xbc200281963c03ab58a903575442f2042a18c548042d0c8f6c04,
                  0xa4011c01d5c002])
                )
                )
                (.branch 169
                (.leaf [
                  0x18da02112f2003966d4c8104f2425457042ac5394804c93c2d0c04,
                  0xbc018e017e6c02])
                (.branch 60
                (.branch 28
                (.leaf [
                  0xdfc502f257c003afd0a403262f582004])
                (.leaf [
                  0xafa402544c028576dfd004c0485740045b586d8e04a3262f2004,
                  0xc5011101f27e02])
                )
                (.branch 192
                (.branch 12
                (.leaf [
                  0x8501afa4025b4702541c0258dfd003])
                (.branch 47
                (.leaf [
                  0xd001960147017e1c026ca402b4544203])
                (.branch 45
                (.leaf [
                  0xbc01af0185015b1c0258dfd00320261103])
                (.branch 208
                (.leaf [
                  0x96016c012a012647027e1c5b035442b403])
                (.leaf [
                  0x9601850154420258df027e5b1c038f6ca4032047261104bc2ab403,
                  0xaf01])
                )
                )
                )
                )
                (.branch 12
                (.leaf [
                  0xa4a3025b474c03ab4839e104d0766d58048118dac5048e85401c04,
                  0xd5015401dfaf02])
                (.branch 72
                (.leaf [
                  0x542db403a3262003f281a48f04c9afc34c04d0766d580485118e2f04,
                  0xdf015b01])
                (.branch 129
                (.branch 47
                (.leaf [
                  0xd001ab0147015754021cc902d5c33903])
                (.branch 17
                (.leaf [
                  0xdf01ab01d5c3025754022dc902bc2a3903])
                (.leaf [
                  0xab0157015b2602542d02dfd0bc2004c3afc903472a3903a38e851c04,
                  0xd501])
                )
                )
                (.branch 32
                (.branch 180
                (.leaf [
                  0xe101a40185016c5739036d8e1c03])
                (.leaf [
                  0x8501afa402c9ab96037e6c2d036d5b1c8e0454425740042a39c3e104,
                  0xd501])
                )
                (.branch 142
                (.leaf [
                  0xbcda02c97602264702a4c5d0037e6c3903544257f2042a18b42d04,
                  0xd5014c01])
                (.branch 45
                (.leaf [
                  0x5b01dfc5bc03402602c3af4c035739e103a385111c04d076586d04,
                  0xf201ab01])
                (.branch 57
                (.leaf [
                  0xdf015b01da5402a3a402c9af4c0340b49603d076586d048526112f04,
                  0xf201])
                (.branch 87
                (.branch 208
                (.leaf [
                  0xab0147011ca3025b2f2603c3b42a03])
                (.leaf [
                  0xaf014701ab7602a4a302dfbcc5035b1c6d032ac3b4038526112f04,
                  0xd501])
                )
                (.branch 180
                (.leaf [
                  0xe101a3014701dadf024c1c02852f261104c56ca48f04d076586d04,
                  0xf201])
                (.branch 47
                (.leaf [
                  0xab014701d5d0024042026de19603a4f26c03c97e1c7604dac554c304])
                (.branch 197
                (.leaf [
                  0xf201e1af02d59602a3586d037e4cc9034711265b044085761c04])
                (.branch 28
                (.leaf [
                  0xbc01e1c302474202d5960226f202d0dfaf03ab6c5803da188fa404])
                (.branch 88
                (.leaf [
                  0xaf01960142018511027ee102474c02f2bc2a03da188fa4044054c303])
                (.branch 195
                (.leaf [
                  0xbc01a3019601180142ab02dfd0857604f26c8fa4045b47112604])
                (.branch 242
                (.leaf [
                  0xe1af02da1802a38540034cab96035b471103d076df6d04])
                (.branch 208
                (.leaf [
                  0x6c015401474202e17e5b03da182a03a3402603ab96c94c04])
                (.leaf [
                  0x2abc027e76021147026d5be103a48f18da04ab96c94c04a326854004,
                  0xdfaf02d56c02544202])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c93 :
    checkPm1HalfCert 244
      0x40002c4210a2910128a188048c03240613000399013851280a54519423400 10
      t_Table2Half_c93 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_93`. -/
theorem Table2Half_244_chunk_93 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x40002c4210a2910128a188048c03240613000399013851280a54519423400 10 c = true :=
  ⟨t_Table2Half_c93, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c93⟩

end ForbiddenDifferences
