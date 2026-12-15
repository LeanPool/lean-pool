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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 7)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c43 : NatCert :=
  (.branch 100
    (.leaf [
      0x3c182d9f040d39ab420422932a84047ad4485d04f20cec1b04,
      0xe3da02a6a10275542b4c04cecbc5d904])
    (.branch 13
      (.branch 122
        (.leaf [0xf001ce0146e15554042d3c9603])
        (.branch 206
          (.leaf [
            0xf001daee02887902a12d02e154465504])
          (.branch 212
            (.leaf [
              0xf00120013c2dec0346cde1038896795504])
            (.branch 236
              (.leaf [
                0x4801dccdf00388795c035d54465504])
              (.branch 72
                (.leaf [
                  0x20013c2d02eb887903f2755403eedccd5504])
                (.branch 205
                (.leaf [
                  0xe3017901750165f202da3c96035d2d547b04])
                (.branch 84
                (.leaf [
                  0xe301a10188013c9602dceeeb032079654704])
                (.leaf [
                  0xa175f203f0dceb037b3c2d5d048896e15504cbeec5da045c79476504,
                  0xe30146012001])
                )
                ))))))
      (.branch 72
        (.branch 34
          (.leaf [
            0xeb015bcd02f21b0cec0490887903b54c97a604])
          (.branch 85
            (.leaf [
              0x3c01ebd902f2900297a90284756d032dec1b0c04])
            (.branch 76
              (.leaf [
                0xf2013c01dccd028879eb032d1b0cec049485eea904])
              (.branch 159
                (.leaf [
                  0xec01b501cda9ee0379200284751b0c04a6ebd9dc04])
                (.branch 166
                (.leaf [
                  0xf201ee0179013c01847554036d9081032dec1b0c04])
                (.leaf [
                  0xb59485033c2d02ebdcd9ee0484755b6d04f21b0cec0497a9887904,
                  0x5401908102cd2002])
                )))))
        (.branch 122
          (.branch 150
            (.leaf [
              0xb501a90154012a017e5b4603312e2b03])
            (.branch 225
              (.leaf [
                0x40012d9f02ce840c03164c3d2b04])
              (.branch 61
                (.leaf [
                  0xa901ce84ab032d2a0c0355312203])
                (.branch 132
                (.leaf [
                  0xb501a901f090023c2d9f0316554603])
                (.branch 85
                (.leaf [
                  0xce01a90193012b016d90023c2d2a0c04])
                (.branch 43
                (.leaf [
                  0xa9019301f04302906d4603ce3c0c03])
                (.branch 70
                (.leaf [
                  0x9301ceab0281f02e032d2a0c3c04])
                (.leaf [
                  0xb54302a9ab023c2d2a0c04907e5b4c0440312293046d819f2e04,
                  0xce011601f05402])
                )
                )
                )
                ))))
          (.branch 147
            (.branch 166
              (.leaf [
                0xee01ce016d012b9f0266dae3033c2d187b04])
              (.branch 46
                (.leaf [
                  0xe301d9017b18da03cd46a9ee0465ce5c4704])
                (.branch 220
                (.leaf [
                  0xe3014647027bab66032b204c033c182d9f04])
                (.branch 70
                (.leaf [
                  0xf0012b2002e366ab03d9655cce043c2dda1804])
                (.branch 71
                (.leaf [
                  0x9701eeda022bab02eb43b5039f6d7b031866f003])
                (.leaf [
                  0xdae3ee037b66ab03202b4c033c182d9f045cd9ce65045543cdf004,
                  0x6d01ebb502a99702])
                )
                )
                )))
            (.branch 85
              (.branch 27
                (.leaf [
                  0xeb016d01a99702d4c590032bd93d03])
                (.branch 197
                (.leaf [
                  0xf201eb016d01a997023c2d0c032b753d03])
                (.branch 101
                (.leaf [
                  0xe301cb01a1013d017b18da90042b75842a04])
                (.branch 117
                (.leaf [
                  0xebd90290e30297a902395c023cda2d1804])
                (.branch 123
                (.leaf [
                  0xebe302a99702cb3902422b3d035ca1d903])
                (.branch 66
                (.leaf [
                  0xcb019701846d02ecebe303a9d902182ada03])
                (.branch 236
                (.leaf [
                  0xa99702846d02d45c02189002d92b3d03])
                (.branch 212
                (.leaf [
                  0x6d01a997026684022b3d023c182d2a04])
                (.branch 42
                (.leaf [
                  0xeb01a9970266e302cbd9ce03906d3d03])
                (.leaf [
                  0x9701392b02a9a102906d3d033cda182d04cecb5cd904660ce38404,
                  0xf201eb01])
                )
                )
                )
                )
                )
                )
                )
                ))
              (.branch 123
                (.branch 166
                (.leaf [
                  0xeecb02e1e30240960242392b1604])
                (.branch 217
                (.leaf [
                  0xe30196018501cd5b022e20970342391603])
                (.branch 205
                (.leaf [
                  0xe301960165423903b58594034c3d2e2b04])
                (.branch 46
                (.leaf [
                  0xe301cb01a1016501169602a99485ee045b475c03])
                (.branch 92
                (.leaf [
                  0xeb012001a94002f096e197042b164c3d04])
                (.branch 61
                (.leaf [
                  0xcb01a101e3e1024739029485ee0365dca903])
                (.branch 151
                (.leaf [
                  0xcb01a10140015b4702ebe3ee0339162b4204])
                (.branch 169
                (.leaf [
                  0xf001e301cb9602b5eb02204c024239162b04])
                (.branch 22
                (.leaf [
                  0xcb019401f04002e3e10265472003b5a1eb03])
                (.leaf [
                  0x8501a1eb02209402e18896034239654704f0dc40ee045b4cb52b04,
                  0xe301cb01])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 240
                (.branch 27
                (.leaf [
                  0xc501a988025dd4022b94228504b54c5b4604])
                (.branch 71
                (.leaf [
                  0x1601cbc502b59485035dda84036c75222b04])
                (.branch 93
                (.leaf [
                  0xcb01b501880120ecc50375164c03a922948504])
                (.branch 43
                (.leaf [
                  0xe301cb01a10146018865a9033cdaec03ce5cd4c504])
                (.branch 92
                (.leaf [
                  0xa901847502ec20da0346164c033c2d6c2204])
                (.branch 236
                (.leaf [
                  0xd401b5018401a98802164c5b032294854604])
                (.branch 34
                (.leaf [
                  0xe3018801b5a102cbda025b4c160365ced4c504])
                (.branch 197
                (.leaf [
                  0xb501880175013c2d02a99485035b4c461604])
                (.leaf [
                  0x2001b5a10284e3da03a99485033c2d6503164c5b4604cecb6c7504,
                  0xd4018801])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 132
                (.branch 101
                (.leaf [
                  0xe1016c0118cb0294b502eecd16039f903d4604])
                (.leaf [
                  0xe1a9dccd049f903d880442473c2d04eed45cd90494a6974604,
                  0x2001ebb502161802cb6cf2ec04])
                )
                (.branch 159
                (.branch 101
                (.leaf [
                  0xb501ab01eeda02752a1603cd3143e104])
                (.branch 92
                (.leaf [
                  0xeb011601aba902da2002e14331030c7566ec04])
                (.branch 236
                (.leaf [
                  0x5d01d97902421602cda93103b5a6dc4304])
                (.leaf [
                  0x20dac50347cda9030c7542ce045d6631430416392a1b04a6ebd9dc04,
                  0xee01e1b50279ab02])
                )
                )
                )
                (.branch 92
                (.branch 150
                (.leaf [
                  0xeb01f27e6c03a9314603202e2b03])
                (.branch 46
                (.leaf [
                  0x7e011601ecda02a9224603f20c756c04])
                (.branch 108
                (.leaf [
                  0xeb01da2002e1a931034c3d974604])
                (.branch 61
                (.leaf [
                  0xf201da01ab013122e1a9042d0cec03])
                (.leaf [
                  0xa997ab032dda3c0320f20cec046d9046e10416752b4c044340312204,
                  0xeb016601817e02])
                )
                )
                )
                )
                (.branch 117
                (.leaf [
                  0xb5d9dca6048118c5da049794854604393c2ee1048879476504,
                  0x2001ebe3022d905d03a9eecd03])
                (.branch 225
                (.branch 32
                (.leaf [
                  0xeb016601cbd4024042021685ee03a15d2d6c04])
                (.branch 66
                (.leaf [
                  0xeb7902cb6c024ca6025dda18039485ee03])
                (.branch 93
                (.leaf [
                  0xf201eb019401c5cb024779021685ee034c3da603])
                (.leaf [
                  0x47a10266da18c5044085ee034c3da6036c2d2b16040cd4ce6504,
                  0x9401f2cb02eb7902])
                )
                )
                )
                (.branch 93
                (.branch 166
                (.leaf [
                  0xee0142c5026d2202f21beccb0479169603])
                (.branch 217
                (.leaf [
                  0xcd018501966d022e9702421602f2ec1b2004])
                (.branch 32
                (.leaf [
                  0xcb014201a9ee026d9602b5ebdc0388851603])
                (.leaf [
                  0x4742024cb53d03f2cb1bec0494226d960416dccdee042e79889704,
                  0xeb01c501a98502])
                )
                )
                )
                (.branch 61
                (.branch 236
                (.leaf [
                  0xd401cd018501180179dc02319422a904])
                (.branch 197
                (.leaf [
                  0xf20185017947022d0c1b03319422a904])
                (.branch 27
                (.leaf [
                  0x8501d4ab02cd310279dc029422eea904])
                (.branch 212
                (.leaf [
                  0xcd01850179016c012a182d0331a9942204])
                (.leaf [
                  0xabe3027965dc03cb183903a12d2a47046cf20cce049422eea904,
                  0xda018501cd3102])
                )
                )
                )
                )
                (.branch 101
                (.branch 43
                (.leaf [
                  0xe301cbee02a196024346cd031890da03])
                (.branch 70
                (.leaf [
                  0x96012e012aa102e36cab0318dacb8104])
                (.branch 129
                (.leaf [
                  0xee01ab015401a12a02b585025bcd160343319403])
                (.branch 144
                (.leaf [
                  0xb501cb54022aa102ab940216eecd0343402203])
                (.branch 34
                (.leaf [
                  0xe301cd01b501ab2e02da18cb037ea102165b4c03])
                (.branch 22
                (.leaf [
                  0xe301b5017ea102ab9402cb54da034031432e04])
                (.leaf [
                  0xeecd02e36cab032aa102b58594037e5b4c0318dacb032e43314004,
                  0x96015401])
                )
                )
                )
                )
                )
                )
                (.branch 108
                (.branch 166
                (.leaf [
                  0x4201967902ee31022a180254d4da03])
                (.leaf [
                  0xb59485032a18da035b7947034c202e9704d4ebdcd90431cda94604,
                  0xee01968802544202])
                )
                (.branch 46
                (.branch 203
                (.leaf [
                  0xe30194017e01165b02a12a47038522a94604])
                (.branch 238
                (.leaf [
                  0x1801f254025b7e0296ce0c0347a12a1b04])
                (.leaf [
                  0x96940216cd5b0318dac5030ce3ced4048522a94604a1ec2a1b04,
                  0x7e01d9470254f202])
                )
                )
                (.branch 70
                (.branch 197
                (.leaf [
                  0xf201960188013c012d012b011b010c01])
                (.branch 27
                (.leaf [
                  0xdc01d901d401ab019601880181012b01])
                (.branch 236
                (.leaf [
                  0xdc01d901d4018801810142012b011801])
                (.branch 212
                (.leaf [
                  0x88012b20026696023c2d2a1804])
                (.leaf [
                  0xa101e3660288d9023c8196032b3942ab0420f20cce042a2d18da04,
                  0xdc01cb01])
                )
                )
                )
                )
                (.branch 150
                (.branch 71
                (.leaf [
                  0xee8502f27e0218c502b5ebdc0354312b03])
                (.branch 197
                (.leaf [
                  0xb501f21b0231eb02a985a6037e5b2b03])
                (.branch 43
                (.leaf [
                  0xf201181b02eeebd4e304a9a6cddc04])
                (.branch 212
                (.leaf [
                  0x31012a01b58502201b1803cda95ba604])
                (.leaf [
                  0x85017e0154420231ee022a183903b5dcd9eb0420f21b035bcda9a604,
                  0xe301])
                )
                )
                )
                )
                (.branch 197
                (.leaf [
                  0x47a602403122033c2d0c1b047988eb4304979485a9044c5b162b04,
                  0xb5016d01f27e02])
                (.branch 43
                (.branch 205
                (.leaf [
                  0xf20118013c0c02dad49003ece3661b04])
                (.branch 236
                (.leaf [
                  0xd4016d01884302189002a997a6dc04])
                (.leaf [
                  0xeecb02906d0266f20243ebdc0347a988a6043cda181b040ccee3d404,
                  0xa1019701])
                )
                )
                (.branch 71
                (.branch 34
                (.leaf [
                  0xcb011601ebb502ab97027ef20c0390da1803])
                (.branch 220
                (.leaf [
                  0xab0185017e01cb540231940218819003660cf203])
                (.branch 49
                (.leaf [
                  0xab016d011601f27e0c03b5978503da18cb8104])
                (.branch 129
                (.leaf [
                  0xab015401ee160243eb020c6602b597859404])
                (.branch 102
                (.leaf [
                  0xeb01cb017e0140016d900216ee02b597948504])
                (.leaf [
                  0xeb01ab015401906d0216ee024340020c7ef20318dacb03b597948504])
                )
                )
                )
                )
                )
                (.branch 27
                (.leaf [
                  0x54d402b58594037943ebdc04906d5b4c04d9314022048897a6a904,
                  0xab018101eecd02])
                (.branch 34
                (.leaf [
                  0x42160218dacb03978879ab04b5a6a1eb044c7e5b9004ce0cf2d404,
                  0xcd01ece302])
                (.branch 212
                (.leaf [
                  0xb5859403665b02cd4031032d2a181604798897a9044c20a64304,
                  0x6d01ec3c02])
                (.branch 205
                (.leaf [
                  0x790118da02b594d9033c39ab03f2544266042d2a0cec044c7e819004,
                  0xe3018501])
                (.branch 217
                (.branch 66
                (.leaf [
                  0xe3017e019785022aec026d5b02182002])
                (.leaf [
                  0x9785027e5b024320023c39ab036d8190032d162a180466f20cec04,
                  0xe3015401])
                )
                (.branch 236
                (.leaf [
                  0x5442028597021881028879160331a9400394b5a643046d905b4c04,
                  0xdc017e01])
                (.branch 66
                (.branch 166
                (.leaf [
                  0xe301cb016d017e790231ee022a18da03])
                (.branch 151
                (.leaf [
                  0xe301cb017e016d5b0231ebee032a18da03])
                (.branch 238
                (.leaf [
                  0xb50188017e012a18022079026d5b4c03])
                (.branch 121
                (.leaf [
                  0xe301cb0131016d4c022a18da03b5859403])
                (.branch 148
                (.leaf [
                  0xe301dc01cb017e5b4c0388eb022a18da03])
                (.leaf [
                  0xe301cb017e0131012a018885a903dcb5eb036d4c5b032018da03])
                )
                )
                )
                )
                )
                (.branch 76
                (.leaf [
                  0x3901948502dcda028879eb03cbf20cce04183c2d2a043140a9ee04,
                  0xe301a101])
                (.branch 121
                (.leaf [
                  0xa1016d013c392a03b5a685940466e3f20c045440310318da2dcb04,
                  0xee01ce01])
                (.branch 166
                (.leaf [
                  0x7e013c0166e3021639026d90810354403103cbce0cf2042a2d18da04,
                  0xee01])
                (.branch 218
                (.leaf [
                  0xce01946d02165b0239ab02eba1b5030cf27e0340433103889785a904])
                (.branch 242
                (.leaf [
                  0xee0188016d5b023c39ab03b5ebdc03434031032d181603979485a904])
                (.branch 49
                (.leaf [
                  0x20016ddc027ea102e3abce03165b02cb188103888597032a2d0c03,
                  0xb501])
                (.branch 24
                (.leaf [
                  0xee01ab8802a17e026d5b025440020ccee303b543dceb04979485a904])
                (.branch 169
                (.leaf [
                  0xe301cb017e0166540220ce02163902ebb543036d9081033c2a2d0c04])
                (.branch 12
                (.leaf [
                  0xee01a10181013901ab9794035440025b906d03ebdc43b50416888503])
                (.branch 220
                (.leaf [
                  0xa1018101540194200288850239cb02e366ab035b7e90033c2a2d03])
                (.branch 45
                (.leaf [
                  0xee0139016d5b02ce2002814002eb88430366abe303b585979404])
                (.branch 133
                (.leaf [
                  0x5b012001ebe302cb54022aa1026d8102397e024366023cabce03])
                (.branch 171
                (.leaf [
                  0xee012001817e022a160254cb02ebb5a1034340026d905b03])
                (.branch 67
                (.leaf [
                  0xa1019701eee3023cce025b7e0254cb02162a39036d908103])
                (.branch 129
                (.leaf [
                  0xee01a1015b01ce200254660288eb029794b503392a1603])
                (.branch 91
                (.leaf [
                  0xa1018801eecb02544002972094033c392a03ebe3ce03])
                (.branch 235
                (.leaf [
                  0xcb017e0166013c016d900297209403405402162a3903])
                (.leaf [
                  0x8801eecb0266e3027ea1023cce024054026d900220979403162a3903,
                  0xb501])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c43 :
    checkPm1HalfCert 244
      0x5580a1610682000200a4280d901324e203070383011cd32026c0509403000 10
      t_Table2Half_c43 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_43`. -/
theorem Table2Half_244_chunk_43 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5580a1610682000200a4280d901324e203070383011cd32026c0509403000 10 c = true :=
  ⟨t_Table2Half_c43, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c43⟩

end ForbiddenDifferences
