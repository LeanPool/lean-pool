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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 19)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c86 : NatCert :=
  (.branch 220
    (.branch 27
      (.leaf [0xbc01afa0d0039681950376469f03])
      (.branch 12
        (.leaf [
          0xa1017601954702d046afa004b618819f04])
        (.leaf [
          0x767502b695188f04c3af46c904a0d04d6e0447a1ec2a04b4cb819f04,
          0xd01962d02f2e3bc03])))
    (.branch 107
      (.branch 150
        (.leaf [
          0xe501de015001c3b846031b0d02d9a73ed004])
        (.branch 31
          (.leaf [
            0x7c01d0a402c9c3b4039895a703503eec1b04])
          (.branch 85
            (.leaf [
              0x2d01de0d02e5d0a403c375ec1b0495d998a704])
            (.branch 27
              (.leaf [
                0xe501de01644602b895a40322d9d003819f7cf004])
              (.leaf [
                0xf09fde03b895a403ecc9b42d043ed998a70410e146c3047c0d812204,
                0x7501e5d002645002])))))
      (.branch 62
        (.branch 150
          (.leaf [
            0xd401e5bc02c3b802de180d03687af203])
          (.branch 129
            (.leaf [
              0xde01b8018e01e5bc022dc9027a680275cec303])
            (.branch 159
              (.leaf [
                0xe501c90195018e01640175ce02687a02b810e103])
              (.branch 31
                (.leaf [
                  0xd4011801bcf2027c687a03c9c3ceb404a495aab904])
                (.branch 185
                (.leaf [
                  0xd4018e01227c0264c3e103180d1003f2c9def004])
                (.branch 240
                (.leaf [
                  0xd401bc012d01687a020d2202a495aa03c3b4ce7504])
                (.branch 24
                (.leaf [
                  0xc901bc01b8018e012201e5687c0375d4f2ce0464e1c303])
                (.branch 117
                (.leaf [
                  0xc9018e0168016401bc9502a42d02e110b8030d7ce503])
                (.branch 124
                (.leaf [
                  0xbc0164012d01f2d4cec90410e1c303b8aa95a404])
                (.branch 195
                (.leaf [
                  0xde01d4012d01e5bc02220d02687af203aa95a403])
                (.leaf [
                  0x8e01e5bc022db4027a680264e1020d102203b8a495aa04cec9d4f204,
                  0xde01])
                )
                )
                )
                )
                )
                )))))
        (.branch 152
          (.branch 31
            (.leaf [
              0x7c5002ecc9c3b404d4a4c5da045c766e7304])
            (.branch 115
              (.leaf [
                0xd4018e01de0d0246e1022ddaa403c5c3ec2a04])
              (.branch 124
                (.leaf [
                  0xd4c902645c02b810e103daa42d03c5ec2ac304])
                (.leaf [
                  0xdec9f00350826e03ecdac52a0464554676042db4229f04b810e1c304,
                  0xe50d02d4a4028e5c02]))))
          (.branch 203
            (.branch 151
              (.leaf [
                0xeb01af2202dee3022aa1024755507c04])
              (.branch 235
                (.leaf [
                  0xde01760147018f8e022a0d02af5522e104])
                (.branch 85
                (.leaf [
                  0xe3018f0182010dde02658e89032aa16e03])
                (.branch 124
                (.leaf [
                  0xe301644d028f8902b8a1b5032a1f10e104])
                (.branch 225
                (.leaf [
                  0xa10173014d01898f020d76026547506e04])
                (.leaf [
                  0x8f8e8903b873f00382a04d030d22101f0464af46b5046550476e04,
                  0x7601e3de02a12a02])
                )
                )
                )))
            (.branch 235
              (.branch 42
                (.leaf [
                  0xde01af8e029776c9038fa4d00355819f9604])
                (.branch 159
                (.leaf [
                  0xe101da01c9014701d0c5028eaf5c03750c8f1b04])
                (.leaf [
                  0xe18ec39704c5bcd05c04daa42d180455229681048f750c1b04,
                  0x4701f2de02760d02b4afc903])
                ))
              (.branch 71
                (.branch 129
                (.leaf [
                  0xd0bc02c9af0275de0c03978eb5c304])
                (.leaf [
                  0xe18ef0af040dde9f18048975f20c0410221f960482c3b59704,
                  0xda01c97602bcb402d0a48fc504])
                )
                (.branch 159
                (.branch 101
                (.leaf [
                  0xd001c901758f02da4d2a03e110b5ca04])
                (.branch 143
                (.leaf [
                  0xc9012aec02af644d03ca10b5e104])
                (.branch 27
                (.leaf [
                  0xe5018e01c5d002896802b895d9ca0464afb503])
                (.branch 175
                (.leaf [
                  0xce01da6802102a02cad9c503750cec8904])
                (.branch 217
                (.leaf [
                  0xc90189011001e56e02645002752aec0c04])
                (.branch 42
                (.leaf [
                  0xc90195018e01687a02645002e5ced003b8cab503])
                (.leaf [
                  0xe18e02645002897a68da046ed05c4d0475ec0cce04b810b5ca04,
                  0xe501c901c59502])
                )
                )
                )
                )
                )
                )
                (.branch 101
                (.branch 42
                (.leaf [
                  0xe301a0018f017601b9968103decad0035546b5c904])
                (.branch 129
                (.leaf [
                  0xc301ded002a17502bc4dcaa704a046c9b504])
                (.branch 181
                (.leaf [
                  0xf001e301d0b9028f1802221f9675044dbcda03])
                (.branch 85
                (.leaf [
                  0xe301ca01c3da02a18f7503180dde03d0bcb9a704])
                (.branch 117
                (.leaf [
                  0xf001e3e102da1802a046c903d0bc4d030d10ca03])
                (.branch 202
                (.leaf [
                  0xe3017601b9b402f01f9603c3a046038f18da03])
                (.branch 150
                (.leaf [
                  0xe3018f017601c3a04603de180d03bca74dd004])
                (.branch 208
                (.leaf [
                  0xa101e3da02c9b4c3030d1802f0e11f1004])
                (.branch 225
                (.leaf [
                  0xa18f02c97602b9b4020d1802bca74dda04])
                (.leaf [
                  0xb9017601a18f0222b402f0de1f034da7dabc04c3a046c904100d1803,
                  0xe301])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 129
                (.branch 110
                (.leaf [
                  0xde018e017aec7503a7cad903c346c9b504])
                (.branch 161
                (.leaf [
                  0xde01bc01680146d002978e4d03cec3c90c04])
                (.leaf [
                  0xb8b5af03decad9d0042a1bec0c04978e7a03a046c9c304bc5c4da704,
                  0xe56802502d0275ce02])
                )
                )
                (.branch 217
                (.leaf [
                  0xb9aa75890446c3a09704182d506e042aec1b0c04557396b404,
                  0x1001af6402f2e3c903e57c8203])
                (.branch 27
                (.branch 151
                (.leaf [
                  0xde01d4016801bcaa02d0c5a4037c5522af04])
                (.leaf [
                  0xd0c5bcca0496aaa49504766873e5048ea0afb5044622557c04,
                  0xde01d48902b8820264f01f03])
                )
                (.branch 151
                (.leaf [
                  0x7c5522af04bcece3f20418da2d5004ce0cb9aa042ac5b6a704,
                  0x6801de7502a4d0025cd4a103])
                (.branch 175
                (.leaf [
                  0xb92d96038fd4f2ce04767368030d2a1f100418c5b6da048975ec0c04,
                  0x8201e3de02cabc02])
                (.branch 42
                (.branch 124
                (.leaf [
                  0xd0b902b56402e3d4c9ce04b88f95a404])
                (.branch 208
                (.leaf [
                  0xc901b80168018eb502e3d495036496735504])
                (.leaf [
                  0x968e027ab96803e3d4cec9045064738204b8a4958f04765546b504,
                  0xdeca02e5a002])
                )
                )
                (.branch 150
                (.branch 208
                (.leaf [
                  0x6801180d02c3b8b503e3d4f28904])
                (.branch 92
                (.leaf [
                  0xe5015001c3b84603f2896803de0dca03])
                (.branch 77
                (.leaf [
                  0xe5e302c3b84603897a688f04de0db503])
                (.leaf [
                  0xa0c34603de0d1803bce3c5037668e56e04a7b6cab5048f7af28904,
                  0xd401b8015001])
                )
                )
                )
                (.branch 143
                (.leaf [
                  0xc3a082b40476644d03ece3dec904227c7355044610e1b504,
                  0xf001ca011f0d02b9aabca704])
                (.branch 181
                (.branch 110
                (.leaf [
                  0xf2f002daec02221f7503c5e3d47a04])
                (.leaf [
                  0xbc4dd0037c7322032d1850037a75d4f204ceb9ec0c0495e3c5da04,
                  0xa4016801f01f02])
                )
                (.branch 12
                (.leaf [
                  0x7664554604a418b695041fe110b8047ac55cd004687c738204,
                  0xda018e01ca2202e5a1a003])
                (.branch 110
                (.branch 236
                (.leaf [
                  0xd401aa018e01ca0d026455f0034622101f04])
                (.leaf [
                  0xd2202cac5b6a7046446c303e3f2dec90410551fe104d47a897504,
                  0xb401daaa02f08e02])
                )
                (.branch 218
                (.leaf [
                  0xceb475030d10ca038ea05c03f2f0dec9047c228273041fe1465504,
                  0xd001b8a102647602])
                (.branch 208
                (.branch 240
                (.leaf [
                  0x950168010d01a12daa03e3d48903c3b4ec7504])
                (.branch 117
                (.leaf [
                  0xe3018e012dc902b89502687c0264e155030d181003])
                (.leaf [
                  0x64e1c303aa95180373687c03e3d4f289042db4c9ec04b8551f1004,
                  0xa1018e010d01])
                )
                )
                (.branch 236
                (.leaf [
                  0x82a002f055b80318aaa4950476645c4d0446221f100468e5737c04,
                  0xd4018e01ca0d02])
                (.branch 92
                (.leaf [
                  0xc3b47503e5688203f2f0dec904b895a4b90446557c03e122101f04,
                  0x8901502d020dca02])
                (.branch 117
                (.leaf [
                  0xdca022dc902a068e57c0418a4c595048264504d0410e1465504,
                  0xb801e3bc028ef002])
                (.branch 124
                (.leaf [
                  0x4d6402e3c9f2d4041fe110b80418aa2d03a7bc89ce04c5b695a404,
                  0xc301b901a101])
                (.branch 184
                (.leaf [
                  0xa08e02645002de180d037668e5032db4c903d4f27a8904bca7c54d04,
                  0x2201e3ce02])
                (.branch 24
                (.leaf [
                  0xa08ec303f2d4a103b9a7bcce04221fe103738268e504765546c904,
                  0xe301ca016401])
                (.branch 201
                (.leaf [
                  0x6801220d0264504d03a4a1e5037a89aab90410e11f820495c5b6a704,
                  0xbc018e01])
                (.branch 77
                (.leaf [
                  0xf0e1de03cec3b403a495e3036873e50346221f10047a89aab904,
                  0xd01a12d02])
                (.branch 185
                (.leaf [
                  0xd01f08e02cac5a103e3f2de0346c3a003767355640422101fe104,
                  0xd4018201])
                (.branch 225
                (.leaf [
                  0xb40195010d01502d02c57ad403e576736804aa89cebc04b6a7a4a104,
                  0xf201])
                (.branch 161
                (.leaf [
                  0x6801f08e020dde02c3b48203e3cebc890476645573044622101f04,
                  0x9501])
                (.branch 31
                (.leaf [
                  0x5001aaa702c3b4a003e3d47a0376736803b6c5a49504bccef28904,
                  0xca01])
                (.branch 137
                (.leaf [
                  0xe5012d01def002467602c3b48203c5b695a4040d2210035064557304])
                (.branch 115
                (.leaf [
                  0x8e01cebc02de0dca0346a0c303a42daa037ad4f2e304a7b695c504])
                (.leaf [
                  0x76466455047ad4e3f204ca0d221004e568a08204a7b6c59504,
                  0xa401f0de02c38e02bcceb403502daa03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c86 :
    checkPm1HalfCert 244
      0x5182a56114e281370849381e0c20614684930102120c04000240489013000 10
      t_Table2Half_c86 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_86`. -/
theorem Table2Half_244_chunk_86 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5182a56114e281370849381e0c20614684930102120c04000240489013000 10 c = true :=
  ⟨t_Table2Half_c86, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c86⟩

private def t_Table2Half_c87 : NatCert :=
  (.branch 101
    (.branch 144
      (.leaf [
        0xed01cb0149280261cad3d004a12a847504])
      (.branch 211
        (.leaf [
          0xe3019301280118dac0b1047584c32a04])
        (.branch 117
          (.leaf [
            0xca012819d003e3dab1bc040dea1803])
          (.branch 132
            (.leaf [
              0xea01ca1c02cbc0b1180449d0281904])
            (.branch 147
              (.leaf [
                0xca01b901e3c0028f18da03ea2819d004])
              (.leaf [
                0xed1c02c3ea02bcb9a70349281903180d2a03c0cbb1da04de61cad004,
                0xe301a18f02]))))))
    (.branch 203
      (.branch 109
        (.leaf [
          0xa901ebe302976102423c19032aa1028f668903])
        (.branch 151
          (.leaf [
            0x9001eba1022a1c02e3de6684043c194203])
          (.branch 102
            (.leaf [
              0xa901eb9d02908e022aa1027082023c28ea1904])
            (.leaf [
              0x49a9029d898e8f0461de1c03826eeb03423c28190470ed0d8404,
              0xea01a12a02e39002]))))
      (.branch 143
        (.leaf [
          0xece3c0de04827061c304aab9a7eb041ced0d6d04bc482a9304,
          0xea01ca01b1420249d6281904])
        (.branch 185
          (.branch 151
            (.leaf [
              0xe301d901191802f2932a036d1cde03d4a15cc504])
            (.branch 147
              (.leaf [
                0xe301ea19029dc002d9caa90382286d03185c2603])
              (.branch 192
                (.leaf [
                  0xea01a12a02edca1c03822819035c2670d904])
                (.leaf [
                  0x611cde0382c3a90318c52a0349708e6d04e3d4265c040dedcad904,
                  0x9d01f2a1022819ea03]))))
          (.branch 188
            (.leaf [
              0xc361c0038268eb7a042d19181b04ea0da997044975706d04,
              0xde9d022826028eed1c03d4a4a14204])
            (.branch 27
              (.leaf [
                0xaaa9a49504b18e6d900468eb896b04d628499704cad9d3d004,
                0xeae502de9d02d4c5480382706103])
              (.branch 107
                (.branch 147
                (.leaf [
                  0xd301c0012f01d9a4a903ea3c282d0419e5d6d004])
                (.leaf [
                  0xea3c2dec04c361847504a495d9a9041cde0d9004e5d6d3d004,
                  0xed01c0b102a7982f0328194903])
                )
                (.branch 167
                (.branch 151
                (.leaf [
                  0xe3d4022d1918036d1cde033c423903])
                (.branch 109
                (.leaf [
                  0x6101e3260242397ad4042d193c1804])
                (.branch 24
                (.leaf [
                  0xe3019d0142d402ed1c8e03c382706104d649e52804])
                (.branch 66
                (.leaf [
                  0xe3019dc002ed1c8e03d649e52604c382617004])
                (.branch 192
                (.leaf [
                  0x7a013c01ed1c0282706e0326d6e5032dea281904])
                (.leaf [
                  0x8261026e3c2d03e3d42603de1c0d3904c3b18e7004d61928e504,
                  0x4901edea029d7a02])
                )
                )
                )
                )
                )
                (.branch 66
                (.branch 112
                (.leaf [
                  0xe5019d01a91c02ece3c003aad6eb03182ada8904])
                (.branch 137
                (.leaf [
                  0xc0490282c36103edd91ca904d6e5d06d04])
                (.branch 237
                (.leaf [
                  0xe301c3016882029dc002492f2603aa2a18da04])
                (.leaf [
                  0x9d8e6dc004e58268eb0484c32ada04d697492604ca61d0d304,
                  0xaa01ece3022f1802d91ca903])
                )
                )
                )
                (.branch 211
                (.branch 42
                (.leaf [
                  0xeb01a4016d01c097a90366680290e3989504])
                (.branch 152
                (.leaf [
                  0xa901480128016ea402ecda3c2d046db1c0c304])
                (.branch 177
                (.leaf [
                  0xec01a4950284750268eb02283c022f2d6e03])
                (.branch 192
                (.leaf [
                  0xa4012801938402eb68023c95022f0c2d6e04])
                (.leaf [
                  0x6d28023c6802f266e3ec04daa49095040c7584c3042f2d186e04,
                  0xeb01a9970293483903])
                )
                )
                )
                )
                (.branch 24
                (.branch 237
                (.leaf [
                  0xa10149019d6802c3822803e3d4ce0c04])
                (.branch 109
                (.leaf [
                  0xc01d9a9029761ca03ece3ceeb04f293d4a104])
                (.leaf [
                  0x826802499728e504ec0c937504d9caa9d004d4d6a1eb0484c3617004,
                  0x9d01f2e3ce031c8e02])
                )
                )
                (.branch 147
                (.branch 208
                (.leaf [
                  0xc09702eb68022d3c022f2602da66e38904])
                (.branch 229
                (.leaf [
                  0xc066023c2d025c9d02d9caa9032f897a03])
                (.leaf [
                  0x9d6dc003ead6eb0328193c2d0482a99703d9ce5c260466897a6804,
                  0xca016e2f02e3daa403])
                )
                )
                (.branch 217
                (.branch 42
                (.leaf [
                  0x9d01e36602ea19e503c097490382906d03])
                (.branch 12
                (.leaf [
                  0xea019d9702829019034839c00349e5286d04])
                (.branch 192
                (.leaf [
                  0xaa01eae5028489022f6e820328193c2d04])
                (.leaf [
                  0x49e59703aa483903f290e3b1043cea192d04ec758966042882c36d04,
                  0x9d0184016e2f02])
                )
                )
                )
                (.branch 236
                (.branch 109
                (.leaf [
                  0x980161011901d4a402aa485c03ca97a99504])
                (.branch 151
                (.leaf [
                  0xd001840168011c1902d45c4803aaa49003])
                (.branch 208
                (.leaf [
                  0x8e0184016801aa9502d4b148030d1c9003])
                (.leaf [
                  0xe56e6803d4485c03d628194904caa90d1c04aaa49590048482617004,
                  0x9801b18e9d03])
                )
                )
                )
                (.branch 151
                (.branch 42
                (.leaf [
                  0xce0168660219eb02de6dd003a490d4e304])
                (.branch 212
                (.leaf [
                  0xd001aa018401686d023c2d19031cde6603])
                (.leaf [
                  0x3c192d031c6dde0368b6eb03c5daa49004660c758404395c48aa04,
                  0xd001a12f02f2e3ce03])
                )
                )
                (.branch 208
                (.branch 42
                (.leaf [
                  0xeb01666802908ec0032695d4e304])
                (.leaf [
                  0xebaa95031c0d39038475a103c38ec09004b14866da040c89e3d404,
                  0xf268022d3c022f2602])
                )
                (.branch 212
                (.branch 109
                (.leaf [
                  0xa9019866023c190261ca022d2aaa03])
                (.branch 237
                (.leaf [
                  0xc30149019d9802aa2a02826e68033c2d192804])
                (.leaf [
                  0xaa2d02846698033c2ac30382706e680449e5192804a9de1c0d04,
                  0xea019d8e02ca6102])
                )
                )
                (.branch 42
                (.leaf [
                  0xe3a490037a688203498e706d049d269598046166dec004ead6e5eb04,
                  0xce011901edcaa903])
                (.branch 102
                (.branch 195
                (.leaf [
                  0x95012da4025c9d2603eb19e5d6042fcab6a104])
                (.branch 214
                (.leaf [
                  0x9d01caa902908e023c2d02b6395c0382702f03])
                (.leaf [
                  0x8e6d9d033c2dea032fb6caa10470265c0390a49503821928e504,
                  0xa9013901ebce02])
                )
                )
                (.branch 109
                (.leaf [
                  0x39aa023c192d0361caeb03c5daa495045c487aa104260c899804,
                  0xa901b62f02f2e3ce03])
                (.branch 152
                (.branch 195
                (.leaf [
                  0x5c4802a42d6e03de0ded1c044919e5d604])
                (.branch 229
                (.leaf [
                  0xa9013c2d028e705c0361de1c03c548b1c004])
                (.leaf [
                  0x6ea4025c6102c0b1c5480428193c2d04498e70031cde0da904,
                  0xda018201edead603])
                )
                )
                (.branch 206
                (.branch 169
                (.leaf [
                  0xda900239b6029d8e7a0328192d0361702f03])
                (.leaf [
                  0x390dde038e497003da95a4b604822f7a031ced61ca04ea2d199004,
                  0xa10128019d6802])
                )
                (.branch 144
                (.branch 161
                (.leaf [
                  0x3901ed7061030c3c029d89680328492603])
                (.branch 38
                (.leaf [
                  0x7a4802ed846175046e3c3903cab668eb04])
                (.leaf [
                  0x84b602e5d64928046e0c2f03485c390375ed6170047a89eb6804,
                  0x9d013c01caa902])
                )
                )
                (.branch 161
                (.leaf [
                  0xde611c03689d02ea3c2819040ded7003e30c89260439c0b1c304,
                  0x8201da95028e4902])
                (.branch 218
                (.leaf [
                  0xf2750c036e395c03a90dea0361822f7004d628492604cade1ced04,
                  0xeb19028e9d02])
                (.branch 235
                (.leaf [
                  0xc5485c033c282d03a90d1c03702f4926048475de0c0439c3b1c004,
                  0x8e01f2a402])
                (.branch 112
                (.leaf [
                  0xea3c2d031cdea903c5b6a49504e52819d604aa7a483904890cf2e304,
                  0xc09d02])
                (.branch 169
                (.leaf [
                  0xf2e302d62819e504618475036e3c2d0c0448c5395c042f8e897a04,
                  0xb6019d01])
                (.branch 12
                (.leaf [
                  0xc04902a495b603ed611cca047a9d8e032819e5d6045c4839c504,
                  0xea01826802])
                (.branch 57
                (.leaf [
                  0x8e4902a42d029d950275ed0282612f03f2e32689041928d6e504,
                  0xea01ca6802])
                (.branch 227
                (.leaf [
                  0xd6aa02c382020dca023c6e68038e492f037561ed1c042dea281904,
                  0xb6019d01])
                (.branch 117
                (.branch 229
                (.leaf [
                  0xca01b19d8e033c95022d2f025c48c503])
                (.leaf [
                  0xb18e02ca0d028268025c48c5033cea2819049d2695032f2d6e03,
                  0xd6a402])
                )
                (.branch 214
                (.leaf [
                  0x48016e3c2d03840d025cb6c50382612f038ec3b1c0049d68897a04,
                  0xf201ca01])
                (.branch 47
                (.leaf [
                  0x5c01c384029d6802aa95a4031c0dedde043c1928ea0448c5b1c004,
                  0xf201e501])
                (.leaf [
                  0x8261c38404aa7a485c04edde1cca04491928e5049d8eb1c004,
                  0x6801ea0d022689f2036e2d3c03c5b6a49504])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c87 :
    checkPm1HalfCert 244
      0x43c2846594c291242069221a9c21404216962100003041200a5401b003000 10
      t_Table2Half_c87 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_87`. -/
theorem Table2Half_244_chunk_87 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x43c2846594c291242069221a9c21404216962100003041200a5401b003000 10 c = true :=
  ⟨t_Table2Half_c87, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c87⟩

end ForbiddenDifferences
