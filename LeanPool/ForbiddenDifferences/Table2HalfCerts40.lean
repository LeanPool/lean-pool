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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 40)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c177 : NatCert :=
  (.branch 123
    (.branch 151
      (.leaf [0xb201a19302473942035bd3c42b04])
      (.leaf [
        0x9a65470393c3b403e220b282042b0d394204c45bd34c04881fe11004,
        0xcf014d01a196022ed6b503]))
    (.branch 76
      (.branch 27
        (.leaf [
          0xe201b201b101890188015d01580148011f01])
        (.branch 72
          (.leaf [
            0xf201e201b401b201880158013c012d010c01])
          (.leaf [
            0x2d42a1031839f803e2ce6589041f10932a04d504b4b1043c0c6c5d04,
            0xf201e101b2a702885802])))
      (.branch 177
        (.branch 211
          (.leaf [
            0xc901f875025d5402653c2d1b041096438404])
          (.leaf [
            0xeac97303a1d6b50320f889a70465e247c4041096438404193c2d1b04,
            0x5d010d01824d02de755403]))
        (.branch 13
          (.leaf [
            0xe28882e1045d3a544f04a748a14704c919b49604208965ce04,
            0xd67302f24d02c3f875032d3c2503])
          (.branch 180
            (.leaf [
              0x101fd603896cf203583a252004e1cf6d4f042be2d3c4045d57394804,
              0xa1016501dec0024da74703])
            (.branch 225
              (.leaf [
                0x586c750318d59f036547422d04b2203a2b0489ce0cf2042584665d04,
                0xc901a1014da7029a7302])
              (.branch 93
                (.leaf [
                  0xd6b5b2c404f2421bc9044d70d382046d1f2ede041097887304,
                  0x967502c39a9f03e2204703])
                (.branch 16
                (.leaf [
                  0xce658920046d58de7504c447d3a70404ea3ab2046c570cf204,
                  0xc901a1014d01f8d5022b7e9f03])
                (.branch 222
                (.leaf [
                  0x20e23a2504ce89a7480419ea3c040465978273042d2a1b4704,
                  0xc301a1018196024d704f03])
                (.branch 58
                (.leaf [
                  0x732ec903f88918810465472d03cf1f752a04969f829704a7f20c1b04,
                  0x4d01cec302a1b502])
                (.branch 117
                (.branch 46
                (.leaf [
                  0xea019a0182b2024d1802c44765e204])
                (.branch 234
                (.leaf [
                  0xc4019a01824d022520024839654704])
                (.branch 130
                (.leaf [
                  0xd6019a012501c9c40248394703182d3c03])
                (.leaf [
                  0x484d029a978803c4b5b2d6043c3925039f182d190420e2654704,
                  0xd301c90190814f03])
                )
                )
                )
                (.branch 207
                (.leaf [
                  0x4d8202a75493032e252b2d044765e22004043c0c1b04198873d304,
                  0x8901ead60239c30296a102])
                (.branch 37
                (.branch 242
                (.leaf [
                  0x6d0118019a4702d6b5c40382195e4f04])
                (.leaf [
                  0x4d8202f8896c0347c4a1a704ea18199f0465ce0c1b0481905e4f04,
                  0x9a01d66d02c9b502549302])
                )
                (.branch 159
                (.leaf [
                  0x9384704f0420d3b2890448394d4704665843c9041b0cce6504,
                  0xe201ab012a01574202d6b5c403])
                (.branch 132
                (.branch 234
                (.leaf [
                  0xc0019a016c01c44d02206547031f574803])
                (.leaf [
                  0x4d42f2039a889703c4b5b2d304481857c0042d901f1904e273476504,
                  0xd6013c0120016c5e02])
                )
                (.branch 115
                (.leaf [
                  0x541f934204f8896c66043c2d182a042b57394804a7f20c1b04,
                  0xce01a1015b584d03c3c0b503])
                (.branch 31
                (.leaf [
                  0x418ead504ce896c034da74703b5c9c0c304b22be2d3040c66f21b04,
                  0xf801a1019a6502585b02])
                (.branch 43
                (.leaf [
                  0x89f8661804473cce65046d90c3c00443888296040ca7f21b04,
                  0xd6d50293a102974d5803])
                (.branch 27
                (.branch 130
                (.leaf [
                  0x9a01ea5802895402c4d6022e485703])
                (.leaf [
                  0x90816d03e2b289035743489604b5d3705b049788ea58045e4fd62e04,
                  0xc401ab019a015401])
                )
                (.branch 201
                (.branch 71
                (.leaf [
                  0xd60182016c0154890218f8d503046d908104])
                (.branch 72
                (.leaf [
                  0xd6019a015401e220d30390814f036d5e5b8204])
                (.branch 79
                (.leaf [
                  0xf801a10165015be2022a183903d3a7208904])
                (.branch 130
                (.leaf [
                  0xf801d6019a015401a16c02041839032aa78903])
                (.leaf [
                  0xe25b02d6a1029a650290d56c034d2a183904816d5e0404d3a7208904,
                  0xf8015401])
                )
                )
                )
                )
                (.branch 72
                (.leaf [
                  0x5e81023c2d0c0320e2975804906d4fc304d35b708204b2d619ea04,
                  0xc4b5029a8802f25402])
                (.branch 79
                (.leaf [
                  0xe2d35b032d2a1803ab9796880465423c3904c4b5a7a1040cce208904,
                  0xf80143017ef202])
                (.branch 144
                (.branch 101
                (.leaf [
                  0xf801ab015401d3a1024d2a0243b2b503])
                (.leaf [
                  0xb24302704d97030c576603a1c4d6b5043c392a4704d3e2208904,
                  0xf8019a015401ceab02])
                )
                (.branch 234
                (.leaf [
                  0x54a702827065032e4320036ca17e9304392a4d4704890c665704,
                  0xc401c00196ce029a5b02])
                (.branch 101
                (.leaf [
                  0x5e5b580318f8c0034d2aa7032e19d3b504816c7e9304960443d504,
                  0xb201ab01a101c35402])
                (.branch 108
                (.branch 211
                (.leaf [
                  0xc00196012a015442020418029a97c303])
                (.leaf [
                  0x201802425402e2c45b03d6b20403c02e88032aa74d4704b570829704,
                  0x9601c39a02])
                )
                (.branch 150
                (.leaf [
                  0x54f202422e027e70c30358e25b03188920032a394d4704a7b2b5d304,
                  0xc0019a01d6c402])
                (.branch 195
                (.leaf [
                  0x4d5b02f2a7a10318818903ab885819042e4257660420e247d304,
                  0xb2012d015ed602])
                (.branch 46
                (.branch 167
                (.leaf [
                  0xe201d5019a01820170015b01580118010401])
                (.branch 242
                (.leaf [
                  0xc4019a0182015801180104b2027047e25b04])
                (.branch 91
                (.leaf [
                  0xf801ce01b201a10154011804d5032a0c8903])
                (.leaf [
                  0x7e015801f8180254930282704d0304b2d503c4a147e2042a0c8903,
                  0xce019a01])
                )
                )
                )
                (.branch 137
                (.leaf [
                  0x2d01824d02d6c4a10358ab19030443d503473c394204705b6d5e04,
                  0xc0019a019301])
                (.branch 71
                (.leaf [
                  0xb543026d588103ab9782037e0cf2570419d6b20404f8d566c004,
                  0x1801935402])
                (.branch 130
                (.leaf [
                  0x5401d6c402cec0027e2da1033c043918042a0c93a70442f2665704,
                  0xf8019a015801])
                (.branch 192
                (.leaf [
                  0x544202e2582003d6d3c4a1043c2d041904937e705b044da72a0c04,
                  0x9a01])
                (.branch 66
                (.leaf [
                  0xa72a027e705b03f8d51803d6046d5e042097e25804b5c4d3b204,
                  0x9a8802])
                (.branch 88
                (.leaf [
                  0x9a015401d6ce027e70022a3902d3c4b5a104043c182d040c93f2a704,
                  0xf801])
                (.branch 167
                (.leaf [
                  0xd601810143d502ab19025739029a978803705b6d5e042d3c180404,
                  0xe201])
                (.branch 4
                (.leaf [
                  0xb501ab017e0154014dc402ce20029a8897032aa193f204705be2d304,
                  0xf801])
                (.branch 211
                (.leaf [
                  0xab014301937e029a9702542d026d5e81033c2a1839040cf2576604,
                  0xf801])
                (.branch 242
                (.leaf [
                  0x4301e2c402ab39022d183c039a9788036d5e705b04b5b2d61904])
                (.branch 24
                (.leaf [
                  0xe2015401abce0243b202937e0c03d6b5c4a1049a9788036d5e705b04])
                (.branch 91
                (.leaf [
                  0xa101810197ab02545702f8d53903b24320038819d6032a0c2d3c04,
                  0xce01])
                (.branch 214
                (.leaf [
                  0xab019a015401938102e220024d7002436602577e39033c2d2a0c04,
                  0xf801])
                (.branch 12
                (.leaf [
                  0xab01810154014301e2c4a103f8d53903706d5e039a97880319b5b203])
                (.branch 57
                (.leaf [
                  0xce018101c4a1029a8802664302542d02706d5e0319b2b5039720e203])
                (.branch 112
                (.leaf [
                  0xc4015401ceab0281f8022aa1029a8802b2200257664303192d3c03,
                  0xd501])
                (.leaf [
                  0x4dc402575466039a8897036d815e0319ab3c032043b2032d7ea103,
                  0xb501f8d502e2ce02932a02])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c177 :
    checkPm1HalfCert 250
      0x10404064068c2190036088284c90316482930606990b18c16006c218b013010 11
      t_Table2Half_c177 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_177`. -/
theorem Table2Half_250_chunk_177 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x10404064068c2190036088284c90316482930606990b18c16006c218b013010 11 c = true :=
  ⟨t_Table2Half_c177, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c177⟩

private def t_Table2Half_c178 : NatCert :=
  (.branch 220
    (.leaf [
      0xc3af46c904a18ff27504a0d04d6e04b418819f04ec2a0c1b04,
      0xe30196f802472d02760dcf03cbbcb69504])
    (.branch 235
      (.branch 159
        (.leaf [
          0xda01c9014701e18eaf03d0c58f5c04750c2a1b04])
        (.branch 27
          (.leaf [
            0xde01c5bc02afa40297968e037655810322cfd003])
          (.branch 42
            (.leaf [
              0xf8de02afd002978e8f037655c903cba4819604])
            (.leaf [
              0xe1c38e9704cbbcd05c0475f8decf040cc9b49604c5da188104,
              0xf2014701760d02a48f2d03af552203]))))
      (.branch 151
        (.branch 167
          (.leaf [0xde01d4e302502d18037c55228104])
          (.branch 203
            (.leaf [
              0xafa102f8e3de032a22027c55504704])
            (.leaf [
              0xcebcd9d0040c75d4f204182a5caa042dec1b4704a4dac5b604,
              0xb96802e3def803afa150038122557c04])))
        (.branch 71
          (.branch 129
            (.leaf [
              0xf601c901d0bc0275de0c038eafb5c304])
            (.branch 207
              (.leaf [
                0xaf012e01bc890282c302a48fc50396cb0cb404])
              (.branch 150
                (.leaf [
                  0xf2017601c3af02c5bcd00389188f03de2e0db504])
                (.branch 159
                (.leaf [
                  0xda01c901d0c5028eaf02f610e1b504750c898f04])
                (.leaf [
                  0x8222d003de2e0db504c58fda1804f6101fe1040cc9b4c304,
                  0xbc017601a4cb02f08eaf03f88975f204])
                ))))
          (.branch 203
            (.leaf [
              0x4d82506e0422bb0dcf0446afa0b5042e73557c04b8101fe104,
              0xa18f02766402e3def8032af6f003658e8903])
            (.branch 129
              (.branch 161
                (.leaf [
                  0xde018e01f64602686502bc4dd003c9c3ce0c04])
                (.branch 62
                (.leaf [
                  0xf601de01b8018e01e5bc022dc902687a6b0375cec303])
                (.branch 92
                (.leaf [
                  0xf601e5015001de750268ca02b846c3032dc9ec0c04])
                (.branch 12
                (.leaf [
                  0xf601b801e5d0028e7a0268cabbd90446afa0b504])
                (.branch 175
                (.leaf [
                  0xf601de01bc01ce75022d2a1bec0468bbcad904])
                (.branch 217
                (.leaf [
                  0xe5016b01502d6e03c9c346a004752aec1b04])
                (.branch 27
                (.leaf [
                  0xde01e56802b84602bcd0cabb048e6ba0b504])
                (.branch 110
                (.leaf [
                  0xde01a7018e01f646c3037aec7503cac9bbb504])
                (.branch 181
                (.leaf [
                  0xd00175ce02687a022a4dbc03502d65ec04])
                (.branch 208
                (.leaf [
                  0xf601b8018e01c92d02686b6503ec752ac304])
                (.leaf [
                  0x2d01e5cebc03504d02b8bbca03c9a046c3046b7a686504a72a75ec04,
                  0xf601de018e01])
                )
                )
                )
                )
                )
                )
                )
                )
                ))
              (.branch 181
                (.leaf [
                  0x737c686504ceb97596049fe3d4f2048f18c5da040c1b506e04,
                  0xf8f002ec7a02a49502d04dbc032d221f2a04])
                (.branch 27
                (.branch 124
                (.leaf [
                  0xd401d001b801641f02bcaa896b04c5a495d904])
                (.branch 159
                (.leaf [
                  0xe50189016401c5d002b895028e6baf0368bbd9ca04])
                (.branch 217
                (.leaf [
                  0xcf01e52e02aa896b0396648273045546afa004])
                (.branch 31
                (.leaf [
                  0xd401767302d0cabcc504afaaa49504a068896b04])
                (.branch 175
                (.leaf [
                  0xd401de2e02bcc50276cf02968273036889cabb04])
                (.branch 187
                (.leaf [
                  0xe5018e016401d4c5025546a003aa96950373826b03])
                (.leaf [
                  0x76e502d4c5a495048264960322cfcad00473552eb804a068896b04,
                  0xde014601bcaa028ef002])
                )
                )
                )
                )
                )
                )
                (.branch 217
                (.leaf [
                  0x6e50182d04aa896bf8045546afa004752aec0c04739f96b404,
                  0xb9016401f2e3cfc9041082c303e57c2e03])
                (.branch 107
                (.leaf [
                  0x9875a703d03e5003b8105546040ddecfbb049f22b49604e1f02e1f04,
                  0xe57c0295a402ecc92d03f664c303])
                (.branch 159
                (.branch 101
                (.leaf [
                  0xda01c901758f02d0ca4d03f6e1102a04])
                (.leaf [
                  0xe110b8ca044d506eaf04750cec2a0498687a89045cd03e8f04,
                  0x8e01e5ce02f66402bbc902da95c503])
                )
                (.branch 42
                (.branch 124
                (.leaf [
                  0xf8016401c9e3d403d0b998ce04b8a4958f04])
                (.branch 101
                (.leaf [
                  0xe3018f01a02e02b996f803decad003764655c904])
                (.leaf [
                  0xdeca2e03ceb99603767368e5048fb8a49504a04655c904bb7a98d004,
                  0xaf8e02f8e3d40382645003])
                )
                )
                (.branch 101
                (.leaf [
                  0x8f18f8da0476c95546042e100dca04b9b4759604f0e1decf04,
                  0xf6c302e3bc02a1a702221f02d04da003])
                (.branch 143
                (.leaf [
                  0xaab9bca7048296736404e3decfc904b455227c04f61f10e104,
                  0xf001ec01764d02ca2e0d03c346afa004])
                (.branch 150
                (.branch 208
                (.leaf [
                  0xc30168012eb802180d02e3d4f28904])
                (.leaf [
                  0xc5d47ae304a0c346af04180ddecf046e3e5c4d0489a7cabb04,
                  0x50012e01f2bc02b8b602e5766803])
                )
                (.branch 175
                (.leaf [
                  0x76736803ecb975031ff62e1004bcc5b6da04ce0cf28904bb0ddecf04,
                  0xca0182012d1802e3d4f803])
                (.branch 187
                (.branch 80
                (.leaf [
                  0xf201e5018e011001b47502f646e1a004c5e3d4ce04])
                (.branch 248
                (.leaf [
                  0x8e01e5ce026446022dec0c038273100355a04d03])
                (.leaf [
                  0xaa2d1803f664730355e1461004d4c595da04ec750cce04a0826e4d04,
                  0xf201b4018e01e5e302])
                )
                )
                (.branch 207
                (.leaf [
                  0xc5b6a4a10473552eb40468e56ea004890caab904a75c4d3e04,
                  0x7a012d01c34602bc95980382645003])
                (.branch 12
                (.branch 130
                (.leaf [
                  0xca018e014601f8da02a4a102552e02765c029518b6c504])
                (.leaf [
                  0x8ea002767368e504b895a4b6042246557c047a18c55c04101fe12e04,
                  0xd001f8da0264f602a1ca02])
                )
                (.branch 248
                (.branch 46
                (.leaf [
                  0x7601ecce02a4a10222460282687a03bcb64dd004])
                (.branch 124
                (.leaf [
                  0xecc902644d02d0cebc031f102d03b8a4a1b604])
                (.branch 208
                (.leaf [
                  0xc9018e0168010d01647302a1ec2d03b855101f04])
                (.branch 31
                (.leaf [
                  0xce01a401a06802ec7aa1037673c903bc4dcab604])
                (.leaf [
                  0x7a8e022decc90364824d03a4b8b6a104767368e5042210465504,
                  0xce01a0010d01cabc02])
                )
                )
                )
                )
                (.branch 160
                (.branch 117
                (.leaf [
                  0xbc01b80164f002e3c5a4030d10ca0350da2d1804])
                (.leaf [
                  0x7ad4e3f204502daa18040d221f1004bca7b9ec04c5b6a4da04,
                  0xce01f0de02cab80276647303])
                )
                (.branch 202
                (.branch 117
                (.leaf [
                  0xf00182015c8e02e3daa4e504465564036e502d1804])
                (.leaf [
                  0x185002eccec3b4044655641f04d4f2e37a0476736e5c04aa2da4da04,
                  0xb901f08e0282e502])
                )
                (.branch 185
                (.branch 85
                (.leaf [
                  0x8e01f2e302f682c303180dde03a1d4c55c04])
                (.leaf [
                  0x22820276644603d4f2e3c90473f02e7c0418c54d5c04f6101fe104,
                  0xc38e02a13e02de0d02])
                )
                (.branch 115
                (.leaf [
                  0xa17aec03461fe103a74d98d004a42daa1804ce89e3f20495b6dac504,
                  0xd401bc01c38e02de0d02])
                (.branch 218
                (.leaf [
                  0xb4228203a15c6e03f29875ce04f6644676040dde2e7c045510e11f04,
                  0xd001c901b8018ef002])
                (.branch 208
                (.branch 46
                (.leaf [
                  0xe301c3016801a1ec02aa189503d475f28904])
                (.branch 240
                (.leaf [
                  0x950168010d01a12daa03e3d48903c3b4ec7504])
                (.branch 31
                (.leaf [
                  0xa1017c68029518aa03ecc9c3b404d4e3f28904])
                (.branch 195
                (.leaf [
                  0xa1019501680155010d7c022daa1803e3d4f28904])
                (.leaf [
                  0xf66402aa9502687c02180d02ecc9b42d04b85510e104d475f28904,
                  0xe301a1018e01])
                )
                )
                )
                )
                (.branch 236
                (.leaf [
                  0xf664820355462203aaa495b804185c4d037c68766e04f02e101f04,
                  0xd40198018e01e50d02])
                (.branch 24
                (.leaf [
                  0x8ec302a7a17503e5687c8204c9d4f2ce04f664764604552ee11f04,
                  0xbc01b80122013ee302])
                (.branch 31
                (.leaf [
                  0x7c766803c3b4cec904aa95a4034d3e506e047ad4c55c0489bc98a704,
                  0xf2e302b6a102])
                (.branch 161
                (.leaf [
                  0xdde02b4228203e389cebc046446760355f02e7c04c3f610e104,
                  0xc901950168018e4d02])
                (.branch 77
                (.leaf [
                  0xb8c3460395a4e3032db4c903220d7c03aa89ce750410e1f02e04,
                  0xf601e501de017a6802])
                (.branch 124
                (.leaf [
                  0xaa2d0275d4f20310f6e1c304b8b695a4043e5cc5e304ce8998a704,
                  0xc901bc016401])
                (.branch 206
                (.leaf [
                  0xde0d02b6a49503222d027a68820376463e03f664f02e04b85510e104,
                  0x8e015001])
                (.branch 227
                (.leaf [
                  0x76460268b6020d2202502d6e03aaa77503f664c3820455f02e1004,
                  0xb801b4018e01])
                (.branch 46
                (.leaf [
                  0xc38202766802224602aa7a750350956e033eb6c55c04f28998a704,
                  0xbc01d4a402])
                (.branch 130
                (.leaf [
                  0xaa2d020dde028e5c02d4f27503c5b695a404764655c9048998bca704,
                  0xf001])
                (.branch 117
                (.leaf [
                  0x8e016801502d020de502f664f0033ec55c0310e1465504b8a4956e04,
                  0xc901bc01])
                (.branch 85
                (.leaf [
                  0xf6c302aa2d02e56e6803de0d028e5c7a03c5b695a4048998bca704,
                  0xf2d402])
                (.branch 92
                (.leaf [
                  0x5001e50d02b8a49503dec9f00322b42d03988968f204c346e11004,
                  0xf601])
                (.branch 149
                (.leaf [
                  0x8e0164013e01102d2203687a89030de57603f2dec9f004f6e1c34604,
                  0xb401])
                (.branch 242
                (.leaf [
                  0xaa018e01f66402b8b602b4222d03e5760d03503e6e03c310e14604,
                  0xc501])
                (.branch 70
                (.leaf [
                  0xb401aa50028ef00268b6020de502d4c57a036e2da4038998a7bc04,
                  0xde01])
                (.leaf [
                  0xf664f00368897a03e50d76036e502d03b810e1c3043e98a7b604,
                  0x8e01dec902bcaa0222b402d4c5a403])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c178 :
    checkPm1HalfCert 250
      0x145182a5611ce281b70849381e0c20614684930102120c04000640489013000 11
      t_Table2Half_c178 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_178`. -/
theorem Table2Half_250_chunk_178 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x145182a5611ce281b70849381e0c20614684930102120c04000640489013000 11 c = true :=
  ⟨t_Table2Half_c178, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c178⟩

private def t_Table2Half_c179 : NatCert :=
  (.branch 107
    (.branch 208
      (.leaf [0x5b01ec9602957e7b03c31b937504])
      (.leaf [
        0x50ec0249465b3e0498957e7b04048b132204d558b2a904c31b937504,
        0xea01cf9a02961602d9a7a403]))
    (.branch 152
      (.branch 213
        (.leaf [
          0xa4015001df70022ac502465b025c856e3b04])
        (.leaf [
          0xeadf760404c32ac5da04495b58a9045c6e857004468b221304,
          0xec0116015dcf02825002a43bd403]))
      (.branch 208
        (.branch 137
          (.leaf [
            0xc401c301a1019601950193015b0147011b01])
          (.branch 27
            (.leaf [
              0xa301960168015bc4023baa02d45d549504])
            (.branch 93
              (.leaf [
                0xc301a301f23b02aa47c40396ec7503])
              (.branch 117
                (.leaf [
                  0xc4a302da1802686547033be39503])
                (.leaf [
                  0xc4a3a1037b182a035b7e93036547d4036cec0cf204f8daaa9504,
                  0xc3019601e33b02685402])))))
        (.branch 167
          (.branch 19
            (.leaf [
              0xa3016501e33bd47a045bcf70038f6e50e204])
            (.branch 213
              (.leaf [
                0x8f01854602657a02f7705be2043b9a6e5004])
              (.branch 226
                (.leaf [
                  0xc30196013b01cf76027a6c021804029a85228b04])
                (.branch 133
                (.leaf [
                  0xe301c30196018f015b0165d40258496c0318ea0403])
                (.branch 73
                (.leaf [
                  0xe301c30176ea0265d47a03968b82038f18506e04])
                (.branch 139
                (.leaf [
                  0x6c01f765028f185003a37016033be3d47a04])
                (.leaf [
                  0x5b4602e3d47a3b04a38f509a04180416036c22cf5804656e827004,
                  0xf701c301960176ea02])
                )
                )
                ))))
          (.branch 110
            (.branch 117
              (.leaf [
                0xf701ea01e301da01d901c501a9015d014601])
              (.leaf [
                0x5b49cf7e044658221304e37ad4da04c5eccb930404d57b5d04,
                0xf201961602aa8902d9b6f703eac3a903]))
            (.branch 117
              (.leaf [
                0x85a3c403183b5c03828b68a904dac5f1e204af3e4d5004f7a495d904,
                0xeab20246df029a654703e3bc5d03])
              (.branch 218
                (.leaf [
                  0xcf26c7e0458a3b2039a476503853b705c04139316490446228ba904,
                  0xce01825b02ea760403afa1c403])
                (.branch 92
                (.branch 213
                (.leaf [
                  0xf101c401a4019a01460189680295937e030c50b903])
                (.branch 34
                (.leaf [
                  0xf101c301a401957e026889f203c416a303ec0c50b904])
                (.branch 73
                (.leaf [
                  0xea0189f202c4c3029695a40368828b0350ec0cb904])
                (.branch 139
                (.leaf [
                  0xa4017e01f1ec029550b903c416a3030cf27b6c04])
                (.branch 108
                (.leaf [
                  0xf101c4019a019601460168b90282a35003ea04c3a904])
                (.branch 195
                (.leaf [
                  0xf101cf017b016889f203a49695b9045058a303])
                (.branch 163
                (.leaf [
                  0xf201b968021304ea03467e7b039693ec0c04])
                (.leaf [
                  0x826802937e02465802f1ecb90304961613049a9550a904890cf27b04,
                  0xea01a401cfc402])
                )
                )
                )
                )
                )
                )
                )
                (.branch 149
                (.branch 62
                (.leaf [
                  0xea01cee20216c3027a68f203cf228503d504138b04])
                (.branch 19
                (.leaf [
                  0xf101cf01a10170e20289687a034d5bc4030cceecf204])
                (.branch 22
                (.leaf [
                  0xea01ce01a1014d0182687a03cf58228b040c89ecf204])
                (.leaf [
                  0xea04c30382687a034d7085760446495be2040c1becf20458d5228b04,
                  0xf101cfce02a1c402892a02])
                )
                )
                )
                (.branch 226
                (.branch 123
                (.leaf [
                  0xcf01c3a9024d3e3b0396931303689a8b8504])
                (.branch 147
                (.leaf [
                  0xa401f83e029acf027a6802d504a9034d3b1803])
                (.branch 213
                (.leaf [
                  0xbc01a4019a017e017a015468023e2a0c034d853b03])
                (.branch 242
                (.leaf [
                  0xc30196013e015d1802a99a857604228b041304])
                (.branch 19
                (.leaf [
                  0xf801a401ecbc0268a9027ecf027a3b024d3e0c03])
                (.branch 12
                (.leaf [
                  0xa401f8cf0268a9025422027a3b1803768b9a8504])
                (.leaf [
                  0x9a766803f83e3b0304a9c3037a6c5d034d2a181b048b8522cf04,
                  0x7e015401ecbc02a49602])
                )
                )
                )
                )
                )
                )
                (.branch 62
                (.branch 19
                (.leaf [
                  0x6801cf7e02a9a4a303cebcb9aa047ad47bf204])
                (.branch 213
                (.leaf [
                  0xa4017e017af702549302df9a688504cebcb9aa04])
                (.branch 93
                (.leaf [
                  0xdf01f7f202c38b02a31602b9aa96a404229a85a904])
                (.branch 242
                (.leaf [
                  0xdf01a301c38b02b9aa96031816040322859aa904])
                (.branch 34
                (.leaf [
                  0x6801c37e02a31602f7d4a403bcb9ce0318aa7a03])
                (.branch 169
                (.leaf [
                  0xcf01bc017a0116180296ceb903937e6c0354d47b03])
                (.branch 123
                (.leaf [
                  0xf701df01c301cfa302b9aa02969316038b689a8504])
                (.leaf [
                  0x54c302a37a0218ea0403cfced4038b689a8504a496b9aa046c169303,
                  0xf7017e01dfbc02])
                )
                )
                )
                )
                )
                )
                )
                (.branch 93
                (.branch 169
                (.leaf [
                  0xf2f102c4c502961602703b4d03b91bcbec04])
                (.branch 217
                (.leaf [
                  0xf2f102aa9602858202c3af1603ec1bb95004])
                (.leaf [
                  0xc4b94703968b822204a4cbc5f7041b16c3033baab2af04a385504d04,
                  0x9a01f2f1ec037076df03])
                )
                )
                (.branch 242
                (.leaf [
                  0xd976df9a04a385827004180416130447aa50c40446228ba904,
                  0x9601c5c302b9b602b2af025b584903])
                (.branch 169
                (.branch 197
                (.leaf [
                  0x8901cf707e03961316031bb90c03])
                (.leaf [
                  0x937e70037a3be303c4b6bcb90416132a1804547b89d4040cec6c1b04,
                  0xf1014d01f8cf02cb96ce03])
                )
                (.branch 122
                (.branch 19
                (.leaf [
                  0xf801cebc02a4b6027e705bcf04500c4d03])
                (.branch 34
                (.leaf [
                  0xf8017601cebc02a4b60216c3025b7e02504d0c03])
                (.branch 195
                (.leaf [
                  0x7601a4960249cf02dfbcb6035b50584d04])
                (.branch 118
                (.leaf [
                  0xf801ce01b6015b5002544902a496022abc0c03])
                (.branch 73
                (.leaf [
                  0xce01f85002dfea02a4b6028b9602bc2a4d0c04])
                (.leaf [
                  0x9a50027e70cf03df4db6031604d59604bc2a930c04468b585b04,
                  0xce01a4015401f8ea02])
                )
                )
                )
                )
                )
                (.branch 197
                (.leaf [
                  0xaa890c7e0416708576045849a3b2041bb9475004d522138b04,
                  0xea01826802af4602960402cf9a5b03])
                (.branch 19
                (.branch 212
                (.leaf [
                  0xa3016801ecbcb9035b7002b2aac45004])
                (.leaf [
                  0xcbb9b6ec04cf7e5b7004a3a18fa404aa47c45004bcce0c8904,
                  0x7b014d01f1b202686502f8e33b03])
                )
                (.branch 27
                (.branch 178
                (.leaf [
                  0xbc0196019a7602d45402705b02462285df04])
                (.leaf [
                  0x8954d40349f1a303afaa3ba404cf5b9a8b047668857004584622df04,
                  0xf701ea01968202bcd9c403])
                )
                (.branch 212
                (.leaf [
                  0x70687603bc2aec03b2afc4aa048285a350049604228b04465b491604,
                  0xb901c39a026c580218ea02])
                (.branch 170
                (.leaf [
                  0x4da382038f68b6d9047b6cec03cf5b9a8b041676857004495822d504,
                  0x4601f7f1e303eac30403])
                (.branch 236
                (.branch 112
                (.leaf [
                  0xf801c4019a01540104b20246588b03a4188f03])
                (.branch 178
                (.leaf [
                  0xf80154019a76027e5b02184d02df85224604])
                (.branch 70
                (.leaf [
                  0xf801c401a4016801824d020418029aa3d98f04])
                (.leaf [
                  0x8b5b5803a43b1803c416af030422490382a3854d047668d99a04,
                  0xdf017e015401f88f02])
                )
                )
                )
                (.branch 112
                (.leaf [
                  0xe36cf803f1b2580318b6cba4048b04ead504cebc0c8904a1c4508f04,
                  0x9a012a01b99602544602])
                (.branch 139
                (.branch 182
                (.leaf [
                  0xe30150f83b037bce0c03f1a3164904])
                (.branch 12
                (.leaf [
                  0xf801df015401c4a1f7033b18a403a316f14904])
                (.leaf [
                  0x2aa102a316490365c4f7033b184d5004b9bccef1047b8f6ca404,
                  0xdf017e01f8e30254cb02])
                )
                )
                (.branch 73
                (.leaf [
                  0x2ac302cbb996a404df76856804f8188f5004bc89ce0c044dc4d9b604,
                  0xea01e301afa102826502])
                (.branch 182
                (.leaf [
                  0x228202ce0c9603b2a358cf04c3af461604859a3b50047bea04d504,
                  0xf10176015b01f889e303])
                (.branch 80
                (.leaf [
                  0x96a402896ce30346df7603c32a931604bcd9cecb0404d5227b04,
                  0xea01f7f102cf7e02685402])
                (.branch 123
                (.branch 196
                (.leaf [
                  0xf182023be302cb9396039adf6803])
                (.leaf [
                  0x65f7f103b996cb03b23baf03854da382045b9316034768d99a04,
                  0xdf01c301a101e3cf02])
                )
                (.branch 217
                (.leaf [
                  0x96b902858202ea1804035b5846037e890c036ccff8d504c32a931604,
                  0xaf015401f1e302])
                (.branch 137
                (.leaf [
                  0xafa4a103cf5802cb93c3034dc4475b049604d522044685761604,
                  0xf701ea019a0182f102])
                (.branch 22
                (.leaf [
                  0x824d023be3f803a1f7a403eadf58220465479a6804b9bc0cce04,
                  0x8f01cf7e02cb5402])
                (.branch 207
                (.leaf [
                  0x824d028fa4a103c3ea0403b9bcf10365476803463baf0396930ccb04,
                  0xf701df015401])
                (.branch 195
                (.leaf [
                  0xb2a302852202b9684703183b0265f7f103df76584d046ca18fa404,
                  0x96015b01e3bc02])
                (.branch 34
                (.leaf [
                  0x7e7602f1e3026568024d183b03b9cebc0c04a1a4a38f045bf747c404,
                  0xf801cb01b201])
                (.branch 77
                (.leaf [
                  0x937e029a6802465402b204ead504cbb9960365f1cef704a4a18f6c04,
                  0xf8e302])
                (.branch 164
                (.branch 118
                (.leaf [
                  0xf801ce01540182f1025b47022a0cbc03])
                (.leaf [
                  0x7e015401f1ce0204ead503856882039a5b4703bc2a0c93044658df03,
                  0xf801c401])
                )
                (.branch 12
                (.leaf [
                  0x5401f18202f8ea180346af3b03f7c45b470468df768504d5a358b204,
                  0xa1019a01])
                (.branch 178
                (.leaf [
                  0x9a5b02bce3022a1802df8576460496b9cb0365ce4703a16c7e9304,
                  0xf8015401])
                (.branch 71
                (.leaf [
                  0xf1bc02af3b028f6cf80385a3820376df580354cb93031804ead504,
                  0x96017e01])
                (.branch 118
                (.leaf [
                  0x650154cb023baf022a18025b8202f8e3f7036c8fa103b9bcf1ce04,
                  0xa3019601])
                (.branch 203
                (.leaf [
                  0x7e012a01f8e3025b9a0204ead503f165820358463b03c4a18fa304,
                  0xaf018501])
                (.branch 241
                (.leaf [
                  0x2a01c4af02f896026854025b9a0285463b0304ead518047e6ca19304])
                (.leaf [
                  0x58463b0396b9ce03af65c4030418ead5047e6c93a104df689a8504,
                  0x5401a38f02bc2a025b8202f8f7e303])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c179 :
    checkPm1HalfCert 250
      0x186140c8631c8381244869a05688a244c615920391122c04800040409481010 11
      t_Table2Half_c179 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_179`. -/
theorem Table2Half_250_chunk_179 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x186140c8631c8381244869a05688a244c615920391122c04800040409481010 11 c = true :=
  ⟨t_Table2Half_c179, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c179⟩

end ForbiddenDifferences
