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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 27)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c110 : NatCert :=
  (.branch 196
    (.branch 212
      (.leaf [0x6c0168012001102502b84f464904])
      (.leaf [
        0x5cdc026cf2e30346104f03b895a43b04574825490468df89da04,
        0xc001f12002]))
    (.branch 220
      (.leaf [
        0x494602ed1c48034c0dc003856e4d3b048fa16c5704201126a304,
        0xf201760195e302])
      (.branch 163
        (.branch 87
          (.leaf [0x1001c5a702463b3e03e57668df04])
          (.leaf [
            0x686502daa73e031f104f4604e36cdef2040de576df04d45cc54804,
            0xf001aa3b024c2502]))
        (.branch 101
          (.branch 79
            (.leaf [
              0xf001e301a7a1022511028fda02de0ddfca04])
            (.branch 13
              (.leaf [
                0xf001a18f02e33b02a74dda034946251104])
              (.leaf [
                0xf01f0276ed024cc0026c0a4903daa7df4d0485ca1cde041011462504,
                0xa18f02e33b02])))
          (.branch 223
            (.leaf [
              0x1c1102a18f503e04f010c0480426f2e33b04987a6c5704c71f0a4f04,
              0xa40164014c4902])
            (.branch 143
              (.branch 79
                (.leaf [
                  0xf001e301251102ca0dde03aaa74803])
                (.leaf [
                  0xaaa70276ed0d0385644d3b04f010c048044cde1cd6041f11462504,
                  0xe301ca01490a02]))
              (.branch 59
                (.leaf [
                  0xa1986c034cc057037668e5031120f1e2041f48102504ca1cde0d04,
                  0xed01daa7020af002])
                (.branch 72
                (.branch 133
                (.leaf [
                  0xf2014c01e20a02c795a4033e9820f104])
                (.branch 199
                (.leaf [
                  0xe2018e014c3e02f2260211f1982004])
                (.leaf [
                  0x4c3e02b8952603de0dca037668e56e04640a4fd604119820f104,
                  0xe2018e01f2a402])
                )
                )
                (.branch 214
                (.branch 241
                (.leaf [
                  0xc00189016c0168015c0157014d014601])
                (.leaf [
                  0x6c0d025c6e02dac0e3570420e21125044da73ec504f27a988904,
                  0x8e014601ca6802])
                )
                (.branch 226
                (.leaf [
                  0x1f8e02caa73e037a68f203c7b8a495044c57de0d0464854d4f04,
                  0x6c012601c07602])
                (.branch 241
                (.leaf [
                  0xed1cde03a4a1e503896c5703c79550aa045c4d8576044610b84f04,
                  0xc00168012601])
                (.branch 87
                (.branch 133
                (.leaf [
                  0xed01a49502100ac7033e20a7c504])
                (.leaf [
                  0xe52602ca68020a1002761ced036450201104c5a73e4d04b8a495c704,
                  0x8e014601])
                )
                (.branch 133
                (.leaf [
                  0xe3d4c003aaa7a1034c493e03c71f100a04209889f204da95a4c504,
                  0x6c01f0ed02])
                (.branch 32
                (.leaf [
                  0x4dd45c03c768e503c0f08e036ce395a4041cde0dca040a4f10b804,
                  0xed01a1014601])
                (.branch 199
                (.leaf [
                  0xf2a16c03ed8e1c03dad4c0035ca73e4d042611492504987ae38904,
                  0x4c4602])
                (.branch 77
                (.leaf [
                  0x46490295aaa403ed0de503897ae36c041c1f2511040af010b804,
                  0xa1016801dec002])
                (.branch 184
                (.leaf [
                  0xf26c02dad40276e5680325116403de4c0d03c5a73e5c0498897ae304,
                  0x8e015001])
                (.branch 227
                (.leaf [
                  0xf08e0268a7027664026ea15003ed100dca044c494625040a1f1c4f04,
                  0xaa01])
                (.branch 17
                (.leaf [
                  0x6e68020af0023ea7ca034f4cc0036ca1f203daa495c504ed760de504,
                  0xde01d401])
                (.branch 79
                (.leaf [
                  0xf2d402e5f0026e5c02ca0dde03aada95a404987a896804c53ea7a104,
                  0x2501])
                (.branch 161
                (.leaf [
                  0x7601da896803492602f0640a031ced8e03de4c0dc004101f462504,
                  0x9501])
                (.branch 37
                (.leaf [
                  0xaa50029868f2030d0ae503d4c55c7a046ea4956c043e89a7da04,
                  0xf0de02])
                (.branch 62
                (.leaf [
                  0xaa016401c08e02687a02a4956c03ed1cde0d0426d4f203100a1ff004,
                  0xe501])
                (.branch 108
                (.leaf [
                  0xc001caa702464c0250aada038eed1c03d4265c031ff010037668e503])
                (.branch 229
                (.leaf [
                  0x8e01f2a702461002509502645c02de1cca03c5d4c003aa98897a04])
                (.branch 192
                (.leaf [
                  0xa40146015c2602edca1c03506e027a8968030a1f6403aaa7989504])
                (.branch 137
                (.leaf [
                  0xed01a4014c49025cc502f0100a0350956e03467664031fde1c0d04])
                (.branch 149
                (.leaf [
                  0x5c01f0de02494c027a68f2031ced8e0346647603100d0a1f04])
                (.leaf [
                  0xdaaa50034c494603f298a76804100a1ff004cade1c0d04d4c57a5c04,
                  0x2601ed8e02a46e02647602])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c110 :
    checkPm1HalfCert 244
      0x7202cd45004b10100049a0120c220044051301081b3404800006190032400 10
      t_Table2Half_c110 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_110`. -/
theorem Table2Half_244_chunk_110 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7202cd45004b10100049a0120c220044051301081b3404800006190032400 10 c = true :=
  ⟨t_Table2Half_c110, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c110⟩

private def t_Table2Half_c111 : NatCert :=
  (.branch 242
    (.leaf [
      0x1c8ea303e528768b04c5b65c3e047c04a0df0485506ec404,
      0x64014c4902dab9aa9504])
    (.branch 110
      (.leaf [
        0x8e7a0226e3d403de1c4cc904492804d504dac5cbec0498897e7504,
        0xb6b102ea6402aaa702])
      (.branch 137
        (.branch 196
          (.leaf [
            0xf101ea01b1015c01a495cb03497cd50404])
          (.branch 118
            (.leaf [
              0xde01cbb102a15002f1494c0395a4b6c504])
            (.branch 76
              (.leaf [
                0xa4015ca102d5b104035085640395cbc5b604])
              (.branch 133
                (.leaf [
                  0xf101ea01cb01a10149d528040495b6a4c504])
                (.leaf [
                  0xa4015ca102dec91c03ea28e503504d64034904d57c0495cbb6c504,
                  0xf101b101])))))
        (.branch 152
          (.branch 124
            (.leaf [
              0x2801645c02ecc9ea03daa4d4c504])
            (.branch 133
              (.leaf [
                0xec014cea02d4a4dac504492804d504])
              (.leaf [
                0x498e02ecc9ea03a4e5da03de1c8b4c04d4c55c3b04762804d504,
                0xdf01b101645002])))
          (.branch 196
            (.leaf [
              0xa43b9503f1ce20ec04d5047c49045ccbdf03570c756c04b1dae3d404,
              0xea017e01688b02])
            (.branch 203
              (.branch 124
                (.leaf [
                  0xe3014d01a18f02ea280264f12003])
                (.leaf [
                  0xde1c7e03eaa0d503854d3b500420284c0349f18ea304048b766404,
                  0xe3016501a18f02]))
              (.branch 32
                (.branch 212
                (.leaf [
                  0xea01de6c0268e5028e04021c857c8b04])
                (.leaf [
                  0x68e5028eb104034d5cb603a4953be304757e6c57041c8b857c04,
                  0xa101ead502dec902])
                )
                (.branch 212
                (.leaf [
                  0x763e02a3645003498e0403bcb9a7ec044cea28e5041c858b7c04,
                  0xaa01de6c02a06802])
                (.branch 92
                (.branch 124
                (.leaf [
                  0xf101c90128ea02a495dab9046c750cec04])
                (.branch 213
                (.leaf [
                  0xf101e5680295a402c97e1c4c040c50b903])
                (.leaf [
                  0xecc9ea031ca30268e58b03de756c0c049550dab904287e494c04,
                  0xf101a401b10402])
                )
                )
                (.branch 124
                (.leaf [
                  0x28ea02bcb9aa0395a48f6c043ef1e3ec047557ce0c04dac5b6a704,
                  0xc901a101644d02])
                (.branch 218
                (.leaf [
                  0xde4c023b8e026465022649a30376c91c850428ea048b040c6c757e04,
                  0xce01a1a002])
                (.branch 12
                (.leaf [
                  0x1c4c027aa1023b95c5a404dfea28a00449f18ea3046885768b04,
                  0xe501b601d56402])
                (.branch 236
                (.leaf [
                  0x8fe502b1570403aa3ba4950428494c7e04a04da38e04688b768504,
                  0xdf0164011c01])
                (.branch 229
                (.leaf [
                  0xdec91c036404d503c5b6a795043e4d503b04f17a8ea304756c577e04,
                  0xb101aa01])
                (.branch 87
                (.branch 77
                (.leaf [
                  0xf10168011c01a49502ead5288b04])
                (.leaf [
                  0x26013ef102688b7603a495c5a7041c8ea3033b50648504ea28a0df04,
                  0xd501bc01])
                )
                (.branch 149
                (.branch 118
                (.leaf [
                  0xde01a101ceb1028e7a024c49f103])
                (.leaf [
                  0x6801644d02cec902a17a750328ea04d5048e1c8b8504f13e494c04,
                  0xde01b101])
                )
                (.branch 117
                (.branch 77
                (.leaf [
                  0xf101c901b101686502ea288b03a4e302])
                (.leaf [
                  0xa40164500268df0226e33b038b28eaa004f1c53e6504b1a38e8504,
                  0xc901bc01])
                )
                (.branch 197
                (.leaf [
                  0x64012601eac9a003b9aa500328494c7e048e1ca38504d504768b04,
                  0xde016801])
                (.branch 133
                (.leaf [
                  0x7e01e3ce02b66502d5a0042804bcb9aaa704a4a18f6c044c493ef104,
                  0xea01])
                (.branch 241
                (.leaf [
                  0xa4016801b1d50250aa02de1cc903264d3b03a1b66c7e0428048b7604,
                  0xea01])
                (.branch 77
                (.leaf [
                  0x4901b9aa028fa1a4038bd528040465687a03de1cc97e04ceb1e36c04,
                  0xea01])
                (.branch 108
                (.leaf [
                  0xa301bcdf023e4c02652602b968a7031cc976033b50aa038e8b04a004,
                  0xea01])
                (.branch 126
                (.leaf [
                  0xa401df6802cebcb903503e6503263be3038bea04a004a38f7a8e04,
                  0xd501])
                (.branch 163
                (.leaf [
                  0xea01cec902b6686503de8b4c03e33b3e03aabcb9a704280476df04])
                (.branch 62
                (.branch 139
                (.leaf [
                  0xdf01c901b101a4017a012601cebcb9aa04])
                (.leaf [
                  0xa4012601d564028eb102687a02dec91c03cebcaab904ea2804df04])
                )
                (.leaf [
                  0xb6a4a18f0449263b03de4c1cc9047a686503bcb9a7aa04ead5048b04,
                  0xa08e02645002e3ceb1037628df03])
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c111 :
    checkPm1HalfCert 244
      0x61428c4304a301242049b0120ca2054605130108132004800014110001010 10
      t_Table2Half_c111 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_111`. -/
theorem Table2Half_244_chunk_111 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x61428c4304a301242049b0120ca2054605130108132004800014110001010 10 c = true :=
  ⟨t_Table2Half_c111, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c111⟩

private def t_Table2Half_c112 : NatCert :=
  (.branch 34
    (.leaf [
      0xb84f5e0368da890342abb103a495183b04cb1b0cf20448cee3d404,
      0x7e01f1ec025c8802])
    (.branch 177
      (.leaf [
        0x688b02a49596034946b83b0489847554041b193c2d04f143dcdf04,
        0xea015c0120ec02])
      (.branch 73
        (.leaf [
          0x31df0295a4d442042aec3c038bdc688904e31b0cce04182dcbda04,
          0x5c01f2ea02968402])
        (.branch 117
          (.branch 223
            (.leaf [
              0x4f0148018b8802e3a481033c3b2d1804])
            (.branch 24
              (.leaf [
                0xe30188017c01b84f4603f125dc039a688ba904])
              (.leaf [
                0x9a8b8803467c3b0320f125033c2dea19049581e3da044fb8a9dc04,
                0xa40168015c4802])))
          (.branch 218
            (.leaf [
              0x7ef20c6c04705c3b033425ab42047c8b31460404ea5e4f04,
              0xce0143011901b8a99a8804])
            (.branch 4
              (.branch 242
                (.leaf [
                  0x95014601ab8802705c02319ab803])
                (.branch 212
                (.leaf [
                  0x6c012a019a880270680220ec0246b83103])
                (.branch 137
                (.leaf [
                  0xf101cb019a01abc002705c02a49542034631b803])
                (.branch 149
                (.leaf [
                  0x706802c0ab88034631022a5c02f120ecce04])
                (.branch 206
                (.leaf [
                  0xa4017e012a019a8802706802543102463bb803])
                (.branch 92
                (.leaf [
                  0xc001a4017e019a6802f120026cabec034631b803])
                (.branch 236
                (.leaf [
                  0x7e019a8802a44202706802543102463bb803])
                (.branch 184
                (.leaf [
                  0x42012a017e7002f12002cb685403e3ab6c03])
                (.branch 227
                (.leaf [
                  0xcb017e0142012a0120019a880270680246315403])
                (.leaf [
                  0x7e0142012a019a6802f120023b7002c0ab8803cba46c0346315403])
                )
                )
                )
                )
                )
                )
                )
                ))
              (.branch 108
                (.branch 223
                (.leaf [
                  0xc00184013b01425402968b88032a1802])
                (.branch 37
                (.leaf [
                  0xd401685402eab8a903185c3b037c8b319a04])
                (.branch 139
                (.leaf [
                  0xb8017001f120022a8402d4425403183b5c03])
                (.branch 92
                (.leaf [
                  0xea01c0016801968402f120029ab8a90346317c03])
                (.branch 124
                (.leaf [
                  0xf10170012a012018025442d403b8a988ea04])
                (.branch 169
                (.leaf [
                  0xf1019601703b022018025442d4032a8402])
                (.branch 184
                (.leaf [
                  0xf10196017068021820022a8402d4425403])
                (.leaf [
                  0xc0019a6802ea4202842a023b7002f1dcd40396880220180246315403])
                )
                )
                )
                )
                )
                )
                )
                (.branch 192
                (.branch 223
                (.leaf [
                  0x96017e0142013ba4025484022a3c0c2d04])
                (.leaf [
                  0xf12002847e7003ea4219038968dc039a953b03463154032a0c3c2d04,
                  0x5c01a49602])
                )
                (.branch 150
                (.branch 223
                (.leaf [
                  0xe3017e014f01425402183b022a1bf203])
                (.branch 242
                (.leaf [
                  0xdc019a0170014601185c02b8a9314f04])
                (.branch 59
                (.leaf [
                  0xf101ea017e0131012a0154420268dca903201b02])
                (.branch 79
                (.leaf [
                  0xe3016801420120f1027ed489032a185c1b04])
                (.branch 92
                (.leaf [
                  0xf101ea017e019a68022089024631b8a904])
                (.branch 137
                (.leaf [
                  0xf101ea019a0170011b420246b8a93104])
                (.leaf [
                  0xe3019a012a017e7002ea4202546802dcf1d40320181b034631b8a904])
                )
                )
                )
                )
                )
                )
                (.branch 137
                (.branch 66
                (.leaf [
                  0xf101cb019a0170014601d55e7c0331b8a94f04])
                (.leaf [
                  0x705c02cba495037cd55e031b2d3c19044643342504314fb8a904,
                  0xf1019a01eaab02])
                )
                (.branch 66
                (.branch 124
                (.leaf [
                  0xe301cb01880170012a1802b8a94f0320f1ec03])
                (.branch 169
                (.leaf [
                  0xcb01e33b022a18027e70840320f1ec03])
                (.branch 79
                (.leaf [
                  0xe3017e018b88022a1802dfcb680320f1ec03])
                (.branch 223
                (.leaf [
                  0xec017e018b88025e3b022a180284e3d503])
                (.branch 184
                (.leaf [
                  0xe301cb018b68022a18027e70840320f1ec03])
                (.leaf [
                  0x842a0288f102467e02cb68022018025e3b7003d5e3ec03319a8b03,
                  0xdc01])
                )
                )
                )
                )
                )
                (.branch 212
                (.leaf [
                  0x842a1b035eb8ea039a8b687c04342043250419182d3c044fa9463104,
                  0xec0188017001])
                (.branch 37
                (.branch 203
                (.leaf [
                  0xe301ea8b029a3b025e197c0331a9b84f04])
                (.branch 59
                (.leaf [
                  0x810168540219ea02ecce0c1b0431a98b03])
                (.leaf [
                  0x5e19ea03545c029a688b7c04a4958118041b0ce3f204314fb8a904,
                  0xecce02])
                )
                )
                (.branch 242
                (.leaf [
                  0x4834ab03705e5c037c8b9a0343dfdc032d183c1904b8a9463104,
                  0x95018801844f02])
                (.branch 60
                (.leaf [
                  0x705e029a8b8803847e7c03cb48575c0446b8a94f04f143dcdf04,
                  0x54012001e3a402])
                (.branch 223
                (.leaf [
                  0x2aec028b88025ed5027e57344804544f8403a43b2d18041b0ccee304,
                  0xab018101])
                (.branch 79
                (.leaf [
                  0x88ab028b687c03cba49503f1432034042a185c4804ceec0c1b04,
                  0xe3017e2d02])
                (.branch 24
                (.leaf [
                  0x6854025e7002f1dc4334049a88b8a904e3ce0c84047c8b463104,
                  0x7e01ecab02])
                (.branch 227
                (.branch 49
                (.leaf [
                  0xdc0188017e015e012a012001cb6802ea192d03])
                (.branch 139
                (.leaf [
                  0xb8017e012a01705e0243203403cb542d03])
                (.leaf [
                  0x70012a01881902467e0220433403cb542d039a7c68035eeab8a904,
                  0xdc01])
                )
                )
                (.branch 169
                (.leaf [
                  0x1901703b02ce20f10354cb5c03817c7e840443345748042dec0c1b04,
                  0x2a01])
                (.branch 124
                (.leaf [
                  0x5701b8a49503542d02ab88ea032a485c03f1204334041b0ccecb04,
                  0xec017001])
                (.branch 203
                (.leaf [
                  0x2a019a3b02ab1988037e70840346318b03d55eeab80420f1344304,
                  0xdc01])
                (.branch 67
                (.leaf [
                  0xb8a402ecceab03545c029a8b68037e8195035e19ea032a0c1b2d04,
                  0x7001])
                (.branch 27
                (.leaf [
                  0x5701f1dc0281a402705e025468028b88ea0346314834049a953bb804,
                  0xab01])
                (.branch 184
                (.branch 206
                (.leaf [
                  0x8b01810170012a01347e02546802192d02])
                (.leaf [
                  0xab0181017068025c5402f120ec038b19022a8402574834032d0c7e03])
                )
                (.branch 45
                (.leaf [
                  0x9501ab880270840220f1025e81029a8b6803575cce034631483404,
                  0xdc01])
                (.branch 72
                (.leaf [
                  0xdc0181a402705e02ec20f1035468020c84029a953b038b8819ea04])
                (.branch 132
                (.leaf [
                  0xec01a4015e01460168dc02575c0220f134039a953b03ea19888b04])
                (.branch 92
                (.leaf [
                  0xd501a4019a6802f13402eaab19037e9581030c20ec0346318b03])
                (.branch 139
                (.leaf [
                  0xf101ab0154012a01a4819503705e3b0357347e03ec20ce0c04])
                (.branch 52
                (.leaf [
                  0xd501ce0188017001a481025468022a0cec039a3b950319ea5e03])
                (.branch 234
                (.leaf [
                  0xa4012a01706802f1ce2003544631039a953b037e570c03])
                (.branch 206
                (.leaf [
                  0xd501a40188012a017e810268700254463103195e029a953b03])
                (.branch 59
                (.leaf [
                  0xf101d50181012a0168dc02577e02315402ab881903200cec03])
                (.branch 126
                (.leaf [
                  0x2a01dca402d55e029a3102546802ab881903f120ec03])
                (.leaf [
                  0x2a01f1dc029a6802a4819503705e02ab88190346315403200cec03,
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
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c112 :
    checkPm1HalfCert 244
      0x614089430480101020a1004600b12502111005090834c181224250b001010 10
      t_Table2Half_c112 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_112`. -/
theorem Table2Half_244_chunk_112 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x614089430480101020a1004600b12502111005090834c181224250b001010 10 c = true :=
  ⟨t_Table2Half_c112, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c112⟩

private def t_Table2Half_c113 : NatCert :=
  (.branch 223
    (.branch 80
      (.leaf [
        0xb501a4018b0126010a01f0c99d03e3b18103])
      (.leaf [
        0xa4a3024865023ee3023b3c2d03f0b18118041126889d044f0ac76404,
        0x8b01c9b502]))
    (.branch 133
      (.branch 197
        (.leaf [0xf09d022dea0207a0023c0a281904])
        (.leaf [
          0x3c2d02f120bc03f0e20728049d3edc650418ea190a048195e3da04,
          0xa4014801a0c702]))
      (.branch 199
        (.branch 37
          (.leaf [0x81019a8b025c3ee3034d18da03])
          (.branch 40
            (.leaf [
              0xb19d8e03f1e3da3e0448184d5c04])
            (.branch 218
              (.leaf [
                0x9a018e8b0246370703265c119d04])
              (.branch 92
                (.leaf [
                  0x9a012d01f1200281b102468b023c073703])
                (.leaf [
                  0x81019a8b023ef1024d8e0248b1e3032d3c1803374607032620119d04,
                  0xe201])))))
        (.branch 220
          (.branch 24
            (.leaf [
              0xc901a39a02bce302881102a007462804])
            (.leaf [
              0x46c9022d3b02a320112604bc48b1e304a09a956e043c07192804,
              0x88014d01810d02]))
          (.branch 160
            (.leaf [
              0xa43bb80364f00a03bcb148e3043c2d5065042611882504c5da811804,
              0xe201ca0d02])
            (.branch 101
              (.branch 25
                (.leaf [
                  0x3b010d01254602bc4dca0381e3dab104])
                (.leaf [
                  0x37c9024f3b4d03e3dabcb1040db5ca03ea0a1881042507462804,
                  0xf0018b01a31102]))
              (.branch 163
                (.branch 60
                (.leaf [
                  0xf00188014f010de502468b02e3c55c4804])
                (.branch 234
                (.leaf [
                  0x5c012501da6802463b3e03e3c5bc4804])
                (.leaf [
                  0xf0c9020d8102883e5c038b68e5032d3b180348e3c5da044625372804,
                  0xbc014f01])
                )
                )
                (.branch 136
                (.branch 24
                (.leaf [
                  0xe3014f01cabc02b50746037c68e503])
                (.branch 218
                (.leaf [
                  0xf001ca014f3b02b50746030d0a7c03])
                (.branch 59
                (.leaf [
                  0x8101cab50248f00268e50220bc02070a0d03])
                (.branch 129
                (.leaf [
                  0xe5012d012001ca68024607b503484dbc03])
                (.leaf [
                  0x2001cab5023c2d024f4602e3a49503687ce5030d070a034d48c5bc04,
                  0xf001])
                )
                )
                )
                )
                (.branch 59
                (.leaf [
                  0x810d02bc48b1da048b68caa904c9f00a0704112520f104eae5192804,
                  0xe201b5013701])
                (.branch 40
                (.branch 197
                (.leaf [
                  0xc901b8010d018e9d026450a9036e687c03])
                (.branch 110
                (.leaf [
                  0xc90164018e9d02ca0da903e3da48b104])
                (.branch 218
                (.leaf [
                  0xc901b80164a9029d8e5c037c0dca03])
                (.branch 202
                (.leaf [
                  0xe3a4026450029d8eb10318485c03])
                (.leaf [
                  0xbc0168010d016450023ee3f103b18e9d7c04b8a495a90418484d5c04,
                  0xc901])
                )
                )
                )
                )
                (.branch 24
                (.leaf [
                  0x9d3e023707c9038bd6e5038e2511f1047c689aca044fa9644604,
                  0xe201b8b502bce302])
                (.branch 100
                (.branch 218
                (.leaf [
                  0x8e01ca0d026eb802c9370703269d7c03])
                (.branch 110
                (.leaf [
                  0x8e01ca0d02269d02e3c548b104c9370703])
                (.branch 227
                (.leaf [
                  0xb8018e012d010dca023c3707039d687c03])
                (.branch 124
                (.leaf [
                  0xe201b8013e012d01bc4802a495c50307c93c03])
                (.branch 60
                (.leaf [
                  0xe201ca018e01a4b802269d020de502b148c503])
                (.branch 157
                (.leaf [
                  0xcab802e53702070d0248c5bc032da402])
                (.branch 197
                (.leaf [
                  0x8e0168012d01b826020de502c9370703])
                (.branch 202
                (.leaf [
                  0xe2018e01a42d0248b10226e502370702])
                (.leaf [
                  0xe2018e0168013e01a42d02bc48b10326b89503c93707030de502])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 124
                (.branch 218
                (.leaf [
                  0x5c01251102eab8a94f0407c9b503])
                (.leaf [
                  0x4f01b507023e4d02a495a9b8042511f12004eac92d3c04485ce3c504,
                  0xe201bc01])
                )
                (.branch 218
                (.leaf [
                  0xf0d6ea039d8e251104ca0db5036e9a8b030a19c9070426a94fb804,
                  0x5c01463702])
                (.branch 110
                (.leaf [
                  0x37a9028eb50246112503810dea039d264f03e3c548b1040a19c90704,
                  0xca01f0d602])
                (.branch 234
                (.branch 197
                (.leaf [
                  0x8e016801509a02460702269d251104])
                (.leaf [
                  0xf1ca02a49502078e02689d9a035c48e3bc04504d3e032620112504,
                  0xb1014601])
                )
                (.branch 157
                (.leaf [
                  0x2d5002e5370246b8b5034d48bc03a90dca03c581e3a404073c190a04,
                  0xf101d601])
                (.branch 202
                (.leaf [
                  0xf08e02a42d02e35c48033c3707034fb181035020e21104e5d6190a04,
                  0x46012601])
                (.branch 227
                (.leaf [
                  0xf0d6024d8e02688b0246b8b50320372503504fa99a043c0a190704,
                  0x2d010d01])
                (.branch 10
                (.leaf [
                  0xc5a4028eb102688b02b5463e0325112003bc5c4d480426959aa904,
                  0x50013701])
                (.branch 25
                (.branch 197
                (.leaf [
                  0x8e01680150010d01462502b8269aa904])
                (.leaf [
                  0x5001b8a402b18e02463e020d810220e22503bc5c4d480426959aa904,
                  0x6801])
                )
                (.branch 37
                (.leaf [
                  0xbc016801b8f0020db502a49581033e5c4dc5048be5d603504fa99a04,
                  0xc901])
                (.branch 80
                (.leaf [
                  0xb1018b6802b82602a48102c94637035cbcc503078ef003b50de503,
                  0xf101])
                (.branch 70
                (.leaf [
                  0x6801f0b102a42d0226d6025c4d8e033c9581030de59a03f120c5bc04])
                (.branch 154
                (.leaf [
                  0x8e018101d6bc023eb5022da402e21120f10407c93c03484d5cc504])
                (.branch 197
                (.leaf [
                  0xf0012d018b6802b50d02b84fa903118e023c37c9070426d6e503])
                (.branch 229
                (.leaf [
                  0xb8012d014d4802819502f1203e03b1a94f0307c93c035c118e03])
                (.branch 142
                (.branch 60
                (.leaf [
                  0x48010d01d6a402e22002a9b82603])
                (.branch 149
                (.leaf [
                  0xe201680148013e010d01c92d02372002])
                (.branch 169
                (.leaf [
                  0xe201d6018101c92d0248bc023e2002])
                (.leaf [
                  0xe20168013e010d01bc4802c92d02813702d6b8a403262002])
                )
                )
                )
                (.branch 169
                (.leaf [
                  0xd60181013eb5022d3c02e211f12004c907f003bc484d5c04])
                (.leaf [
                  0xdb502a4958103e21120f104bc484d5c044f26b8d604c907373c04,
                  0x3e012d01f0b1028b6802])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c113 :
    checkPm1HalfCert 244
      0x3042c944006a01122021924204922100041301001a1405880216103022480 10
      t_Table2Half_c113 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_113`. -/
theorem Table2Half_244_chunk_113 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3042c944006a01122021924204922100041301001a1405880216103022480 10 c = true :=
  ⟨t_Table2Half_c113, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c113⟩

private def t_Table2Half_c114 : NatCert :=
  (.branch 182
    (.branch 31
      (.leaf [0xf201aa01610702c3eac903e389ce0c04])
      (.leaf [
        0x2888020748027061c34f042d3ceac9042089ce0c04f164432504,
        0x3401f2e302aaa902]))
    (.branch 206
      (.leaf [
        0x542d024d703e03eab8a94f04da1895a40488614364042a28251f04,
        0xa101340107b502])
      (.branch 218
        (.leaf [
          0x614f0228ab6c03c97007b504980cf2420464a988ea044311251f04,
          0xb80134015ca102])
        (.branch 12
          (.branch 31
            (.leaf [
              0x6101eab502a4951803e2c5a15c04])
            (.branch 136
              (.leaf [
                0xa10170b502544f02344802a49518c504])
              (.branch 92
                (.leaf [
                  0xa49502ab2802f143342504ea4fb8a904])
                (.leaf [
                  0xf1e20248a102617002542802b8a9ea4f04a49518c5046443342504,
                  0xb501ab01]))))
          (.branch 92
            (.leaf [
              0x4334202504b895a4b904a94feac3049889f26c041f28ab3c04,
              0xf1010701ec2dc903])
            (.branch 152
              (.leaf [
                0x344302d4c5a403072a480388eac9ab04a9644fc3043c28251f04,
                0xb801706102ec2d02])
              (.branch 197
                (.leaf [
                  0xb8a98803b57007c904614f6403b9aa8957043c2d28ea044311251f04,
                  0x3401f21b02])
                (.branch 31
                (.leaf [
                  0x614d3e03eac3c9b5046ce3f20318aa95a404e2d48f8904a7ec1bcb04,
                  0xa1010701bcb902])
                (.branch 108
                (.branch 170
                (.leaf [
                  0xc301d44d02f1883e030770250342eac903])
                (.leaf [
                  0xd4425403bcb9200388b8a9ea040770b5c9044d2a3ea704f111e22504,
                  0xc3011801])
                )
                (.branch 170
                (.branch 201
                (.leaf [
                  0x8f014f2802614d3e03f134256404])
                (.leaf [
                  0xece30270076103f2d4424d04c34f28ea048f3e3c1b04f164432504,
                  0x88013401])
                )
                (.branch 66
                (.leaf [
                  0x2a1802b570070388a9b80320f111e204c34f616404eca7893e04,
                  0xe3018f01cbbc02])
                (.branch 236
                (.leaf [
                  0xb88802d4545703b5072803a9a4958f0464614d4f044843342504,
                  0x1801e27002])
                (.branch 32
                (.leaf [
                  0x88ab02b5700703cba49503b8a94fc304a15748d4042d3ceac904,
                  0xe30154014d2a02])
                (.branch 203
                (.leaf [
                  0x8fa1024d700234f1022a8902ea4fb8a9046188436404073c282504,
                  0xb501e3ab02])
                (.branch 37
                (.leaf [
                  0xea1802d4c902544f02a1b5b8033ee38903a98fa495044d1bf2a704,
                  0x6101bcb902])
                (.branch 137
                (.leaf [
                  0xb89502ab2802f14334032da1a403644d6103071bc93c04a9ea4fc304,
                  0x7001])
                (.branch 60
                (.leaf [
                  0xf25402e2f10270614d4f044857e3d4041188644304a9a7a4a104,
                  0xb8b502])
                (.branch 161
                (.leaf [
                  0x1801c3540207c902b9bc95034d4f61700428ea88ab04f111436404,
                  0xe3013401])
                (.branch 167
                (.leaf [
                  0xe3d402433402700702644fc36104188f57032811e203ea88abc904,
                  0xb8012d01])
                (.branch 195
                (.leaf [
                  0x7014d3e02ab3402e211f188042da4188f0448bcb90357f2d4e304,
                  0x9501])
                (.branch 227
                (.leaf [
                  0xb90154014334028f18027007b503ea88a9b8042a2d2803614d644f04])
                (.branch 136
                (.leaf [
                  0x4f013401b9a49503b5077003f2d4545704bc4d2a48041b2d8f1804])
                (.branch 143
                (.leaf [
                  0xb901540161ab02c9b57007043411644304bc4d2a48044fea2803])
                (.branch 77
                (.leaf [
                  0xe201aba902575402b507c90343f11134042dea2803b895a4b904])
                (.branch 185
                (.leaf [
                  0x34012801f2d45403613e4303182a02eaa9644f047007c9b504])
                (.branch 234
                (.leaf [
                  0xbc4802a4950270613e035754d4031b2a0703f111344304])
                (.branch 67
                (.leaf [
                  0xe201bc01ab014f70022d1b1803f2d45403b8a9a495042a072803])
                (.leaf [
                  0x4f2802a495b8a90464f11134042d1b182a04c9b57007045457f2d404,
                  0xe201bc01613e02ab4802])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c114 :
    checkPm1HalfCert 244
      0x6140c04104a2813600e9201208300000110121090a10c5010252189021080 10
      t_Table2Half_c114 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_114`. -/
theorem Table2Half_244_chunk_114 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6140c04104a2813600e9201208300000110121090a10c5010252189021080 10 c = true :=
  ⟨t_Table2Half_c114, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c114⟩

end ForbiddenDifferences
