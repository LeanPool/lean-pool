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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 14)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c70 : NatCert :=
  (.branch 123
    (.leaf [
      0x6e50394204d6cb26e5045596e110042ba3d311046b4dafa004,
      0xe301c7aa02b482028e934003])
    (.branch 93
      (.branch 211
        (.leaf [
          0xec01c76e02b19ff203109602b475421b04])
        (.branch 130
          (.leaf [
            0xc501aa0126d602754202b18eaf03f21beccb04])
          (.branch 175
            (.leaf [
              0x9f01c7c50226a30275420210967303f21beccb04])
            (.branch 203
              (.leaf [
                0x7301e18e026ec7a0034237100364504da304])
              (.branch 80
                (.leaf [
                  0xe501c501750110019fa00226f202e18eb10337b49603])
                (.leaf [
                  0x641102c542b103ec261bf204d6c710e1046ea0a34d0475b4967304,
                  0x8e01aa9f02e53702]))))))
      (.branch 108
        (.branch 211
          (.leaf [
            0xc701960118da025442b4032a841003])
          (.branch 16
            (.leaf [
              0x1c01dad402eab40226e502aa50af03a08ea34d04])
            (.branch 160
              (.leaf [
                0x2601968402507302d45442032a18aada041c112503])
              (.branch 37
                (.leaf [
                  0xe501d401b401a38202aa5402e1ead6c704da184d5004])
                (.leaf [
                  0x8273e503d44254032a0784b4048e1ca31104e1eac7d604da184d5004,
                  0x2601af460296aa02])))))
        (.branch 66
          (.branch 211
            (.leaf [
              0xece3029f96027e8402182ada03c74f5e5504])
            (.branch 225
              (.leaf [
                0xda01730107840226e5021c11a3039faa18cb04])
              (.branch 17
                (.leaf [
                  0x7e01e5a00296da02189f022a0784034fd6c75e04])
                (.branch 79
                (.leaf [
                  0xec01a3017e01e5e302189f022a0702aa96cbda04])
                (.leaf [
                  0xece326032ada840382c7a0e504a38e1c070418cbaa9f047355645e04,
                  0x9601d6af027e4602])
                ))))
          (.branch 150
            (.branch 43
              (.leaf [
                0xf201d60146af02c5e3d40350181b03a06e6b4d04])
              (.branch 77
                (.leaf [
                  0xe3b1025446021c1102eae5c7d6047e07283a04])
                (.branch 58
                (.leaf [
                  0xf201e501501b0246a0af03c5d4e3036e182a6b04])
                (.branch 107
                (.leaf [
                  0xb101d34602eae528031c1b7e070450c7d64f04])
                (.branch 211
                (.leaf [
                  0xe301c76e027ef2b10354284f0339182a1b04])
                (.branch 40
                (.leaf [
                  0xf2011c01c76ea303c5e3d4b104501b183904])
                (.branch 27
                (.leaf [
                  0xa3015401eae502d4c5b1034611af03c7d6a04f04])
                (.leaf [
                  0x7e074603506eaf03e326f2d4041ca31103b1182a3904c7a0d64f04,
                  0xeae502c55402])
                )
                )
                )
                )
                )))
            (.branch 79
              (.branch 203
                (.leaf [
                  0xe3017e01a36e0237ab022a3c250704])
                (.branch 42
                (.leaf [
                  0x9f01e53702957e02a311d303ceabe3d404])
                (.branch 206
                (.leaf [
                  0xda013701a395029f2d18033907257e04])
                (.leaf [
                  0x3725073c0475f2d47e04e3c5ecab04186b4839042db41b0c04,
                  0x9f01e5da02a3956e03d311aa03])
                )
                ))
              (.branch 180
                (.branch 211
                (.leaf [
                  0xf20195e302396e02100ac703da486b5704])
                (.branch 72
                (.leaf [
                  0xf201e5018e016401956e021126020ad6c7a304])
                (.branch 163
                (.leaf [
                  0xf201e501aa01e1461003dac5d4e30425395703])
                (.branch 57
                (.leaf [
                  0xf201e5018e01460195da02640ad6c70411e32603])
                (.branch 17
                (.leaf [
                  0xf201e5019501576e024dc5dad404e10ad6c704])
                (.branch 199
                (.leaf [
                  0xda014601f2264d038e1c250357e3d46b04])
                (.leaf [
                  0x8e1c02c5e302aa50da95043a2b25570426d44d6b0410e10ad604,
                  0xf201e56e02644602])
                )
                )
                )
                )
                )
                )
                (.branch 43
                (.branch 107
                (.leaf [
                  0xec01d60195930246379003556450033c1b10e104])
                (.branch 27
                (.leaf [
                  0x5501d6aa02c5d495034637a0af048273649004])
                (.branch 144
                (.leaf [
                  0xec6602d6cecb03554dafa004503c6e0c04])
                (.branch 80
                (.leaf [
                  0xce01e1a00266f2e30337461003c5d4cb9304])
                (.branch 149
                (.leaf [
                  0xe101ce0173014d82640366ecf20c043746551004])
                (.branch 12
                (.leaf [
                  0xa001738202dac51803e1afd664043746551004])
                (.leaf [
                  0xf2e3ecce04aa18da660493d4c5cb0482a06e4d04554610e104,
                  0xaf013c370273d66403])
                )
                )
                )
                )
                )
                )
                (.branch 225
                (.branch 12
                (.leaf [
                  0x9f01e53702dac595180425732803a33a1c4004])
                (.branch 38
                (.leaf [
                  0x3701aa9f02757302071c026e502d03dac5846604])
                (.branch 107
                (.leaf [
                  0x9f0195018401e53702502d02751c4003283a072504])
                (.leaf [
                  0xe537280384c5ce03a36e504d04754073036625073a042d18aacb04,
                  0xf29f02111c02da95d403])
                )
                )
                )
                (.branch 16
                (.branch 107
                (.leaf [
                  0xe501b1019501ec7502d36450039f28ea033a1c7e03])
                (.branch 211
                (.leaf [
                  0xb1016e01ec7502289f0295dae3037ef2570c04])
                (.branch 12
                (.leaf [
                  0x9f018e0164ea02dac595033a1ca303afe528a004])
                (.branch 177
                (.leaf [
                  0xec01aa016e012695021c7502ea28e5a004644d5003])
                (.branch 149
                (.leaf [
                  0xec01e5019f01644d028e1c0257ce75f2043a28ea03])
                (.branch 77
                (.leaf [
                  0xec019f7e1c03e5cee3033aea2803cbaa755704])
                (.branch 203
                (.leaf [
                  0xea01e3018e017e016e0150640228a0af033a1ca303])
                (.branch 206
                (.leaf [
                  0xda018e017e01af6450033a1ca303eaa09f2804])
                (.branch 126
                (.leaf [
                  0xea018e01500126a302e3c5daec04af6ea0e504])
                (.leaf [
                  0xea9f02dac5ec033a1c0275aa570364a35003afe528a00426f2d4e304,
                  0x8e016e01])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 58
                (.branch 107
                (.leaf [
                  0xe5019f01750195810264465503ec2d1b5004])
                (.branch 77
                (.leaf [
                  0xec014601737502e5e3ce032d9f029581aacb04])
                (.branch 203
                (.leaf [
                  0xe3012a01a08e027350826e04644655af04])
                (.branch 80
                (.leaf [
                  0xe5018e01c52a0246a002f275ce039f81e3d404])
                (.leaf [
                  0x466402e3c5d4ce042d2a18da0495afa06e04f2ec1b0c0455739f8104,
                  0x8e01e58202aa7502])
                )
                )
                )
                )
                (.branch 170
                (.branch 25
                (.leaf [
                  0xec016e01b18e0284e3c50355462503f226d44d04])
                (.branch 64
                (.leaf [
                  0xea01826e02e3f2ec03252802c5d44d03073c1b03])
                (.branch 163
                (.leaf [
                  0xd4014601eae50284c5023c25372804f2ec1be304])
                (.branch 37
                (.leaf [
                  0x5e01d4c5020aeae503f21bece304a0826e4d04])
                (.branch 40
                (.leaf [
                  0x8401f2ec026455028e1c02d4b1c5e3046e1b4d03])
                (.branch 77
                (.leaf [
                  0xb10173014601ec3c0284e3021c0a0703375ee5ea04])
                (.branch 7
                (.leaf [
                  0xecea026ee502b1c502d4f226e3048264735e04])
                (.branch 94
                (.leaf [
                  0xd401a0460284c5023c6e021c0a02f2ece31b04])
                (.leaf [
                  0x46018e1c02ecea3c03d4b1c50382e537a0045564730a041bf226e304,
                  0x84016e01])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 177
                (.branch 25
                (.leaf [
                  0xec014601847502952602554d50036b6e5403])
                (.branch 40
                (.leaf [
                  0xec01d30184016b01c7956e031c751b0355644d5004])
                (.branch 80
                (.leaf [
                  0xeae5028475026b2602460737a0040a1c5403])
                (.branch 160
                (.leaf [
                  0x260184750273641103541c0a033c2dec1b04])
                (.leaf [
                  0x847554031c11d3033c2dec1b0455463707044d6b826e0464d6ea0a04,
                  0x7301c7950226e502])
                )
                )
                )
                )
                (.branch 25
                (.leaf [
                  0x5546af2504937e819504392ac5480475ecf20c0457cbd46b04,
                  0x8e01e3ce26036e504d03548466da04])
                (.branch 107
                (.leaf [
                  0xc795d650040a901c0364555e4004813c28ea044625077e04,
                  0xecab029f2d02e5d337038493751b04])
                (.branch 126
                (.branch 211
                (.leaf [
                  0xab015401c75e40033c2a186e04ece3da6604])
                (.branch 229
                (.leaf [
                  0x8e0154013c0150a311032a184d03ecab66c504])
                (.branch 80
                (.leaf [
                  0xe3012a018e4002cbce26036654c503ea37a0ab04])
                (.branch 110
                (.leaf [
                  0xda01d6018e0137ea0211cb0226405e03abc5e3ec04])
                (.leaf [
                  0x54370211cecb033c2ada18048e4dafa00426a3405e04e3c5ecab04,
                  0x82016601ead6c703])
                )
                )
                )
                )
                (.branch 203
                (.branch 85
                (.leaf [
                  0xea01826e02e38466038e1c9003283c2a03])
                (.leaf [
                  0x3cea0a03af4d506e04408ea3a004372825070482735e6404,
                  0xc7019046022a1c02e3ab846604])
                )
                (.branch 64
                (.branch 60
                (.leaf [
                  0xd601900111820266f2e303d34dc5d404])
                (.branch 27
                (.leaf [
                  0xead60282ab2803d4c59590042511d303])
                (.branch 197
                (.leaf [
                  0xf201821102d6ea026e2d0c500407252803])
                (.leaf [
                  0x66ab02da2d9003d34dd403072a25280439506e1804cee3ec0c04,
                  0xf2ea0282110295d602])
                )
                )
                )
                (.branch 80
                (.leaf [
                  0x8e93900357756654042a25071c0481e3f2d404eaa0372804,
                  0x26019f46020ae502c5ab84ce04])
                (.branch 37
                (.leaf [
                  0x5eea9f030aa3d6034d18da1b046e82c7e5049081c59504750cf2d404,
                  0xa001935402e3ceec03])
                (.branch 40
                (.leaf [
                  0x8e1c93900455644da3046e18576604ecf20c1b043948d4c504,
                  0xd301c701e3da950375ce8403])
                (.branch 144
                (.leaf [
                  0x11af025775546604ec3cab390407a3a05504d6d326ce042a1b0c6e04,
                  0x8401e5c7024d4802])
                (.branch 12
                (.leaf [
                  0x4839ab039f544655048ea31c0318dac595048173645e04e537d3a004,
                  0xaf018201ead6c703])
                (.branch 211
                (.leaf [
                  0x956ec7039f5e550348392a930484dae3810475665754041b2d3c1804,
                  0xf2010a01abec02])
                (.branch 27
                (.leaf [
                  0x48ab02af114603a3c7d65e045495c5d40482e537a004730a645504,
                  0x8e015701ea9f8103])
                (.branch 129
                (.branch 110
                (.leaf [
                  0xd6018e01460175ab02ec26110348071c03])
                (.leaf [
                  0xab3902e5d6af037566575404ec1126ce044d8ea3a0042a48071c04,
                  0xc70146012d01])
                )
                (.branch 171
                (.leaf [
                  0xda57021c07930326e5d65e046e2a4d1804461164af040a2d5403,
                  0xf29f02c79502])
                (.branch 84
                (.leaf [
                  0xecea3c03af8e0703e3ce261104c7a0d6e504392a184d0473645ea304,
                  0x82014801])
                (.branch 77
                (.leaf [
                  0x849302735e0246370703ec11cee3049f2d3c031c667503e5d60aea04,
                  0x5701c79502])
                (.branch 94
                (.leaf [
                  0xa01461102956ea003f2d457032d3c18da0448c5e3ce041c07392a04,
                  0xec018401])
                (.branch 7
                (.leaf [
                  0xc5da026ec79503f27557d404ea9f2d18046411827304ec26e3ce04,
                  0xe5d602])
                (.branch 110
                (.branch 212
                (.leaf [
                  0xec01840137018e1c020aea026455461104])
                (.leaf [
                  0x8e0175f202dac5840337554603d6640aea0448931c031126ece304,
                  0x9f01])
                )
                (.branch 227
                (.leaf [
                  0x2d01af8e02ead6c70375931c033c18392a04554637a004a373640a04,
                  0x8201])
                (.branch 10
                (.leaf [
                  0x57018e9302ce261103da6684033746a0032a75f2ec0439c548d404,
                  0x9f019501])
                (.branch 236
                (.leaf [
                  0x9f0184019518028e1c02e5c782035748d403557364a3044637afa004,
                  0xd601])
                (.branch 24
                (.leaf [
                  0x3701ce84028e1c0273a38203f2d4937504afa0e5d6044655641104,
                  0xc701])
                (.branch 160
                (.leaf [
                  0x26013c2d02751c0273641103dac584660457f2d4ce044839932a04])
                (.branch 212
                (.leaf [
                  0xc701af01730166012a84023c2dea03a38e1c0337e582034655116404])
                (.leaf [
                  0xf2577566043c2dea9f04e5d626ce044839932a047364a31104,
                  0xda018e1c02828402c795c503554637af04])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c70 :
    checkPm1HalfCert 244
      0x4142a045848a000128c09806940164828585060b1a14516802d601b031480 10
      t_Table2Half_c70 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_70`. -/
theorem Table2Half_244_chunk_70 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4142a045848a000128c09806940164828585060b1a14516802d601b031480 10 c = true :=
  ⟨t_Table2Half_c70, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c70⟩

private def t_Table2Half_c71 : NatCert :=
  (.branch 212
    (.leaf [0xa96802ec2002704f40032e8897b404])
    (.branch 137
      (.leaf [
        0xf101b4015c7002a495cb034f40a90339ab2e4204])
      (.branch 180
        (.leaf [
          0x4f01f2e302dc68022f20f103395c3b037b95a4da04])
        (.branch 242
          (.leaf [
            0xda9502702f02395c02aba99788044f40dc2e04])
          (.branch 220
            (.leaf [
              0xe301cb018801703b02ab4239037e7b81950420ec0c03])
            (.leaf [
              0xda68cb03a99788034f403b70044239ab2e04200cceec04a495817b04,
              0x7e01f12f025ce302]))))))

private theorem ok_Table2Half_c71 :
    checkPm1HalfCert 244
      0x610081410480000100a1000a0030248010100100080050a00c00100001000 9
      t_Table2Half_c71 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_71`. -/
theorem Table2Half_244_chunk_71 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x610081410480000100a1000a0030248010100100080050a00c00100001000 9 c = true :=
  ⟨t_Table2Half_c71, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c71⟩

private def t_Table2Half_c72 : NatCert :=
  (.branch 211
    (.branch 101
      (.leaf [
        0x3b017e7b02e3dacf03b455abc904404f1f8104])
      (.branch 66
        (.leaf [
          0x68012f017e7b02553b4f03a697a9c704ecdae33e04])
        (.branch 129
          (.leaf [
            0xecc90268c7026b3b3903aba9a697042f0c3e6e04])
          (.branch 199
            (.leaf [
              0xab012f017eb4026b3902e3da3eec047bf2980c04])
            (.branch 227
              (.leaf [
                0x7b016801b497a903397e022fa66e034f40551f04])
              (.branch 151
                (.leaf [
                  0xa40139012fec0268da02554f403b047e0cf27b04])
                (.branch 12
                (.leaf [
                  0xcf013901a96802a495da034f403b0355a6ab1f04])
                (.leaf [
                  0xb4c9ec036b68da034f40a9033e396e3b04987e7bf204551faba604,
                  0xcf012f01a49502])
                )))))))
    (.branch 101
      (.branch 85
        (.leaf [
          0xe301cb01a101ed2b028f7b02b2cfde03b9a7bcda04])
        (.branch 207
          (.leaf [
            0xb401a1014d3b027b8f022b2e4003cbb9bca704])
          (.branch 222
            (.leaf [
              0xa3a18f034f3b4d03cbb48103b9bca7da04])
            (.branch 129
              (.leaf [
                0xa1015b01c9ab023bb202bca74d03ed07a3b504])
              (.branch 43
                (.leaf [
                  0xe301a101cbb4021fe1027b8f024d3b02b9a7dabc04])
                (.branch 180
                (.leaf [
                  0xed01e301a7014c011fe102a3a1028fda7b033b4d4f03])
                (.branch 181
                (.leaf [
                  0xe3018f014d011fab027e7b02403b4f03cbb9bcda04])
                (.leaf [
                  0x4c5b02e3e1ab03a18fa303dabca74d04c9077e7b04401f2e4f04,
                  0xed01cbb902b23b02])
                )
                ))))))
      (.branch 107
        (.branch 222
          (.leaf [
            0xb401a4015095023e2f98a7044f558103])
          (.branch 46
            (.leaf [
              0xa4019801eccf02a95b02503eb2037e7b95a704])
            (.leaf [
              0xe1cf1f81047bc9abec04505ba9a604404fc7b204077e4c5504,
              0xb401ed2b02a495d6033e2f98a704])))
        (.branch 152
          (.branch 199
            (.leaf [
              0xed01dad4024c0702ecb4ab035c8e5b7004])
            (.branch 46
              (.leaf [
                0xeccf02a95b5003d4a4c5da04706e5c3b04])
              (.branch 112
                (.leaf [
                  0xec01d601555002d4a4c5da04dea988ab04])
                (.branch 171
                (.leaf [
                  0xda0140016ea4025b5c0207ed02d6504f3b04])
                (.leaf [
                  0x4ccfc90350a95b03dac5a4d4048ee11f880455404f3b04072bedde04,
                  0xd601ecb4026e5c02])
                ))))
          (.branch 166
            (.branch 129
              (.leaf [
                0xe201680139018eed07033e3bb203cebc0cec04])
              (.branch 203
                (.leaf [
                  0x4201e3e102b23b02ed7b077e048e4f402b04])
                (.branch 57
                (.leaf [
                  0x6801ede20295e3da038e4f40b204ce0cf27b04])
                (.branch 12
                (.leaf [
                  0xed016801e1e2023b8e0295c5dab6044f402bb204])
                (.branch 149
                (.leaf [
                  0x68013e01e207024fe102f2ceec03408e2bed04])
                (.branch 226
                (.leaf [
                  0x7e01680142013e018e4f3b4004ecbc7bf204])
                (.leaf [
                  0x2b8e02b968b603f2d4ce420407ed7b7e044f40b23b04dac5bcec04,
                  0xe101aa013ee302])
                )
                )
                )
                )))
            (.branch 212
              (.branch 199
                (.leaf [
                  0xb401ed8e0703a720ec034c3e5b7004])
                (.branch 181
                (.leaf [
                  0x88016801ecbc024f401fa9046eb9205004])
                (.branch 32
                (.leaf [
                  0x880168014f0107b4025bdee1a90440ed8e7004])
                (.branch 112
                (.leaf [
                  0xde0155882e03bcb9a7ec04b2aaa95004])
                (.branch 169
                (.leaf [
                  0xec018e016ebcb903553e024c2b2e0704])
                (.leaf [
                  0x97886e034cde0703aaa7bcb9045b55503e044f2b40b204e11f8e2e04,
                  0x6801eda302b4ec02])
                )
                )
                )
                ))
              (.branch 62
                (.branch 199
                (.leaf [
                  0xe2017a0126018eed0703b4ab42ce04817ef27b04])
                (.branch 171
                (.leaf [
                  0xbc01a4014f017a6802e207ed032695d603817ef203])
                (.branch 129
                (.leaf [
                  0xe201c901bc01a9de027a680226d6ce038e07eda304])
                (.branch 237
                (.leaf [
                  0xb40126017a6802e11f02aabcce03a49542b904])
                (.leaf [
                  0xa926a303cebc7bf2042e07b4034f1f8ecf04aaa495d6042bdec94204,
                  0xe2017ee1027a68b903])
                )
                )
                )
                )
                (.branch 178
                (.branch 236
                (.leaf [
                  0xdc0142017e07028897025b4d704c04811f2e5504])
                (.branch 126
                (.leaf [
                  0xe301dc014d4702882e9703cbb9bcda0442abcec504])
                (.branch 171
                (.leaf [
                  0xdc01a101ed0702cb81da03475b7003f20cbc4d04])
                (.branch 77
                (.leaf [
                  0xe301dc01a1018801ed7b0703cbb9ce0381e11f2e04])
                (.branch 129
                (.leaf [
                  0xed01a101dcce0239bc028897020c0702705b4703])
                (.branch 71
                (.leaf [
                  0xe101ed0702dacbc503dc1f972e04f20cbc7b04])
                (.branch 46
                (.leaf [
                  0xb6a102705b02e3cef2037bdac5030cb9cbbc04])
                (.branch 188
                (.leaf [
                  0xdc018801ed5b02a14202074c55037097e11f04])
                (.branch 197
                (.leaf [
                  0xf20188015bed02b90c02554c0703e11f977004])
                (.branch 225
                (.leaf [
                  0xa1014c01ed7b0703dacbb9b60442f2ce0c04])
                (.leaf [
                  0x9701dcda025b4c0239cbb9b60488551f037b07ed700442f2ce0c04,
                  0xe301a101])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 185
                (.branch 112
                (.leaf [
                  0xf2015501c5e302a9a18f032e88de03])
                (.branch 142
                (.leaf [
                  0xc501554c02a9a102f2e326037bdec97e04])
                (.leaf [
                  0x55e15b7e0497881fa9042b2e4cb5044f3b4d2604ed07c9de04,
                  0x7b01a34002f2e3cf03c55ca18f04])
                )
                )
                (.branch 143
                (.branch 222
                (.leaf [
                  0xb4013b7002cbbca7aa04554f474d04])
                (.branch 85
                (.leaf [
                  0xd6014201ed702b03e3eccf03aaa7cbbc04])
                (.branch 112
                (.leaf [
                  0x4201ece302dcd602ab882e03cbbca7aa04])
                (.branch 46
                (.leaf [
                  0x7e013b01ece3cf035b4d4703cbbcaaa704])
                (.branch 201
                (.leaf [
                  0xe101403b02bca7aa035b474d03d6dc1f4f04])
                (.branch 207
                (.leaf [
                  0xb401dcd6024d3b024788022b4002cbbca7aa04])
                (.leaf [
                  0xece3e103cbbcaaa704ed2b077e045b4c4d470442abb403dc1f4fd604,
                  0xb5018801403b02])
                )
                )
                )
                )
                )
                )
                (.branch 236
                (.branch 199
                (.leaf [
                  0xe2018e018142027e4c07035c4d5b7004])
                (.branch 112
                (.leaf [
                  0xd6014201a9dc0288552e0381aa95a404])
                (.branch 85
                (.leaf [
                  0x6801d697022b8e025c426e03a9aaa49504])
                (.branch 142
                (.leaf [
                  0xe201d601a968027e4c02426e0281aaa49504])
                (.branch 46
                (.leaf [
                  0x6801e2aa027e5b02a3a495a9045c4d3b6e04])
                (.branch 169
                (.leaf [
                  0xe201d6b5028142023b4d6e5c047e4c072b04])
                (.branch 214
                (.leaf [
                  0x6801e25b028140026e5c4d4204077e2b03])
                (.leaf [
                  0x5bb5029788e2034281a495044f401fdc043b5c4d6e04077e4c2b04,
                  0xaa01a3016801])
                )
                )
                )
                )
                )
                )
                )
                (.branch 112
                (.branch 170
                (.leaf [
                  0xf201b601885502c5e3f1032ede4203])
                (.branch 197
                (.leaf [
                  0xa901555002f2890c03ded62e8804])
                (.branch 167
                (.leaf [
                  0xd601ab018155027ae30250394203c788de2e04])
                (.leaf [
                  0xa150a903cbbcb6390420897a03d62ec78804a48195da04ce0cf24204,
                  0xe3deab03f1dc5503])
                )
                )
                )
                (.branch 199
                (.branch 242
                (.leaf [
                  0xda01b4014cab028e5c5b033907022fe2b603])
                (.branch 47
                (.leaf [
                  0x5c3902da81e303ceb4ab4204ed077e7b04])
                (.branch 92
                (.leaf [
                  0xf101ed01b4ab02814c0289da20030c077e7b04])
                (.branch 12
                (.leaf [
                  0xf101a1e202ab4c02397a02ed5b8e0381dab603])
                (.leaf [
                  0x5b4c02e3e2f1037acbda0326ce2089044d3942b604ed7b077e04,
                  0xa7a102b481028eab02])
                )
                )
                )
                )
                (.branch 220
                (.branch 126
                (.leaf [
                  0xe301a3018801cbbc0242ab023b4d6e0320472603])
                (.branch 66
                (.leaf [
                  0x88015b4c02e33b02cbbc02ed7b0703a3202603])
                (.branch 242
                (.leaf [
                  0xb60188015b01a3950207b4024c2bab03396e4703])
                (.branch 38
                (.leaf [
                  0xed01a101ab7b02bc6e390381b4b6034ccfc90704])
                (.branch 201
                (.leaf [
                  0xbc01a1015b013b01a3200281b695034d39476e04])
                (.branch 71
                (.leaf [
                  0x3b01cfab02817b02bc0ccbb4042ba3ed0704])
                (.leaf [
                  0xe33b025b4c4d03eda3cf0704cbb6958104392bab03206e0cbc04,
                  0xa1017b01b48802])
                )
                )
                )
                )
                )
                )
                (.branch 66
                (.branch 137
                (.leaf [
                  0xf101ed5b02cbd602e1a94f0307554c03])
                (.branch 226
                (.leaf [
                  0xbc018e01a968024cb5027e7ba703d63b264f04])
                (.branch 181
                (.leaf [
                  0xe301cb0188017e7b02a9680220f1bcda044f3b2603])
                (.branch 38
                (.leaf [
                  0xf101ed01aa016801e18e027bbcdaa704554c077e04])
                (.branch 241
                (.leaf [
                  0xcb010701a968027ee15b033bd6aa037b4fed03])
                (.leaf [
                  0x20a302e18897a9045b2f8e03077e4c5504dabcaaa7043b4fd603,
                  0xe301ed7b02cb6802])
                )
                )
                )
                )
                )
                (.branch 226
                (.branch 222
                (.leaf [
                  0xb4018e01a7bc027a680281a495034f4d263b04])
                (.leaf [
                  0xbc4d390368a9a703cf4cc9ab04d695263b04404f1f2e047e0c7bf204,
                  0xb5b4027a8e02a48102])
                )
                (.branch 167
                (.branch 46
                (.leaf [
                  0xe301cf01a3017a016e015b0150013b01])
                (.branch 85
                (.leaf [
                  0x6e01e37a02d62602de2b3903edcf8e9704])
                (.leaf [
                  0x6e503903ed40a303b4ab8897044f3bd62604c907de2b041fe1cf8e04,
                  0x81017ae3025b4c02])
                )
                )
                (.branch 38
                (.branch 126
                (.leaf [
                  0xbc01b501a4016801ab8e02506e027af1c5da04])
                (.branch 171
                (.leaf [
                  0xf1bc02a48102edb5070350a16e03687ada03])
                (.leaf [
                  0xbcb6b403a4a16e038ecfe11f0450aa3903817bc5da044cc907b504,
                  0xedde02f15502687a02])
                )
                )
                (.branch 46
                (.branch 149
                (.leaf [
                  0xf101cf01a1010cce025b4d5c0389687af204])
                (.branch 242
                (.leaf [
                  0xdaaa02a36e02c5b65c035ba9504704])
                (.branch 170
                (.leaf [
                  0x7b01b66802cf5b02f1e3c503a36e4d03])
                (.branch 197
                (.leaf [
                  0xcfa302686e027e0c8903a95b475004])
                (.leaf [
                  0xcf7e5b037bbcce03e33ba403b6a1475c0468da897a040c504d6e04,
                  0xf101cb01a9a302])
                )
                )
                )
                )
                (.branch 126
                (.branch 110
                (.leaf [
                  0xe301d6b502a9ab028e404f03cbdac57a04])
                (.leaf [
                  0xd6cba403408ea303ab9788a904c5bcce5c04504f3b4d042f20f17a04,
                  0xb501e3da02684702])
                )
                (.branch 163
                (.leaf [
                  0x4f4c02e11f889704f2e3c9de04aa395c47047bc5da81040ccebccb04,
                  0x3b01b668025bb402])
                (.branch 170
                (.branch 142
                (.leaf [
                  0xb4016e01e3c5024c550268b6027bf2dec904])
                (.leaf [
                  0x6e6802e1cf9703402b4f035b4c2f4d04551f88f104ed07c9de04,
                  0xf2e302b6b4027bc502])
                )
                (.branch 142
                (.branch 188
                (.leaf [
                  0xa4016801dec90281554c03a9a1504704])
                (.branch 203
                (.leaf [
                  0xe301a9017b016ea1024cde025520504704])
                (.branch 71
                (.leaf [
                  0xb401ded602dac5a48104c90cf27b04])
                (.branch 164
                (.leaf [
                  0xde0168015039024c552003ceb4c90c04])
                (.branch 12
                (.leaf [
                  0xda013901d6a102a96802554c029581c5b604])
                (.leaf [
                  0xb4550268a90239b602d64cde03206e50037bf2cec904dac5958104,
                  0xe301a101])
                )
                )
                )
                )
                )
                (.branch 188
                (.branch 85
                (.leaf [
                  0xcf01a4a1022bde02687a0297eda903])
                (.branch 169
                (.leaf [
                  0xcf017a3b022b8102c9b5074c04])
                (.leaf [
                  0xde07ed033b7a025b504703e1ab1f8804812b404f04c9b54ccf04,
                  0x97016801a4a102])
                )
                )
                (.branch 222
                (.leaf [
                  0x9597025ccecb03554f3b4d04da68897a0481a4b6c5042050476e04,
                  0xf101b401a12f02])
                (.branch 71
                (.leaf [
                  0x7ed2b03f2893b03abe11f032fcb0c03cfc9b59704a47bda8104,
                  0xd601f1c502b44002])
                (.branch 129
                (.leaf [
                  0xa1d602f1207a03c907edb5044d3b395c04a9ab8897040c2f506e04,
                  0xce0168015b01])
                (.branch 151
                (.leaf [
                  0x5b5502da68cb03077b024f402b030c2f5003e33ba4f204b6395cc504,
                  0xce01a101])
                (.branch 85
                (.leaf [
                  0xe3cfce03a9a4a10368da7a03395c6e030c897bf20495c5b6cb04,
                  0xd6012f012bed02])
                (.branch 197
                (.leaf [
                  0xf268022bed028988026e502f0c04e1cf5b03401f4fa904c9074cb504,
                  0xd601b401])
                (.branch 242
                (.leaf [
                  0x4001d6950207b4025c39b603a94fe11f044c2b5bb504882f6e5004,
                  0xda01ab01])
                (.branch 47
                (.leaf [
                  0xed7b025ce30268da02392b0703d6a4953b041fa9404f04cfcec9ab04,
                  0xe101b401])
                (.branch 80
                (.branch 201
                (.leaf [
                  0xf101e101a4015cb602401f0289687a03])
                (.leaf [
                  0xf1e302b440027ba402cb5cce0368897a034c2b07b5041fe1cfab04,
                  0xed01b601])
                )
                (.branch 171
                (.branch 59
                (.leaf [
                  0xa10168015b010ccb02f120da0307edb503])
                (.leaf [
                  0xa1014d010701ed404f035c5bb503cb95a4d60489687ada04200c6e03,
                  0xf101])
                )
                (.branch 181
                (.leaf [
                  0x880168017ba49503ce0ccb034f401fa90420f17ada044d393b6e04,
                  0xe301])
                (.branch 110
                (.leaf [
                  0xd6015b01cbb6b403a91fe1037b897ada04c9074ccf042b40ed4f04,
                  0xe301])
                (.branch 122
                (.leaf [
                  0xd6014d014001b6a49503cf5bed03ce0cb4034c2b07c904a9e11f4f04])
                (.branch 79
                (.leaf [
                  0x68015b0188f102a1a40207c9b403395c0220890cce0495dab6cb04,
                  0xe301])
                (.branch 201
                (.leaf [
                  0xf1016801e15b02a1d602892002a495b6da04401fa9035c4d393b04])
                (.branch 218
                (.leaf [
                  0xa15c02ed4002ce0cb4034c5b023bd602392b0703e1881fa904])
                (.branch 169
                (.leaf [
                  0xf101d6017b01cfe302b6cb022b074c033b4d5c390420890cce04])
                (.branch 206
                (.leaf [
                  0xa101680140015b4c02e1881f0395a4b60307ed2b033b4d3903])
                (.branch 214
                (.leaf [
                  0xf1017b01b66802cfe30240b4025c4d5b03392b070320890c03])
                (.branch 57
                (.leaf [
                  0xed01e301a101680188f102b440027b95a4034ccf5b03200c8903])
                (.branch 227
                (.leaf [
                  0xa10188017b0168015b4d0240ed02201f02cbb6b403074c2b03])
                (.branch 91
                (.leaf [
                  0xa1016801403b027b0702f1881f03cbb695a404200c8903])
                (.branch 182
                (.leaf [
                  0xf1017b01403b02cf4c02890c2003e1881f032bed0703])
                (.leaf [
                  0x40b402cf4c027b95a4035c4d3b03e1881f0320890c032bed0703,
                  0xf101a101cb6802])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c72 :
    checkPm1HalfCert 244
      0x6300e5458caa012740eda01a0c3024c0149201821b0854a00c84180001080 10
      t_Table2Half_c72 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_72`. -/
theorem Table2Half_244_chunk_72 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6300e5458caa012740eda01a0c3024c0149201821b0854a00c84180001080 10 c = true :=
  ⟨t_Table2Half_c72, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c72⟩

end ForbiddenDifferences
