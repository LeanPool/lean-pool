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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 44)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c191 : NatCert :=
  (.branch 27
    (.leaf [
      0xf48268eb04bcc5b190047061cabb04aaa495a904e5d66dd004,
      0xde9d02ea2802d4488903f78e4903])
    (.branch 101
      (.branch 132
        (.leaf [
          0xea01f4cb02ca1c02c0b190180449d0281904])
        (.branch 144
          (.leaf [
            0xf801f4cb02caa1022af6024928d00361ed7503])
          (.branch 117
            (.leaf [
              0xf6ca02ea180d03e3bcdab104d02819f404])
            (.branch 147
              (.leaf [
                0xf401ca01b901e3c0028f18f8da04ea2819d004])
              (.leaf [
                0xbcb9a7031c19f403eac3f803180d2a03c0cbb1da04de61cad004,
                0xe301f6ed02a18f02284902])))))
      (.branch 203
        (.branch 109
          (.leaf [
            0xe301a9016101423c022aa102f619eb038ff8896604])
          (.branch 132
            (.leaf [
              0xeb9d023c6e02a949bb03901c8e032842ea1904])
            (.leaf [
              0x4970bb036ef86603ea283c42048e9d898f04f61982eb04dea90ded04,
              0xa1016101e390022a1c02])))
        (.branch 143
          (.branch 147
            (.leaf [
              0xea01ca01b901f7e302c06d0282eb022819f4d604])
            (.leaf [
              0xea421928042abcb14804b9a7ebec04ca0d70f604de1cd66d04,
              0xed01e3c002f4aa0249f70282c36103]))
          (.branch 185
            (.branch 247
              (.leaf [
                0xca01c001826102ea1918032a28c30393edde0d04])
              (.leaf [
                0xcaa9a103284926036182c37004182ac55c049d6ddec0041c0ded9304,
                0xea018e01f6f41903e3d4f203]))
            (.branch 188
              (.leaf [
                0x2819422d04c375c0f80482687aeb041cde0da904498e706d04,
                0xea01f69d0226180261ed02a4a1d4f704])
              (.branch 147
                (.branch 208
                (.leaf [
                  0xeb6802c0e3022d3c022f268903f866da1804])
                (.branch 229
                (.leaf [
                  0xf801ca013c01c0a9022f2d025c9dbb037a89661804])
                (.branch 24
                (.leaf [
                  0xe301caa902d6cef70382286df4049dbb68eb04])
                (.leaf [
                  0xa4bba903f8da66c004ead6286d042f2d6e03e35c26f704897aeb6804,
                  0xca019d01ce3c02f4821903])
                )
                )
                )
                (.branch 247
                (.branch 102
                (.leaf [
                  0x82013901cabbeb03ea2d9019042a3c28c304])
                (.leaf [
                  0x2882c303ea192d4204a78968eb040dc039180484750c2a04,
                  0xed01b190026e3c02aa4802cabb61de04])
                )
                (.branch 167
                (.branch 109
                (.leaf [
                  0xf6016101e3260242397ad4042d193c1804])
                (.branch 25
                (.leaf [
                  0x6e01de6102d426e3039d8e7a030ded7003c339b1c004])
                (.leaf [
                  0xde1ced037a9d8e036e3c2d42046182c3700426d6e528040dc0183904,
                  0xf401ea0149f602e3d4b103])
                )
                )
                (.branch 24
                (.branch 109
                (.leaf [
                  0xf601a90161014201ece302d4f2ce0c04caa1eb03])
                (.branch 235
                (.leaf [
                  0xa9018e1c028470c30328d04903f2420c7504])
                (.leaf [
                  0xf684c303e5d6490342d4a10328d082f404f2750cce04bb6170ed04,
                  0x8e01ece302689d02caa91c03])
                )
                )
                (.branch 66
                (.leaf [
                  0xe5d6492604f8f6c3c0046882f4eb04842ada8904d0bb706d04,
                  0x9d01ece302aaa9028e2f0261ca1ced04])
                (.branch 192
                (.branch 235
                (.leaf [
                  0x84011c01d0a4023c2802265c70032f2d0c2a04])
                (.leaf [
                  0xa4b69503827068037a5caaa104262f8998046e2d0c2a0419d6e5d004,
                  0xf4018401ea3c2803ca1ced03])
                )
                (.branch 208
                (.leaf [
                  0x2f2da1031c0d3903c3b18e900484f866890448d4e3da0475ec0c2a04,
                  0xf601f22602683c02ebaa9503])
                (.branch 235
                (.branch 42
                (.leaf [
                  0xa9260290a402f866de038e6d704904])
                (.leaf [
                  0xa91c0d033c2dda03c55c483904702f4926040cde7566046d90b1c304,
                  0x8e012801f88402a4f202])
                )
                (.branch 42
                (.branch 109
                (.leaf [
                  0xf801ce01ca011901a4a9026661027ad402952698e304])
                (.leaf [
                  0x9d8e7a03a490d4034919e5d604a9f4826804bb61deed04e398952604,
                  0xea01ce01ca700266f802])
                )
                (.branch 102
                (.leaf [
                  0x3c39f603caa995032dea2819045cced42604bbb6a4a10482706dc304,
                  0x9d019001f4e5d6032f8e02])
                (.branch 109
                (.leaf [
                  0xce0c269804a4c5b695042da12fec04395c48aa04f289e3d404,
                  0xf801a9017ada0261ca023c19f603])
                (.branch 161
                (.branch 195
                (.leaf [
                  0x6801e39502491902edde0d1c049d892603])
                (.branch 144
                (.leaf [
                  0xf8019d6802492802ed6170033c39f603ce0c892604])
                (.leaf [
                  0xf895da03391cde03b18e9d03ea28193c040ce3892604ed0d70f604,
                  0xce0168014901618202])
                )
                )
                (.branch 137
                (.leaf [
                  0xa42d90035c6170033c956e03c539b1c304de1c0da904d6e5281904,
                  0xb6014901edea02f482f603])
                (.branch 195
                (.leaf [
                  0xf468f2032f2d6e03de1c0dca0448e3d47a044919e5d6049d26989504,
                  0xed01b6a402aa5c02])
                (.branch 212
                (.leaf [
                  0x1cf402bb9d986804ecea2d3c048e49700382e5281904a9ca0ded04,
                  0xf601aa016e01de618403])
                (.branch 152
                (.leaf [
                  0xf4826e03ecea3c2d04b148c5da04615c7003d6e52819041ca90ded04,
                  0xf601de01a4018e4902])
                (.branch 237
                (.leaf [
                  0xf4826e68043c2d28190426e3ce0c04aa7a395c0490a495da04,
                  0x9d01492f02c5b6b103])
                (.branch 218
                (.leaf [
                  0xf2ce750c04cabb6103ead6281904396e5c03a90d1cde0426492f7004,
                  0xf682028e9d02])
                (.branch 222
                (.leaf [
                  0xa49502b6c5b103262f4970043c2d281904aa7a485c04e582686e04,
                  0xea01ce018e01f6f402])
                (.branch 38
                (.leaf [
                  0x756102f4826e6804ca0d1c0384c5b603ea2d199004aa7a483904,
                  0xbba402f63c028eb102])
                (.branch 57
                (.leaf [
                  0x754902a42d9003f48268a904ce0ce3f204bb61702f042819d6e504,
                  0xea01ca018e019d9502])
                (.branch 112
                (.leaf [
                  0xe5d602a91cf4037a48aa03e3ec0cce042d2819ea04c590a49504,
                  0xb6019d013c01f8f202])
                (.branch 206
                (.branch 169
                (.leaf [
                  0xf801b601900161019df602282d19038e7a2f03])
                (.leaf [
                  0x9d8e0249f602b6a49503827a68030d1c9003ea2d28190461ca2fbb04,
                  0xf801f401])
                )
                (.branch 244
                (.leaf [
                  0xb6b1023cea02a4902d037a9d8e030c84750361cabb2f045c48e3c504,
                  0xf8014901])
                (.branch 122
                (.leaf [
                  0x3c01e5d649030cb102f8f68403caa91c0d046ea495032dea281904,
                  0xb60190016101])
                (.branch 144
                (.leaf [
                  0xa9019d6802846175036e3c0c035c48f8032fcabbb604e5d6284904,
                  0xf601ec01])
                (.leaf [
                  0xcab6bb6804e348c55c043c19f603a9aaa495042f2dec0c04,
                  0x840d02b19d8e036e8202f2eaf8031c61750349d628e504])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c191 :
    checkPm1HalfCert 250
      0x1d43c2844514c291a4206922129c21404216162100003041200a5401b003000 11
      t_Table2Half_c191 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_191`. -/
theorem Table2Half_250_chunk_191 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d43c2844514c291a4206922129c21404216162100003041200a5401b003000 11 c = true :=
  ⟨t_Table2Half_c191, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c191⟩

private def t_Table2Half_c192 : NatCert :=
  (.branch 93
    (.branch 130
      (.leaf [
        0xc501aa01754202f726d603b18eaf031bf2eccb04])
      (.branch 203
        (.leaf [
          0xc701370173a36403e1af8ea004426e504d04])
        (.leaf [
          0xc7d6aa03c542b1031126f703b4751bec047364a3500437e5a0af04,
          0xf4019ff202e18e96036e4d02])))
    (.branch 108
      (.leaf [
        0xb44254030746af03a3507382042a18aada041c8e112504eaa0c7d604,
        0xe101f7f4e5038496024dd42603])
      (.branch 180
        (.branch 247
          (.leaf [
            0xaa01e146026e5702a30a64034d50483904])
          (.leaf [
            0x8e1c1103f2d4e32604aadaf4030ae1644f045095d6a3042557394804,
            0xc54d02f64602e5c76e03]))
        (.branch 150
          (.branch 40
            (.leaf [
              0x1c01f2b102c76e50a304e3d4c5f7041b4d183904])
            (.branch 77
              (.leaf [
                0xb1015401eae5c70311e3027e074603f4d6f71c04])
              (.branch 79
                (.leaf [
                  0xc5017e01e56e0211e30207a30242f2d403182a391b04])
                (.branch 110
                (.leaf [
                  0xead602c5b10246077e0311f71c0326f2e3d404])
                (.leaf [
                  0xf4af4603c52a1803f7e3261104391b071c0442b1d4f204c7a0e5d604,
                  0xea017e015401a35002])
                ))))
          (.branch 66
            (.branch 79
              (.leaf [
                0xf801e501a301cb9f027e07f603ece311032ada18aa04])
              (.branch 17
                (.leaf [
                  0x7e015e01f4dae503189f02f607842a04e1d6c7a004])
                (.branch 214
                (.leaf [
                  0x8e0182017e4602ece3da0318f89f032a07f68404])
                (.leaf [
                  0xafa08e070473f682a304cbaa189f045e26e5f7047e4664e104,
                  0xc701f4ec022a1c02f8e384da04])
                )))
            (.branch 79
              (.leaf [
                0x3725f6ab04aa182d9f04c5da95f804072a483904ceec0c1b04,
                0x7e01e5e302a311023c6e02f2d475cb04])
              (.branch 225
                (.leaf [
                  0x3728e5f40475407303250784660495d4f72604ce0caacb04,
                  0xf29f02a3111c03dac54d036e502d1804])
                (.branch 170
                (.branch 25
                (.leaf [
                  0x8e0184014601f2ec026e4d0226f72503b1d4c5e304])
                (.branch 64
                (.leaf [
                  0xea01826e02e3f2ec03252802c5d44d03f6073c1b04])
                (.branch 37
                (.leaf [
                  0xd4c502a35e02eae50a03f21bece304a0826e4d04])
                (.branch 163
                (.leaf [
                  0xe50184014601f2ec1b033c3728ea04d4c5f7e304])
                (.branch 40
                (.leaf [
                  0xb10184016e01f71c8e0364f602d4c54d03f2ece31b04])
                (.leaf [
                  0xb15e8e03ec3cea03d4e3c5f7040a8273e504f2261b4d04463707f604,
                  0x840164011c01a06e02])
                )
                )
                )
                )
                )
                (.branch 177
                (.branch 25
                (.leaf [
                  0xec0146016e4d500384755403f72695f804])
                (.leaf [
                  0xc7d695034d648203460737a004ec1126f7042d1b6e500473ea0a2804,
                  0x3c01f4e502f884021c547503])
                )
                (.branch 25
                (.leaf [
                  0xaf506e9504482a39250466f8e3da0457750cf204c593cbd404,
                  0x8e4d0254460284817e03f7ecce2604])
                (.branch 27
                (.branch 40
                (.leaf [
                  0xf78e025748029095c5d404c764a34004])
                (.leaf [
                  0xa3d6c70a04af8e11250481d4c5950482e537a00473645e4004,
                  0xab01f7f40290ea02574802549f4603])
                )
                (.branch 40
                (.branch 197
                (.leaf [
                  0xf6016e01645002f275570c048e1c40a304])
                (.leaf [
                  0xf86e6603644da3039340847504e3da95f704570cf2d4045018394804,
                  0xf601c701eccecb03908e1c03])
                )
                (.branch 203
                (.branch 100
                (.leaf [
                  0x8e016ea002e384f8033c37ab031c2a0703])
                (.leaf [
                  0xabe384660490730aea044637af40046e50a382042af6250704,
                  0xf8013c01c75e027e1c02a04d8e03])
                )
                (.branch 64
                (.branch 60
                (.leaf [
                  0x4d01f4d602118202f8e366c5047e90f2d404])
                (.leaf [
                  0x2dea02824d506e04907ed4f2040725f6390495c5da1804cee30cec04,
                  0x2a01f4d602f81102ab6602])
                )
                (.branch 212
                (.leaf [
                  0x8e1c1103c7a06e035ee537af042d180aea046450a382042af6072504,
                  0x7301846602f446023cec02])
                (.branch 37
                (.branch 149
                (.leaf [
                  0xec014d01e50aea039f5e8203ce750cf204])
                (.branch 242
                (.leaf [
                  0x5e01a06e02dac518030ad6e50350a382c704])
                (.leaf [
                  0x549f0293ec0c7504a3d6c75e0490e3dac50481180aea04824d506e04,
                  0xf801f401ce01a0e502])
                )
                )
                (.branch 110
                (.leaf [
                  0x116446037584ab03d60a1c0326ece3f7049348077e045eea819004,
                  0x8e01dac502f29f02f63702])
                (.branch 144
                (.branch 12
                (.leaf [
                  0xf8015401f4a302c7f702afa0e5d6044839abf604])
                (.leaf [
                  0xf4e5f703af4d50035484667504a3a0c7d6042611ecce0407f6483904,
                  0xf801ab0157012a3c02])
                )
                (.branch 80
                (.branch 242
                (.leaf [
                  0xf601e5018e011c0a02c584ab034637a00704])
                (.branch 132
                (.leaf [
                  0xf401570126010a019f46028ef71c03eaa037e504])
                (.leaf [
                  0x810a029f467e03755766540426f7cee304ea37a0ab042a93071c04,
                  0xf601c5018e01e5f402])
                )
                )
                (.branch 126
                (.leaf [
                  0xcef7261104ea3cab3704a38ea04d0466c5e3ec04c75ed6e504,
                  0xf801af01540182f4022a18da03])
                (.branch 197
                (.leaf [
                  0xf275570c045e26e5d6043c2d9fea04074637af04736482a304,
                  0xf4010a01a0f6028e111c03])
                (.branch 94
                (.branch 42
                (.leaf [
                  0xf801ab015701f44602a095020a540211cee303])
                (.leaf [
                  0x1cf4020a3c0211f802a04607f6042dda5403ece3ce0c044d18394804,
                  0x9501ab8402f25702])
                )
                (.branch 218
                (.leaf [
                  0x75ab02d6c70aea0411260cce0439931c03a046370704736482a304,
                  0xf601f29f02af8e02])
                (.branch 242
                (.leaf [
                  0x1c11022d3c1803ab8ea003afe5d60a043937f60704736482a304,
                  0x8401c79502484602])
                (.branch 246
                (.leaf [
                  0x9f81028e4daf0395d626037566541c0411ce0ce3042d18ea0a04,
                  0xec015701e5c702])
                (.branch 10
                (.leaf [
                  0x938e02a0374603847566ab04f79526f8044d2a48390411eccee304,
                  0xf4019f015701])
                (.branch 171
                (.leaf [
                  0x2d01c7e5021c5402641146af04f881189f0493072a0c0426f7d69504,
                  0xf40157014d01])
                (.branch 7
                (.leaf [
                  0xf8950282f402c7e5d603545775032d9f1803816473ea0411e3f72604,
                  0x4d01ecce02])
                (.branch 17
                (.leaf [
                  0x4d4802ea8137037566575404e5d6c7a004392a8493049f2d3c1804,
                  0xf49502])
                (.branch 149
                (.leaf [
                  0x8e4d0246370284ce029f2dea03647382031c48392a045766750c04,
                  0xec01e501])
                (.branch 234
                (.leaf [
                  0x4801848202af46f4035775665404a38e4d0326e3ce0c04392a931c04,
                  0xf701])
                (.branch 12
                (.leaf [
                  0x9f5402e5c7f703483918f8044637afa004f4d6a31c048164738204,
                  0x8e01])
                (.branch 28
                (.leaf [
                  0xc70157014d01f884024637afa0043c2d1803e5cee326047364828104,
                  0xec01])
                (.branch 24
                (.leaf [
                  0xf4018e01e3ceec039354847504a0af4637047364a38204c7f7d6e504])
                (.leaf [
                  0x3c9f8103577566540448932a3904f726cee3044da3a08204,
                  0x8e01e5c702f88402ec2d027364d6034637f4af04])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c192 :
    checkPm1HalfCert 250
      0x1d4142a045048a000128c0980694016402850506091a145128025601b021480 11
      t_Table2Half_c192 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_192`. -/
theorem Table2Half_250_chunk_192 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d4142a045048a000128c0980694016402850506091a145128025601b021480 11 c = true :=
  ⟨t_Table2Half_c192, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c192⟩

private def t_Table2Half_c193 : NatCert :=
  (.branch 72
    (.leaf [
      0xdfd676ea049aca0dde04a4af3b95041b0cecc9049d26988f04,
      0xf2013c2d02c48ef703b6755403])
    (.branch 27
      (.leaf [
        0x25ca02f0ded6c4045d5754d404b1af8e9d04463b494004aabc95df04,
        0xea018901f7c5a4039a7602])
      (.branch 87
        (.branch 149
          (.leaf [
            0xea018e014676022aec2d03edc41c0704])
          (.leaf [
            0xa4f7c5039a264703ead676df0493a72aec048e9daf3b0407ed1cc404,
            0xf8014601cabc022d3c02]))
        (.branch 93
          (.branch 196
            (.leaf [
              0xdf01b101a442023b9a02ec75cbf204])
            (.leaf [
              0x9847ca037576ed033baaa4d6040d16de4204b1af9d9a0426ecf2cb04,
              0xb901f0c902f7c502df8e02]))
          (.branch 147
            (.branch 24
              (.leaf [
                0xe301ca9a02d6b9ce034625afdf04f79dc44704])
              (.branch 38
                (.leaf [
                  0xea01a40146af02c066f003ca04df033c2db9da04])
                (.leaf [
                  0x9a8f024625df0304f7d6032d3cb947048966f8da045c3baf9d04,
                  0xa401f0ea02cac402e3cec003])))
            (.branch 102
              (.branch 71
                (.leaf [
                  0x7e011601cba402eadfd676048e403baf04])
                (.branch 59
                (.leaf [
                  0x7e012a1602f7cecb03eadf7603cac4a1b604])
                (.branch 92
                (.leaf [
                  0xc4017e014001a4d602164602ea3c2d03ca9a9503])
                (.leaf [
                  0xf7ce26032a3c2d0340467603cac4a1b6049d168eaf04d6d4cb9504,
                  0xea01a4017e39029adf02])
                )
                ))
              (.branch 57
                (.leaf [
                  0xead6eddf049a26494004daf7a495049dc476c904f27589a704,
                  0xca01af8e025446022da102e3ce0c03])
                (.branch 149
                (.leaf [
                  0x2d252a03ea0d04760489ecf20c04497540c004ed1c071604,
                  0xa1014601ceb1028e5c02dec9f0c404])
                (.branch 242
                (.leaf [
                  0xc5b65c1804ca0d9a40043c2db947049d8e16c404070476df04,
                  0xda011c01d6afaa0349462503])
                (.branch 117
                (.leaf [
                  0xe34726f704f0c907c4043b3c2d18045cc5bcdf04b19d8eaf04,
                  0xea01da01462502d6a402ca9a0d03])
                (.branch 12
                (.leaf [
                  0xead676df04f818c55c0416251ced044640af3b04b6a1c4f704,
                  0xca01a40154da029d8ec0039a474903])
                (.branch 196
                (.branch 45
                (.leaf [
                  0xc0019a0189f8025cdf0246494003b1cee3d404])
                (.branch 177
                (.leaf [
                  0xa401df8902ec3cea03544946035cf83b03])
                (.leaf [
                  0x9a403b03ecc0da037e49462504ce6ce38904ea04183c0454cb5cd404,
                  0xf801df012a01a44202])
                )
                )
                (.branch 92
                (.leaf [
                  0xc946077e049a40b1f0040425164904b9ec3c2d040d1cdeed04,
                  0xea01ca01dac002d6a4026c988903])
                (.branch 152
                (.leaf [
                  0xc5d4a43b04da3c2d2a04ea0476df04b18e40c0041c1607ed04,
                  0xd01f0d60246254903ecdec903])
                (.branch 177
                (.leaf [
                  0x70dde1c04aaa7a147043b2689f804c9ec3c2d0476eddfd604,
                  0xf701ea01ca018fa40254464903])
                (.branch 197
                (.leaf [
                  0x2daab90340f0af03499a2647041cde7ec904048e162504070d76ed04,
                  0xd60146019d89023cea02])
                (.branch 201
                (.leaf [
                  0x2a47029a0d40038e2504df04f8183b26046ca4a1b604a7daaa8904,
                  0xf7018f015401bcb9d603])
                (.branch 137
                (.branch 37
                (.leaf [
                  0xcb01f0ea0247b6020dde409a04a1a4d603])
                (.leaf [
                  0x464902af9af0033c2d4247040476071604a1a4f7d604edde0d4004,
                  0xea01c0011c01b6cb02])
                )
                (.branch 37
                (.leaf [
                  0x9a400d038fa16c03d6d43b03b9a747ce04def018f804dacbb6a404,
                  0xea01aa5402ece3bc03])
                (.branch 214
                (.leaf [
                  0x9d8ec00318f88f0346071603ec47a7b604ca9a400d04da2a3c2d04,
                  0xe3015442027e6c02])
                (.branch 45
                (.leaf [
                  0x1cde02cab6bca7048e9df0c004e3d426f704764607df040ded9a4004,
                  0xf801ce01af014901])
                (.branch 182
                (.leaf [
                  0x49c002ea3c0403aff09d8e04f8e3263b04761c1607040ded9a4004,
                  0xde014601ceaa02])
                (.branch 222
                (.leaf [
                  0x4676028e490403bc2ada3c0426cbd4f704aaa4af3b04a7b9ce4704,
                  0xea01a18f02])
                (.branch 64
                (.leaf [
                  0xf818ea03cecbbc0307160403a4a18fd40447ec2a3c04b9aaa7da04,
                  0xe301df019d017e01])
                (.branch 71
                (.leaf [
                  0xf07e02541c02ea04df03a46ccb0316af8e03dac0f81804760d07ed04,
                  0xbc018f013b01])
                (.branch 218
                (.leaf [
                  0xca1c0246af02ea42f003a16c7e038e04ed039a263b49040d76071604,
                  0xce019d01])
                (.branch 13
                (.leaf [
                  0x544602a4a102f09daf03ce3c8f03498ef703cbb9aaa704e3d4263b04,
                  0xf801ecbc02])
                (.branch 203
                (.leaf [
                  0xa142029a8f022af00249467e033c04ea038e9daf3b04ed1c160704,
                  0x7601f8e302])
                (.branch 237
                (.leaf [
                  0x3c2a026ce3028f9d0246490218263b03a7b9bcce0442d4a1a404,
                  0xf701c001afaa02])
                (.branch 59
                (.leaf [
                  0xcadf028fce022a1c025442f0037e6ca1031604760704b9ecbca704,
                  0xf701ea01c001])
                (.branch 167
                (.leaf [
                  0x761c02494602ea423c03e3d4f703f018c0039d9a8f2604078e041604,
                  0x6c01])
                (.branch 22
                (.leaf [
                  0x5401ecea3c03ca9adf03a48fa103c0f8f003cebcb9aa0426f7e3d404,
                  0x7e01])
                (.branch 206
                (.leaf [
                  0xca019d9a02a418027ea102544649032a1c02ea04df7604af8e07f004,
                  0xf801])
                (.branch 240
                (.leaf [
                  0xaa01494602ca1c027604df038f6ca4a104bcb9ec3c04d4e326f704])
                (.branch 161
                (.leaf [
                  0xe30146019d8e02541c02bcb93c0318f8c003499a260376df070404,
                  0xea01])
                (.branch 223
                (.leaf [
                  0xf80154019dc0022a1c02b9a442037e6c49033c8f1803ece3f72604])
                (.branch 60
                (.leaf [
                  0xf801ca018ec0027e1c02afa4aa039a9d760354464903e3d426f704])
                (.branch 247
                (.leaf [
                  0xea01ca01c001af016c01b9bc028f9a025442027e46077604182aaa03])
                (.leaf [
                  0xbc2aaa036ce3ec03b942a403048e49031c7e0776048f2618f804,
                  0xea01ca01d4c002465402af9d9a03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c193 :
    checkPm1HalfCert 250
      0x1853408c4504e31124284922528c20040601040309003c51a00246019403090 11
      t_Table2Half_c193 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_193`. -/
theorem Table2Half_250_chunk_193 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1853408c4504e31124284922528c20040601040309003c51a00246019403090 11 c = true :=
  ⟨t_Table2Half_c193, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c193⟩

private def t_Table2Half_c194 : NatCert :=
  (.branch 110
    (.leaf [
      0xa9abc0038926119d040ad664dc044cea1928044325d50404,
      0xcab502f09f02374602f7da7ae304])
    (.branch 208
      (.leaf [
        0x47c44c033bf8e303252d3c03652f892604185766c004dceb647304,
        0xab01da68029ff002b8b5a303])
      (.branch 115
        (.branch 218
          (.leaf [0xce01cac7b5039d26023746afa004])
          (.branch 137
            (.leaf [
              0xf101c0014d013c2d02f7c7a403af46f43704])
            (.leaf [
              0xc0b5024ddfca033c2db903ce26e3f7043746a0af045766188f04,
              0xf801f4f102c7a4029d7a02])))
        (.branch 220
          (.leaf [
            0x463b02ab19a0a3043c2dd59f04c4f71147042026f81804aff44c2804,
            0x4d019a8f02e3c0665704])
          (.branch 235
            (.branch 24
              (.leaf [
                0xab01dfaf02a31102f747a9036d4c372804])
              (.leaf [
                0xdf2faf03f8d59f03f726115c04abc0a9a3043c2dda8f04204c372804,
                0xa40147016657026d0a02]))
            (.branch 163
              (.leaf [
                0xf0ea9ff804372546af0418da576604f7ce47e50428042d3c04,
                0xdf01b9014c01656802e33b5c3e04])
              (.branch 71
                (.branch 24
                (.leaf [
                  0xb501ab016dd602f143df03af25372804])
                (.leaf [
                  0xf12fdf370457da8f8904f00ad6af04432566c0040419ea2804,
                  0xb501ab01a4016d3b02f8d59f03])
                )
                (.branch 175
                (.leaf [
                  0x20f143039f19ea0326f7cee3045766b9033c2dd50404898fda1804,
                  0xf801ca01abc0026dc76803])
                (.branch 101
                (.branch 40
                (.leaf [
                  0xb901e3c002ca4d02433b028f18f8da04])
                (.branch 25
                (.leaf [
                  0xb9014d018ff80225ca0246433b03e3dac0d504])
                (.branch 213
                (.leaf [
                  0xdf018f011101f00a02b9ab023b4d02b54cf44604])
                (.leaf [
                  0xdfca4d0311e302b5f44603da8f18f80443254cc00437a004ea04,
                  0xab013b019fb9020af002])
                )
                )
                )
                (.branch 40
                (.leaf [
                  0x64f12f4304b8a9a4f704504d3e3b0466f8e3da04187a898f04,
                  0xca01c09d02b9c768035cce5703])
                (.branch 143
                (.leaf [
                  0xa0df4d03e3c0d59f04f00a64031146254304ab4c37190404ead66d04,
                  0xb9013b01f7f402cab502])
                (.branch 160
                (.branch 218
                (.leaf [
                  0xce01ca014c01643b02f00ab8032611254304])
                (.branch 24
                (.leaf [
                  0xca016401f7f402b9b8024c432503e3cee21104])
                (.branch 37
                (.leaf [
                  0xf401ce01a401f00ab803f850b9037ae33b03])
                (.leaf [
                  0x2d3c02b8a4f70364f00a03c057664304f8e3263b04e25011b904,
                  0xce01ca017a01f44c02])
                )
                )
                )
                (.branch 100
                (.leaf [
                  0xca68df03b9a4b803c0ab4c9d043c2d189f04e3cee2e504577a89da04,
                  0x3e01f43702f826f703])
                (.branch 24
                (.leaf [
                  0x46b53e03b8d6c7b90443259d03a99adfca04f1e211f704374cf4e504,
                  0xc4016d6802e3ceab03])
                (.branch 76
                (.branch 185
                (.leaf [
                  0xf701df01f00a023be3265c04d5caa90404])
                (.branch 247
                (.leaf [
                  0xd501f00a02df8968ca04503b2d3c04])
                (.leaf [
                  0x7a8968030a04025cce11e204c7b8caa904503c2dda04f826e33b04,
                  0xf001df01d501a401])
                )
                )
                (.branch 185
                (.leaf [
                  0xf00a19039aa9ca036d46f4034d5c263b04c025439d04ea0437df04,
                  0xf701d501b5013ee302])
                (.branch 223
                (.leaf [
                  0xabce027a665703503c2d3b04f00ac7c404d59fc09d041126f8e304,
                  0xf7a402b53e02])
                (.branch 247
                (.leaf [
                  0xb589020af002463702ca689a03504d3b3e045766c0430419ea2d3c04,
                  0xab01d59f02])
                (.branch 157
                (.leaf [
                  0x503c2d033746a903f4b5e5d6044dca2f03c70a19ea045766e3da04,
                  0xf801f1ce02b8a402])
                (.branch 218
                (.leaf [
                  0x3b9a020a19f003462fb50304eaa9370425431126046dd6c7b804,
                  0xab019f01cac4025cce02])
                (.branch 59
                (.leaf [
                  0x2fb502ca68a903f00ac4e504572566c0042011f1e20404ea193704,
                  0xf401ceab02d59f02])
                (.branch 234
                (.leaf [
                  0x5cce02c4504d039a68f4037a66e35704f143ca3e04262f201104,
                  0xc001a4018901462502])
                (.branch 227
                (.leaf [
                  0x4d2f0225204303d6c7c450042d04190a049a68a9ca046d46f43704,
                  0xf0013c01b5b802])
                (.branch 240
                (.leaf [
                  0x7a6802ce265c033c2d2503504d3e03d50437a9048911202f04,
                  0xca01a401f446b503])
                (.branch 37
                (.leaf [
                  0xce89026d9f027a5c0219b502a99a68f404504d2f3e040ae5d6c704,
                  0xf801c401b8a402])
                (.branch 47
                (.leaf [
                  0x6db8025c57ce033c199f0404f4689aa90466f8d5c004e50ac7d604,
                  0xc401ab01a401])
                (.branch 169
                (.leaf [
                  0x6d9f0243576603d6b5e5c4044d5c3e033c2d190a04ce89201104,
                  0xf801e2017af102])
                (.branch 196
                (.leaf [
                  0x9a68025cf802ab19028920ce036d46b803574366c0043c2d049f04,
                  0xf101d501a401])
                (.branch 25
                (.leaf [
                  0xf8d5026d46027a5c029acab8035743c06604504d3e03ce26208904,
                  0xe201a4016801])
                (.branch 67
                (.leaf [
                  0xf89f02d6b8a4037a68890337f49a03e2ce5c03502d3c030ac76de504,
                  0xab014d01])
                (.branch 109
                (.leaf [
                  0xab01a401f1e2ce039aca02d52d3c037a5766034d3e5c032611208904,
                  0xf801b501])
                (.branch 137
                (.leaf [
                  0xa4015c01c0ab02504d02469f020ad6c7b8043c2d04d504e59af43704,
                  0xf101])
                (.branch 206
                (.leaf [
                  0xa4019a010a0146f437037a6668034d503e03d5042d9f04b5c7b8ca04,
                  0xf801])
                (.branch 213
                (.leaf [
                  0xa4012601b54602f10a02577a024d3e5c03f4689ae504502011e204,
                  0xab01])
                (.branch 80
                (.leaf [
                  0xc0ab02f10a0268ca02a49f025c7a0237f4e5036657040346b8b503,
                  0x2601])
                (.branch 229
                (.leaf [
                  0xf801ab01ca4d0246b8025766c0037a115c039f3c2d0404f1203e03])
                (.branch 184
                (.leaf [
                  0xf801e201ab01680137f4025766024d3e5c039f2d043c047a11f12004])
                (.leaf [
                  0xa4d6c7037a5766034d3eca034637f403f826115c040a2d3c0404,
                  0xb501ab019a6802f1e220039fc002])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c194 :
    checkPm1HalfCert 250
      0x1930c2c9461449103208a19a400820004086170108130c85880a16103020410 11
      t_Table2Half_c194 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_194`. -/
theorem Table2Half_250_chunk_194 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1930c2c9461449103208a19a400820004086170108130c85880a16103020410 11 c = true :=
  ⟨t_Table2Half_c194, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c194⟩

end ForbiddenDifferences
