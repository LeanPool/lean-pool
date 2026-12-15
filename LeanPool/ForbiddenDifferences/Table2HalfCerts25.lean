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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 25)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c103 : NatCert :=
  (.branch 93
    (.leaf [
      0xed769f03dcc710032620f20385a3ca03751becb9046d1fde0d04,
      0xf101cb960242c502])
    (.branch 117
      (.leaf [
        0xea9f810368dc02a3268503cac7100d04e3dabcc504192d3c1804,
        0x483902f12002])
      (.branch 13
        (.leaf [
          0xe3c54803963c2d1904b66854cb04a3208f032689d4ce04bcecb9da04,
          0xf201dc014901])
        (.branch 72
          (.branch 143
            (.leaf [
              0xec015401dcca0276850219ea02de5b6d9f04])
            (.branch 159
              (.leaf [
                0xec018401a3f102dc68c7ca041b0c262004])
              (.leaf [
                0x81760226f2022d193cea04dcc7ca6804200c1bec046d5b84de04,
                0xf101b6540285a302])))
          (.branch 132
            (.branch 25
              (.leaf [
                0xec01d401ca68dc033420260357c0f2cb04])
              (.leaf [
                0x576c02c768dcca049f182dea0426a32049043c42341f04d4c0cbf204,
                0x1c01f1ec02]))
            (.branch 159
              (.branch 143
                (.leaf [
                  0xdcca02ec2a0242ab023143341004])
                (.branch 32
                (.leaf [
                  0x570131012a01dcc768ca04ab42391004])
                (.leaf [
                  0x57011b01c768dc0331a343ca042aecdac50426ce0c89044239341004,
                  0xf101ab01])
                ))
              (.branch 27
                (.leaf [
                  0x968102bcf1c5ca045754d48904aba34934047668c76d043143de1f04,
                  0x85015b01eadc02])
                (.branch 236
                (.branch 31
                (.leaf [
                  0xd4017601a38f025b49021804026885ca03])
                (.leaf [
                  0x7e5b49038f68c7035442d45704ca85a31c048104766d043143341004,
                  0xdc01191802])
                )
                (.branch 87
                (.branch 202
                (.leaf [
                  0xab012a01262002816d76032d193cea04])
                (.branch 118
                (.leaf [
                  0xdc01a3f1025b26022abcc503193c2d1004])
                (.branch 163
                (.leaf [
                  0xea01bc015b0168dc0281c5022d2a103c04])
                (.branch 16
                (.leaf [
                  0x6801ead5022685021c6d02f1c5bc2004])
                (.branch 60
                (.leaf [
                  0xf1018501262002c7dcc503ed5b1c6d04])
                (.branch 234
                (.leaf [
                  0x5b01856802312602f1c5bc20042a1c02])
                (.branch 197
                (.leaf [
                  0xd501856802192d02312602ed6d5b1c04])
                (.branch 28
                (.leaf [
                  0xab0181012601d52d02f1bc2003dc68c703])
                (.branch 109
                (.leaf [
                  0xd501ab0185012a01312602f1bc20032d1902])
                (.branch 199
                (.leaf [
                  0xf101ab01850181013101ed5b022d2a02202602])
                (.branch 38
                (.leaf [
                  0xf101ed01d501ab01810168dc022abc022d1902])
                (.branch 241
                (.leaf [
                  0xd501ab0181013101856802ed5b022a2d02])
                (.branch 45
                (.leaf [
                  0xdc01ab0181013101ed5b02bc2002856802])
                (.leaf [
                  0xdc01d501810131012a01ed5b02ab190220bc02856802])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 60
                (.branch 202
                (.leaf [
                  0x7e015401207602c06d490326e3d4f204])
                (.leaf [
                  0xc7dc02c06d7603204349a304b654cbc5042689f2d4045bed1cde04,
                  0x85017e01f1e302])
                )
                (.branch 129
                (.branch 163
                (.leaf [
                  0xdc015b01bcce0254680239de022d2a0c03])
                (.branch 222
                (.leaf [
                  0x68012a01342602192d02f1bcce2004])
                (.branch 202
                (.leaf [
                  0x54012a01ab343903192d02ce26200c04])
                (.branch 52
                (.leaf [
                  0xd5016801cebc02ed1c540319c7022a0c2d03])
                (.branch 28
                (.leaf [
                  0xab01f1bc02d52d02dc68c703260c20ce04])
                (.leaf [
                  0xd5c702ed5b02856802315402f1dc43032d1902bc2a3903ce0c202604,
                  0xab01])
                )
                )
                )
                )
                )
                (.branch 222
                (.branch 218
                (.leaf [
                  0xce011001ea7602a334260349190403])
                (.leaf [
                  0x2a100289b968038fd4c5b6044934a326040419962d04bccef12004,
                  0xcb01ea7602])
                )
                (.branch 57
                (.branch 137
                (.leaf [
                  0x8501ed5b02f1434903962d1903c7ea766d04])
                (.leaf [
                  0xf1dcda03ed5bca0396192d030ce3cef204766dc76804432049a304,
                  0xea015401852602])
                )
                (.branch 242
                (.leaf [
                  0xdcc5da03b9b6ab0376c76d03182d19040431a31cca0443341f1004,
                  0x960185015b4902])
                (.branch 197
                (.leaf [
                  0xb989680319101f03edea6d760426495b340443311ca3040c2d960404,
                  0xd50185017e01])
                (.branch 52
                (.leaf [
                  0x6dc776038fb6d403ed1cca0319ea2d1804b9bcce0c04546889da04,
                  0xcb012a01e3d502])
                (.branch 137
                (.branch 16
                (.leaf [
                  0xf101cbb602851c02d549026dea047604])
                (.branch 118
                (.leaf [
                  0xf101b60196cb025b4902422d1f1904])
                (.branch 25
                (.leaf [
                  0x85013101cbb602ed6d5b03d543c003])
                (.leaf [
                  0x85015b01d5c702b64202cb962d03abc04903edea046d04311c431f04,
                  0xf101])
                )
                )
                )
                (.branch 45
                (.leaf [
                  0xb6bc0231260276c76d6804abe3d4ce04ed5b1cca04204943a304,
                  0xc0018501f1dc02])
                (.branch 67
                (.leaf [
                  0x2a01ed7e5b03e3abd4036dc768031819ea03b9bcce0c0454cbdab604,
                  0x8f018501])
                (.branch 218
                (.leaf [
                  0xca85021fc7027e0c6c03ea76040331a326035b1ced6d041042ab1904,
                  0xce014901])
                (.branch 163
                (.branch 12
                (.leaf [
                  0x5b01eadc02b61802766802541f1003])
                (.branch 182
                (.leaf [
                  0x76015b01e3ce02961f1003ea04dc03])
                (.leaf [
                  0xbc2a027668026ce3025b7e0218ea040354421f100496b9cecb04,
                  0xdcd402])
                )
                )
                (.branch 206
                (.leaf [
                  0xd5c702856802194902b62a1803ed5b10ca046d76ea040454311f1c04,
                  0x7e01])
                (.branch 16
                (.leaf [
                  0x851c02cbb66803f120bcb9047e496c03ea046d76048fd4260c04,
                  0xe3d502])
                (.branch 12
                (.leaf [
                  0xf14902eadc02315402c0d518031fab1903ed5b1cca0468c7766d04,
                  0xb6018501])
                (.branch 31
                (.leaf [
                  0x8576026ce30249c002ed5bca038fd4260318ea04d504b968b6cb04,
                  0xbc01])
                (.branch 118
                (.branch 182
                (.leaf [
                  0xf101e301dc0196015b01490126011901])
                (.branch 203
                (.leaf [
                  0xe301dc018f015b0142012a014919f103])
                (.leaf [
                  0xe301dc0196012a015bca025442d4036c491903188f2603b9bcf103])
                )
                )
                (.branch 182
                (.leaf [
                  0xf101c70185013101961902e3c0d503ed5b1c0326204903dcea046d04])
                (.branch 73
                (.leaf [
                  0x85013101edea02e3bc028f180242d4022a1c0296b9cb03dcc768ca04])
                (.branch 202
                (.leaf [
                  0x7e0154012a01e3c002b996026d6c022018028f26d403ea4219ab04])
                (.branch 212
                (.branch 109
                (.leaf [
                  0xbc01b901850131012a01200119011801])
                (.leaf [
                  0xc70196016c0131012a0185680220bcb903ed5b1c03ea18041904])
                )
                (.branch 109
                (.leaf [
                  0xf10185017e012a01543102d5e302ab421903cbbcb9038f20261804])
                (.branch 24
                (.leaf [
                  0x960185014201f1bc02315402e36cab037e5bed1c04dc68c7b904])
                (.branch 185
                (.leaf [
                  0xc0018f01850154012a01ea1904033126026ce3d5037e5bed1c04])
                (.branch 25
                (.leaf [
                  0xdc0185013101bc2a02ed7e5b03d5c0e303cb6854038f202603])
                (.branch 28
                (.leaf [
                  0xf101c001ea4202cbbc0268dcc7036ce3ab0326208f039604d503])
                (.branch 38
                (.leaf [
                  0xf101c0019601ed54022abc026c7e02dcc7680342ab02d504ea03])
                (.branch 213
                (.leaf [
                  0xdc0185013101ab4202bc2a02ed7e5b038f20f103cb685403])
                (.branch 104
                (.leaf [
                  0xc0019601420131012a017e5b02f120bc03ea04ed036ce3ab03])
                (.branch 171
                (.leaf [
                  0xcb0185012a01dc04028fc7023154027e5bed03f120bc03])
                (.branch 188
                (.branch 237
                (.leaf [
                  0xdc01c00196018f0185016c0142013101])
                (.leaf [
                  0xc00196018f0185015b0142017e6c02315402eadc0403])
                )
                (.branch 234
                (.leaf [
                  0x960185015b0131012a01e3c0028f20f10354cb027e6c02])
                (.branch 84
                (.leaf [
                  0x85015b012a01dcc702e3c0027e6c02960402f1208f03])
                (.branch 108
                (.leaf [
                  0xc0018501420131012a01ed5b02f12002c7dc02960402])
                (.leaf [
                  0xe3018501420131012a01dcc702cbc002ed7e5b039604028f20f103])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c103 :
    checkPm1HalfCert 244
      0x6340854304ca11240080880408232406031002890030c121224419b013010 10
      t_Table2Half_c103 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_103`. -/
theorem Table2Half_244_chunk_103 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6340854304ca11240080880408232406031002890030c121224419b013010 10 c = true :=
  ⟨t_Table2Half_c103, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c103⟩

private def t_Table2Half_c104 : NatCert :=
  (.branch 101
    (.branch 16
      (.leaf [0xdf01da01c901a3018f0175014d013b01])
      (.leaf [
        0xa4f02cadf4d0337abc9031134a3032a251607047561314304,
        0xb5013b01da8f8403]))
    (.branch 143
      (.branch 16
        (.leaf [0xec01df01c90164014d013b01])
        (.leaf [
          0xab424803cab5dc030a07c9034f3b4d700461316443043734162504,
          0x2a01dfd60211ec02]))
      (.branch 220
        (.branch 12
          (.leaf [0xc4a3023b9502ab48390361703103])
          (.leaf [
            0xecc9ab034d3b6e0331847561044857420311a3267004071b2a3904,
            0xc4012001955d02]))
        (.branch 163
          (.leaf [
            0x75ec025d5c4803e5df68da04614f10840442570cce043e1b2a3904,
            0xc901c53b02253702])
          (.branch 47
            (.branch 16
              (.leaf [
                0x7501c9c402da68e5033b95c5035d5c57ce04])
              (.leaf [
                0xc91607c404b83b950375ab84035c57ce42044f0ad6c7042539485d04,
                0xc501a901e5da6803]))
            (.branch 16
              (.branch 137
                (.leaf [
                  0xe501c9019501f164025cc502c4504d6e04])
                (.branch 110
                (.leaf [
                  0xc9018e01750164015d01269802ecc5da7a04])
                (.branch 122
                (.leaf [
                  0xc9016401df9502e5ce2603503e4d0c04])
                (.leaf [
                  0x64c40275579803e568dfda04263b5c03c520ecce040c503e4d04,
                  0xc901f18e02955d02])
                )
                ))
              (.branch 57
                (.branch 223
                (.leaf [
                  0x7501c9b5024f61022611ce0c040ac764c404])
                (.leaf [
                  0xe5da6803c464610389cee20343c9b5ca044f0ad6c7040c20112604,
                  0xf18e02b8a99503757002])
                )
                (.branch 32
                (.branch 112
                (.leaf [
                  0xe501ab01b895a9035742022a5d4803c4d6c70a04])
                (.branch 199
                (.leaf [
                  0xab013184025c4d8e037516574204072a5d4804])
                (.leaf [
                  0x68a9028e5c4d3b04cac9c4b50475165742040ab8314f04072a485d04,
                  0xe501ab840295d602])
                )
                )
                (.branch 196
                (.branch 93
                (.leaf [
                  0xf1ec02703b02b8a9df03421b7503])
                (.branch 117
                (.leaf [
                  0xf1015c0168da024f3b02254802b8a995df04])
                (.branch 72
                (.leaf [
                  0x6801f1ec02841b0c033b4f7003b895a9df04])
                (.branch 132
                (.leaf [
                  0x6801f1ec025c3b0257423403b895a9df04])
                (.branch 223
                (.leaf [
                  0xab014f3b022aec0257340242ce1b0c04])
                (.branch 66
                (.leaf [
                  0xf10168013b7002ec2ada8904b8a9314f04])
                (.leaf [
                  0x95016801705c3b03ec2a1bda044f31b8a904f143342504ce0c895704,
                  0xab01])
                )
                )
                )
                )
                )
                )
                (.branch 66
                (.branch 112
                (.leaf [
                  0xe501f1ec02b8a90264d6c7035d892ada04])
                (.branch 137
                (.leaf [
                  0xf1010701e5d602a9b8c7036164314f04])
                (.leaf [
                  0x8ef111035d8407033bd6c76404caa968df04ec3e2ada04b826314f04,
                  0xe2016101b5e502])
                )
                )
                (.branch 112
                (.branch 93
                (.leaf [
                  0xe501b801981b02a93702ecc5f1036450d6c704])
                (.branch 206
                (.leaf [
                  0x95017a0143010ab8023734022ada02a950c76404])
                (.branch 218
                (.leaf [
                  0x4301b8a902980c02ab373403d60ac76404])
                (.leaf [
                  0xab370289987a0350a995032a1b0cec04640ad6c7044334574804,
                  0xe501b801f1c502])
                )
                )
                )
                (.branch 137
                (.branch 100
                (.leaf [
                  0xe5011b01c5ab02b8956e0307c93703])
                (.branch 199
                (.leaf [
                  0xf101ab34025c4d1b03433161033725071604])
                (.branch 55
                (.leaf [
                  0xc501614302509502b80ad64f046e1b5c4d04])
                (.branch 10
                (.leaf [
                  0xc5014301166102a95095033425ab036e1b5c4d04])
                (.leaf [
                  0xc907024fd602c5ab02a9b89503f134251604504d1b6e0443316103,
                  0xe5015c01])
                )
                )
                )
                )
                (.branch 67
                (.leaf [
                  0x987a680316073703b84fd60a04c55ccee2046e5095c7044d2a0c1b04,
                  0xec01e5da02a9ab02])
                (.branch 92
                (.leaf [
                  0xda50ec03ca986803d64f0a3104341625f104c9070c8404b895a9c704,
                  0xe5017501ab3702])
                (.branch 206
                (.branch 100
                (.leaf [
                  0x8e01687a023707023e2ada03cab895df04])
                (.branch 202
                (.leaf [
                  0x7a010a013734022ada02504f3b0307168e03])
                (.leaf [
                  0x613e027a68da030ab8c7032a25160704504d4f3b043731a9df04,
                  0xb5019501348e02])
                )
                )
                (.branch 37
                (.leaf [
                  0xa9509503e56e68030a4f3103ecc57ada044d3e0c1b043bd6b8c704,
                  0xc90198b502617502])
                (.branch 77
                (.branch 10
                (.leaf [
                  0xb501950184016801ec117a03ab37a9035716347504])
                (.leaf [
                  0xecc9ab03577a750331a93703b8d6b5c70407845d0311f1163404,
                  0xe201950168e502])
                )
                (.branch 218
                (.leaf [
                  0x8eb5027534ab036e3bc7b804980c112604c9370716040a644f3104,
                  0xd601a90161ca02])
                (.branch 12
                (.branch 223
                (.leaf [
                  0xb5017a01ab610216344803c73b4f6404])
                (.leaf [
                  0xca68a903e5d6b5037a48c503373416f104614f6431043b95b8c704,
                  0xe201ab8e02])
                )
                (.branch 49
                (.leaf [
                  0xe568c703ecabc503b53e98038e11f17a042a1b071604953b506e04,
                  0xe201c95702])
                (.branch 199
                (.branch 22
                (.leaf [
                  0xdf017a013eec02ab845d03269802])
                (.leaf [
                  0x2601846102ec3e2a038ef1110337df07037a751b98045d48ab3404,
                  0xe2015701])
                )
                (.branch 241
                (.leaf [
                  0xc9b502a968027557029550d6035d48ab032a1b8407043bb8264f04,
                  0xe5016101])
                (.branch 7
                (.leaf [
                  0x3411026e68e503cac53e037557987a04a94f6450043bb8952604,
                  0xd601ecab02])
                (.branch 22
                (.leaf [
                  0xe5d6260384abc5037a6898030a4f5d036e3e503b04a9dfb89504,
                  0xec01cab502])
                (.branch 79
                (.leaf [
                  0x4801e21102c9b5ca0337ab340368e56edf04ec3e2ac504751b7a9804,
                  0x9501])
                (.branch 152
                (.leaf [
                  0x8e016101c90a02c52aec03a93702d63b5064046eb8df035d4834ab04,
                  0xe501])
                (.branch 80
                (.leaf [
                  0xe526022ac502c93702b80a028eb5025d57340368cadf03756184ab04,
                  0x7a01])
                (.branch 171
                (.leaf [
                  0xe2015701cab8b5037a1102640a022a1b3e039526d63b0468e5df6e04])
                (.branch 223
                (.leaf [
                  0xc9b5027a3b02261102846175030a64025d485734043e2aec1b04])
                (.branch 122
                (.leaf [
                  0xc90161012a8402e5e26e0334370264d60a033ecab503a92695b804])
                (.branch 38
                (.leaf [
                  0x7501e2c502c937028eb502686e02640a02485702613eca035d842a03])
                (.branch 110
                (.leaf [
                  0xec01d6018e01a9370248c5025d0a0275618403cab5c90364113403])
                (.leaf [
                  0xa968ca03e20ae503841bc903d63b95b804ec3e2ac50464113403,
                  0x3701b58e027561025d485703])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c104 :
    checkPm1HalfCert 244
      0x21024944046b001200a080120c210042141323081a10c4a92846108431480 10
      t_Table2Half_c104 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_104`. -/
theorem Table2Half_244_chunk_104 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x21024944046b001200a080120c210042141323081a10c4a92846108431480 10 c = true :=
  ⟨t_Table2Half_c104, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c104⟩

private def t_Table2Half_c105 : NatCert :=
  (.branch 101
    (.branch 132
      (.leaf [
        0xcb01b5018b013b015ec0024ddfca030af0ea03])
      (.branch 129
        (.leaf [
          0xab018b0154013b01b5a102df433103bc4da7ca04])
        (.branch 167
          (.leaf [
            0x8f01e3ab025e3b028b3122030a4fea0343f0c003])
          (.branch 192
            (.leaf [
              0xea01b9018f013b017ea10254310a03bc4ddfca04])
            (.branch 202
              (.leaf [
                0xea01e3017e018fda02b9ab025e4f3b03540af003])
              (.branch 234
                (.leaf [
                  0xe3018f014d015431027ea102433b02cbb9bcda04])
                (.branch 49
                (.leaf [
                  0xb5018f015e01e3ab027ea1024d3b02cbb9bcda04])
                (.branch 218
                (.leaf [
                  0xab018b01b5a1024322025e4f3b037e0af003])
                (.branch 240
                (.leaf [
                  0xe301df01b5018fa1028b22024f4d3b03b9cbbc03])
                (.branch 59
                (.branch 203
                (.leaf [
                  0xb501ab018f010a018b22027ea102])
                (.leaf [
                  0xb5018f018b010a01dfbc02abb9027ea102542202])
                )
                (.branch 188
                (.leaf [
                  0xb501ab018f018b015e014322027ea102544f0a03])
                (.branch 34
                (.branch 79
                (.leaf [
                  0xe301cb01b5018f01b9ab027ea102])
                (.branch 161
                (.leaf [
                  0xe301cb01b901ab015e014d010a01])
                (.leaf [
                  0xe301cb01b5018f015e014d017e0a02b9ab02])
                )
                )
                (.branch 79
                (.leaf [
                  0xe3018f018b01dfcb02b9ab02b543027ea102])
                (.branch 161
                (.leaf [
                  0xe3018b015e014d010a0143df02b9ab0254cb02])
                (.leaf [
                  0xe3018f018b015e01df4d027e0a02b9ab02b5430254cb02])
                )
                )
                )
                )
                )
                )
                )
                )))))))
    (.branch 143
      (.branch 214
        (.leaf [
          0x7e015401432202ece3abc004ca4da703])
        (.branch 192
          (.leaf [
            0xea017e013b01dfca4d0354310a03b9bcaaa704])
          (.branch 223
            (.leaf [
              0xe301b5018b017e01b9ecab035e4f3b03540af003])
            (.branch 124
              (.leaf [
                0x5401e3bc02b543024f4d02ecabea03b9cbaaa704])
              (.branch 167
                (.leaf [
                  0xf0018b01e3ab025e3b02432231034f0aea6d04])
                (.branch 234
                (.leaf [
                  0xe3017e0154014d3b02ca433103bcb9cbaa04])
                (.leaf [
                  0x7e014d01ece3ab03540af0036d5e3b4f04cbbcb9aa0443ca223104,
                  0xb5018b01])
                ))))))
      (.branch 167
        (.leaf [
          0x313c02e58b9a6e044322c003810aeaf004b84f263b04d6c76d7c04,
          0xab015e50027ae3d403])
        (.branch 137
          (.branch 184
            (.leaf [
              0xab014301e5cb02507c023c22024d5cc503])
            (.branch 199
              (.leaf [
                0xcb01ab01a1019a0143c0023c31024d5cb603])
              (.branch 214
                (.leaf [
                  0xab0143c0026e3c025c4db6c5049aa92203])
                (.branch 169
                (.leaf [
                  0xcb01f043023c0a024dc5b65c04e57c6d6e04])
                (.leaf [
                  0xea0a4f0343312203a1a4e5034d5cb6c5043c95506e04f05e7c6d04,
                  0xcb019a01abc002])
                ))))
          (.branch 149
            (.branch 192
              (.leaf [
                0x68014d01843102eae50a037a5ca103200c3e2f04])
              (.branch 234
                (.leaf [
                  0xce014d017c6802a17a5c0343318403200c3e2f04])
                (.branch 124
                (.leaf [
                  0xf20143014f4d02abecce03b5a15c03200c2f3e04])
                (.leaf [
                  0x4d4f027a68f2034322318404b5a13e5c040af0e56d042fec200c04,
                  0x8b015e01ceab02])
                )))
            (.branch 203
              (.branch 79
                (.leaf [
                  0xf001e301b501a17e023cab028b7c6e0343202203])
                (.branch 124
                (.leaf [
                  0xe301b5014d01204302a9b8a103ea3cab5d04])
                (.branch 184
                (.leaf [
                  0x8b017e014d013c500243202203e3ab845d04])
                (.branch 234
                (.leaf [
                  0xe3019a012001a17e02433184034d6e503b04])
                (.branch 80
                (.leaf [
                  0xf001b5018b01e3ab027e0a5d032284433104])
                (.branch 34
                (.leaf [
                  0xb5a102f05e02e3ab026e4d3b030a7e5d03])
                (.branch 93
                (.leaf [
                  0xf001b5014d012001a98b9a03c76d3b6e04])
                (.branch 59
                (.leaf [
                  0xb501ab0120018ba902847ea103f00a3103])
                (.leaf [
                  0x5e014d01b543023cab02206e02a17e8403a99a8b3104c76d0af004,
                  0xe301])
                )
                )
                )
                )
                )
                )
                ))
              (.branch 93
                (.branch 199
                (.leaf [
                  0xdf01f2ec028b9a023e4d0298262f2004])
                (.branch 110
                (.leaf [
                  0xf001ecc502b5aad603a922ca0398f22603])
                (.branch 214
                (.leaf [
                  0xf29802a9229a03c5ec20032f4d3eca04])
                (.branch 154
                (.leaf [
                  0xf201b5016d01c54d02b9aaa4033e2fec2004])
                (.branch 32
                (.leaf [
                  0xf001b501a9014d01a4e5027c8bca036d3bb803])
                (.leaf [
                  0xb9ec0226982f038b6de503a9a4aab804503e4d3b047c22dfca04,
                  0xc501b501f2f002])
                )
                )
                )
                )
                )
                (.branch 110
                (.branch 129
                (.leaf [
                  0xd601ec7a02cab502aba90243312603])
                (.branch 192
                (.leaf [
                  0xea01ca012601aa7a02310ad603b6847e9804])
                (.branch 38
                (.leaf [
                  0xb5017e0122ca02f00aea03da7aaa03abc584b604])
                (.branch 132
                (.leaf [
                  0xec01ca01aab5025ea902d4f27a030af0d6ea04])
                (.leaf [
                  0xa95e027eaa0243ca223104f2e37a9804d4abc5b6044f0ad6ea04,
                  0xf001b501ecda02])
                )
                )
                )
                )
                (.branch 214
                (.branch 152
                (.leaf [
                  0xda01a9015c0143013c2202ecc5abc004])
                (.branch 197
                (.leaf [
                  0x683c02432f02a99a2203f27e0c03])
                (.leaf [
                  0x545c02847e8103caa99a68040cf2ece304204322034d3edab604,
                  0xc0017a2f023cab02])
                )
                )
                (.branch 152
                (.leaf [
                  0xda50ec3c044fb80aea04d4c5a43b048b22a9c0045ec77c6d04,
                  0xe5015c01abf0024331df03])
                (.branch 197
                (.branch 49
                (.leaf [
                  0xb5017e0168f202b950aa0c04ea5e6de504])
                (.leaf [
                  0x43b502f27ef003688b9a7c042fb9500c04a94f5e2604b80a6dea04,
                  0xe501aa013c2202])
                )
                (.branch 124
                (.branch 182
                (.leaf [
                  0x43013c01f2e302a94fea03aa20ce0c04])
                (.branch 170
                (.leaf [
                  0xe3014f01ec3cea034dd4f203432f3e03])
                (.leaf [
                  0xb9ab3c03b5a15c03b84fa9ea04daa4e3d40420432f3e04cebc0cec04,
                  0x54014df202])
                )
                )
                (.branch 170
                (.leaf [
                  0xa4f02ec3e3c039a8b68ca04d4f2e3c004f0e5ea6d0443312f2604,
                  0x5e01b64d02228402])
                (.branch 182
                (.leaf [
                  0x503c027ae30220f20cce04c76d0af00431a98b22045e4f3b2604,
                  0xea01c043029ae502])
                (.branch 242
                (.leaf [
                  0xa98b023cdab903432fb53e04b86ddf035e4fc750049aca223104,
                  0x5c01ab8402e50a02])
                (.branch 184
                (.leaf [
                  0xe58b6803ecceab3c04432022034d5cd403503e2f0c0484bce3da04,
                  0x7a015401817e02])
                (.branch 218
                (.leaf [
                  0x5ca1020cce0243ca2fb5045e4f3b2604c76d0af004318b22a904,
                  0x9a017e01eaab02])
                (.branch 229
                (.branch 47
                (.leaf [
                  0x7e015c3b02c0aba90384544f033c812203])
                (.branch 34
                (.leaf [
                  0x4f01ecab025c7a027e0cd403503e4d3b04])
                (.leaf [
                  0x7a013c8102432002aba9c00384544f31044d3b5cd404ec0c503e04,
                  0xca017e01])
                )
                )
                (.branch 12
                (.leaf [
                  0xc0ab02a48102a17a5c03df9a680343cab5036d5e4f3b04318b22a904,
                  0x5401eac702])
                (.branch 169
                (.leaf [
                  0x4d013ccebc0354f00a03b5433e036d8184037a3bd45c04b9ec202f04,
                  0xe3017e01])
                (.branch 47
                (.branch 109
                (.leaf [
                  0x9a017e01e3a402545c023cabce03])
                (.leaf [
                  0x5c01f07e028b689a03842254035e4f3bc704e3ceabc0043c0aea8104,
                  0xa401])
                )
                (.branch 59
                (.leaf [
                  0xc0b5027ea102546802bc20ec03f0810aea04abceb984048bca312204,
                  0xdf01])
                (.branch 34
                (.branch 92
                (.leaf [
                  0xab01a40168014f01f07e0a0350ecb903])
                (.branch 236
                (.leaf [
                  0xb50168015e01d4a4024f4d02f07e0a03])
                (.leaf [
                  0xb501ab015e4f02a4a1027e0af0037a68b9034d3e500326cee3d404,
                  0xbc01])
                )
                )
                (.branch 79
                (.leaf [
                  0x8b6802bc20027ef00243dfca037ae3d403b53ea15c043cceb9ec04,
                  0xab01a401])
                (.branch 212
                (.leaf [
                  0xb501f00a023e20029a8b68ca0450ecb93c0484433103ea5e6dc704,
                  0xbc01])
                (.branch 236
                (.leaf [
                  0xa4017e015484025ec7029a8b68034d5c024331dfca04816d0af004,
                  0xb501])
                (.branch 240
                (.leaf [
                  0x8b0184017a01df4dbc033c6802b5a13eca045020b90326cee35c04,
                  0xa401])
                (.branch 92
                (.leaf [
                  0xa401c0ab0268c7027e84022043029a8b31ca04503cb903ea0a816d04])
                (.branch 132
                (.branch 199
                (.leaf [
                  0xc0017a01df4d029a8b023c3e02262002])
                (.leaf [
                  0xdf01b501a4017a015ec0024d26023c0aea03503e20038b9a68ca04])
                )
                (.branch 202
                (.leaf [
                  0xa4017e017a016d015401265e02c0abcee3045020b9033cea0a8104])
                (.branch 60
                (.branch 38
                (.leaf [
                  0xdf01b5017e015401a4c7027aa102c08b6d03])
                (.branch 192
                (.leaf [
                  0x9a017e0154014d01c7a40220df027aa102])
                (.leaf [
                  0xb5017e0154014d01e3a4029a8b026d5ec7037aa1024320df03])
                )
                )
                (.branch 109
                (.branch 32
                (.leaf [
                  0xb501ab019a014d01a4e3025431027ea102])
                (.branch 227
                (.leaf [
                  0xb901b5019a0154014d017ea102433102])
                (.leaf [
                  0xa4019a017e017a015401bc4d02abceb903b53ea10343312603])
                )
                )
                (.branch 185
                (.leaf [
                  0xe3018b015401a17e02df4d025ec0020aea0243b53e03269a3103])
                (.branch 227
                (.leaf [
                  0x4d012001eab5027ea1029a688b03540a02c75e50034331df03])
                (.branch 32
                (.leaf [
                  0xb501ab01a4014d016854027ea1029a8b3103815ec0030ac7ea03])
                (.branch 199
                (.leaf [
                  0x8b015401a17a02df4d02817e02433e02ceabc003269a3103])
                (.branch 49
                (.leaf [
                  0xa4017e01eab5027a6802bc4d02ceab02c05e8103503ea103])
                (.branch 192
                (.leaf [
                  0xea01bc01a4017e0126017aa102540a02df9a6803503e4d03])
                (.branch 234
                (.leaf [
                  0xce01a4019a017e017a014dbc02546802432602503ea103])
                (.branch 161
                (.leaf [
                  0xceab02815e02540a02df4dbc038b9a6803432602])
                (.branch 38
                (.leaf [
                  0xb501ab01a4018b017a01dfbc02503e027e0a8103546802])
                (.leaf [
                  0xa4017a015401ceab025e5002dfbc4d037e0a8103b5433e038b9a6803])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c105 :
    checkPm1HalfCert 244
      0x5142884504ca113600e9205208a12540061207011a0085802804500001400 10
      t_Table2Half_c105 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_105`. -/
theorem Table2Half_244_chunk_105 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5142884504ca113600e9205208a12540061207011a0085802804500001400 10 c = true :=
  ⟨t_Table2Half_c105, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c105⟩

end ForbiddenDifferences
