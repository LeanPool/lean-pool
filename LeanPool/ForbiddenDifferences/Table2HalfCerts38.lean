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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 38)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c173 : NatCert :=
  (.branch 123
    (.leaf [
      0xf765d90368e5850342392e0d04964c8b033eb2a0b5041126e82b04,
      0xe301a301c3b49303])
    (.branch 43
      (.leaf [
        0x6568028ff83e03bc93a7f2049637b43c04d4c0da9004660cec1b04,
        0xe30158011801c3a002])
      (.branch 102
        (.branch 112
          (.leaf [
            0x37012a3902b28be503d49f8190043c2d0a1904])
          (.leaf [
            0x2d9f023e3c392a041126e8d9040a79817e043790857604b28ba01904,
            0xe501d4f702c39302a3b502]))
        (.branch 147
          (.branch 25
            (.leaf [
              0xe801c057023e6502f726f8e30468d98fda04])
            (.branch 229
              (.leaf [
                0xf801ab013e3c0257c002d911a3032d049f1804])
              (.leaf [
                0x11f7f8e304b5a0b23e0457c04c2e0404182d3c04a326d9e804,
                0x9f0165010a01da8f6803ab375803])))
          (.branch 144
            (.leaf [
              0xa3b5b2a004618475ed0454225749043c391b3e0426e8d97004,
              0xf8f702c9ab0268e565032a4802110cec03])
            (.branch 132
              (.branch 25
                (.leaf [
                  0xf2013eec02e8d9680348b157c004f726d46504])
                (.branch 101
                (.leaf [
                  0xb5011101b1180237a0020a6c021c8b9f0349c0b2a304])
                (.leaf [
                  0xa08b68e504180a2d3c04d4b1c09f0457486c4904d9b5a3b204,
                  0xf2011c013eec02374202e82611f704])
                ))
              (.branch 58
                (.branch 12
                (.leaf [
                  0xda0122d902a02eb5037668e503f8189f8104])
                (.branch 159
                (.leaf [
                  0x7501e56502c9b502d9da8f68043e2aec1b04])
                (.branch 218
                (.leaf [
                  0xde0165f202760d02b4227503a0c92eb504])
                (.branch 27
                (.leaf [
                  0xde01d401bc0196228103e5a0b52e046876d903])
                (.branch 180
                (.leaf [
                  0xde01a701d4e302e5760d038f68f203653ed903])
                (.leaf [
                  0x96228103e5bce3032d2ec903d48f75f80476b50dd904a72aecf204,
                  0xc301686502de18023ea002])
                )
                )
                )
                )
                )
                (.branch 159
                (.branch 101
                (.leaf [
                  0xb5011101da8f02614f022a75020aa3b203c937ab5804])
                (.branch 38
                (.leaf [
                  0xb5010a01da6802755702613e02ab37c942042a5d483904])
                (.branch 88
                (.leaf [
                  0xb50148423903f711e870042a1b0cec04d9688fda04])
                (.branch 143
                (.leaf [
                  0xb501482a02790a02f711ec03c93742ab04614f7003])
                (.branch 112
                (.leaf [
                  0xda013701ab5d02b20ae503ec1b2a0c045748423904])
                (.branch 178
                (.leaf [
                  0x790175011101da5d0237ab022a1b0cec045748423904])
                (.branch 218
                (.leaf [
                  0xb5017901750111a3024f6102c90c0a03393742ab04])
                (.branch 12
                (.leaf [
                  0xf70179014801b5a30268e5023739ab03614fd9e804])
                (.leaf [
                  0x75610268e5024857025d4f0a033eec1b2a04a311e8d904374239ab04,
                  0xf7017901c9b502])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 201
                (.branch 217
                (.leaf [
                  0xe50154012a018104b103f86c75034839185d04])
                (.branch 232
                (.leaf [
                  0xb1018b013e01755402f85d816c042a18483904])
                (.branch 93
                (.leaf [
                  0xf701b1013e018b79020de50275612203a3112603])
                (.leaf [
                  0x5475220365e56803b14f816c04f811f726040d04183904482aa7da04,
                  0xbc01a38f028b7902613e02])
                )
                )
                )
                (.branch 93
                (.branch 112
                (.leaf [
                  0x963702f21bec03e5b28b032e42de03])
                (.branch 217
                (.leaf [
                  0x8501ec9602f242b103e5a02e3704751bc3b404])
                (.branch 46
                (.leaf [
                  0xa30196017601f7f2023eb202228b8503c31bec7504])
                (.branch 133
                (.leaf [
                  0xed01b201960142f2024c3e02c3a07903b4ec1b7504])
                (.branch 178
                (.leaf [
                  0xc30122011101f24202767902964c3703edec1b7504])
                (.leaf [
                  0x22968b03613e4c03f7ec11260442f2de750437a0c3b4040de876ed04,
                  0x79011b01e5b502b1a302])
                )
                )
                )
                )
                )
                (.branch 117
                (.branch 46
                (.leaf [
                  0xbc011801f76502a385023ee3da038b68b2d904])
                (.branch 229
                (.leaf [
                  0x79013e014f81022d3c02a311d903483918b104])
                (.branch 217
                (.leaf [
                  0xe301a00185012d018137023948b103190a3c1804])
                (.branch 232
                (.leaf [
                  0x8b0181013e012d0137a002b1483903190a3c1804])
                (.branch 25
                (.leaf [
                  0xbc0181013e01856802390d02f726650348b1e3da04])
                (.branch 177
                (.leaf [
                  0x37018b68020d0a02f7261103b53ea0032d653c03])
                (.leaf [
                  0x688b02483965030d0a8103a3112685043eb5a0b2042d18da3c04,
                  0x79013701f74f02bce302])
                )
                )
                )
                )
                )
                )
                (.branch 13
                (.branch 218
                (.leaf [
                  0xf26502b437024f6102a311492604798ba01904])
                (.branch 180
                (.leaf [
                  0xe30179014f018f6802a74802653e02a3114903f2d4f72604])
                (.branch 38
                (.leaf [
                  0xb1018b01613e02546802bc48a70337c3a0032d96193c04])
                (.branch 236
                (.leaf [
                  0xa3016801614f0248b102f8d48f03375449038b7919a004])
                (.leaf [
                  0x8b799603bc48a703652d3c03614fa0c304f7e3d4f204a311491904,
                  0xb1016801375402f83e8f03])
                )
                )
                )
                )
                (.branch 177
                (.branch 217
                (.leaf [
                  0xe5a002f89602ec1b02544937033c2d0a1904])
                (.leaf [
                  0x76ed6103f711ec0349372254048f3c1b3e048b4c1c19046526e8e504,
                  0xf8de02a0b50268a7022d0a9603])
                )
                (.branch 232
                (.leaf [
                  0xde575442045849ab3704f818c039042d193cb404f20c7e6c04,
                  0x4801c3a08b03810a96033eec1b2a04])
                (.branch 25
                (.branch 242
                (.leaf [
                  0xdac3028576024839027061d93e04])
                (.branch 218
                (.leaf [
                  0xed01850139016526020cde027e76617004])
                (.branch 212
                (.leaf [
                  0xc301edde02688502bca72aec043e76706104])
                (.branch 236
                (.leaf [
                  0x85015401f88102574802d9688f037e61707604])
                (.leaf [
                  0x546802de57e30376ed617e043ea72a0c0448c039f804266570d904,
                  0xc301bc01f785028f8102])
                )
                )
                )
                )
                (.branch 180
                (.branch 217
                (.leaf [
                  0x8501f2e3c00358490ae50439486c5704])
                (.leaf [
                  0x7976ed03398f3e03e5f7266504a311851c04d4c057e3044f0a584904,
                  0x4c014801f2de6c03da68a703])
                )
                (.branch 192
                (.branch 12
                (.leaf [
                  0xa001546802f7851c035837e503ed79d97004])
                (.branch 60
                (.leaf [
                  0xd901a00185e5027ea702587902541ced03f711267004])
                (.branch 217
                (.leaf [
                  0xa00185012a017e6c0254420258e5370396042d0a04])
                (.branch 229
                (.leaf [
                  0x6c015442023e2aa703111c0279707e0396042d03])
                (.branch 112
                (.leaf [
                  0x8f011c01586c02bca72a035442370396042d0a04])
                (.branch 10
                (.leaf [
                  0xed01bc018f01a03702656802a72a3e038511f72604])
                (.branch 45
                (.leaf [
                  0xed01bc0168013ea70237a002792658031cf7118504])
                (.branch 55
                (.leaf [
                  0xbc01ed7e028f6802652679033e2aa703f7111c03])
                (.branch 28
                (.leaf [
                  0xa0016c014201bca7029604028f680279266503583e02])
                (.leaf [
                  0x8f01654202586c02960402546802ed7e7903a72a3e038511f72604,
                  0xbc01a001])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 217
                (.branch 108
                (.leaf [
                  0x96015401e585022a1802422e02c3a00403])
                (.branch 60
                (.leaf [
                  0xa00185015401f8e3f20358e5027e48495704])
                (.leaf [
                  0x7ec30254f257038158490a04422eab37042aec1b0c044839180404,
                  0xa001f8e3022d960285e502])
                )
                )
                (.branch 12
                (.branch 28
                (.leaf [
                  0xab01707902f8da1803e5b268a0048137584904])
                (.branch 73
                (.leaf [
                  0xda01edb5023918f803a0612e038b68857604])
                (.leaf [
                  0x18f8da03b5a3ed034839ab2e04a0688be504614f8570048137587604,
                  0x79014c01f7b202225402])
                )
                )
                (.branch 57
                (.leaf [
                  0xa0b5a3030a968103588b7903daa76854044f768570042649b2e504,
                  0x2d01f2ed024c610211f7e303])
                (.branch 73
                (.branch 27
                (.leaf [
                  0xd401bc019601deb5028b68768504a02e6103])
                (.leaf [
                  0xc3a0610365422d0385768b68048ff8d4f2042e1cedde04ec2a3cda04,
                  0x96011801e3bc02b5a702])
                )
                (.branch 60
                (.leaf [
                  0x8be5a0b20411a385700454574cde04f8e3f7260461761ced04,
                  0xb5017901f2d4024f5802a7487e03])
                (.branch 129
                (.branch 236
                (.leaf [
                  0xe5015401706102485702b28ba06804b5a31c8504])
                (.branch 28
                (.leaf [
                  0xc301bc01ab0157012d013ea702e568b2a00426706503])
                (.branch 112
                (.leaf [
                  0xab012d1b02e5b28b035754de03bc482aa704])
                (.leaf [
                  0x2d1b0268e5650357de5403bca72a4804a3112685043eb5a0b204,
                  0xf701ed01c38b02ab6102])
                )
                )
                )
                (.branch 222
                (.leaf [
                  0x4fc3a0032d0a026568e503962237040411f72670043e1b2ada04,
                  0xd401797602a38f02bca74803])
                (.branch 27
                (.branch 229
                (.leaf [
                  0xd4017901614f02a31170034896ab0322545703])
                (.branch 79
                (.leaf [
                  0xd401b5017901680111a302bc4802228b0237ab9603])
                (.leaf [
                  0x96480279580a03542257038b68a0b2044c37ab2e046176857004,
                  0xbc01b501f7d402a31102])
                )
                )
                (.branch 229
                (.leaf [
                  0xf26c7e03d442ab0354222d033ea72aec044fc37061041804574804,
                  0xf801799602a31c1103])
                (.branch 72
                (.leaf [
                  0x222d028b7668034f0a5803c34c375404613ea0b2041126857004,
                  0xb50179018fa302f7ecf203])
                (.branch 79
                (.branch 218
                (.leaf [
                  0xb501f27e028b220211a302657902ab374203])
                (.branch 242
                (.leaf [
                  0x1801b53e02ab37028b790211a3022d229603])
                (.branch 236
                (.leaf [
                  0xd4016801b5a302797e02374202228b0218f88f03])
                (.branch 45
                (.leaf [
                  0xd401bc01a3017901688b0237ab02b53ea70311f8e303])
                (.branch 248
                (.leaf [
                  0xbc017e01b5a3028b68024237ab032a2202657902])
                (.branch 171
                (.leaf [
                  0xbc01b5017e0111018b22028f18026568023e2aa703])
                (.leaf [
                  0x68013701e3bc027e7902a31102188f0222968b036542d4032aa73e03,
                  0xb501])
                )
                )
                )
                )
                )
                )
                (.branch 112
                (.leaf [
                  0x8b96022e1c025837ab6c04bc2aa7da0418040a2d0442f2d45704,
                  0xf8015401ece302b28f02])
                (.branch 242
                (.leaf [
                  0x22960211a38503182d0a0337ab765804b2a08b04041c2e4c6104,
                  0xda01b53e0279c302])
                (.branch 218
                (.leaf [
                  0x8b4c0226118503042237030aa3b25804aba0792e047e76611c04,
                  0x6c01edb502654202])
                (.branch 28
                (.leaf [
                  0x5879023eb2a703d457426504c3a0370404f826188f04ab6ce3ec04,
                  0xbc016801962d02])
                (.branch 38
                (.leaf [
                  0xbc2aa7036cab37033eb57603c34c7e61042d0a42540496228b0404,
                  0xed015701a06802])
                (.branch 87
                (.leaf [
                  0xf711f8030a7902edb5a3038b68857604bca72aec04613eb2a004,
                  0xc3012d01ab3702])
                (.branch 97
                (.leaf [
                  0x65790237420211a302546802f8e3f7d404ecbc2aa70418040a2d04,
                  0xb5018f018b01])
                (.branch 45
                (.leaf [
                  0xbca702eda302856802ab4c370311f7e3f804a0b23eb5048b79587604,
                  0xd401c301])
                (.branch 55
                (.leaf [
                  0x8b0111018f18026568027eed7903f7e3d4f8040aa3b203ec2aa73e04,
                  0xbc01b501])
                (.branch 62
                (.branch 10
                (.leaf [
                  0xed01c301bc016801f71102abd402228b8503])
                (.leaf [
                  0x6c011801f7d402685402a3118503c3797e03422eab039622048b04,
                  0xed01bc01])
                )
                (.branch 139
                (.leaf [
                  0xb5a302ab2e02f8188f03bc2aa7037e6c0a03f711e3ec045442d403,
                  0x6501])
                (.branch 171
                (.branch 167
                (.leaf [
                  0xed01c3018f0165012201f7118503180a0403])
                (.branch 4
                (.leaf [
                  0xb5017e016501f88f02bc2a02851102546802])
                (.leaf [
                  0xed01bc0165012201c37e0285b502b28f6803182a020a5402f711f803])
                )
                )
                (.branch 10
                (.leaf [
                  0xa0018f01220111014cc3026568028576b503f7e3d4f804bca72aec04,
                  0xed01])
                (.branch 236
                (.leaf [
                  0x7e01a3a0022285021804025442d4034c2eb50368b28f0358797603,
                  0xf801])
                (.branch 248
                (.leaf [
                  0x850165017e4c02bc2a025468022e4202042202b5a3b2a00458797603])
                (.branch 181
                (.leaf [
                  0xbc018f017e79022a1802f711e303686502586c02960422035442d403])
                (.branch 4
                (.leaf [
                  0xe3018f017e4c026568022e7902bc2aa703586c02a38511035442d403])
                (.branch 121
                (.leaf [
                  0x4c011801f7e302226c02b2688f03bca72a03a3118503d4425403])
                (.branch 84
                (.leaf [
                  0x96018f0176016501e3bc02a02e022a18027e6c0285f7110358b2a303])
                (.leaf [
                  0xa02e02bca72a034265d4036c582203a3851103c34c7e038fb26803,
                  0x96011801f7e302ed7602])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c173 :
    checkPm1HalfCert 250
      0x18431284610020910360889804988324a6111622190930456806c441b023410 11
      t_Table2Half_c173 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_173`. -/
theorem Table2Half_250_chunk_173 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x18431284610020910360889804988324a6111622190930456806c441b023410 11 c = true :=
  ⟨t_Table2Half_c173, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c173⟩

private def t_Table2Half_c174 : NatCert :=
  (.branch 123
    (.leaf [
      0xdcbb2fa604423947b904a13e6e500455e11f3404c3a08b8204,
      0xf401cf01b401aa96930313d0af03])
    (.branch 19
      (.leaf [
        0x6e503ef804dec9ec0c04e11f817e047a2fdca6044247b93904,
        0xf4f202abcf02b4550703aa98a103])
      (.branch 180
        (.leaf [
          0x987a6cf204503e47a1040a641fdc0449d0586d045d48395704,
          0xe101f4aa022f6e02254602bbdecfc004])
        (.branch 108
          (.branch 70
            (.leaf [
              0x4201c0bb02aa2a18038496b9038273dc5004])
            (.branch 130
              (.leaf [
                0xbb01540125c002af07c903b9474203182aaa03])
              (.branch 175
                (.leaf [
                  0xdc01c00184019673022a180247bbb90354421f03])
                (.leaf [
                  0x42541f032f182a037c8ba00325849603c3c0a6bb043e73504704,
                  0xe101f4d002c90702dcb9aa03]))))
          (.branch 126
            (.branch 110
              (.leaf [
                0xc00196ecd503dc7abb0358ab193704])
              (.branch 55
                (.leaf [
                  0x8b015001bb7ab903f8c06618042a3eec4704])
                (.leaf [
                  0xa0d019037aafa6033c2aec4704ab96b9660458bb6d8b04822f3e5004,
                  0xf401dc01544202f8d5c01804])))
            (.branch 150
              (.branch 166
                (.leaf [
                  0x1801f24202d03e025d5449280407391b2a04])
                (.leaf [
                  0xd03ea0af0418c0decf04dcbb2f7a0449582846046e2a1b3904,
                  0xf401c3b1025d070250470254f24203]))
              (.branch 213
                (.branch 66
                (.leaf [
                  0xaa01a6f402072a02e16ddc033e2faf4604])
                (.branch 166
                (.leaf [
                  0xb9013e01e16d8103aa54570307932a0c04])
                (.branch 170
                (.leaf [
                  0x6d013e2f6e03c919070a0434e11f4604])
                (.branch 225
                (.leaf [
                  0xc90702b9987a03f46ea14704503e2f0c04])
                (.branch 47
                (.leaf [
                  0xab019301f447025754021907c903816d0a1f04])
                (.leaf [
                  0xab1902c9af4603b97a9857042a07930c04473ea16e04816d0a1f04,
                  0xf4015401500134dc02])
                )
                )
                )
                )
                )
                (.branch 66
                (.branch 70
                (.leaf [
                  0xec01f88402bbc002dc7382032aaa1803])
                (.leaf [
                  0x5d07845804ece1c3c00464dc73550449bb3e2f04a0828b6d04,
                  0xd001a6012a017cf4af03f89f18aa04])
                )
                (.branch 88
                (.leaf [
                  0x3c0cb96e0447a17a98048264c3e10418aa2d9f042aec391b04,
                  0x5401afa002dc7302f8c0f20348931f03])
                (.branch 225
                (.branch 161
                (.leaf [
                  0x1801d0b9027c7302c9070c66042528493704])
                (.branch 12
                (.leaf [
                  0xd0011801a6f4029f7302bb7a7c47042537284904])
                (.leaf [
                  0x5d0784033e2fbb03aa9f182d0466b9987a042528374904736e504704,
                  0xd001f27502a6c9027cf402])
                )
                )
                (.branch 31
                (.branch 27
                (.leaf [
                  0xaa0173015d4902f48bd003a0af377c04])
                (.branch 110
                (.leaf [
                  0xf201493702aa987a0384075d03c3ecc0c904])
                (.branch 152
                (.leaf [
                  0xf48b027350025d0702ecc9c3c00449377c03])
                (.branch 175
                (.leaf [
                  0xf8017301ecf202494702840cb90318c05d6604])
                (.leaf [
                  0xa08bd00349377c032f187a03ecc9c3c004a13e50470407840c6604,
                  0x73015d01f4f202b9aaf803])
                )
                )
                )
                )
                (.branch 93
                (.branch 109
                (.leaf [
                  0xf2ec02afa6c903aab947033e2f1b9804])
                (.leaf [
                  0xb19ff203aab9dc03ec1bc9c304a0d03e98048b7c6e470450822fa604,
                  0xbb0175de02647302f437af03])
                )
                (.branch 124
                (.branch 27
                (.leaf [
                  0xd001aa016401a6ab025428025748253404])
                (.branch 102
                (.leaf [
                  0xd001a60139c302a12f3e032d283c2a04])
                (.branch 42
                (.leaf [
                  0xf801d001c90164015401aba6340357b99803])
                (.branch 57
                (.leaf [
                  0xc9016401d02802a1a6025475f2032f0c2d03])
                (.branch 12
                (.leaf [
                  0xd0016401a6a102f81802542802ab48253404])
                (.leaf [
                  0x54c302aba634031848f803a1ec2d2f040728253c04aa75579804,
                  0xb9016401f2c9023ed002])
                )
                )
                )
                )
                )
                (.branch 195
                (.leaf [
                  0x735534ab047a982fdc04190a49d0042d6e5047044866571804,
                  0xb9013e01de0702f4aaa10381cff203])
                (.branch 102
                (.branch 130
                (.leaf [
                  0xbb013901af55460393a1023c2d2a4704])
                (.leaf [
                  0xd0bb8b6d04a655730a04afa04637043950473e042d9f192804,
                  0xf401dc013c01939081032fa12a03])
                )
                (.branch 57
                (.branch 10
                (.leaf [
                  0xf401cf012fbb02a09f468b0475f2a103])
                (.branch 109
                (.leaf [
                  0xa101190154f2020c2f2d03af55a6c904])
                (.leaf [
                  0xd08bf4030c75f20364dc732f04c9bb49cf0455a0af46048219289f04,
                  0xa6a102908102542d02])
                )
                )
                (.branch 166
                (.branch 42
                (.leaf [
                  0xf801d001540190648b0357b902496d819f04])
                (.leaf [
                  0x8b649003574818038475549304d06d2849043cec0c1b04819faab904,
                  0xf2012d013ef802072502])
                )
                (.branch 109
                (.leaf [
                  0xaf2fa13e04ab3425480418192d3c04577aaa98042a0cec1b04,
                  0xf80147b9029354f203c9075503])
                (.branch 185
                (.leaf [
                  0xcfc04903a0828b03a12a93f2046455253404190a07c904af46372804,
                  0xf4015401733e0218de02])
                (.branch 201
                (.leaf [
                  0xdc643425042f6e3e50049081b11804d0288b8204a17a98aa04,
                  0xf401f89f0275540248472a03])
                (.branch 47
                (.leaf [
                  0xab847503939081b1040a5455034748aa03073c192804f2dec0cf04,
                  0xf89f02572502f4d08b03])
                (.branch 159
                (.leaf [
                  0x4857020a0702bb987a4704ab37342504503ed0af04932a1b0c04,
                  0xec01dc64026ef402847502])
                (.branch 71
                (.branch 222
                (.leaf [
                  0xaf01810a023425b1031982372804])
                (.branch 207
                (.leaf [
                  0xdc0154010c9302af2537038219280a04])
                (.leaf [
                  0xab34029018810393548475040c070a032557c0b1048219283704,
                  0xdc01f8f202d0af02])
                )
                )
                (.branch 117
                (.branch 175
                (.leaf [
                  0x4801dcbb02908182033c2d191804])
                (.leaf [
                  0xf48b6e03908137030a64dc03503c2d180407a04655042819d08204,
                  0xbb3e02b1482503])
                )
                (.branch 24
                (.leaf [
                  0xdc648b820484070c9304d049bb3e047355253404af46283704,
                  0x5401aba002f4f2eca104])
                (.branch 37
                (.leaf [
                  0xecdecf03bb7aa10390198b030c50aa033e6e82d0041b93f29804,
                  0xf401a001f88102540a02])
                (.branch 62
                (.leaf [
                  0x648b1903de849307042d0a28540434c0cfab04f2b1819004,
                  0xf437027a5748aa04])
                (.branch 40
                (.leaf [
                  0xbb7a026455dc340493841b0390decfc00450a1aa4804980cf25704,
                  0xec01b101f86e02])
                (.branch 147
                (.leaf [
                  0xdcbb7a03f446afd00457c0cf03730a6455043c2d6e5004a037198204,
                  0xf801ab01])
                (.branch 207
                (.leaf [
                  0x54013c0c02a08202a17aaa98047364190a04553746af042d1b6e5004,
                  0xf401dc01])
                (.branch 130
                (.leaf [
                  0xbb490255af022da10207464803ecf2dec004aa985457043c1b2a0c04,
                  0xf801b101])
                (.branch 152
                (.leaf [
                  0xf46e0249c002502dec0355468b032a07480373640a19043c3734ab04,
                  0xde01b101])
                (.branch 55
                (.leaf [
                  0xbb8b0284f8020a6402736e5003ecf2dec00448577aa1042d1b2a0c04,
                  0xb101aa01])
                (.branch 80
                (.leaf [
                  0xaba002bb7a0254de840357344903908b4603070a190381f2b1c004,
                  0xf4012a01])
                (.branch 10
                (.leaf [
                  0xf88402f46e027aaa02a0468b03b1ab34480457f2dec004ec1b2aa104,
                  0xbb01])
                (.branch 110
                (.leaf [
                  0xbb01640149190284de0255460703aa7adc03f2b19081044834c0ab04,
                  0xec01])
                (.branch 170
                (.leaf [
                  0xb101a00184017301f2ecdec00464558b033c1b190704d049463404,
                  0xbb01])
                (.branch 192
                (.leaf [
                  0x5401f4d002dc7364032a0c84037aafa1033c2d19035546a00704])
                (.branch 222
                (.leaf [
                  0xf401a001b12a0281736455047aa1af0349483446043c2d1b1904])
                (.branch 25
                (.leaf [
                  0xaf015401dcbb02ec2a02f881840334465503487aa103b10c57f204])
                (.branch 52
                (.leaf [
                  0xf401a001f88102542d02908b027aafa1030c0784032aec1bf204])
                (.branch 161
                (.leaf [
                  0xf801dc01d001b1ab02908b023c070c03544946038173645504])
                (.branch 70
                (.leaf [
                  0x730157012d01f884023cab02dcbb7a03b1f28103ec1b2a0c04])
                (.branch 242
                (.leaf [
                  0xa00184012d01dc7302d0bb023c07024948ab03af8b645504])
                (.branch 85
                (.leaf [
                  0xf401b19002f884023cec02d0bb7a034948022d2a0c1b04])
                (.leaf [
                  0x2dec02078402736490810449574803a0d0af8b043c1b2a0c04,
                  0xf801f4015401b1ab02dcbb7a03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c174 :
    checkPm1HalfCert 250
      0x1141002502182090a128c43814908165c28705021b103c45290a5208b081480 11
      t_Table2Half_c174 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_174`. -/
theorem Table2Half_250_chunk_174 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1141002502182090a128c43814908165c28705021b103c45290a5208b081480 11 c = true :=
  ⟨t_Table2Half_c174, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c174⟩

end ForbiddenDifferences
