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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 47)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c205 : NatCert :=
  (.branch 101
    (.leaf [
      0xdf37f4032ada4d033411a303ab617584041625f6070431e1ca4304,
      0x8f013b01c9b5024f0a02])
    (.branch 163
      (.branch 206
        (.leaf [
          0x68013b01e1614f03da2a3e033725df03])
        (.leaf [
          0xc91bec0384614f032537dfdc045d485c03750c4257043e2ac5da04,
          0xf701e1013b0168e502]))
      (.branch 220
        (.branch 12
          (.leaf [
            0xf701f401ab0195017001610148013b013101])
          (.leaf [
            0x317061035742c903075d48033b956e032011f7260484752a1b04,
            0xf4018f014d01abec02]))
        (.branch 47
          (.leaf [
            0xc9070a033bc5950375ab84035c57ce4204d64fb8c704f625485d04,
            0x1601e1a902e5daf46804])
          (.branch 143
            (.leaf [
              0xf7ec1103b5f4d603ab3742c9043b4f704d041607f62504344331e104,
              0xa01dfca02482a02646102])
            (.branch 223
              (.leaf [
                0xb5983e032a845d0326f711ec0416344842043bc7644f0475ce1b0c04,
                0x5001ab61027a57020ac902])
              (.branch 247
                (.leaf [
                  0x504d3b6404ab758461041637c9420448573443043e2a1b0c04,
                  0x6e01e1b5026889ca030a075d03])
                (.branch 67
                (.branch 110
                (.leaf [
                  0xc5019801a9ab02d60a4f0316073703ecda897a04])
                (.leaf [
                  0x4d0c5003aba9370398897a68040ab8c74f04c55ccee2042a1becda04,
                  0xe5017016070395f4d603])
                )
                (.branch 112
                (.branch 206
                (.leaf [
                  0xf401b8017a01343702640a022ada0250c795a904])
                (.branch 218
                (.leaf [
                  0xb8a902980c02ab3734420464d6c70a04])
                (.leaf [
                  0xe5f4370350a995032a1b0c0364d6c70a04c57aec20045734484204,
                  0xb801ab01f19802895d02])
                )
                )
                (.branch 206
                (.branch 100
                (.leaf [
                  0x8e013e01f43702cab895032a07027a68da03])
                (.branch 202
                (.leaf [
                  0xf4017a010a013437022ada02503b4f0307168e03])
                (.leaf [
                  0x348e0237a9f4033b9550c7042a4d3eda04f625160704b831e14f04,
                  0xb50161010a017a6802])
                )
                )
                (.branch 27
                (.branch 79
                (.leaf [
                  0xe201b501950137e502ab48c50368ca890311f1342504])
                (.leaf [
                  0xa968ca0337e5f40357485d8904d60a6431043b95b8c70411f1342504,
                  0xe2c502b58e0261ab02])
                )
                (.branch 137
                (.leaf [
                  0x615c4d03f634ab03b8d60a036e5095c704251637420431e14f6404,
                  0xe501f1c502c90702a9f402])
                (.branch 37
                (.leaf [
                  0xf4e56e68045095a903c90a0c03c57adaec045c3b4d3e044fd6b8c704,
                  0xe10198b50275613103])
                (.branch 225
                (.leaf [
                  0x84075d035c263b03e568f46e04c9371642044d3ec5da041120980c04,
                  0xf101955002757a02])
                (.branch 241
                (.leaf [
                  0x5d5c57037561ab03953bd6c704504d48420407842a0c04b826314f04,
                  0xe501c9b502a96802])
                (.branch 12
                (.leaf [
                  0x8eb502a995c7b804371634f60468dae5f4047a5c3bc50461314f6404,
                  0xe201d601ca01ab4802])
                (.branch 92
                (.leaf [
                  0xca9868034fd60a035020ecda0431758403b895a9c70416f6343704,
                  0xab01f4e50207c902])
                (.branch 79
                (.branch 66
                (.leaf [
                  0xcab502e2110268e5022a07f603ec3e20da04])
                (.leaf [
                  0xc937027a68da0375ecab03b53e98ca041607482a043411e22004,
                  0xf601e501c501956e02])
                )
                (.branch 218
                (.leaf [
                  0x8e0702981126037561ab03b8c7cab5044237341604d60a316404,
                  0xf601c901a9016e3b02])
                (.branch 52
                (.leaf [
                  0xab802987a680307842a03f4e5d6b504614d3eca04503b95c704,
                  0xc901a9016e01c5ec02])
                (.branch 66
                (.leaf [
                  0xe568f403ca613e03e21120035d2a840704a931b8260464d6c7b504,
                  0xf601ec018e3b02])
                (.branch 199
                (.leaf [
                  0x31014d3e0237f4027a575d4804846175ab0426112098042af6071604,
                  0xec01e2018e01])
                (.branch 152
                (.branch 7
                (.leaf [
                  0xf4e56e03c5abec03b831a90364503bd604])
                (.branch 171
                (.leaf [
                  0xb801f4e5022a1602503b6e0364310ad604])
                (.branch 49
                (.leaf [
                  0xc9018e01f4e502c5ec026e503b03f6162a03])
                (.leaf [
                  0x8e016101c5ec02b86e025d0a02a937f403d664503b04482af61604,
                  0xe501c901])
                )
                )
                )
                (.branch 7
                (.leaf [
                  0xa93102577a7503ca4d3ec504e56ef4680464112050043b95b82604,
                  0xd601ecab02])
                (.branch 49
                (.branch 110
                (.leaf [
                  0xf6017a01c9b502c5ecab0316118e03])
                (.leaf [
                  0x6801ecab025716c9038e3b7a03e5b5f403e2502011044d2a3ec504,
                  0xf6019501])
                )
                (.branch 80
                (.branch 171
                (.leaf [
                  0x26010a017a57022a1602cab5b80368f4e503])
                (.branch 22
                (.leaf [
                  0xf4012601c584020ae502cab8b5037a5d6803])
                (.leaf [
                  0x8e01680161012601c90a0237f4e50375577a03b8cab503f6842a5d04,
                  0xc501])
                )
                )
                (.branch 197
                (.leaf [
                  0x2601756102c90a025d5702a93702d6b8b5036e68f4e50411641603,
                  0xf6018e01])
                (.branch 22
                (.leaf [
                  0xa9010ad602ec7a2003ab845d034dca3e03e56ef46804b8953b2604,
                  0xb501])
                (.branch 110
                (.leaf [
                  0x48013701617502a92602cab5c9038e117a030ad66403f65d84ab04,
                  0xec01])
                (.branch 171
                (.leaf [
                  0x95012a017a5702e20a0268f4e5034d3eca03641120033b26b8d604,
                  0xb501])
                (.branch 38
                (.leaf [
                  0xc9018e01680161840237f402640a027a5775033ecab503485d2af604,
                  0xe201])
                (.leaf [
                  0x8e4d3b0337a9f40348f62a5d043eb5ca03ec20117a040ad66403,
                  0xe201b89502c9570268e50284617503])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c205 :
    checkPm1HalfCert 250
      0xd21026944046a001200a080120c210042141323081a10c4892846108421480 11
      t_Table2Half_c205 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_205`. -/
theorem Table2Half_250_chunk_205 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0xd21026944046a001200a080120c210042141323081a10c4892846108421480 11 c = true :=
  ⟨t_Table2Half_c205, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c205⟩

private def t_Table2Half_c206 : NatCert :=
  (.branch 213
    (.leaf [
      0x19ab02f4689ae5047e1c07c904545c57aa048195c54204e11f0af004,
      0xed01ce01a43b02])
    (.branch 129
      (.leaf [
        0xc9ab9d035cce570307f6254804e5d6c719048ba99ac30416de1ced04,
        0xf4017501b83b02685402])
      (.branch 240
        (.leaf [
          0x8b687603e3c55c3b0416b4c303956c5d3c040d1cf4a9047522840404,
          0xce014f012501daa4aa03])
        (.branch 4
          (.leaf [
            0xceabc0039af468e504541c1f03f85c3baa0442f2c9de04e3c5a49504,
            0xda01c7b802f67e6c03])
          (.branch 31
            (.leaf [
              0x5c3baa03cec05d03a46cf203c384b4c9049a8b7c760495c5e3f804,
              0xea019d0107ed02f4da6803])
            (.branch 192
              (.leaf [
                0xd6c7ea03f49a68e5045484b40316071ced043ba4aa95043c280a1904,
                0x96017e6c025c4202])
              (.branch 171
                (.leaf [
                  0x9af46803a4da95030a1c077e04225754035e3bb84f048be5d67c04,
                  0xc7015c01c31602f2edf803])
                (.branch 126
                (.leaf [
                  0xa9b8a4033c229603545cc54204f4e568da049d9a4f3b045ec7ea1904,
                  0x8b011601f8e302d6ce02])
                (.branch 25
                (.leaf [
                  0x5c9d760348b12503aaa4953b04de577554040deda99a04f8dac5e304,
                  0xb801f26802ce84c303])
                (.branch 222
                (.leaf [
                  0x252202aa5c3b0368e57603b4ceb1c30496a495da040a285d3c04,
                  0xf6f402c54802eab84f03])
                (.branch 79
                (.leaf [
                  0xe58b6803c9e3f2030df6160704c5a495da045c48ce42047c22b49604,
                  0x3c2502f8aa7503])
                (.branch 118
                (.leaf [
                  0xf8c5c303b442b1030a3c96e104aaa43b95045dda575404ce48e36c04,
                  0xf201b85e0222f402])
                (.branch 150
                (.branch 154
                (.leaf [
                  0xf2e36c03d6c7ea0354425cc504071c5d03])
                (.leaf [
                  0xf26cb103b8d61c03c7e56803e3c55c3b0442542803a90dedea04,
                  0xf401c3019d015d0702])
                )
                (.branch 93
                (.leaf [
                  0xe50ded03c5c3b1033baad6037542b41604a4c7b8a904228b7c9a04,
                  0xe101f4f202c99d02])
                (.branch 180
                (.leaf [
                  0xae1021c0ded03c595a46c04e568daf4043bb8d6c7045ce3574804,
                  0xf201aa01f62502])
                (.branch 237
                (.leaf [
                  0xf468da03ce5c57039d5ee1b104c7a43baa04956ce3c504420a283c04,
                  0xc3012201])
                (.branch 195
                (.leaf [
                  0xe36cf203e5d65e03221cf403425c574804aaa4953b04c77c0a0d04,
                  0x7019d6802])
                (.branch 66
                (.leaf [
                  0xaa3b02f6e19d031c22a903da84e3f804d6b85ec7049af48b7c04,
                  0x6c010701e56802])
                (.branch 108
                (.leaf [
                  0xaad60284c902251c07039d5c3b0368da5403e1c7a9b804e5f48b7c04,
                  0xea019a01])
                (.branch 199
                (.leaf [
                  0xf69d02ce3c025cf8029a8b28f404847554031c16072504e3b1574804,
                  0xf201da01])
                (.branch 225
                (.leaf [
                  0xda68025cc50275f2ce03251c1603a4953baa040d0784037ce59af404,
                  0xc9012801])
                (.branch 28
                (.leaf [
                  0x683c02f684f8039a28e503f2b157ce049d5e5c3b0495dac5e304,
                  0xea01aaa402])
                (.branch 59
                (.leaf [
                  0xa01ce7502c9078403f48b28e50457da5403b148251604eaa9220d04,
                  0xf6016801])
                (.branch 87
                (.leaf [
                  0x5e010a01f884c5033c07f6039d8b687c04b8a99a9504ea28e5d604,
                  0xf401a401])
                (.branch 229
                (.leaf [
                  0xf2019db1023cc902f85cc54804b8a9aa950484227554041607f62504])
                (.branch 132
                (.leaf [
                  0xaa018b01b11648035c5e9d033c0aea2804a495b8d60468f49aa904,
                  0xf201])
                (.branch 149
                (.leaf [
                  0x68015c01f6b102c90a0275f2ce030d7c5e038b2228ea044825071604])
                (.leaf [
                  0x5475f2030d7c5e03c90a073c04a9b8a4aa049a8b222804e3c548b104,
                  0xea015cf802f468da03ced602f625169d04])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c206 :
    checkPm1HalfCert 250
      0x155242a446042a901120e102460081250601100709081041800012492402490 11
      t_Table2Half_c206 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_206`. -/
theorem Table2Half_250_chunk_206 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x155242a446042a901120e102460081250601100709081041800012492402490 11 c = true :=
  ⟨t_Table2Half_c206, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c206⟩

private def t_Table2Half_c207 : NatCert :=
  (.branch 220
    (.leaf [
      0x464c4903958f6e033be3f2030d1c85f404485d6c5704201126a304,
      0xed01c001f7a1024d7602])
    (.branch 226
      (.leaf [
        0x26b895034cc002de0d1fc704487a6c5704caa73e4d04853bd64f04,
        0x8e01f2a4027664025d6802])
      (.branch 214
        (.leaf [
          0xf60dca03f298e36c046e5c4d0325c05d4804a73e20f104578f897a04,
          0xc5018e0168da02461102])
        (.branch 241
          (.leaf [
            0xed1cde035c4d260350a1aa03c768e576046c5d574804853bb84f04,
            0xc0018901a4950246e102])
          (.branch 247
            (.leaf [
              0xde4cc00d046e8fa303504d3b3e0468a7cadf046c5d574804,
              0xed01aa8902467602f00ae16404])
            (.branch 72
              (.branch 133
                (.leaf [
                  0xf2014c010a01c795a4033e20988f04])
                (.leaf [
                  0xf268f4033e98ca03644f3b0376e50ddf04262011a304a48f6ec704,
                  0x95018e01de4c020ab802]))
              (.branch 163
                (.leaf [
                  0x6865f2034f463b03f01fe1de04a7dac53e040de576df045cd45d5704,
                  0xaa01e36c024c2502])
                (.branch 223
                (.leaf [
                  0x4cc002a18f5003493b3e03659826f204641f0a4f047a6c5d5704,
                  0xf001e301c7a4021c1102])
                (.branch 87
                (.leaf [
                  0x26b802118e1c030ac7e503a7c595ca04f646647604504d3b8504,
                  0xed01a401f468023e2002])
                (.branch 59
                (.leaf [
                  0x6ca15d03f0e11f0a0411982003c07625f6048fda68e504cade1c0d04,
                  0xed01a7016501f44c02])
                (.branch 143
                (.branch 79
                (.leaf [
                  0xe301a701f6f00265aa02251102de0dca03])
                (.leaf [
                  0x490a0265aa0285764d031f1102e3e1c003cade1c0d04644625f604,
                  0xa701f0ed02f44c02])
                )
                (.branch 101
                (.leaf [
                  0xdaa74d036c490a031f11254604e3e1dec004edca0df60485761c4f04,
                  0xf001a1014cf402])
                (.branch 133
                (.leaf [
                  0x4c49c00398aa95031f0ae1f004c5a4a16c0489a73e20045ddad4e304,
                  0xc701f2ed02])
                (.branch 79
                (.leaf [
                  0x95a402aa117a03de0dca036e3e5ca104dad4c5e304208998a704,
                  0xf26802f62502e5f002])
                (.branch 32
                (.leaf [
                  0xf646f4038ec0f003d4a4a1031ccaed0d040ac7e1b804e3956c5d04,
                  0xde01e568025c4d02])
                (.branch 227
                (.leaf [
                  0x4c4902aaa7a1036e504d0376ed0d1c046446f625041f0ac7b804,
                  0xf401f08e02ca6802])
                (.branch 161
                (.leaf [
                  0x4d8e028968da0346f676034cde1c0d042611492504f0e1641f04,
                  0xed01c00195010ac702])
                (.branch 199
                (.leaf [
                  0xa7f2024c463e03118e1c03d4265c4d046c987a8904f649255d04,
                  0xf401ed01c0da02])
                (.branch 77
                (.leaf [
                  0xa4956c03f468e503897a11aa04ed1cde0d04f649255d04e1b80a1f04,
                  0x4601f0c002])
                (.branch 93
                (.branch 229
                (.leaf [
                  0xc501f2de02b8aa028ee10264501103983eca03])
                (.leaf [
                  0x7664024cf402aaa40226981103edcade0d04506e3e03f01fe1b804,
                  0xf201c5018e01])
                )
                (.branch 184
                (.leaf [
                  0x8e110250da02f676256404f4e54c0d04c5a73e5c04f298897a04,
                  0xd4016801de6c02])
                (.branch 17
                (.leaf [
                  0x6c0a02caa73e03f4e56e6804f0eddef204dac5a49504c076f60d04,
                  0xe101d4014c01])
                (.branch 108
                (.leaf [
                  0xaa500226d402464c02f08e1fe1045ca73e03f4e568da0476ed1c2504,
                  0xca01c001])
                (.branch 192
                (.leaf [
                  0x50014601ed1c02265c020a1f6403ca893e03f4686ee50498a7aa9504,
                  0xa4017a01])
                (.branch 202
                (.leaf [
                  0xaa01766e02492602645002dad4a4034c46f4038e7a5c03f01f0ae504,
                  0xf201])
                (.branch 229
                (.leaf [
                  0xf201e18e02aa9550031cde02f6644625043ea7988904d4c57a5c04])
                (.branch 62
                (.leaf [
                  0xf6f4027a68028e2502a495aa03edde0d1c0426d4f20364f0e11f04,
                  0xa01])
                (.branch 242
                (.leaf [
                  0xf601c5018ee1024c4902aa50da9504766e5c030a1c0d036446251f04])
                (.leaf [
                  0xf646492504d4c57a5c04de4c0d1c04a7a4da950464f0e11f04,
                  0xf4010a01ed8e0250aa0226988903766e6803])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c207 :
    checkPm1HalfCert 250
      0xd7202ed45004a10100049a0120c220044051303081b3404800006190022400 11
      t_Table2Half_c207 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_207`. -/
theorem Table2Half_250_chunk_207 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0xd7202ed45004a10100049a0120c220044051303081b3404800006190022400 11 c = true :=
  ⟨t_Table2Half_c207, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c207⟩

private def t_Table2Half_c208 : NatCert :=
  (.branch 32
    (.leaf [
      0x5c4d3b0395a4cb0316c907ed04d52d6c5d04a142d4b604f4857c0d04,
      0x84011c7502e59a6803])
    (.branch 143
      (.branch 22
        (.leaf [
          0xf401b9014d0165f7023b737c03a7cbbcaa04])
        (.branch 37
          (.leaf [
            0xc901b90165014d3b02f40d7c03a7cbbcaa04])
          (.leaf [
            0xbcf4024d42023b490211738503a7b9cbaa04074c372804761c0d7c04,
            0xd501edc902f76502])))
      (.branch 152
        (.leaf [
          0x49e5025cd4c53b04d55d2dda044c1c0d7c0437282516046e73857604,
          0xf401a4015001edc90703])
        (.branch 110
          (.leaf [
            0x4c0d1c07044926f71104a7da5d840437281625047ad4f27504,
            0xd501edc902aa8902c5b6cb03])
          (.branch 203
            (.branch 37
              (.leaf [
                0xa1010d018965024da3023b9a7c5004])
              (.branch 124
                (.leaf [
                  0xf101a10189015d014d014201280116010701])
                (.branch 22
                (.leaf [
                  0xa10165014d0189845d039a733b5004])
                (.branch 154
                (.leaf [
                  0xf101d501a10189011c014d420207845d03])
                (.leaf [
                  0x1c013b73024265024c4937280489845d03ed0d7607044d8550a304,
                  0xf101d501a101])
                )
                )))
            (.branch 101
              (.branch 22
                (.leaf [
                  0xf401da01bc01b901a701a10184014d013b01])
                (.leaf [
                  0xa16c750318d50d034da7bcda0411a3851c04372528490407ed768404,
                  0xf401b9013b01c94c02]))
              (.branch 218
                (.leaf [
                  0x9a4c374904f2ce0c42047c768573042825112604ed071c1604,
                  0xc901a3010d015c3b02756ca103])
                (.branch 133
                (.branch 93
                (.leaf [
                  0xc501f2ed02aaa4024c3ef103b9427503])
                (.leaf [
                  0x4c493ef104b9aaa78904d56c282d04c5b695a404ce0cf27504,
                  0xbc011801ed0702d4a14203])
                )
                (.branch 12
                (.leaf [
                  0x766802a4953b180473284c25045ca1c5f704d54916a30437e59a7c04,
                  0xf401b6017af102ed1c02])
                (.branch 66
                (.leaf [
                  0xed071c03aabcf4033e737603264911a30484a75d89044ce59a7c04,
                  0x6801f7f102d56c023b1802])
                (.branch 93
                (.leaf [
                  0xb9aaa40375edf203f116a311040d769ae504503e4d3b047cf4374c04,
                  0xc501c9730226f702])
                (.branch 117
                (.branch 38
                (.leaf [
                  0xbc01a4016801c93707033ec502502d020df4f103])
                (.branch 244
                (.leaf [
                  0x1101c5a402c90702503e02252d025c4d183b04])
                (.leaf [
                  0xa42d02a395500328370703f7f12511040de57c9a044dc5183b04,
                  0xc901bc0168013e5c02])
                )
                )
                (.branch 163
                (.leaf [
                  0xe5b96803840d4c033b18aa2d04f7d4c5b60425283776045ca7bcce04,
                  0xc9013e016cf202])
                (.branch 59
                (.leaf [
                  0xd56c3703ed1c0d03f711f1ce04b9b6a78404284cf4e5047607251604,
                  0xc901bc01a1016801])
                (.branch 118
                (.leaf [
                  0x494c026c2da103d47af7f1045011b9aa0426f2ce8904c5b6a49504,
                  0xf4011801a7bc02])
                (.branch 76
                (.leaf [
                  0x68a70250182d03f711265c04d4a17af204a495c5b604ce89b9aa04,
                  0xed01bc01d56c02])
                (.branch 242
                (.leaf [
                  0x2db9021c0d0703c5b65c3e0437e59a7c0418aa9550042816251104,
                  0x840173014901])
                (.branch 17
                (.leaf [
                  0x37f4022d6cd503ed8407c90418a49503e59a7c0d043ea1a7c504,
                  0xd4016801bc4d02])
                (.branch 197
                (.leaf [
                  0x4926020dd502502daab904ed1c07c9043728251604f4e59a7c04,
                  0x8901736802])
                (.branch 229
                (.leaf [
                  0x9501c984027a6c023ea789031c07251604b64d5cd4042d50aa1804,
                  0xf101d501])
                (.branch 167
                (.leaf [
                  0x7350026c7a024926f703182dd5031c07c903ed0d9a7c043728251604,
                  0xf401d401])
                (.branch 22
                (.leaf [
                  0x7a0126ce02503e4d03b6a4950373689a7c04bc89aab904a1f7d45c04,
                  0xf4018401])
                (.branch 124
                (.leaf [
                  0xd4c902bc950228070225f7f103a4a16c2d04b9aa89ce04184d5cb604,
                  0x3e01])
                (.leaf [
                  0x1c07ed0d049526d4f704bc89aab90437d5282504184d5cb604,
                  0x7a01cec98403f49a680349f1023e507303a46c2da104])
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c208 :
    checkPm1HalfCert 250
      0x96202004304a201240049a0520823014685120300132044880216111423080 11
      t_Table2Half_c208 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_208`. -/
theorem Table2Half_250_chunk_208 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x96202004304a201240049a0520823014685120300132044880216111423080 11 c = true :=
  ⟨t_Table2Half_c208, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c208⟩

private def t_Table2Half_c209 : NatCert :=
  (.branch 143
    (.branch 214
      (.leaf [0xec01e301c901a701610154014d010d01])
      (.branch 124
        (.leaf [
          0x5401ece3bc03b5eac903614d4f03b9cbaaa704])
        (.leaf [
          0xf4b50d03cbc9ec03614da003bcb9a7aa04f05431de040aea194f04,
          0xe3018b0165015e3b02])))
    (.branch 149
      (.leaf [
        0x615ede037a6889030a310d7c044d3e1b5c04f0ea19e5040c75ecf204,
        0x8b014f01cec902a1b502])
      (.branch 152
        (.leaf [
          0xd4c55c0350ecda03b8a46e3b040dde31a904f0190aea047cd65ec704,
          0xc901614f02e58bf403])
        (.branch 214
          (.leaf [
            0xa99a0d036e546803613e5c03816cf889044db6dac504f2ec0c1b04,
            0xe3c902a77502187a02])
          (.branch 110
            (.leaf [
              0xa90d31de044f19ea5e04aa89a7b5047af2ec7504c5dad48104,
              0xe3016101cbb602f00ac903])
            (.branch 242
              (.branch 199
                (.leaf [
                  0xda01b6019a018b0161015c013e0131011801])
                (.leaf [
                  0x614f02e50d0a035c3eb6b504aa50da1804a3197c5e04a99a31a004,
                  0xc5018b01b9b802]))
              (.branch 137
                (.leaf [
                  0xc5a4cb03504d4f03e57cf00a041b5cb6a1040da9319a0419ea5ec704,
                  0xf401c901b80161de02])
                (.branch 199
                (.leaf [
                  0xf881da039a8b31037aece36c044d185c030c75d4cb04b63ea71b04,
                  0xce0161015401f4a102])
                (.branch 203
                (.leaf [
                  0xe3f802614da003b85e3b0350a1a3a9040a4f19ea04de319a7c04,
                  0xf0018b016501b50d02])
                (.branch 27
                (.leaf [
                  0xd4c5a48104eaa0b5e504a3a9b85e04540a314f04688b9a7c04,
                  0xf0013b0161de02f4bcaa03])
                (.branch 170
                (.leaf [
                  0x68e59a03d4e3c9034d3ec5b604615e4f6c04317c0dde048bea19a004,
                  0xf001ec01a30a02])
                (.branch 182
                (.leaf [
                  0xa0d02a0a9a303e3cec90c043b505e4f04f0e519ea04de319a7c04,
                  0xf8017a016101f48b02])
                (.branch 229
                (.leaf [
                  0x7aec02f881d403504d3e03b8a9314f040c6cde7504183b5cc504,
                  0xc901a3016101a75402])
                (.branch 197
                (.leaf [
                  0x50b902b50df403eab80a4f04f0c9de0c04a3197c5e04a0a99a3104,
                  0x8b6802756102])
                (.branch 222
                (.leaf [
                  0xcebc02504d3e03b8a4a3a1043b7ad45c04190aea4f0468a7b9da04,
                  0xf401a00181016501])
                (.branch 92
                (.leaf [
                  0x750c028b687cf4040d816c03ec50dab904b831a99a0419eaf00a04,
                  0xc9014f01a4a302])
                (.branch 12
                (.leaf [
                  0x7a3b02543102a481da1804a0b5a1a304688b9a7c04a9ea5e4f04,
                  0xf801b8016101f41902])
                (.branch 79
                (.leaf [
                  0x7501f818f003a465d4030d7c02bce3ecce04b53ea1a70468b9da7a04,
                  0xc901a3018b01])
                (.branch 124
                (.leaf [
                  0xf8e3d403eab5c903614d3e03ecce6c7504b8a9a4a104bcb9daa704,
                  0x54011801])
                (.branch 218
                (.leaf [
                  0x3b01ce65020db502a08b9a0375616c5e040ac9ea190431a9a3b804,
                  0xf001a101])
                (.branch 169
                (.leaf [
                  0x5401c9b502f881b903614d3e0319180af004ecce756c047a3bd4e304,
                  0xbc01])
                (.branch 236
                (.leaf [
                  0xf8f002685402a4b802a3195e034dd43b030d0a8118048ba09a3104,
                  0xb5016101])
                (.leaf [
                  0xf48b9a680475615e6c044d3e503b04ea1881f804a0b5a1a304,
                  0xd01c91902b8a465037ae3d403b9a7bcce045431f00a04])
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c209 :
    checkPm1HalfCert 250
      0x115142844504aa01360069b05208a02142051225011a000480200000b003400 11
      t_Table2Half_c209 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_209`. -/
theorem Table2Half_250_chunk_209 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x115142844504aa01360069b05208a02142051225011a000480200000b003400 11 c = true :=
  ⟨t_Table2Half_c209, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c209⟩

private def t_Table2Half_c210 : NatCert :=
  (.branch 133
    (.leaf [
      0xf2a44203964c02dcc71ff004edec1b7504c53ef12004cbaab99804,
      0xe201c301a09d02])
    (.branch 154
      (.branch 185
        (.leaf [
          0xf201c5f702b5c902614d3e03161f8e7004])
        (.leaf [
          0x42c9024d617003d6c7a4aa043ef1dcc504118e161f04f21beccb04,
          0xb501967502f7e22003]))
      (.branch 220
        (.leaf [
          0x420d028876c903a3201126049675614c041bf2cbec04a06e4d7004,
          0xed013b01f7f402c3b102])
        (.branch 112
          (.leaf [
            0xf21b98cb04de9d8b7c04c5ecf1200450c7a98804d6a4aab904,
            0xb8014201966402f4e53703])
          (.branch 32
            (.leaf [
              0xf4b5e503b1c3cb03751642038b7c968e043bb8c7d6040dcaedde04,
              0xa4014d01f0c902a98802])
            (.branch 214
              (.leaf [
                0xda9028e119d0337229603984df24204cac53ef104751bc31604,
                0xb1016101ecc902e26e02])
              (.branch 124
                (.leaf [
                  0xf7e2c5036164c303aaa4a9b804f24d429804f111168804751beccb04,
                  0xc901b9011f013eb502])
                (.branch 136
                (.leaf [
                  0xf2f0420322cadf03aa3ba403a0a3984d044ce50db504ec1b75cb04,
                  0xf401ed01b901c5c302])
                (.branch 169
                (.leaf [
                  0xf2c91b420411f1ec038e9df0036e4d3b3e0461964c160475cbb99804,
                  0xe5b502c5e202])
                (.branch 22
                (.leaf [
                  0x732202aab95003cac54d3e048bf4e56e04f22698cb043ba4b8c704,
                  0xf001df01b501f7ec02])
                (.branch 199
                (.leaf [
                  0xf4f1df3704b142f2039d9811e204968b8e034d613e4c04751beccb04,
                  0xed01c30173012601])
                (.branch 203
                (.leaf [
                  0x372202421ff0036e8b76034cb50dde044da3a08e043b50736404,
                  0xf101b8019d0161ed02])
                (.branch 241
                (.leaf [
                  0x96aaa403de9d8b03501b42034d263b0376edb5c9042273617504,
                  0xe501b801b1c302])
                (.branch 77
                (.leaf [
                  0xf4228b0337c9c3031f11f7030db5edde04aab975960473f0e2e504,
                  0xec01b8a402b19d02])
                (.branch 229
                (.leaf [
                  0x64503b03b1c5c303aa989603613eca0311a38e9d0442f21b7504,
                  0xb8012201ecdec903])
                (.branch 163
                (.branch 117
                (.leaf [
                  0xf701f0018b01df0d02c937023e3bc503])
                (.branch 150
                (.leaf [
                  0xc3017601f7f202dfde021b420d033e3bc503])
                (.leaf [
                  0x1ff70237c302aa3b02b91bec03220ddf034c613e03c9f042de04,
                  0xf201c5018b7602])
                )
                )
                (.branch 117
                (.branch 157
                (.leaf [
                  0xc501b50137f402506402b8a46e030dcadf03])
                (.branch 110
                (.leaf [
                  0x2601c5b102c9370264f0020dcab503f7118e03])
                (.leaf [
                  0xc9370264f002b50df4035011e2033ecac5033b26b8038ba08e03,
                  0xdf01b101f7a402])
                )
                )
                (.branch 201
                (.leaf [
                  0x616402b9b8a403df0df42204b18e1f03503e6e3b04aae2981104,
                  0xc5018b0126f702])
                (.branch 62
                (.leaf [
                  0x37c302b8a4b9aa042611f703228b9603de0deddf04b142f01f04,
                  0xf2018e016401e2f402])
                (.branch 150
                (.leaf [
                  0xf4e202b1c5023bf202a0c3b50326f7119d04421b506e04ca0deddf04,
                  0xde01b8017601])
                (.branch 184
                (.leaf [
                  0x766102b1c50237a0020d22f40364501103f2981b4204de4c8b9d04,
                  0xec01e2018e01])
                (.branch 66
                (.leaf [
                  0x22ca02c34cb503f72611ec04e2dfaaf40476647361049da08e8b04,
                  0xed013b01])
                (.branch 157
                (.leaf [
                  0xaa011f0137c302edcab5036ea40273646103b950ec1b040d22f4df04,
                  0xf201c501])
                (.branch 223
                (.leaf [
                  0xb5018b01b9ec023ba402f0b11f03614cc303981b26f2041150736404,
                  0xf701])
                (.branch 181
                (.leaf [
                  0x3701f7c502f0b11f036e3ba403736122031bec26f204e2b9501104,
                  0x8b01])
                (.leaf [
                  0xedcade0d047664617304261becf204a08ec38b04aab9501104,
                  0xc5014c01f01fb1036ea43b032237f40398f7e203])
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c210 :
    checkPm1HalfCert 250
      0x973024d0400ea8032206192540492010694012000130044880004588422000 11
      t_Table2Half_c210 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_210`. -/
theorem Table2Half_250_chunk_210 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x973024d0400ea8032206192540492010694012000130044880004588422000 11 c = true :=
  ⟨t_Table2Half_c210, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c210⟩

private def t_Table2Half_c211 : NatCert :=
  (.branch 133
    (.leaf [
      0xa0f120032da418033c0728039d3edc650419f0ea0a0495e3dac504,
      0xe201c701810148bc02])
    (.branch 223
      (.leaf [
        0x3eb502f0b14803a481e3034f0ac76404f726889d04183c3b5004,
        0xc9018b01a31102652d02])
      (.branch 199
        (.leaf [
          0x468b02e381b103f6f4e2f104265c119d044d4818da043c07372804,
          0x9a018e012d013e2002])
        (.branch 101
          (.leaf [
            0xdb5ca03e3da81b1043b184d03f0c9070a0437f6f44604a0ea281904,
            0xbc018b014f01a31102])
          (.branch 160
            (.branch 218
              (.leaf [
                0x881102ca0d02f00a64033b26b803])
              (.leaf [
                0x3cbc02f0dce2033ba4b8038811645004b148e3c5040d0a811804,
                0xf401ca012d0126f702]))
            (.branch 163
              (.leaf [
                0x2dc9020d8118038b68dce5043b3e5c0348e3c5da043c3728ea04,
                0xf001bc01f78802464f02])
              (.branch 220
                (.leaf [
                  0x719c9034dbc48039a0df4038195e30320261128043c6e3b1804,
                  0xf70146012d01b18802])
                (.branch 136
                (.branch 218
                (.leaf [
                  0xca014f463b03f00a7c030db5f60704])
                (.branch 24
                (.leaf [
                  0xe3014f010701cabc027c68e503f6b546f404])
                (.branch 59
                (.leaf [
                  0x48012001ca6802810af003f4e5bc0307f6b50d04])
                (.leaf [
                  0xf0e502ca680295e3a403073c02f6b546f4044d48c5bc040d7c0a8104,
                  0x4f012d012001])
                )
                )
                )
                (.branch 59
                (.leaf [
                  0xf048f60704a98b68ca040d810aea0420f7e2f1041928f4e504,
                  0xb501110137c902dabcb103])
                (.branch 229
                (.leaf [
                  0xf6480703b895ca0320119d035c4d3ec504a94f6446042d3c185004,
                  0xf101c9018101b18e02])
                (.branch 244
                (.leaf [
                  0xa4e302503c2d039d262011044807f0033ec54d5c04ea0a811804,
                  0xc9016401b18e02b8ca02])
                (.branch 24
                (.leaf [
                  0x3ef1e303d6b8b503a94f64038b689aca0411f78e9d043707284604,
                  0xc901bc017c01f6e202])
                (.branch 40
                (.leaf [
                  0x687c02b8a495a904f75c8e9d044d3e506e04f6f10dca04bce3dac504,
                  0xc9016401b14802])
                (.branch 100
                (.branch 218
                (.leaf [
                  0x8e01ca0d026eb802c9370703269d7c03])
                (.branch 149
                (.leaf [
                  0xe201680148013e012d010d01b18e7c03c9370703])
                (.branch 227
                (.leaf [
                  0xb8012d019d8e020dca023c3707036e687c03])
                (.leaf [
                  0x68013e01c937070326b8f7030dca0248bcc503b18e7c9d042d3c6e03,
                  0xe201a401])
                )
                )
                )
                (.branch 124
                (.leaf [
                  0x112002f607e203bc484d5c04ea2dc93c0495b8a9f704f1e3c5da04,
                  0xa4014f01b53e02])
                (.branch 218
                (.leaf [
                  0x8b6e02ca0df6035c118e9d04c946b5070426b8a99a040ad6ea1904,
                  0xf0014f013701])
                (.branch 157
                (.leaf [
                  0xd6a402506e0281373c0307b50d0346b8a9034d48c5bc042d190aea04,
                  0xe301caf102])
                (.branch 241
                (.leaf [
                  0x8b6802d6b8a495040746b503504d4803eac92d3c04264f9aa904,
                  0x5c01b18102])
                (.branch 169
                (.leaf [
                  0xe3c50281f0023eb5022d6e3c031120e2030ac907190448bc4d5c04,
                  0xf601d6018e01])
                (.branch 60
                (.leaf [
                  0x20e2028b46024d8e029a0dca03b148e3c5044fd6b8035c1126f704,
                  0xf001b501a401])
                (.branch 79
                (.leaf [
                  0x8b680211e202a4950237c90703485cc5e304f60db5ca043e206e03,
                  0xf001bc012d01])
                (.branch 110
                (.leaf [
                  0xca018ef0022611f7030d81ea0a0446c9b50348b1c5e3043719f60704,
                  0xd601])
                (.branch 197
                (.leaf [
                  0x2d018b6802b50d0250d602118e023746f6070426b89a030ac9ea1904,
                  0xf001])
                (.branch 240
                (.leaf [
                  0x5c018b68022da40237460220bc02b50dca031126f7e304504d3e03,
                  0x9501])
                (.leaf [
                  0xc94637033e4dca032d190aea0426b895d604f7115ce3040df607b504,
                  0x8e01a481029a688b03e2205003bc48b103])
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c211 :
    checkPm1HalfCert 250
      0xd3042c944006a01122021924204922100041301001a1405880214103022480 11
      t_Table2Half_c211 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_250_chunk_211`. -/
theorem Table2Half_250_chunk_211 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0xd3042c944006a01122021924204922100041301001a1405880214103022480 11 c = true :=
  ⟨t_Table2Half_c211, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c211⟩

end ForbiddenDifferences
