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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 15)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c73 : NatCert :=
  (.branch 107
    (.branch 144
      (.leaf [
        0xd601a90155013c012f43a603ec1b3e5004])
      (.branch 67
        (.leaf [
          0xd6013701a9a402ec3c1b50049893a79504])
        (.branch 166
          (.leaf [
            0x95013e01d56402e1109396047bec1b3c04])
          (.leaf [
            0x5564f0033746a903583e2f5004981ba77b043cb4c3d504961f10e104,
            0x9301cfc0ec03d6a49503]))))
    (.branch 62
      (.branch 144
        (.leaf [
          0xdf01d601ce01a901a6017a0168016601])
        (.branch 102
          (.leaf [
            0xdf01ce0193016d1fe103a9a637c304a495d4d604])
          (.branch 214
            (.leaf [
              0xcf019693027bc01803687af203c3a937b404])
            (.branch 150
              (.leaf [
                0xbc01c3a602df68a9037b187a03f2d4cfc004])
              (.branch 169
                (.leaf [
                  0x93016d01ceb9bc0318f0cf037a7bd4f204])
                (.branch 123
                (.leaf [
                  0xdfaa02f0a602b9680293c3b403cf1f10e104])
                (.branch 192
                (.leaf [
                  0xdf01a401641f02b437027a68b90393bc95aa04])
                (.leaf [
                  0xdf6d68031018027af2d403a6b437c30493bc95aa04e11ff0cf04,
                  0xce01d56402a4b902])
                )
                ))))))
      (.branch 166
        (.branch 218
          (.leaf [0xce01e110023b6d6403f20c9303])
          (.leaf [
            0xeeb668cb04d5646696047b3c181b04d4c5959004ce0cecbc04,
            0xdf6d02b9aa02f2e33b039310e103]))
        (.branch 144
          (.branch 101
            (.leaf [
              0xa101433b02eecbca034da055df04])
            (.branch 110
              (.leaf [
                0xd601b601a901890155017aeccb0343cadc03])
              (.branch 47
                (.leaf [
                  0x66015501a99702ce5c02ebd63b03683c4703])
                (.branch 235
                (.leaf [
                  0xcb016601a997025c470255afdf033c0c1b03])
                (.branch 71
                (.leaf [
                  0x9701eecb0289660c03d6af3b0343dcdf03])
                (.branch 223
                (.leaf [
                  0xce0197016601a150023b7a023c0cec1b04])
                (.leaf [
                  0x554d02d6cecb03a9a1afa00489dc68ca043c0c1b50043b7a5cee04,
                  0x9701ecb602436602])
                )
                )
                ))))
          (.branch 220
            (.branch 27
              (.leaf [
                0xcf01bc01a0019688024658023baf9503])
              (.branch 236
                (.leaf [
                  0x8f0188014d580246a0af033b18956e04])
                (.branch 149
                (.leaf [
                  0xc301a10188b402584602f24d0c03c0cfd56604])
                (.branch 12
                (.leaf [
                  0xb601af8802a0a14703583b4603d5cfc01804])
                (.branch 24
                (.leaf [
                  0x5801a14702f2bce303c3afa0460488969303])
                (.branch 242
                (.leaf [
                  0xb6019688024658023c6e4703c3a0afb404])
                (.leaf [
                  0x5888023b46af038f7b3c03cfc0d566044da0476e04b6cb93b404,
                  0xc301e3bc02a19602])
                )
                )
                )
                )))
            (.branch 27
              (.branch 223
                (.leaf [
                  0xeb01cf01a43b029697f01f048882736404])
                (.branch 235
                (.leaf [
                  0xc5bc02cf6d02afa402559602a997583704])
                (.branch 151
                (.leaf [
                  0xd401af016d6802bcc502435502aaa4ee3b04])
                (.branch 238
                (.leaf [
                  0x89015801d67302cf1f6d039682438804])
                (.leaf [
                  0xcac5bc03a06889035846376d04961f435504648882a904a495d63b04,
                  0xd4cf02afaa0273f002])
                )
                )
                ))
              (.branch 149
                (.branch 67
                (.leaf [
                  0xce0168014d01376d02a17a5c030cec89f204])
                (.branch 100
                (.leaf [
                  0xb401a10158370289687a03cfc010030ccef2ec04])
                (.branch 130
                (.leaf [
                  0xf0018901a15c0258465503cfc0ce030c66ecf204])
                (.branch 236
                (.leaf [
                  0xf0015c4d028837580368736d03461f105504])
                (.leaf [
                  0xcec3b40c044637582f04cfc0e16d04688966f2041f10558804,
                  0xf0014d01d57302a17a5c03])
                )
                )
                )
                )
                (.branch 47
                (.branch 150
                (.leaf [
                  0xcf01c301ebd602a94768037bf2c003c55c3be304])
                (.branch 192
                (.leaf [
                  0x5c01b49302eb68025547023c1f02a4d6aa3b04])
                (.branch 16
                (.leaf [
                  0xda01b4d5026d6802ceaa4703a4f27b035c3bc5e304])
                (.branch 206
                (.leaf [
                  0xd501a40193016d3b0297a902da66680355f0e11f04])
                (.branch 213
                (.leaf [
                  0xeb01a401970193c5024768025c3baa036df0e11f04])
                (.branch 225
                (.leaf [
                  0xeb01b401f2a4024768025caa3b03c57bda6604])
                (.branch 59
                (.leaf [
                  0x93017b014701c3b4a903f0cf1f970468da6603])
                (.branch 31
                (.leaf [
                  0x6801c3b402e3a4f203aa5c47037bc5da6604])
                (.leaf [
                  0xebd6023c6802e3a4f203a997c3b4046dcff003aa5c47037bc5da6604,
                  0x93015501])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 235
                (.branch 123
                (.leaf [
                  0xcf014701969302df5ccb03b4af5503c3a997e104])
                (.leaf [
                  0xcbc5bc5c04585537df048f6618da0497a9c3c004930c96b404,
                  0xf2d502afa402473c02e16dcf03])
                )
                (.branch 102
                (.branch 169
                (.leaf [
                  0x5501d66d023cce02b693cb033b4d5cd404])
                (.branch 160
                (.leaf [
                  0xce01ca01a40173011f88023c503b0393d4b6cb04])
                (.branch 175
                (.leaf [
                  0x977302ce3c0293d4cb036d821f03cab64703])
                (.branch 214
                (.leaf [
                  0xca01930182013cc302ee554637045cb64d4704])
                (.leaf [
                  0x93a102dfcaeecb046d4637c3044d55503b0482881fe104b6d45c4704,
                  0xa401977302ce3c02])
                )
                )
                )
                )
                (.branch 169
                (.branch 188
                (.leaf [
                  0xd4016dcf02965543f004187a3b03])
                (.branch 206
                (.leaf [
                  0x93017a01f06d0255433b03dab64d1804])
                (.branch 212
                (.leaf [
                  0x98016d016e18025543f003ec3cb99604])
                (.leaf [
                  0x7b6d025543f0033cb9ec96045c4d6e3b0489f2980c047ac5da1804,
                  0xd601e3cf02b693cb03])
                )
                )
                )
                (.branch 236
                (.branch 151
                (.leaf [
                  0xd4016d6802afa4024355df0318aa5c3b04])
                (.branch 59
                (.leaf [
                  0xf001ca01a037df038f98680388821f1004])
                (.branch 223
                (.leaf [
                  0xa401f0736403988f180388821f1004])
                (.branch 175
                (.leaf [
                  0xd401ca5802188f02736d68031f82431004])
                (.branch 16
                (.leaf [
                  0xd4016401aaa402586d0298688f03a06e5c4d04])
                (.branch 100
                (.leaf [
                  0xd401ca01aa01375802a0689803a46e188f04])
                (.branch 109
                (.leaf [
                  0xca01aa9802d4a48f03885543034d5c1803])
                (.branch 77
                (.leaf [
                  0xaaa402463702688f02f0734303881fd603])
                (.leaf [
                  0xca9802f01f0258374603aaa4d6035c8f1803826e68a0045543738804,
                  0xd401])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 152
                (.branch 67
                (.leaf [
                  0xd6015c01376d02dac5a4d4046e3c5003])
                (.leaf [
                  0xa4dac5d4041f10828804b4d5c33c04465837550473d6646d04,
                  0xdf5c02f0cfc0e104503b6e03])
                )
                (.branch 212
                (.branch 130
                (.leaf [
                  0xca01f0af023c180258465503bcb9aaa704])
                (.branch 85
                (.leaf [
                  0xca016d011801c39702aabca70368b93c6e04])
                (.branch 151
                (.leaf [
                  0xbc016d014301afa7023cb9680318aa5003])
                (.branch 109
                (.leaf [
                  0xca011801afaaa70388431003bcb93cb404])
                (.leaf [
                  0x465802bcaab9a7048864739604183c6e5004c3a037af041fe1431004,
                  0xf001b401ca6802])
                )
                )
                )
                )
                (.branch 110
                (.branch 67
                (.leaf [
                  0xf201d6013701c5e302aada897a04b693a7cb04])
                (.leaf [
                  0xca58cf036446c303897af27b04f01f10e104a7dac5cb04965537d504,
                  0xe3c002d6aa02b6b49303])
                )
                (.branch 150
                (.branch 197
                (.leaf [
                  0xcf58028968f203d6af50034746a003])
                (.branch 92
                (.leaf [
                  0xcfca02d65002c3c0028968f2037b465803])
                (.leaf [
                  0xcf58ca038f187b0347a04603d6af3b5004b6a7df4d04687af28904,
                  0x6501c3c002eebce303])
                )
                )
                (.branch 218
                (.branch 136
                (.leaf [
                  0xf001ca01a0a1023b466d03ce0cf203])
                (.branch 100
                (.leaf [
                  0xf2ce02ca5802a0a102103702b40c9303])
                (.leaf [
                  0x931fe1035c47a103ce65f20c043b736dd60437a08297041043465504,
                  0xf001ca5802b4af02])
                )
                )
                (.branch 92
                (.branch 16
                (.leaf [
                  0xa4016801d5b4026d580250b902890cf27b04])
                (.branch 225
                (.leaf [
                  0xb401a401680158d5370350b902890cf27b04])
                (.branch 213
                (.leaf [
                  0xa4019301f097026889026d461f0350b90c03])
                (.leaf [
                  0xca6802503cb903584655430482c3379704890cf27b04cff01f6d04,
                  0xc001d6a402b49302])
                )
                )
                )
                (.branch 151
                (.leaf [
                  0xd5435503ce7bf20368b93c470418a4c5b604afaa503b040cbccba704,
                  0xeee302a193026ddf02])
                (.branch 175
                (.branch 123
                (.leaf [
                  0x9301e3cf02cbca02821f1003b947b66804])
                (.branch 206
                (.leaf [
                  0x9301d5ca580318b602736d68031f82431004])
                (.leaf [
                  0xcbc5ca033c8f180393f20cbc0482431f1004e3d5c0cf04b9b6476804,
                  0x89017301586d02])
                )
                )
                (.branch 123
                (.branch 214
                (.leaf [
                  0x93016801e3cf0255ee0282c3b4034d47cab604])
                (.branch 71
                (.leaf [
                  0xf001df0182013bee02c3b493cb04cf1f10e104])
                (.branch 225
                (.leaf [
                  0xb401a10165014d01ee3baa5004cbb968b604])
                (.branch 238
                (.leaf [
                  0xcf01a10165014d01c3b493031f10888204])
                (.branch 85
                (.leaf [
                  0xe301c301cacf02658202aaa19303b9cb68b604])
                (.branch 130
                (.leaf [
                  0xf001df01b9013b01e3cf02a1cab60393cbaa03])
                (.branch 182
                (.leaf [
                  0xe3018801c3a002aa503b03f0cf1f1004])
                (.branch 147
                (.leaf [
                  0xf001e301b901cacf026568023b5002a0df4d03])
                (.leaf [
                  0xb901a1014d01886502c3b4a003f0cf1f1004cb68dfca043baa5003,
                  0xe301])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 203
                (.branch 85
                (.leaf [
                  0xcf01a10189e3023c8f02826d6503])
                (.branch 100
                (.leaf [
                  0xe301a1a00258cf028f89023c103703])
                (.leaf [
                  0xe3cf028889023c37d503584d3b0346a04703e11f1043046550826d04,
                  0xa18f02f07302])
                )
                )
                (.branch 59
                (.branch 180
                (.leaf [
                  0xdf01c00165011f01a18f02f0cf10e1046847a7ca04])
                (.branch 225
                (.leaf [
                  0xbc01d53702a18fb60365ce0c036847b9a704])
                (.leaf [
                  0x8fa102656802d5c337a004bcb9ce0c0482881f100447cab6a704,
                  0xdf019301f0cfc003])
                )
                )
                (.branch 71
                (.leaf [
                  0x58df0289f20cbc04f0cfc06d04a48feec504b48237d504431fe11004,
                  0xd6011801c39302])
                (.branch 225
                (.leaf [
                  0x4df2025837d50318a4c5b604eeb9aa5004ce0cbca70489687a8f04,
                  0xb401a101657302])
                (.branch 238
                (.leaf [
                  0x584d02a193f2a70482736d650418cfc0d504b43c0cce0443881f1004,
                  0xd601c3018901])
                (.branch 101
                (.branch 67
                (.leaf [
                  0xe301b90193011801a037028fa1024dbca703])
                (.branch 16
                (.leaf [
                  0xe301b9015801a18f02b4a0d503df4da7bc04])
                (.leaf [
                  0x1f01a18f02c3b49303df584603f018c0cf04ca4da7bc04a05537d504,
                  0xe301b901])
                )
                )
                (.branch 213
                (.leaf [
                  0x504d02df466d03b97a8968049388101f04a4c5a18f04aa0cbca704,
                  0xf001ce01b601])
                (.branch 16
                (.leaf [
                  0x6d645003c5e3ce03b9687a0358df4d03b6a4a18f04890cbca704,
                  0xf201aa01b4a002])
                (.branch 188
                (.leaf [
                  0xa4a102f0cfc00368a002885837037a8f1803461f5543045064826d04,
                  0xc3017301])
                (.branch 80
                (.leaf [
                  0xb493027a896803c34637a004f0cf1f4304c0cee3f204cab6a7c504,
                  0xdf01a401])
                (.branch 223
                (.leaf [
                  0xa40173f002a193027a8f18038882641f04b93c0cb404c0cee3f204,
                  0xcf01c301])
                (.branch 180
                (.leaf [
                  0x4601aaa70258ca4d03e3c0cf038fa4a1c504d6641f6d0468897af204,
                  0xf001])
                (.branch 242
                (.leaf [
                  0xca5802c33c02d6aab90382738803c5b61803a0466d3704551f644304])
                (.branch 109
                (.leaf [
                  0x9301ca4d02a4e3027ab902554388033c18028fa1b6c504890caaa704,
                  0xce01])
                (.branch 197
                (.leaf [
                  0xa0013c01f0cf0288d602aa89b90c0473826803584637035564431f04])
                (.branch 67
                (.leaf [
                  0xd60193014d01683cb90337a00218aa7a03b68fa4a104a7ce0c8904,
                  0xe301])
                (.branch 137
                (.leaf [
                  0x93018201cfc002584d02d673f003b6a4a1033c37c3034655641f04])
                (.branch 12
                (.leaf [
                  0xca017a01d6a002cfc0180346375803b6a4a103738268031f64558804])
                (.branch 136
                (.leaf [
                  0xf001a101b96802e3cf02c346a00318aaa4038f3cce034dcab6a704])
                (.leaf [
                  0xd673f0034d58ca03c337a08204a7aab9ce044655641f04b6a48f1804,
                  0x3c01a19302e3cfc003687a02])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c73 :
    checkPm1HalfCert 244
      0x5580a9470cc29125086d301e983040c086970112120c85880800089011000 10
      t_Table2Half_c73 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_73`. -/
theorem Table2Half_244_chunk_73 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5580a9470cc29125086d301e983040c086970112120c85880800089011000 10 c = true :=
  ⟨t_Table2Half_c73, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c73⟩

private def t_Table2Half_c74 : NatCert :=
  (.branch 166
    (.leaf [
      0x68df029a403b03cbb63e390416d0d3e2048b8e969304b9116bee04,
      0xe3e102b2aa02421002])
    (.branch 160
      (.branch 217
        (.leaf [
          0xe301960185cf02b9aa50039310423904])
        (.branch 16
          (.leaf [
            0xe3014c01cbb9b6036550aa03853b2603])
          (.branch 57
            (.leaf [
              0x9601dcca02e311e2034ccf028826b88504])
            (.leaf [
              0x4c9602e33b2603f0421fcf0493340d8504b6b9e2110465aadcb804,
              0xcbca02885002]))))
      (.branch 217
        (.branch 130
          (.leaf [
            0xb9015501e3cf02afaa022e9d029342391604])
          (.branch 22
            (.leaf [
              0x5001e3cf02aa6b02e52e97032fb96e2004])
            (.branch 151
              (.leaf [
                0xe301af550293aa022f5b024239b95004])
              (.branch 185
                (.leaf [
                  0xe3cf02c3af029385022e9d02555b1003])
                (.branch 16
                (.leaf [
                  0xf101b4018501e5e302afaa6b0320502f6e04])
                (.branch 80
                (.leaf [
                  0xe501cf01c3019d2e02f16be3039693b403])
                (.branch 107
                (.leaf [
                  0xe501cf01c3019693022f2e0255b45b03])
                (.leaf [
                  0xc301aa960285e5025bcf029daf0242399303f1202f6e042e55b403,
                  0xe301])
                )
                )
                )))))
        (.branch 175
          (.leaf [
            0xcfa385035b472603f1209782044239b6b9042edcc7ca040d101f3404,
            0xe30168eb029693cb03])
          (.branch 130
            (.leaf [
              0xb9d6aacb0455402ef0041639420d04b6a147c404263b5cee04,
              0xe301dfca02938e029d9acf03])
            (.branch 196
              (.branch 238
                (.leaf [
                  0x9a01200196b402394293032e97881004])
                (.branch 16
                (.leaf [
                  0xb401e33b02688b022f20f103d05ccbdf04])
                (.branch 52
                (.leaf [
                  0xb88802cb68df03e33b5c03408ba99a04])
                (.leaf [
                  0xcbd0022e2f20033b395c03968b93400468a9dfdc049ab4978804,
                  0xb8014201f1e302])
                )
                ))
              (.branch 151
                (.branch 238
                (.leaf [
                  0xd301b201a10193015b01470142013901])
                (.branch 80
                (.leaf [
                  0xe30168011601dfcbb65c048b409303])
                (.branch 92
                (.leaf [
                  0xa32f02931602eb68b90355408b03])
                (.branch 182
                (.leaf [
                  0xe301aa018b5b02a316b2033b405503])
                (.leaf [
                  0x5b01e33beb032fdfcb03a193aa0355408b03d316a3b2044239b94704,
                  0xd0016801])
                )
                )
                )
                )
                (.branch 238
                (.leaf [
                  0xe220b203a1969303cf9a0d5b044d47394204b52ed34c04881fe11004,
                  0xc3b402d66502])
                (.branch 211
                (.branch 16
                (.leaf [
                  0xdf01b4018b6802e33b6b033e2f656e04])
                (.branch 64
                (.leaf [
                  0xeb01df013901cfe3022f340268656e6b04])
                (.leaf [
                  0x3ee302c3a9029693b48b043942341f043bb89a550468eb656e04,
                  0x6b01cfc7022fdf02])
                )
                )
                (.branch 220
                (.branch 71
                (.leaf [
                  0xd001c301a3013bb20296cb93b4040dcf8503])
                (.branch 154
                (.leaf [
                  0xe301cb01b201a19693032011024d4239b604])
                (.branch 147
                (.leaf [
                  0xe3014c01d0b2cf034d6e3b031126a32004])
                (.leaf [
                  0xa142b603a3b2200396cbb4035b4c0dcf043b396e4d048885112604,
                  0xe301d001c301])
                )
                )
                )
                (.branch 71
                (.leaf [
                  0x3bb202dfcbd0d6049693b416042fb5a38504402e0d1004e11f348e04,
                  0xcf01c301f1ebf003])
                (.branch 133
                (.branch 226
                (.leaf [
                  0xc701c30196b4023e4c0242391f2e04])
                (.branch 235
                (.leaf [
                  0xb2015b0142014c2002e1c3390396cbb403])
                (.branch 57
                (.leaf [
                  0xc7015b01f1e302a19602b4b2029d204c03])
                (.branch 62
                (.leaf [
                  0xc701c3e10242b402aa96b9032ef01f1004])
                (.leaf [
                  0xcbc302c7b20265f102a196aa034c2e9d200442b6b9b4041ff0e11004,
                  0xe3015b01])
                )
                )
                )
                )
                (.branch 226
                (.branch 64
                (.leaf [
                  0xd601cf01b50168014d014c013901])
                (.branch 46
                (.leaf [
                  0xcf01c3019693024d3e3b0368a99a8b04])
                (.leaf [
                  0x42b402d626b803968e931f043e393b4d04c70dcfb50468a99a8b04,
                  0xca01c34c02])
                )
                )
                (.branch 235
                (.leaf [
                  0xc339e10320554c03cb5cd0df0426b240a9045b112f8e0442b4931604,
                  0xa30196010dcf02])
                (.branch 85
                (.branch 107
                (.leaf [
                  0xcf012f01c3a902930d02e5d6d0b204])
                (.leaf [
                  0x9d2602c3938e030dcaa903b92fb6cb046ee5d0b2044239655c04,
                  0x6801e3cf02d6aaa103])
                )
                (.branch 142
                (.branch 185
                (.leaf [
                  0x4c01e32602caa13e03a9100d9a04])
                (.branch 154
                (.leaf [
                  0xe301c70142012001a1d6aa03cb39b63e04])
                (.branch 169
                (.leaf [
                  0xe3014201206e02d64ce503cbb6393e04])
                (.leaf [
                  0xaa014c016e68c703cab6a1b804100d394204cb26d6e5045020d03e04,
                  0xe301b401])
                )
                )
                )
                (.branch 178
                (.branch 16
                (.leaf [
                  0xe301df01a10165014c4d02b9cbb66b04])
                (.branch 57
                (.leaf [
                  0xe301dfca0296a1028811024c5b9a03])
                (.branch 107
                (.leaf [
                  0xc30196012ef0025b9a4c0393341fe104])
                (.branch 225
                (.leaf [
                  0xa10165014c9a02cbb911034d42b603])
                (.leaf [
                  0xc301886502dfca4d03b996cb035b4c9a03342e1f1104a193b64204,
                  0xf001e301])
                )
                )
                )
                )
                (.branch 16
                (.branch 110
                (.leaf [
                  0xe301cb01b601b401aa014c012601])
                (.leaf [
                  0xe58b4c03a350a1034ddfd00368b6cbb90465203e2f043b265c6b04,
                  0xb401aa01f1e302])
                )
                (.branch 107
                (.leaf [
                  0x96163403c3a9b8e1043e50d00393b4408b049a4c0d5b04f02ec71f04,
                  0xcf012f01e5d602])
                (.branch 154
                (.leaf [
                  0x16f102d6c72ee104cbaa9693043e5ca1b50420b92f1104341f423904,
                  0xe301b64d02])
                (.branch 184
                (.leaf [
                  0xe568cb03504d423904b48b5b039dd0115c04204c2f3e040d93163404,
                  0x9601f1e302])
                (.branch 47
                (.leaf [
                  0xc3b4a903f0d6e503aa3b5c390416d09d039693e18b04c7400d1f04,
                  0xe301680142cf02])
                (.branch 199
                (.branch 92
                (.leaf [
                  0xc3b48b03f1204c039693341604])
                (.leaf [
                  0xdff102c3cb028b96025b2611034d4239b6049d204c3e04b493341604,
                  0xe301a101])
                )
                (.branch 57
                (.leaf [
                  0x5bcf02b4889603dfd0f1034cb5d6e5042620119d0440caa98b04,
                  0xe3016801a3a102])
                (.branch 208
                (.branch 64
                (.leaf [
                  0xe301aaa10288e1026865024c5bb503])
                (.branch 147
                (.leaf [
                  0xf001a301686502b54c2e03e33b2603])
                (.leaf [
                  0xaa01c3e102a3a102686502e33b2603b48896034c5bb5030d421f2e04,
                  0xf001])
                )
                )
                (.branch 62
                (.leaf [
                  0xb9b402a316110368dfa903262ee5d6049693e18b04420d341f04,
                  0xc301aa01f0cf02])
                (.branch 214
                (.leaf [
                  0xf12002cfe3029640026e4d42039d115c03a95b0dca04b493163404,
                  0xc301b66802])
                (.branch 17
                (.leaf [
                  0x3b01f0e196036865e503c34cb5034d426e030ddfa9ca0493b4408b04,
                  0xcf01a101])
                (.branch 66
                (.leaf [
                  0xaa019688023be302c3b54c03ca68dfcb04a3209d26045ba9e18b04,
                  0xf101e501])
                (.branch 169
                (.leaf [
                  0xb601e3f102b5cf02cbb9e50334169396046e4d3b5c049d202e4c04,
                  0xf001])
                (.branch 229
                (.leaf [
                  0xcf01c301b601aa502003e19688034dcaa3033b5c9d0393b4163404,
                  0xf101])
                (.branch 157
                (.leaf [
                  0xe301df01c340021ff102b9b6cb03504d6e03b55b0dca04a1aa969304])
                (.branch 147
                (.leaf [
                  0xe301df015001b968024c2e02cfa3b5ca045c3b264d0465f1206e04,
                  0xf001])
                (.branch 202
                (.leaf [
                  0xf001b9aa02c34c0288b402e33b265c04341f1696046e65502004])
                (.branch 92
                (.leaf [
                  0xcf01c301b96802a350022ef0e1034cf12003b440968b04160d341f04])
                (.branch 150
                (.leaf [
                  0xe301c3012e01a35002dfb66803cf5b0db5043b264d0365f1206e04])
                (.branch 241
                (.leaf [
                  0xa101e1cf02cb68b6033b50aa0340c38b03264d5b032eb4b503])
                (.branch 32
                (.leaf [
                  0xf001e301a10116014d3b0288e102cb68b603cfb50d5b048b40c3b404])
                (.branch 91
                (.leaf [
                  0xc3018801dfb602e33b02a3a102b9cbaa03f02e1f400465686e03])
                (.leaf [
                  0x164c0d03b9b668cb04a3a1b5038b40c3b4043b4d506e0434e11f2e04,
                  0xf001dfaa02e3cf0288652603])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c74 :
    checkPm1HalfCert 244
      0x3482e92498c980374864b24c8492400004920182130854a10c04180432000 10
      t_Table2Half_c74 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_74`. -/
theorem Table2Half_244_chunk_74 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3482e92498c980374864b24c8492400004920182130854a10c04180432000 10 c = true :=
  ⟨t_Table2Half_c74, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c74⟩

end ForbiddenDifferences
