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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 32)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c150 : NatCert :=
  (.branch 202
    (.leaf [
      0x6c4902eac3a00365a4020784029d7a3b03d4c0e3ce0426188f03,
      0xb95002])
    (.branch 160
      (.branch 206
        (.leaf [
          0xed01a40185017a01500149013b011801])
        (.leaf [
          0xc001bc016550026c49028584028f182603b9a7a4cb04e33bd47a04,
          0xed01]))
      (.branch 132
        (.leaf [
          0x5001eadf02c0b5029a8b023e4902a4d4cb037a689d6504184d263b04,
          0x6c01])
        (.branch 203
          (.leaf [
            0xe30165014901a18f0207edb5034d615b039dd58b0404853b509a04,
            0xea01])
          (.branch 154
            (.leaf [
              0xa46c02bc4d027ab902076102ead5041804b5a13ea704cec0d4e304])
            (.branch 62
              (.leaf [
                0xd501bcb902a46c02ed07df0326180285687a03cec0d403c38bea0404])
              (.branch 212
                (.leaf [
                  0xbc019d0185016c490207b502185002b9a7680361ed5b03c3ea8b0404])
                (.branch 24
                (.branch 104
                (.leaf [
                  0xc301bc01a10149015bb502e3ce6c0307ed6103])
                (.branch 181
                (.leaf [
                  0xe301df018b016101659d02496c02b9bcce03])
                (.leaf [
                  0xe301c301a101df85029d6502496c025b8b0207ed6103b9a7bcce04])
                )
                )
                (.branch 38
                (.leaf [
                  0xa4017a01dfbc02b5ed070350a1026cd5610368b9a703c38bea0404,
                  0xc001])
                (.leaf [
                  0xa4a18f6c04853b5003df4dbca704c3c0d56104659d687a04,
                  0xe301b50702b9ce02495b02ea8b04ed04])
                )
                ))))))))

private theorem ok_Table2Half_c150 :
    checkPm1HalfCert 244
      0x240880304c09122000932400883004001122080122004800004001000090 10
      t_Table2Half_c150 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_150`. -/
theorem Table2Half_244_chunk_150 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x240880304c09122000932400883004001122080122004800004001000090 10 c = true :=
  ⟨t_Table2Half_c150, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c150⟩

private def t_Table2Half_c151 : NatCert :=
  (.branch 220
    (.leaf [
      0x8f01851c02cbbc02a19602c3a03103424d022d182a03ed07618404,
      0xe301])
    (.branch 132
      (.leaf [
        0x1c01f0ea02df4dd403cab5c7037acb18039d8ba06804502d654204,
        0xa401])
      (.branch 202
        (.leaf [
          0x9d012a07f003e3d47a03eac3a003b996ce03508f18036542a42d04])
        (.branch 160
          (.leaf [
            0xe3018f5002851c02cba7bcce04f02a18036542d47a0496b92da404,
            0xed01])
          (.branch 164
            (.leaf [
              0xce015001b5ea027a689d03bc4d2a03318bc30307eddf03611c8503,
              0xf001])
            (.branch 122
              (.leaf [
                0xce01b50150c7026131c3032d9602dfbca74d048bedea031c072a03,
                0xf001])
              (.branch 45
                (.leaf [
                  0xf09d02e3d4ce03b5c70231c30285688b03ed07611c04bca74ddf04])
                (.branch 206
                (.leaf [
                  0xa101df31029d8b68032a18f003b5c7ea03504d850361ed071c04])
                (.branch 223
                (.leaf [
                  0xe301c301c7b902a1b5026196029d8f021c8b02f0182a0365425003])
                (.leaf [
                  0xc3318b034d2aa7bc045042a10361ed071c04659d680318eaf003,
                  0xe3d402b58502c78f02cb96b903])
                )
                ))))))))

private theorem ok_Table2Half_c151 :
    checkPm1HalfCert 244
      0x1240890104c88122000932040883004000122000120040002240011000080 10
      t_Table2Half_c151 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_151`. -/
theorem Table2Half_244_chunk_151 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x1240890104c88122000932040883004000122000120040002240011000080 10 c = true :=
  ⟨t_Table2Half_c151, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c151⟩

private def t_Table2Half_c152 : NatCert :=
  (.branch 203
    (.leaf [
      0xe3018f0188013401f00adc032a84025e3b85031ced7e0342655003])
    (.branch 87
      (.leaf [
        0xed01a401dcca025e8102502d3b031c0a02842abca7042688118504])
      (.branch 129
        (.leaf [
          0xce01ca017a0134012d3b0254ed1c032abca7035065dc032688118504])
        (.branch 206
          (.leaf [
            0xca01a4015e0134012a017e0af003887a850354ed1c03503b2d1804])
          (.branch 45
            (.leaf [
              0x8801ed1c02e38402dcd47a03bca7ca03f05ec0033426118504])
            (.branch 122
              (.leaf [
                0xca01c001a49602505e027eed1c03263402bc2aa78404540af003])
              (.branch 164
                (.leaf [
                  0xca01c088025e5002842abc037eed1c03540af0033426118504])
                (.leaf [
                  0x7e6c3403dc65d403881150035442f00a042abca78404855e3b2604,
                  0xe3c002b99602edca1c038f1802]))))))))

private theorem ok_Table2Half_c152 :
    checkPm1HalfCert 244
      0x1200810104c01120000900040813244001020409100040810244011020400 10
      t_Table2Half_c152 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_152`. -/
theorem Table2Half_244_chunk_152 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x1200810104c01120000900040813244001020409100040810244011020400 10 c = true :=
  ⟨t_Table2Half_c152, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c152⟩

private def t_Table2Half_c153 : NatCert :=
  (.branch 220
    (.leaf [
      0x46012001c05e02422d029a88026ccb57031c1119034d3b261804])
    (.branch 25
      (.leaf [
        0xc001a401ca9a68034634027a57d4cb04504d3e3b0426209d6504])
      (.branch 101
        (.leaf [
          0xc0b502df4d026ccb023b5e028b1cca0334114603ea0af01804])
        (.branch 24
          (.leaf [
            0xc70142011cb5026c5e02f1dfd4039d883e03463411038b9a68ca04])
          (.branch 157
            (.leaf [
              0xf1014601c7500257d4021cb5026ccba4034ddfca03ea0a2d4204])
            (.branch 203
              (.leaf [
                0x4d0146011cb502f12034039a888b03f0420aea04c75e3b5004])
              (.branch 59
                (.leaf [
                  0xb50188016c01df680257c0021cca8b03f0420aea04342011f104])
                (.leaf [
                  0x264dd40320503e036c5734038b9a68ca04f17a118804ea0a2d4204,
                  0xc7a402df4602c0f05e031cb502]))))))))

private theorem ok_Table2Half_c153 :
    checkPm1HalfCert 244
      0x3040090100c81002000102400090004001120408120444810204113020400 10
      t_Table2Half_c153 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_153`. -/
theorem Table2Half_244_chunk_153 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3040090100c81002000102400090004001120408120444810204113020400 10 c = true :=
  ⟨t_Table2Half_c153, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c153⟩

private def t_Table2Half_c154 : NatCert :=
  (.branch 66
    (.leaf [
      0xe301968802c32a028f6c023b5e02077e460318c00220119d2604])
    (.branch 24
      (.leaf [
        0xd401b901886502c354025e960234119d03077e46036ce3ceab04])
      (.branch 45
        (.leaf [
          0xc3018801074602815ef003e3d47a570420ce261104349dabc004])
        (.branch 87
          (.leaf [
            0xab012001a48102c346022a07025e503b030a19ea039d26881104])
          (.branch 129
            (.leaf [
              0x2a01ceab02503b02190702c35446039d7a6588043426201104])
            (.branch 157
              (.leaf [
                0xea0150012a01d47e02ce96b9036ce3a4035446c30307190a03])
              (.branch 206
                (.leaf [
                  0xea01a40154012a017a88027e3446035e503b0319070af004])
                (.branch 171
                (.leaf [
                  0x2a01a48f027a65025446c3030a7e07035e503b0326112003])
                (.branch 17
                (.branch 240
                (.leaf [
                  0xd401c301a4018f016c0165013b01])
                (.branch 212
                (.leaf [
                  0xea01c30196016c015e012a010a010701])
                (.leaf [
                  0xea01c0019601650154012ac3028f6ca4033b5e02077e0a03])
                )
                )
                (.branch 212
                (.leaf [
                  0xea01b9016c0146019688022ac302505e0220340207f00a1904])
                (.branch 240
                (.leaf [
                  0xc301b901344602a48f6c03885002e33b260365207a03])
                (.branch 108
                (.leaf [
                  0xea01c00196013b012a0702b92050035446c30326658803])
                (.branch 38
                (.leaf [
                  0xea01c0017e017a0150012a01a496b9035446c30307190a03])
                (.branch 80
                (.leaf [
                  0xea01c0012a01a496027ae3027e34025446c30307190a03])
                (.branch 122
                (.leaf [
                  0xea01c001a4012a01965e027e34025446c30307190a03])
                (.branch 150
                (.leaf [
                  0xea01c0018f017e013be3026520022a07025446c303])
                (.leaf [
                  0x8f0154018865022ac3025ec0023420020a19ea03e33ba403077e4603,
                  0xb901])
                )
                )
                )
                )
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c154 :
    checkPm1HalfCert 244
      0x1040800104009020008102040810244001020409100440810244103020480 10
      t_Table2Half_c154 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_154`. -/
theorem Table2Half_244_chunk_154 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x1040800104009020008102040810244001020409100440810244103020480 10 c = true :=
  ⟨t_Table2Half_c154, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c154⟩

private def t_Table2Half_c155 : NatCert :=
  (.branch 62
    (.leaf [
      0xd4011c01bcdf026cce02687a02d5c3048b04a42db9033426118504])
    (.branch 133
      (.leaf [
        0xe3015b0120bc02c304d50365a4d403a18f6c2d04b9a7cbce04])
      (.branch 203
        (.leaf [
          0xe301b50188018fa1024d3b02d5048b03344602611c5b0365205003])
        (.leaf [
          0xd504c38b04e33bd47a04bca7df4d048f6ca42d041126ce2004,
          0xb5a102b9680234460288655003611c5b03]))))

private theorem ok_Table2Half_c155 :
    checkPm1HalfCert 244
      0x880304808122000920000892004001122080120404810204110020010 10
      t_Table2Half_c155 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_155`. -/
theorem Table2Half_244_chunk_155 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x880304808122000920000892004001122080120404810204110020010 10 c = true :=
  ⟨t_Table2Half_c155, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c155⟩

private def t_Table2Half_c156 : NatCert :=
  (.branch 25
    (.leaf [
      0xed01b9019d012abca7035b463403859a6803c33161700450203e03])
    (.branch 91
      (.leaf [
        0xc70196016c01c331029d6802072a02858802bc20a7b904ea182d0404])
      (.branch 97
        (.leaf [
          0x2d01c7b502344602bca72a039d9a8b68041150b903180aea0404])
        (.branch 139
          (.leaf [
            0x3401c7bc027007b5036c5e02182d0a033ea72a03b911502004])
          (.branch 4
            (.leaf [
              0xc7019a016c012a017068021c3102463eb503bcb920a7048850118504])
            (.branch 80
              (.leaf [
                0x9d019601eac302706802bca72a036c0a02344631031ced07b504])
              (.leaf [
                0xbcb9c7033ea72a03689a85039d20341104ea182d0a04ed0770b504,
                0x1c019688026c5e02c3463103])))))))

private theorem ok_Table2Half_c156 :
    checkPm1HalfCert 244
      0x240000000088122000802440092000011102480100404012240113020490 10
      t_Table2Half_c156 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_156`. -/
theorem Table2Half_244_chunk_156 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x240000000088122000802440092000011102480100404012240113020490 10 c = true :=
  ⟨t_Table2Half_c156, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c156⟩

private def t_Table2Half_c157 : NatCert :=
  (.branch 133
    (.leaf [
      0xdc0181015b01c3310207ed02bcc702ab9d02f1a7203e0457c0e3ce04])
    (.branch 91
      (.leaf [
        0x81010701c7bc02c33102ab8802dc687a9d0420f1a7df0457c0e3ce04])
      (.branch 157
        (.leaf [
          0xc70181014d0157e302c346b5031c613103f1cea7bc04ed0770df04])
        (.branch 97
          (.leaf [
            0xf101b50181019a8b02c7bc02577a024634022611cee304dfa768dc04])
          (.branch 223
            (.leaf [
              0xc7017a013e01c38b02815e023457021cb50226118803e3ceabc004])
            (.branch 206
              (.leaf [
                0xc7019a014d01463402815e027a68023e88021c318b03ed07b57004])
              (.branch 112
                (.leaf [
                  0x810146011c01dcc702e3577a039a888b0334abc003bca720f104])
                (.branch 52
                (.leaf [
                  0xc301bc01880181017ae3025ec702a74d3e039a8b6803ed1c07b504])
                (.branch 136
                (.leaf [
                  0x4d01dc6802e357025e8102c346310320bca703ed1c07b504])
                (.branch 181
                (.leaf [
                  0xab0157014d018b6802815e0220bc029a312603f17a11e304])
                (.branch 227
                (.leaf [
                  0x9a014d012001c75e021c07ed03a7dc680346c3318b04])
                (.branch 139
                (.leaf [
                  0xc701ab0107017a57024dbc02815e021126023ea7f12004])
                (.branch 32
                (.leaf [
                  0xab019a0157014d011c07ed03dcc7680346c33103815ec003])
                (.leaf [
                  0xc346024dbc02117a02ed1c0703815ec0039a312603f1dc3ea704,
                  0xab015701c76802])
                )
                )
                )
                )
                )
                ))))))))

private theorem ok_Table2Half_c157 :
    checkPm1HalfCert 244
      0x2200890004089102008802400092204010102488020404012004110020080 10
      t_Table2Half_c157 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_157`. -/
theorem Table2Half_244_chunk_157 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x2200890004089102008802400092204010102488020404012004110020080 10 c = true :=
  ⟨t_Table2Half_c157, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c157⟩

private def t_Table2Half_c158 : NatCert :=
  (.branch 4
    (.leaf [
      0xc001bc017e01a4c7029a3126037a6c025468021c118503ceab42b904])
    (.branch 25
      (.leaf [
        0xd501bc018501a48102ed5402cec3c0037a68b90331269a037e345703])
      (.branch 10
        (.branch 133
          (.leaf [
            0xed01bc01ab01a401d5c3c00357b9ce03])
          (.branch 185
            (.leaf [
              0x5e01eddf9a03342602d5c0c38b04])
            (.branch 192
              (.leaf [
                0xed01bc01a4017a0126110268df9a03])
              (.branch 154
                (.leaf [
                  0xbc01ab01a4017a01d55e0257340211ce02])
                (.branch 206
                (.leaf [
                  0xa4015e013401eddf02d58b027a6802])
                (.leaf [
                  0xed01bc01ab01a4015e017a570268df02d5c38b0326113403])
                )))))
        (.branch 185
          (.leaf [
            0x5401ea18026c5e02df9a3103348526037e1c07ed04c0d5c38b04])
          (.branch 52
            (.leaf [
              0xdf017a01c35402cebc02a48118038b9a6803071ced03c75ed5ea04])
            (.branch 139
              (.branch 108
                (.leaf [
                  0x1801544202df0702c7bc02112602])
                (.leaf [
                  0xdf01ab017a015e01c7bc027e07022611ce03a481180354574203]))
              (.branch 206
                (.leaf [
                  0x7a01543102a48118037e07ed1c04d5c75eea0485689adf04])
                (.branch 234
                (.leaf [
                  0xc001bc01a496029a6802543102118526037a6c57037e071c03])
                (.branch 87
                (.leaf [
                  0xc301bc01ab016801a48102ed1c0703d55ec703319adf0311268503])
                (.branch 94
                (.leaf [
                  0xbc01ab01a4180268df02117a02544202c39a31037e07ed1c04])
                (.leaf [
                  0x7a6c02261102544202c3c0d503df9a856804a48118037e07ed1c04,
                  0x3101c7bc02ab9602])
                )
                )
                ))))))))

private theorem ok_Table2Half_c158 :
    checkPm1HalfCert 244
      0x240080204089120008100440082244001100409000040012004013020490 10
      t_Table2Half_c158 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_158`. -/
theorem Table2Half_244_chunk_158 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x240080204089120008100440082244001100409000040012004013020490 10 c = true :=
  ⟨t_Table2Half_c158, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c158⟩

private def t_Table2Half_c159 : NatCert :=
  (.branch 10
    (.branch 167
      (.leaf [
        0xed01ab0150017a5702468b02d5c361c004])
      (.branch 185
        (.leaf [
          0xdf01b5ed022aa1028b460261d5c0c304])
        (.leaf [
          0xab01a4015001edb502bc2a02688b0246df027a57a10361d5c3c004])))
    (.branch 185
      (.leaf [
        0xdf01c0012a017e6ca103544602ea19b50361ed1c070404d58bc304])
      (.branch 25
        (.branch 126
          (.leaf [
            0xa40154015001d5c002bc2a027a68dc03])
          (.leaf [
            0xed01bc0157015001a481027a68dc03d561c003c3465403a12aa703]))
        (.branch 220
          (.leaf [
            0xed01d5c002bc2a02ab9602816c025446c30342a157031c077e6104])
          (.branch 126
            (.branch 234
              (.leaf [
                0xc0015001a49602f17a022abc02546802])
              (.leaf [
                0xb501a4012a017a6802abc002f1dfbc035442029604d58b0450c702]))
            (.branch 234
              (.leaf [
                0xf101c00168015001a496024654021c0761032abca7037a6c57a104])
              (.branch 161
                (.leaf [
                  0xf101ab0181c002c7bc02546802ed1c61034607df0304d5c38b04])
                (.branch 4
                (.leaf [
                  0xc0014601c7a402f17a025468021cb5026cab61035042022abca703])
                (.leaf [
                  0x7a6802a4816c03edb51c070454574203f1dfbca704c3c0d56104,
                  0x2a01ab9602c75002468b02])
                ))))))))

private theorem ok_Table2Half_c159 :
    checkPm1HalfCert 244
      0x2240090200089122008920040080244001102009100440000040012000490 10
      t_Table2Half_c159 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_159`. -/
theorem Table2Half_244_chunk_159 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x2240090200089122008920040080244001102009100440000040012000490 10 c = true :=
  ⟨t_Table2Half_c159, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c159⟩

private def t_Table2Half_c160 : NatCert :=
  (.branch 195
    (.leaf [
      0xed01c70181a402ab3496035b505e03dfbca74d041c070a1904])
    (.branch 91
      (.leaf [
        0x543102ead5c703cec0ab032abca703a481960307df190404])
      (.branch 4
        (.leaf [
          0xc7a402cec0ab039a500246b5027e706103541c31034d2abca704])
        (.branch 97
          (.branch 167
            (.leaf [
              0x8b018101509a02344602c7190aea04])
            (.branch 199
              (.leaf [
                0xdf01ce01810154012a018b9a02344602])
              (.branch 234
                (.leaf [
                  0xce01a40154019a50022abc02344602])
                (.branch 70
                (.leaf [
                  0xce01a481029a50022abc02190a02])
                (.branch 25
                (.leaf [
                  0xce0154013401a481029a50022abc02])
                (.leaf [
                  0xdf01ce01b5018b013401a48102540a022abc02509a02])
                )
                ))))
          (.branch 25
            (.leaf [
              0xd501ce01a40154019a500281c0027e70ed03344631034d2abca704])
            (.branch 223
              (.branch 150
                (.leaf [
                  0xc701c001b5017e01540150012a011c01])
                (.leaf [
                  0xb501a4012a01ceab02d58b027e340250c702540a1c03815ec003]))
              (.leaf [
                0xb570ed03a4819603344631034d2abca704eac7d55e047e071c0a04,
                0x8b015401509a02ceabc003])))))))

private theorem ok_Table2Half_c160 :
    checkPm1HalfCert 244
      0x240080204089102008900440080240010002481120400012040012000490 10
      t_Table2Half_c160 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_160`. -/
theorem Table2Half_244_chunk_160 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x240080204089102008900440080240010002481120400012040012000490 10 c = true :=
  ⟨t_Table2Half_c160, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c160⟩

end ForbiddenDifferences
