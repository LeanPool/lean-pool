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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 12)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c63 : NatCert :=
  (.branch 27
    (.branch 214
      (.leaf [
        0xf10181015b01570148c502544037039058cf5d04])
      (.branch 144
        (.leaf [
          0xe801dc015401a0f1eb03af28d0cd0448574003])
        (.branch 205
          (.leaf [
            0xa00158015401e8bc0248d4575d0481374c2e04])
          (.leaf [
            0xe888f1eb045d5bcf580481a4c5d404544c283704401ff02e04,
            0xdc01d0bc02afa07c035748aa03]))))
    (.branch 87
      (.branch 55
        (.leaf [
          0x8401ec2d02e8eb02cdd6a4034d4726032abcc5a704])
        (.branch 167
          (.leaf [
            0xc3a002813c02265b7c03d688cd10042d19b42804])
          (.branch 180
            (.leaf [
              0x4701f1ebe803d0a4c5032f264d0310d6dccd04])
            (.branch 205
              (.leaf [
                0xbc01c3a00226e8028184021990022dec2a3c04])
              (.branch 16
                (.leaf [
                  0xec01a40128017c472603d0f1bcc504afa02f4d04])
                (.branch 40
                (.leaf [
                  0x84014701a49002f12fec03ebdc7c034de8bcc504])
                (.branch 197
                (.leaf [
                  0xeb01af88023c2d47035b262f0319d6a07c04])
                (.branch 47
                (.leaf [
                  0xe801d001c38402473c02a4908103ebd6197c04])
                (.branch 124
                (.leaf [
                  0xc301d04d022da402f188e803ec3c2abc04])
                (.leaf [
                  0xbc8402d019f103a48190032dec2a3c045b474da00426e888d604,
                  0xebdc02c3af02])
                )
                )
                )
                ))))))
      (.branch 144
        (.branch 101
          (.leaf [
            0xcb01a04d025440022816d0cd04a12a847504])
          (.branch 110
            (.leaf [
              0xdc014801ecb60228160240847503e8d626cb04])
            (.branch 205
              (.leaf [
                0xa001483902e8260284755466043c2aec0c04])
              (.branch 206
                (.leaf [
                  0xa101660139014054022816afa0044d2fb62a04])
                (.branch 42
                (.leaf [
                  0xcb01f1ebdc036654024026e803d0afa0d604])
                (.leaf [
                  0x3c394703dcf116030c264d03847554400428d0afa0042feccbb604,
                  0xe801664802ebd6a103])
                )))))
        (.branch 152
          (.branch 25
            (.leaf [
              0xec01e85b026ea402d448cf03c32ac5da04])
            (.branch 16
              (.leaf [
                0x6e015801ecb402dad4c5a4044c7c025d042803])
              (.branch 40
                (.leaf [
                  0xec017c6e02e8400248e1cf03a4d4c5da04])
                (.branch 42
                (.leaf [
                  0x880140010401d4a4027c5b5837044c2ed6e804])
                (.leaf [
                  0xecda3c2d045b4c16e804d4cf485d04c304b43704d6e11f2e04,
                  0xc5a402f04002886e0258137c03])
                ))))
          (.branch 42
            (.branch 214
              (.leaf [
                0xf1e3027e816c035b6658035442403704])
              (.branch 55
                (.leaf [
                  0x7e01ebe302666502cdcbb9a40426e8d4ce04])
                (.branch 124
                (.leaf [
                  0xf188026c660254424003e8e3a4d404d0b9cbce04])
                (.branch 232
                (.leaf [
                  0x5401dccd02a0af02817e6c035819d0036642b903])
                (.branch 241
                (.leaf [
                  0xaf0104017e5b0254426603262e4003cba46c8104])
                (.branch 129
                (.leaf [
                  0xaf015b0154660219d0a003ebdccecd0426886503])
                (.branch 206
                (.leaf [
                  0x7e0154010401afa402588802665b4c03a0402e1904])
                (.leaf [
                  0x4d0a0035b265803dcd465eb04544c6603cdb9cba40442402e1904,
                  0xe301af88027e6c02])
                )
                )
                )
                )
                )))
            (.branch 206
              (.branch 55
                (.leaf [
                  0xa10166014db602f0e11f7e042da4da1804])
                (.branch 25
                (.leaf [
                  0xafa102665402397e025b4d2f03a481dab604])
                (.branch 40
                (.leaf [
                  0x7c014001da6602a1a402e13910032f4db61804])
                (.branch 16
                (.leaf [
                  0x5801daa4027ea1b603a0047c034caf4d2f04])
                (.leaf [
                  0xda665403a1a42d037c4c5b7e042f4db618041613a0af042e1ff08104,
                  0x40018858023904e103])
                )
                )
                ))
              (.branch 129
                (.branch 110
                (.leaf [
                  0xec01dc0119d60248a7025be82603c375131604])
                (.branch 167
                (.leaf [
                  0xcd01c33902a05b02652688d6042d19131604])
                (.branch 22
                (.leaf [
                  0x4701665402ebd6a103bc2f4d03260c65ec04])
                (.branch 101
                (.leaf [
                  0xbc01a101cd5b4d03c3547503d019a01304])
                (.branch 47
                (.leaf [
                  0xc301ebe80248473903d019d6036675541304])
                (.branch 77
                (.leaf [
                  0xc301f1dc02a12dec03d68819036675541304])
                (.branch 19
                (.leaf [
                  0xa1013901f1dc02e888d6030cecbc035b472603])
                (.leaf [
                  0xe8265b03bc483903a0d0f1032da1470375660cec041988ebd604,
                  0x5401dccd02c3af02])
                )
                )
                )
                )
                )
                )
                )
                (.branch 72
                (.branch 40
                (.leaf [
                  0x8401f1e802dca402750cf2037ceb6e032fecb603])
                (.branch 47
                (.leaf [
                  0xf201e801c33c02d0a402eb7c19d604755484b404])
                (.branch 180
                (.leaf [
                  0xf201eb0158014c01dca40226e8d603d06ecdf104])
                (.branch 55
                (.leaf [
                  0x2d01ebe8d6038475b6036ecda40326f2ec0c04])
                (.branch 110
                (.leaf [
                  0xf201dc01c301581902b6ec02e8d626035b4c847504])
                (.branch 214
                (.leaf [
                  0xc301f2f1025b58022d3c0cec04b654847504])
                (.leaf [
                  0xc3a0022d3c0cec047c585b2604afd0cda404544c8475041988ebf104,
                  0xf201dc01e8b602])
                )
                )
                )
                )
                )
                )
                (.branch 102
                (.branch 205
                (.leaf [
                  0xa0017e012d1902e826d403c3393c3704])
                (.branch 160
                (.leaf [
                  0xdc017e3902e88826033c2d1f03a4cbb6d404])
                (.branch 214
                (.leaf [
                  0xf1017e014001b64d2f03473c2d031637c33904])
                (.branch 55
                (.leaf [
                  0xeb01e101cba4022d7e1f034d26e80347a1b6d404])
                (.branch 212
                (.leaf [
                  0xd0017c01e188022d3c0240c3af0316281f1904])
                (.branch 31
                (.leaf [
                  0xe801d001c3cb027c472603a1afa4032f4db603])
                (.leaf [
                  0xe1c37e032f26cb037cebdc032d3c190347394db604882816af04,
                  0xf1d00240e802a1a402])
                )
                )
                )
                )
                )
                )
                (.branch 45
                (.branch 77
                (.leaf [
                  0xe3e1cf03f1378803c3407584047cd6f0dc04])
                (.branch 241
                (.leaf [
                  0xcf01b63902d6afe1035b267c03c340758404])
                (.leaf [
                  0xf2d4e3cf04c3a0403704a7b6ebe8045b4c758404cdaf7cd604,
                  0xd001f0e1dc0388265803c5bc3903])
                )
                )
                (.branch 205
                (.branch 12
                (.leaf [
                  0xe801a00158015401390118da024c2e193704])
                (.branch 123
                (.leaf [
                  0xe3014c01b4a0c3036526e80339422e03])
                (.branch 93
                (.leaf [
                  0xe801a001f2ec26034cc3750342b4372e04])
                (.branch 180
                (.leaf [
                  0x58014c013901daa702f2e36c03e86526d404])
                (.branch 57
                (.leaf [
                  0xda01a00158014c190226e3e803f2a7755404])
                (.leaf [
                  0x6542d403c3a00403bca7e8da0426e3ecf2042e37193c044c84547504,
                  0x7e011801586c02])
                )
                )
                )
                )
                )
                (.branch 57
                (.branch 167
                (.leaf [
                  0xe3011301d62602b440a003cf4c5b7c045888281904])
                (.branch 25
                (.leaf [
                  0xdc01cf015401afa1025b262f03e8e3daa4040c75f203])
                (.branch 40
                (.leaf [
                  0xf101cf014001a12f027cebdc030cf27503a4e8dae304])
                (.branch 124
                (.leaf [
                  0xd001544002a1a402882f020cf27503e8dae3f104])
                (.branch 117
                (.leaf [
                  0xebe302d0af02dcdaa4032fa0f10326e888d604])
                (.leaf [
                  0xcf4c5b03d013a003f20ce32604da7b5403a1afd6a40488582ff104,
                  0xe801dceb02b44002])
                )
                )
                )
                )
                )
                (.branch 25
                (.branch 167
                (.leaf [
                  0xe301d401cf01c3016e0165015b012601])
                (.branch 212
                (.leaf [
                  0xec015b01afaa0284c3026ebcb903])
                (.branch 182
                (.leaf [
                  0xc301dcaa02cf5b026eaf02f2e3260c04])
                (.branch 12
                (.leaf [
                  0xe801cf015401afa102475b02dcdac5a404])
                (.branch 218
                (.leaf [
                  0x65017e75f2035b472603af2f6ea104])
                (.leaf [
                  0x26e3f203a16e47034de8c5035b7e758404afaa65a4042fbccbec04,
                  0xcf01dcb902c35402])
                )
                )
                )
                )
                )
                (.branch 117
                (.branch 214
                (.leaf [
                  0x5d014701373c02f1c5e3da046e2f4d1804])
                (.leaf [
                  0xf1ebe8e30428af37a004dabcc54d04f0dc102e042f886e6504,
                  0xe101d0a4027c4726035d3c1803])
                )
                (.branch 167
                (.branch 40
                (.leaf [
                  0xe1014001d4e3027c6e65031810cf03])
                (.branch 55
                (.leaf [
                  0xe3016e1802d665d42604f01fe1cf04])
                (.branch 16
                (.leaf [
                  0xe3016e014c01586c0265d42603b404a07c04])
                (.branch 124
                (.leaf [
                  0x88011801e3d402406c02e1c33c03421f1603])
                (.leaf [
                  0x5b4c026c58130365426e3c042ed6882604f01fe1cf04a004b41604,
                  0x1801e3d402c34002])
                )
                )
                )
                )
                (.branch 40
                (.branch 212
                (.leaf [
                  0x7c01ece102aa1802bcb96e0340108403])
                (.branch 236
                (.leaf [
                  0xaa01e84d027cdc026e18a40384401003])
                (.branch 182
                (.leaf [
                  0xf101aa01e1cf027c6e020cf2e3034010dc03])
                (.leaf [
                  0xe8401003186e4d0384cfe3037cdc65eb04cbdac5a4042fb90cbc04,
                  0xe101f2f102aa47a103])
                )
                )
                )
                (.branch 212
                (.branch 55
                (.leaf [
                  0xec018401aa1802f01fe1036ebcb903])
                (.branch 180
                (.leaf [
                  0xaa014c01d06e02f0e11f10046c581303])
                (.branch 19
                (.leaf [
                  0xec01aa0140015b4c026ebcb903e1881f2e04])
                (.branch 16
                (.leaf [
                  0xec014c01586c02aabcb903047c02afa0d06e04])
                (.branch 175
                (.leaf [
                  0x6c012e1f021804025b588403bcb9ec3c04])
                (.leaf [
                  0xaa1802847c5803f01f402e04bcb9d06e044c5b160304c3e13c04,
                  0xa0018801ec6c02])
                )
                )
                )
                )
                )
                (.branch 55
                (.branch 182
                (.leaf [
                  0x6e01d6aa02cff0e11f04e326f20c04])
                (.branch 12
                (.leaf [
                  0xe801e1cf02a147021febd60318dac5a404])
                (.branch 188
                (.leaf [
                  0xeb01e1011801a4a10247266503cf7e1ff004])
                (.leaf [
                  0xe8c54d035d84a1031ff0cf7e044726ece30465aad6eb0418dacba404,
                  0xf201e101b96e02])
                )
                )
                )
                (.branch 132
                (.branch 101
                (.leaf [
                  0xcb6c02f0e11f034d1802d0a01603])
                (.branch 110
                (.leaf [
                  0xf001aa0116e802f2ec26cb04e11fdcd604])
                (.leaf [
                  0x42473c03d0a016032f264d03aa18a4cb041ff0ebf10488e1afd604,
                  0xe801dc01f2ec6c03])
                )
                )
                (.branch 214
                (.leaf [
                  0x1613c30358cf5b036e4d2f1804e3c5daec0440b45442047b0c5d6c04,
                  0xf2f102b67e023c4702])
                (.branch 236
                (.branch 22
                (.leaf [
                  0xaa7e026ea402584d022ef07c035d405403])
                (.branch 240
                (.leaf [
                  0x88010401aaa4025d5802a06ed0034c5b4d03])
                (.leaf [
                  0x885802dcaaa4037e7c5b4c045d18130404afa06e4d04402e1f1004,
                  0xe801d001544202])
                )
                )
                (.branch 12
                (.branch 16
                (.leaf [
                  0xda0158f102afa1a0034c477c03c5b6a4d004])
                (.leaf [
                  0xda540240dc2e1f0418a4c5b6044c7c5bcf04eb88f1e8041613afa004,
                  0xe101d05802a14702])
                )
                (.branch 182
                (.branch 124
                (.leaf [
                  0xaa014001f2f1e303e13cc30316881f1004])
                (.leaf [
                  0x7b3c04035b4ccf03f040af035888f103c313a016042e1f10e104,
                  0x6e01dcaa02f2e32603])
                )
                (.branch 110
                (.branch 232
                (.leaf [
                  0xc3b402dcaa02f27b025d581303e11fcf7e04])
                (.branch 126
                (.leaf [
                  0xe301cbdac50358260216041303402e10dc04])
                (.leaf [
                  0xb44002f226e303aadacb035d585bcf04131604c3042edc1f1004,
                  0x4c01f0e102c57b02])
                )
                )
                (.branch 232
                (.branch 60
                (.leaf [
                  0xdc01d001f27e0254aa02a02fafa10458cf7c03])
                (.branch 126
                (.leaf [
                  0x580154011801474202dcb92f03afa0d01304])
                (.leaf [
                  0xdcb92f03e11fcf03a147aa0354f242037cb4afa0046c5d581304,
                  0xd001c3017b1802])
                )
                )
                (.branch 24
                (.branch 241
                (.leaf [
                  0xaf016c0154e1c30347a1027c5b7e032e424003])
                (.leaf [
                  0xa17e6c0365dceb03c340afa0045442f203882e1fe104475b4c7c04,
                  0xe3015801d0b9bc03])
                )
                (.branch 66
                (.leaf [
                  0x26cb02e1c3a0af047b5dbcda044c5b7e038858f12f0413eb047c04,
                  0xd001dcaa02e36c02])
                (.branch 124
                (.leaf [
                  0x2fcb025d4054038816f1033ce11f1004a1c5a46c04aab9dabc04,
                  0xc301f2e302d04d02])
                (.branch 241
                (.leaf [
                  0xcbb4540347a1aa037b6ca403102e40035dcf7e5b0413c3043c04,
                  0xe1af02264d02])
                (.branch 175
                (.branch 93
                (.leaf [
                  0xc5012e01b94702f2cb26031f10ebdc04])
                (.branch 60
                (.leaf [
                  0xe3017e01dceb0254c502585bcf03cb26f203])
                (.leaf [
                  0x540158cf0204eb025b472603dc2e1f1004cbbcc5da04f27e6c7b04,
                  0xe301b901])
                )
                )
                (.branch 60
                (.leaf [
                  0x88160240f05403a0a1eb035b4ccf7e04d0cbc5a4044d58262f04,
                  0xf2e302dcaa02])
                (.branch 84
                (.branch 47
                (.leaf [
                  0xeb01a40147e302d01604037ecf6c03])
                (.leaf [
                  0xa17e022edc02168802d0b9a40358cf6c035b4d47260404a0eb03,
                  0x6501e3bc02])
                )
                (.branch 220
                (.branch 88
                (.leaf [
                  0xf2e302a1a04703b4cbbc034cc37e03])
                (.leaf [
                  0xa10188014c01f2e3cf03b4cbbc03c313a0035b4d2647047b6c5d7e04,
                  0xd001])
                )
                (.branch 160
                (.leaf [
                  0x58014c01881f1003cbb9aabc0465f226037bc5daa4045d6c7ecf04,
                  0xf001e301])
                (.branch 93
                (.branch 46
                (.leaf [
                  0xf2014701c31602d0c54d03aab9a4cb04])
                (.branch 203
                (.leaf [
                  0xeb01e1f0024c474d0316881f1004])
                (.leaf [
                  0xeb01b401e1f002d0c5a4034cc30247aab9032f264d03161f108804,
                  0xf201])
                )
                )
                (.branch 108
                (.leaf [
                  0xf0e10265eb024c4702b4c30403dabcaab904265b2f4d041f10882e04,
                  0xd001])
                (.branch 235
                (.leaf [
                  0xe10147014001daa47b0316b4c303582f2603d0c5bccb04cf7e4c5b04,
                  0xf201])
                (.branch 38
                (.leaf [
                  0xb401a1014c01f01002aabcb903da7bc5a404130416c304e11fcf7e04,
                  0xd001])
                (.branch 126
                (.leaf [
                  0xe301580140100265470204161303cbb9daa4042e2f88034dc5bcd004])
                (.branch 188
                (.leaf [
                  0xcf01a10140f00265a4028858025b4c47031304c31604e12e1f1004])
                (.branch 16
                (.leaf [
                  0xe3015801a1f20204d002b4b9cb0365aa47034c4d2f037bdac5a404])
                (.branch 164
                (.leaf [
                  0xf001470158cf02b44002c31604130488e12e1f042f4d4c5b04])
                (.leaf [
                  0x402eb40365aa47037bdac503f01fe1cf04131604c3045b4d4c2f04,
                  0xe301885802a1f202d0b9cb03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c63 :
    checkPm1HalfCert 244
      0x7190a1451e828125084930101011258205060299031851280e5408b491010 10
      t_Table2Half_c63 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_63`. -/
theorem Table2Half_244_chunk_63 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7190a1451e828125084930101011258205060299031851280e5408b491010 10 c = true :=
  ⟨t_Table2Half_c63, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c63⟩

private def t_Table2Half_c64 : NatCert :=
  (.leaf [
    0x96b49303d93e4c032e42390385a3112604a0b2688b040db5e82b04,
    0xe301c30165e502])

private theorem ok_Table2Half_c64 :
    checkPm1HalfCert 244
      0x12802000008003400090048082000000120000010044200484000022000 9
      t_Table2Half_c64 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_64`. -/
theorem Table2Half_244_chunk_64 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x12802000008003400090048082000000120000010044200484000022000 9 c = true :=
  ⟨t_Table2Half_c64, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c64⟩

private def t_Table2Half_c65 : NatCert :=
  (.leaf [
    0xbca79303583e026568f2039637b43c04d4c0da9004661bec0c04,
    0xe301c3a0028f1802])

private theorem ok_Table2Half_c65 :
    checkPm1HalfCert 244
      0x4100804100009101000810049800000000160010000005080000009001000 9
      t_Table2Half_c65 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_65`. -/
theorem Table2Half_244_chunk_65 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4100804100009101000810049800000000160010000005080000009001000 9 c = true :=
  ⟨t_Table2Half_c65, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c65⟩

private def t_Table2Half_c66 : NatCert :=
  (.leaf [
    0xae50293d4817e04a3261170043e392a3c04b5b2a01904908b857604,
    0xe8d902c337022d9f02])

private theorem ok_Table2Half_c66 :
    checkPm1HalfCert 244
      0x12002100008002400098009082240410000000000005280244002020400 9
      t_Table2Half_c66 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_66`. -/
theorem Table2Half_244_chunk_66 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x12002100008002400098009082240410000000000005280244002020400 9 c = true :=
  ⟨t_Table2Half_c66, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c66⟩

private def t_Table2Half_c67 : NatCert :=
  (.branch 25
    (.leaf [0xc0013e01655702e826e30368d98fda04])
    (.branch 46
      (.leaf [
        0xe3010401686502a3580218da02b28fd93e04])
      (.branch 178
        (.leaf [
          0x65011101ab4c3703e3da57039f182d3c04])
        (.branch 229
          (.leaf [
            0xab019f013e0157c002d911a3033c2d041804])
          (.branch 60
            (.leaf [
              0xa001e8e302585702c0b54c03d91126a304])
            (.leaf [
              0xab58022d0a029fc0e303b54c3e033704a0038fda185704a326d9e804,
              0x1101686502]))))))

private theorem ok_Table2Half_c67 :
    checkPm1HalfCert 244
      0x12806000001002408098000800000000120018010005080604003020410 9
      t_Table2Half_c67 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_67`. -/
theorem Table2Half_244_chunk_67 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x12806000001002408098000800000000120018010005080604003020410 9 c = true :=
  ⟨t_Table2Half_c67, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c67⟩

end ForbiddenDifferences
