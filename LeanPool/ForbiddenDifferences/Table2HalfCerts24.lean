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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 24)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c100 : NatCert :=
  (.branch 27
    (.branch 214
      (.leaf [0xc5019f9a029648027011820389546803])
      (.leaf [
        0xd4c5a4950485708268041f11c46404bc4889aa044c73969f04,
        0xf05402b5dc02a09aaf03]))
    (.branch 159
      (.branch 101
        (.leaf [0xda01b5018f012a01160111011001])
        (.leaf [
          0xda8f9503706e6803b564c4af042a481016040cce98890439c57a5c04,
          0x4201dcd602ec1102]))
      (.branch 101
        (.branch 22
          (.leaf [
            0x8f01e3bc02f05402b5c0027ea102b9dacba704])
          (.branch 180
            (.leaf [
              0xed01a7014c018fa102e3c0da0385111c031ff01003])
            (.branch 218
              (.leaf [
                0xf001a1014c0185110204a002ed10b5031f7e1c03])
              (.branch 16
                (.leaf [
                  0xe3018501a18f0204a0027e4c1c03cbbcb9a704])
                (.branch 28
                (.leaf [
                  0xe30196018fa102f0c01803c3a00403bca7b9cb04])
                (.branch 195
                (.leaf [
                  0xe3018501f0ed028f1802b9a7bc03a196021f1102])
                (.branch 167
                (.branch 240
                (.leaf [
                  0xe301a0018f0185014c0111010401])
                (.leaf [
                  0xed01a0018f018501e3c002964c021f1102180402])
                )
                (.branch 240
                (.leaf [
                  0x8f0185014c010401e3bc02a1a0b503cbb91103])
                (.branch 203
                (.leaf [
                  0xe3018f0185014c012a01ed04021f7e02b5a0a103])
                (.branch 161
                (.leaf [
                  0xe3018501ed0402b9bc024c540218c0021f1102])
                (.branch 31
                (.leaf [
                  0xed01e301a0018f018501b9bc02180402c04cb503])
                (.branch 76
                (.leaf [
                  0xed01e301b901a0018f012abc02851102180402])
                (.branch 4
                (.leaf [
                  0xe301b9018f017e015401b5c0022abc02851102])
                (.branch 181
                (.leaf [
                  0x96018f017e015401e3bc022a180211b902])
                (.leaf [
                  0xc001a0018f017e0154ed02bce30296b9022a1802851102])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )))))
        (.branch 152
          (.branch 42
            (.leaf [
              0xed01c0018501a4d4024c827003046473d604])
            (.leaf [
              0x855c640304b43cc3044c1cd603d4c5c048046e827073042d161f1004,
              0xf001eced02a4da02]))
          (.branch 72
            (.branch 110
              (.leaf [
                0xf2011101c34c02b6b4ec03dcd664b504])
              (.leaf [
                0x95d6a403b6546803c4b5af4c042d0c3c8f04118573640470a0c3b404,
                0x9a01f2ec02dc8202]))
            (.branch 92
              (.branch 150
                (.leaf [
                  0xc0019a017ec3026889f203d6c41ced04])
                (.branch 195
                (.leaf [
                  0x9501f0ed028968f2032da4b9031f1cd603])
                (.branch 45
                (.leaf [
                  0xed018901959a02826802c0f0f203d6c41c4c04])
                (.leaf [
                  0x824c021604b4031fc41cd604f2890c7e049a10f0ed0468da3cb904,
                  0xecc002a49502])
                )
                ))
              (.branch 203
                (.leaf [
                  0x3c8f024c1c7e038270856e0404dc647304a0afc4b5042a101f1604,
                  0xe38902a14202ed9af003])
                (.branch 196
                (.branch 60
                (.leaf [
                  0x9a018201e3c002dca4027e70025489f2d404])
                (.branch 180
                (.leaf [
                  0xf2a4023910c0038968dc0395e3dad404])
                (.branch 212
                (.leaf [
                  0xec019a01049602827068032a182d1004])
                (.leaf [
                  0x7e9502708268030c049603eccee3f20454422d1004182a89da04,
                  0x9a01dca402c03902])
                )
                )
                )
                (.branch 180
                (.branch 122
                (.leaf [
                  0xed01c001a70164014c1c026ea4950310f01fd604])
                (.branch 214
                (.leaf [
                  0x6e01f2a70211e30239c5c003da8f688904])
                (.branch 164
                (.leaf [
                  0xed016401896802c04c021c8511031f39f01004])
                (.branch 212
                (.leaf [
                  0xed01aaa70264f0024c1c026e688503101f1103])
                (.branch 218
                (.leaf [
                  0xed0164014c01a1f202856e023910f0031f111c03])
                (.leaf [
                  0xf2ed02aa9502c5e3c0036ea18f031c851103dca76889041ff0103904,
                  0x64014c01])
                )
                )
                )
                )
                )
                (.branch 218
                (.branch 112
                (.leaf [
                  0xa1019a01391c026404d603ce0cf24204])
                (.leaf [
                  0x391002f2edf07e046ece0c420482856473041f111c1604a0afb5d604,
                  0xa10104019a4c02])
                )
                (.branch 57
                (.branch 181
                (.leaf [
                  0x9501739a022da49603f268540311e3ce0c04])
                (.leaf [
                  0x544c0285641103a4a12d96040c89a7f2047082736804a095afd604,
                  0xe301ed9a02dcce02])
                )
                (.branch 12
                (.branch 181
                (.leaf [
                  0x7a015401161f029a736803a495c51804])
                (.branch 214
                (.leaf [
                  0xc0019a011601b654027ac5180370826803])
                (.branch 22
                (.leaf [
                  0xc001a4019a017aa102827368035495b6c504])
                (.branch 130
                (.leaf [
                  0x9a01c5c002afa102ed1c5403b618a49504])
                (.branch 154
                (.leaf [
                  0xdc01c0017001a17a02541c1f03b6a418c504])
                (.branch 84
                (.leaf [
                  0xdc01c001a07002a41802856473037aa1af03])
                (.branch 112
                (.leaf [
                  0xc001b6011c01dc6402a17a02a49518c504])
                (.branch 197
                (.leaf [
                  0xaf4c02ed100268a0021f1c0264857303])
                (.leaf [
                  0xed01c001a068024c1c0264857303b6a49518041fdc10037aa1af03])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 214
                (.branch 236
                (.leaf [
                  0x7e019a8f025442021816028270686e04])
                (.branch 104
                (.leaf [
                  0x96017e014201e31102c3c0c5032a182d1604])
                (.leaf [
                  0xa77e029a6e0216c302118270038f7af2890442b654c5043c2d2a1804,
                  0x9601e3c002])
                )
                )
                (.branch 110
                (.branch 126
                (.leaf [
                  0xdc01c0b502960402ece37ac50411161003])
                (.leaf [
                  0xe3d4f203961f10f0044c1cb503aa897a1104c3c0c5ec04041664dc04,
                  0xed01b6a702])
                )
                (.branch 16
                (.leaf [
                  0x7e4c1c03eccebcb904046402d4c5a1b6048ff2897a04a495aaa704,
                  0xe301afa002856802])
                (.branch 137
                (.leaf [
                  0x1ced028582700395b6a4c504c34c9aaf040464739604422d1f1604,
                  0xa1013c01f0c002])
                (.branch 149
                (.leaf [
                  0x857a6803cec3c003046473dc042aa1f2ec04b54c7082041c111f1604,
                  0x2d01f0ed02])
                (.branch 22
                (.branch 242
                (.leaf [
                  0xaa01c5b6029a73023cb90282b502])
                (.leaf [
                  0xece3c0037e73f0038fa4d40382687a033cb9bcce04c5a1b6a704,
                  0xb5019a0154aa02])
                )
                (.branch 161
                (.leaf [
                  0xed1c029a85680318040270c34c03541ff003cebcb93c041182647304,
                  0xdc01e3c002])
                (.branch 195
                (.branch 164
                (.leaf [
                  0xed01bc017a017368021ff0021c851103])
                (.branch 122
                (.leaf [
                  0xf073021ced02bcb6a7032d961f03])
                (.branch 185
                (.leaf [
                  0xe3d402857302188f021f1c02f2edf003])
                (.branch 242
                (.leaf [
                  0xdc01b6019601857302182daa031f1c1103])
                (.leaf [
                  0xe301962d02dcd4021c110285687303bca7aa0342f01f03188fb603,
                  0xed01])
                )
                )
                )
                )
                (.branch 242
                (.leaf [
                  0x1f1c02c5b61803b9aadc0304963c2d044caf70b5047382641104,
                  0xa001859a02])
                (.branch 170
                (.branch 104
                (.leaf [
                  0xec0164014c1c0204ed0242f01f03d4e3c5c004])
                (.leaf [
                  0xf0ed021f1c02ece3c003043c0285649a0342b6d4c5044c73827004,
                  0xa0018f01])
                )
                (.branch 182
                (.leaf [
                  0xdc7a02ed1c02e3c0ce03af9a4c03963c2d0404701ff0038582736404,
                  0xa001])
                (.branch 197
                (.leaf [
                  0xb901af11024cb51c0368a09a03963c2d04047e1ff064048573827004,
                  0xed01])
                (.branch 240
                (.leaf [
                  0xa701a00111e3023c04024c1cb5032d8fa40385827a6804bcceecb904,
                  0xd401])
                (.branch 17
                (.leaf [
                  0xed7e02bc2a028f9a025442d403c0b54c0368dca70304183c2d04,
                  0xa001a49602])
                (.branch 45
                (.leaf [
                  0xdc7a02ed1c02bca70264af02e3c0d4ce049a857368044c8270b504,
                  0xa001])
                (.branch 104
                (.leaf [
                  0xed014201af4cb50318a402ecbc2a031f7e1c03d4e3cec00404649603])
                (.branch 181
                (.leaf [
                  0x9a017e01a4e3022a1f02960473037a8f18035442d403ecb9ce3c04,
                  0xbc01])
                (.branch 206
                (.leaf [
                  0xa401a0017e0154ed027aaf02180402859a64032a1f1c034c73827004])
                (.branch 31
                (.leaf [
                  0xed01c001af018501a00402e3d4a403b9a7bcec04734c9a03188f7a03])
                (.branch 122
                (.leaf [
                  0xc001a401a001ed541c03649a02bc2aa7033c9604037e70734c04])
                (.branch 76
                (.leaf [
                  0xed01e301a0018f01dcb9028564022aa7bcec0442d4a40304183c03])
                (.branch 164
                (.leaf [
                  0xc0019a017e700204a002ecbc2a3c04541ced038285647304])
                (.leaf [
                  0x70afa0031c7eed03bc2aa7035442d403858273640496ecb93c04,
                  0xdc01e3c0029a8f02041802])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c100 :
    checkPm1HalfCert 244
      0x5300814504839127084938560822444094130101011041200240099431010 10
      t_Table2Half_c100 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_100`. -/
theorem Table2Half_244_chunk_100 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5300814504839127084938560822444094130101011041200240099431010 10 c = true :=
  ⟨t_Table2Half_c100, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c100⟩

private def t_Table2Half_c101 : NatCert :=
  (.branch 57
    (.branch 137
      (.leaf [
        0xf101ed01c701a12d025b464903af95a403])
      (.branch 167
        (.leaf [
          0xed01e301c7019d0146012d01492602a08e8b5b04])
        (.leaf [
          0xa12d0254494603260ccef204ed5bb5ca04e3a4da95048b8eafa004,
          0xc7019d01f1df02])))
    (.branch 218
      (.branch 222
        (.leaf [0xa1018e4902ce9826034637afa004])
        (.leaf [
          0x421f0231463703f2ce0c2604ed5bca0d04a0b5a198041c078e1604,
          0xc7016c4902af9d8b03]))
      (.branch 152
        (.branch 22
          (.leaf [
            0xec01df01c7018bc0025d3c3103a4d4c503])
          (.leaf [
            0x3749465b043cec2ac3048eeddf0704b1d448c0040d1c1f3104,
            0xde8b025d2d02c7c5a403]))
        (.branch 72
          (.branch 143
            (.leaf [
              0xec01df01b5018b01540137afa0c3045b0dcade04])
            (.branch 222
              (.leaf [
                0xb6012601f18e02c337a0032d3c1b03afa49503])
              (.leaf [
                0x2da402c3375403845b0d03dfcab695043cec0c1b048baf8ea004,
                0xf2f102c7b5029d2602])))
          (.branch 12
            (.branch 142
              (.leaf [
                0xcac702a4a102544637310418b695c504])
              (.branch 160
                (.leaf [
                  0x7a01edca02c049021f541c03b6a418c504])
                (.branch 202
                (.leaf [
                  0xc001a401541f02af9d027a18024937461604])
                (.leaf [
                  0xc0b50254311f037aa1af038b5bed1c0418b695c5044946371604,
                  0x9d01f1df02c7a402])
                )))
            (.branch 27
              (.branch 223
                (.leaf [
                  0xb501a401b19d021fc7028b5b025d49545704])
                (.leaf [
                  0xd4c5a403311fb103495b8e03bc95c7ca043746afa004895d575404,
                  0xf101b5aa029d8bde03]))
              (.branch 197
                (.leaf [
                  0x9d8baf8e04de0d1f3104b9aa57890437a0465b04ed1c071604,
                  0xf201b5014926023c2d5d03])
                (.branch 93
                (.branch 22
                (.leaf [
                  0x8b01c7b502f2ec2603df4dca03b9aaa4cb04])
                (.branch 142
                (.leaf [
                  0x423702ec26f203cac70dde04b9aaa4cb04])
                (.leaf [
                  0x4ddf02b1421f03c7aaa4b904ec26cbf204c337a0af04b5ca0dde04,
                  0xf101ed019d8b02])
                )
                )
                (.branch 137
                (.branch 22
                (.leaf [
                  0xc701c001a1014d013c3102cbb6a49504])
                (.branch 66
                (.leaf [
                  0xc7013101f14902cbc3c003ed5b1c0307af4603])
                (.branch 13
                (.leaf [
                  0xb101a1014d0149013c2d02cb95a4b6044637c3af04])
                (.branch 31
                (.leaf [
                  0xed01a1014d01c3c002495b02cb95a4b6040737af03])
                (.branch 55
                (.leaf [
                  0xc7014d01c0b102a12d02ed1cde03cbb695a404])
                (.branch 175
                (.leaf [
                  0xf101c701b6013c3102c049022dcb02ed5b1cde04])
                (.branch 91
                (.leaf [
                  0xf101c701c0010701a12d02c3313c03cbb695a404])
                (.leaf [
                  0xc7014d01c0b102a12d02464902ed1c07de043cc33103b695a4cb04,
                  0xf101])
                )
                )
                )
                )
                )
                )
                )
                (.branch 222
                (.branch 203
                (.leaf [
                  0x4d01a18f023c2a0249f18e034637afa004])
                (.branch 175
                (.leaf [
                  0xb601f149022d2a023cbcb90326d4ce8f04])
                (.leaf [
                  0xa04637c3042daaa10349f18e033cceb9034da7bc2a04a495d48f04,
                  0x7a012601b6b102])
                )
                )
                (.branch 203
                (.branch 22
                (.leaf [
                  0xe3018b014d01c7b5023c3102a18f8403])
                (.branch 142
                (.leaf [
                  0xe301c7014601a142023c3137032a840d03])
                (.branch 160
                (.leaf [
                  0xed01e3014901423c028f84022a1f1c0d04])
                (.branch 13
                (.leaf [
                  0xe301a1014d0149019d8b023c8f023746af03])
                (.leaf [
                  0xf1e3024d4202af9d8b03a1848f032a3c1f035b49463704ed1cb50704,
                  0xc7013101])
                )
                )
                )
                )
                (.branch 22
                (.branch 167
                (.leaf [
                  0xc701e37a028bc0023c310226d48f03])
                (.leaf [
                  0xc0b5028b31ca037aa1aa0326ece3f2043cb9cebc048fd4b69504,
                  0xc7a402845402df4d02])
                )
                (.branch 149
                (.branch 142
                (.leaf [
                  0x463702f2ce5703840d31032deca12a04])
                (.leaf [
                  0xceb157c0042d2a1f0384ed5b03374631c304a17aecf204b5071c0d04,
                  0x8b014d01f14902])
                )
                (.branch 242
                (.branch 160
                (.leaf [
                  0xca01aa018401490118b6023c2db9031f1c0d03])
                (.leaf [
                  0x495b02dfcab6033c2db903af9d8b8e04c3374631040d1c07b504,
                  0x8401c71f0218aa02])
                )
                (.branch 182
                (.branch 142
                (.leaf [
                  0x4601c70d02e3ce26032daa023c373103])
                (.branch 160
                (.leaf [
                  0xed01aa7a02c049023c2d021f1c0d0326e3ce03])
                (.leaf [
                  0xc08b025b49029daf7a033c2d1f0326e3ce0331c346370407ed1c0d04,
                  0xf101c7aa02])
                )
                )
                (.branch 142
                (.leaf [
                  0xec3c6c03d426e30354463731042a180d0342a42da104a7bcb9ce04,
                  0x8401cac70257aa02])
                (.branch 13
                (.branch 175
                (.leaf [
                  0xe301b9014901542d028fd426033cbcecce04])
                (.branch 206
                (.leaf [
                  0x8b014d015449027a9d02a4a12d033746a003])
                (.leaf [
                  0x26e302a08b9d034da7bc0349543746047aa18fd4042d3cb9ec04,
                  0xc3b102aaa402])
                )
                )
                (.branch 206
                (.branch 160
                (.leaf [
                  0x7a01edca02495402a42d18032a1f1c03])
                (.branch 70
                (.leaf [
                  0xc7014d01a1a4029d7a02ed1cca032d2a1803])
                (.branch 28
                (.leaf [
                  0xc701a101df4d02493702182da4039d7aaf03])
                (.branch 175
                (.leaf [
                  0xc70149011801315402ed5bca032a2d1f03])
                (.branch 202
                (.leaf [
                  0xa4011f0107019d7a02544937032a182d03])
                (.branch 42
                (.leaf [
                  0xdf01b50149019d7a02a4c7028bed5b0354313703])
                (.leaf [
                  0xa1014901df4d02c71f029d7a0207b502a42d18038bed5b0354313703])
                )
                )
                )
                )
                )
                )
                (.branch 161
                (.branch 49
                (.leaf [
                  0x9d014d01f1e302ed0702495b0218c002c7b9bc03])
                (.branch 55
                (.leaf [
                  0xe3019d011f014d2602ed8b1c03c7b9bc0318c0b103])
                (.branch 177
                (.leaf [
                  0xf101c7018b014d013c0149260254ed1c0346df0703])
                (.branch 70
                (.leaf [
                  0xc701f1e302ed1c029dc0024d1826033cb9bc03])
                (.branch 188
                (.leaf [
                  0xc3019d0107014926021f540218c0028b5bed1c04])
                (.branch 28
                (.leaf [
                  0xe301c701c3019d01dff1023cb90249c0024d182603])
                (.branch 38
                (.leaf [
                  0xf1015401c7b902c08bc303df07ed033c1f02])
                (.branch 192
                (.leaf [
                  0xf10154015b4d02c7b902ed07df033c1f02])
                (.branch 60
                (.leaf [
                  0xe301c7019d015401df4d0249f102ed8b5b03])
                (.leaf [
                  0xe301c7b902c354024d18029d8b02495b021ff102df07ed03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 177
                (.branch 167
                (.leaf [
                  0xc7017a01492602ed8b1c033c2d8f03a046370704])
                (.leaf [
                  0xdf4d02492602ec7af103a4c7aa038b1cedca043c2d8f03a046370704,
                  0xb501845402])
                )
                (.branch 84
                (.leaf [
                  0xc08b9d03a46ce3035b4dca03187a8f032a3cecbc04b507afa004,
                  0x2601f1df02c7b902])
                (.branch 60
                (.leaf [
                  0xc7aaa4032649024ddfa7037a57e3d404b546a0af04ca1c8b5b04,
                  0xf101c09d02ed8402])
                (.branch 160
                (.branch 87
                (.leaf [
                  0xa42d02edca1c0326ec0284bca72a04])
                (.leaf [
                  0x1f4202edca1c03268fd403bcb9a784042d18aa2a047a6ce3ec04,
                  0xa401c04902])
                )
                (.branch 122
                (.leaf [
                  0xdf4d024926022d1f0207b502bca7842a04c337314604ed1cca5b04,
                  0xc7a402c08b02])
                (.branch 167
                (.leaf [
                  0x7016c4902422d1f038b5bed1c0426188f03c331463704e3d4c05704,
                  0xc7019d01])
                (.branch 223
                (.leaf [
                  0x84b9022a1c02e36cec035b4926031f4257038bc3c003188fa42d04,
                  0x9d01c7b502])
                (.branch 42
                (.branch 55
                (.leaf [
                  0xb5019d01edca8b03b9a4c703e357c00326d48f03])
                (.branch 87
                (.leaf [
                  0xf101c701afa402269d02ed5bcab50431468b03])
                (.leaf [
                  0xc701af9d02c0490242b90226e3d403ed5bcab5046c8fa40331468b03,
                  0xf101])
                )
                )
                (.branch 87
                (.leaf [
                  0x9d8b022da402840702312602f1ecbc0337c346af04ed1cca5b04,
                  0x4d01c7b502])
                (.branch 91
                (.leaf [
                  0x6c01d442029dc002c7aab903311f0207af02f1bce3ec048f182da404,
                  0xc301])
                (.branch 164
                (.leaf [
                  0x4d011f019dc002840702f1ecbc034926028bed1cca0437c3463104,
                  0xb501])
                (.branch 181
                (.leaf [
                  0x49019d8b02d44d026ce3023731022d1f4203b9ecbcf104188f2603,
                  0x8401])
                (.branch 236
                (.leaf [
                  0xaa019d01840149011fc702d44d4203188f02463707af04ca8b1c3104])
                (.branch 49
                (.leaf [
                  0xf101ed019d014d42026c490207af02c0e3d403c7aab9bc04182d8f03])
                (.branch 143
                (.leaf [
                  0xe301c3014d011f420249c002b9aabc03edca1c8b0407af374604])
                (.leaf [
                  0xedca1c03e3d4f103184d26039d8bc003c7aab9bc0407af463704,
                  0xc384026c4902421f2d03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c101 :
    checkPm1HalfCert 244
      0x63008c4104ca9126284932120ca1004001000289023441282244099403080 10
      t_Table2Half_c101 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_101`. -/
theorem Table2Half_244_chunk_101 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x63008c4104ca9126284932120ca1004001000289023441282244099403080 10 c = true :=
  ⟨t_Table2Half_c101, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c101⟩

private def t_Table2Half_c102 : NatCert :=
  (.branch 87
    (.branch 223
      (.leaf [0xec01a401c41c023b9d26033c2d2a1b04])
      (.branch 196
        (.leaf [
          0xea01a40146012a019a953b031bec3c2d04])
        (.leaf [
          0xea3c0226d602cac5a7bc04071ced76042d2a1bec049aaf953b04,
          0xa40146019d8e02])))
    (.branch 27
      (.branch 223
        (.leaf [0xc4015401a43b02485d4903b19df003])
        (.branch 59
          (.leaf [
            0xb101ea7602cac4bc035d48250354def003])
          (.leaf [
            0x769a02d4895d5404cac4c5bc048eaff09d044948462504aad6a49504,
            0xea01de01b101])))
      (.branch 72
        (.leaf [
          0xb6cac4039adf0d7604a4af3b9504f2ec0cde049d26988f04,
          0xd6018e01755402eac93c2d04])
        (.branch 12
          (.branch 223
            (.leaf [
              0xc4a102c09d02544902a4183b03391c1603])
            (.branch 59
              (.leaf [
                0xea01da540225c002cac4a1b60476161ced04])
              (.branch 22
                (.leaf [
                  0xea01c001ca9a025c5402d6a4a103da95b6c504])
                (.branch 197
                (.leaf [
                  0xea01af460249d6029d9a7603ed1c8e2504])
                (.leaf [
                  0x5c3902cac4a103544649031cd6ed7604a49518b604af9d8e2504,
                  0xea019a01dac002])
                ))))
          (.branch 57
            (.branch 167
              (.leaf [
                0xe301d60146012d019d8e029a492603edea76c904])
              (.branch 201
                (.leaf [
                  0xda019a01a1a4028edf027554890326d69503])
                (.branch 214
                (.leaf [
                  0xe301ca018e0146012dda029d9a02f275548904])
                (.leaf [
                  0x9d8ec40354464903a1a42d037576ed03af959adf0426cef28904,
                  0xea01ca01e3da02])
                )))
            (.branch 149
              (.branch 22
                (.leaf [
                  0xea01a15c02c0f00289ceecf204])
                (.branch 201
                (.leaf [
                  0xd01a15c02b18e25040489752a03])
                (.branch 237
                (.leaf [
                  0x89015c01494602c0b1ce032da12a03])
                (.branch 42
                (.leaf [
                  0xce014601dec4028e49c003ea047603])
                (.branch 192
                (.leaf [
                  0x89014601a15c02ea042d03c41c0703])
                (.leaf [
                  0xce5c02494602a12d02b1f002c41c0d760489f2ec7504078e250404,
                  0xea01de01])
                )
                )
                )
                ))
              (.branch 242
                (.branch 223
                (.leaf [
                  0xb9019d0149015d183c2d041cc41603])
                (.leaf [
                  0xafd6aa035d464903769d5c033c2dda1804070d1cc4048e16250404,
                  0xb9019a01cac5b603])
                )
                (.branch 93
                (.branch 196
                (.leaf [
                  0xdf01b101a442023b9a02ec75cb03])
                (.branch 154
                (.leaf [
                  0xd601c9018e01c5ec0275421603a4aab9cb04])
                (.branch 203
                (.leaf [
                  0xf00176ed023baf9d8e0442de0d1604])
                (.leaf [
                  0xcac502760ddf03b9987542043ba4aad60416c9edde04b18e9daf04,
                  0xf001ec2602])
                )
                )
                )
                (.branch 117
                (.leaf [
                  0xca9a0d03252602f0c907c4043b3c2d18045cc5bcdf04b19d8eaf04,
                  0x4601ead602e3daa403])
                (.branch 196
                (.branch 45
                (.leaf [
                  0xc00189015c019a490246df02b1e3ced404])
                (.leaf [
                  0xa46ce30354425c037e254649042aecda8904ea04183c04d4cbc0b104,
                  0xdf01ce013b9a02])
                )
                (.branch 203
                (.leaf [
                  0xf0de42038f8e890304ea3c03760ded7e043baf9d9a041c25160704,
                  0xe301494602a12a02])
                (.branch 223
                (.branch 45
                (.leaf [
                  0x49011c01e3ce982604f09db1c004])
                (.leaf [
                  0xa48fa103493b260342b93c03f09dc0c90416b12a180498e3ce6c04,
                  0xec017e01541c02])
                )
                (.branch 24
                (.leaf [
                  0xaf9d9a035446490342d4a103a7bcb9ce04ed1c8e250476077ec904,
                  0xd601ca01ece36c03])
                (.branch 201
                (.leaf [
                  0x9a3b026ca1a4038e2504b104265c8f03b9aa9889042aa7c5b604,
                  0xd01da5402d6bc02])
                (.branch 177
                (.leaf [
                  0xde0d07035c8fa103493b2603ecea3c2d04761cedd60489a7aa5404,
                  0xa4014601ca9802])
                (.branch 137
                (.leaf [
                  0xdc002f0af9a033c2dea04041cdeedd604b6a4a142047607251604,
                  0xc55c02494602])
                (.branch 37
                (.leaf [
                  0x5c54020d9ade03d6a43bd40498ce6ce304bcb9a7aa048fa1b6c504,
                  0xf001da01ecea02])
                (.branch 92
                (.leaf [
                  0xdac0026ca402ca9a98037e07f00304164903b9ec3c2d041c0dedde04,
                  0x4601ead602])
                (.branch 152
                (.branch 7
                (.leaf [
                  0xead602c04902da2dec03c5d4a43b04])
                (.leaf [
                  0xecde02761cd603da3c2d2a04498ec003c5d4a43b040ded041604,
                  0x4601f0ea02])
                )
                (.branch 197
                (.leaf [
                  0x9a2649033cb92d038ef09daf041cde7e03ea7604d6040ded160704,
                  0xaa014601])
                (.branch 214
                (.leaf [
                  0xca9a027e46028f8e9d03ece36c0354a7b60307160d032ada3c2d04,
                  0xc0014201])
                (.branch 45
                (.leaf [
                  0x8e01764602264902bcb6a7ca040ded1c0704d4cee3c004aff09d9a04,
                  0xde01])
                (.branch 222
                (.leaf [
                  0x2a0146af02ea760403dad4b68f0426493b03ceb9bc3c04aaa7a1a404,
                  0x8e01])
                (.branch 182
                (.leaf [
                  0x46011ced023c04ea03e3c0ce039a2649038e9daf3b040d76160704,
                  0xf001aa01])
                (.branch 13
                (.leaf [
                  0xb901a101494654038f26d4033cbcecce04aaa7a4da049d8eaf3b04,
                  0xf001e301])
                (.branch 236
                (.leaf [
                  0xaaa402ca1c028f9a0249467e03d44254038e9daf3b040476071604,
                  0xf001])
                (.branch 22
                (.leaf [
                  0xc001ca9a02a4da027ea10254f002ce3c8f03bcb9aaa7043b26e3d404,
                  0xea01])
                (.branch 59
                (.leaf [
                  0xc0018f01ca04022ada025442f0037e6ca1031c7607ed04ceb9bca704,
                  0xea01])
                (.branch 126
                (.branch 60
                (.leaf [
                  0xc001a4015401ca9a0226e302af8e9d03])
                (.branch 218
                (.leaf [
                  0xea01ca01af01ce4202269a02048e9d03])
                (.branch 157
                (.leaf [
                  0xea01ca0154012a01e3cebc03a4b94203])
                (.branch 206
                (.leaf [
                  0xea01ca01a40154012a01af9a028e0402])
                (.leaf [
                  0xea01ca01af015401e3c0022abc028f269a03048e02b942a403])
                )
                )
                )
                )
                (.branch 206
                (.leaf [
                  0xea01da01ca9a02a4a1021c2a02494654038ef09daf04760704ed04])
                (.branch 218
                (.leaf [
                  0xea01ca016c0146018e1c0242a102264902f0af9d9a04760704ed04])
                (.branch 240
                (.leaf [
                  0xca01494602761c02e3d426033c0402b9aaa7bc046c8fa1a404])
                (.branch 161
                (.leaf [
                  0xea01e30146011c5402c09d8e03bcb93c039a2649030704ed7604])
                (.branch 4
                (.leaf [
                  0xc0019a014601b942026ce3022abc021c54028f26d403afaaa7a404])
                (.branch 164
                (.leaf [
                  0xea01ca01544602c09d8e03bc2a3c039a2649031c07ed7604])
                (.branch 7
                (.leaf [
                  0xea01ca01e3c0026c4902b9aaa7bc04d44254039d9a8f2604])
                (.branch 84
                (.leaf [
                  0xea01ca01b901af8e02e36c0276c0022abc3c038f269a9d04])
                (.leaf [
                  0xaf46026ce302c08e4903b9423c031ced76032aaaa7bc048f269d9a04,
                  0xea01d401ca01])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c102 :
    checkPm1HalfCert 244
      0x53408c4504e31124284922520c20040601000309003441a00246019403090 10
      t_Table2Half_c102 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_102`. -/
theorem Table2Half_244_chunk_102 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x53408c4504e31124284922520c20040601000309003441a00246019403090 10 c = true :=
  ⟨t_Table2Half_c102, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c102⟩

end ForbiddenDifferences
