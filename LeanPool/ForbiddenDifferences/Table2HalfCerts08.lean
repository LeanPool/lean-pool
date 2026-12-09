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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 8)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c44 : NatCert :=
  (.branch 223
    (.branch 27
      (.leaf [0xd301b201ab01a401a30179015d014901])
      (.branch 122
        (.leaf [
          0xce01a4015001d5490210ab84032a0c2d03])
        (.branch 123
          (.leaf [
            0xe301b901b2011001a1a3d3036539475004])
          (.branch 143
            (.leaf [
              0xe301b901650149d5021079ab032aec4703])
            (.leaf [
              0xab79100365f2a403b2a349d3042a845d39046ce3ce9804502d0cec04,
              0xb901d51802a14702])))))
    (.branch 143
      (.branch 85
        (.leaf [
          0xcb016501e3de024913022aaa02b9a7bcec04])
        (.branch 190
          (.leaf [
            0xcb012a0185761303e3deec03496758ab04])
          (.leaf [
            0x3158766704e110dccd04a72a474d04abdee3ec044925132204,
            0x8501796502d50402cbbcb9aa04])))
      (.branch 238
        (.branch 27
          (.leaf [
            0xded3029a79029189b2035d25ab5804])
          (.leaf [
            0x2504b2d504ce89f26c044d47a7d304102a1839040c847b5d04,
            0xe1de02a12d029a9165037958ab03]))
        (.branch 107
          (.branch 213
            (.leaf [
              0xa401e1ab0250670298a7950310319a03])
            (.branch 34
              (.leaf [
                0xd301b8019801abde02501bec03a7a495b204])
              (.branch 169
                (.leaf [
                  0xd3019801910167550284132503ec2d1b7b04])
                (.branch 123
                (.leaf [
                  0xd301bb0155e10291d0b250041310b89a04])
                (.branch 178
                (.leaf [
                  0x8401ece1ab039a5531032d1b131004])
                (.leaf [
                  0x9895a7032555040367ab588404ec2d1b50044913bbd0041031b89a04,
                  0xa4019101e1ded303])
                )
                ))))
          (.branch 122
            (.branch 132
              (.leaf [
                0xe801e10149016e2da40355504d03a9959ab804])
              (.branch 169
                (.leaf [
                  0xce01675502b6bc022d1325034d6e0c2a04])
                (.branch 34
                (.leaf [
                  0xde01b801cebc0276ab02a7a495b604504d0c6e04])
                (.branch 184
                (.leaf [
                  0xde015001cebc0276ab022d042503a74d2a0c04])
                (.leaf [
                  0xb6a7a495042dd52504041310319a04bc4d0c2a046758765504,
                  0x4901e8ce02506e02e1deab03])
                )
                )))
            (.branch 167
              (.branch 85
                (.leaf [
                  0xde0191014901d4e3026e653903132d1803])
                (.branch 213
                (.leaf [
                  0xab016e0185670231e110037965509a04])
                (.branch 154
                (.leaf [
                  0xe101d40158016ce3022d18040325ab3903])
                (.branch 171
                (.leaf [
                  0x85016501cd31b80318506e032d04221304])
                (.leaf [
                  0x948576031839100367586cde042d656e500491a331b8040425132204,
                  0xe3d402794902cde102])
                )
                )
                ))
              (.branch 213
                (.branch 101
                (.leaf [
                  0xab01a1013101854d02cbbcb903e1102a03])
                (.branch 110
                (.leaf [
                  0x673102cbc5b6e804dc89aa9804e110ab03])
                (.branch 232
                (.leaf [
                  0xe10198dc0267ab02a1472a030c50b9aa04])
                (.branch 152
                (.leaf [
                  0xab01a401850131015cc5022ae1100350796703])
                (.branch 170
                (.leaf [
                  0xf17902c5b64d03e131100385689a6704])
                (.branch 185
                (.leaf [
                  0xe1018501c5a12a039a31100379674d5c04])
                (.branch 92
                (.leaf [
                  0xf101e1ab02a49502896802500c0231109a03])
                (.branch 197
                (.leaf [
                  0x8501890c02e13110034768027950679a04])
                (.leaf [
                  0xf1dc02bc0c89ce0485689a67042ae11003a495cbb6044d79504704,
                  0xab01a1013101])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 92
                (.branch 123
                (.leaf [
                  0xf101130168b902e15510b80450a3a99a04])
                (.branch 169
                (.leaf [
                  0xf201840155012d132503dab9ecf1046c98890c04])
                (.branch 108
                (.leaf [
                  0xe1016801f1a3028425040350dab9039ab8311004])
                (.branch 132
                (.leaf [
                  0xf101a49502e1550268f202502dec0349b89aa304])
                (.branch 85
                (.leaf [
                  0x95016801ecde0249130298890cf204a42ddab904])
                (.branch 185
                (.leaf [
                  0xf201a301e1040258de02109a31034925132204])
                (.leaf [
                  0x50da02b8a495032522042d0489f20cec04ab4958a3041310319a04,
                  0xf101e1de02689802])
                )
                )
                )
                )
                )
                )
                (.branch 101
                (.branch 132
                (.leaf [
                  0xe101cb18026c5502b2a39449044dcdd0d304])
                (.branch 37
                (.leaf [
                  0xe301d001a301a16c02184d0231e1de03cbb9dabc04])
                (.branch 208
                (.leaf [
                  0xe301a16c029431a303da2a187b04e11055ab04])
                (.branch 85
                (.leaf [
                  0xa101e3de02cbb90213180249b2d3037b2adabc04])
                (.branch 123
                (.leaf [
                  0xa101e3e102cbb902b294021310cd034d85a3d304])
                (.branch 211
                (.leaf [
                  0xda01041802ab6ce303317658032a10221304])
                (.leaf [
                  0xa1a30276859403e1cd10310418da2a4d046ce3deab045849221304,
                  0xb20402cbbcb903])
                )
                )
                )
                )
                )
                )
                (.branch 123
                (.branch 184
                (.leaf [
                  0x6801f1e30239cb02504dd3d004])
                (.branch 205
                (.leaf [
                  0xe3013901a385e803b291946804])
                (.branch 80
                (.leaf [
                  0xe101cb01131002f1e3e803b668bbbe04])
                (.branch 190
                (.leaf [
                  0x9401e8e30239cb021385026e91b2a304])
                (.leaf [
                  0xe1dc551004f1b291d004b9396e470494a968bb044de8a3d304,
                  0xe301cbb602aaa1029a851303])
                )
                )
                )
                )
                (.branch 169
                (.branch 188
                (.leaf [
                  0xd401910125016c675503181b2d1304])
                (.branch 27
                (.leaf [
                  0x67019189025d255503d4c5d3f104])
                (.branch 108
                (.leaf [
                  0xd4019101b9840225d3f1034d182ada04])
                (.branch 42
                (.leaf [
                  0xe3019101675502d3cbd403b998cef104])
                (.branch 206
                (.leaf [
                  0xda0191016755022d13250339b6184d04])
                (.branch 77
                (.leaf [
                  0xf101cb0184e30289ecb9035d25132d04])
                (.leaf [
                  0xd3d402552502185d132d04b9cbb639049884890c04dac5e3f104,
                  0x6701f2ec02916e02])
                )
                )
                )
                )
                )
                )
                (.branch 182
                (.branch 85
                (.leaf [
                  0xaa014901f2de022d1302916eb203e389ce0c04])
                (.branch 34
                (.leaf [
                  0xf101aa01def202767902b2a3506e04e389ce0c04])
                (.branch 80
                (.leaf [
                  0xf101de01760110e1310389cef2e3044904251304])
                (.leaf [
                  0x10e1dc03677679032d13250404e389ce0c04b25849f1049194319a04,
                  0xaa01f2de02a36e8503])
                )
                )
                )
                (.branch 80
                (.branch 132
                (.leaf [
                  0xf2f102e1b8026c490268bebb03e8d4cba404])
                (.branch 232
                (.leaf [
                  0xf201be01bb98022a2502e1abde03135d496c04])
                (.branch 187
                (.leaf [
                  0xe101f2d402c56ccb0325102a035dcee3ab04])
                (.leaf [
                  0x2abcc5037604251304496cab036898cbf204312210be04e3ce895d04,
                  0xe1de02f1d402b8a402])
                )
                )
                )
                (.branch 110
                (.leaf [
                  0xe155103104aabedcd3046758deab045de3da89041325042204,
                  0xf2ec02bb944903849802e8d4c5cb04])
                (.branch 132
                (.branch 164
                (.leaf [
                  0xf101e1ec024d55029449d30391689a4704])
                (.branch 71
                (.leaf [
                  0xd00194011801e1dc02f26ccb03e8a3b2f104])
                (.branch 184
                (.leaf [
                  0x6801f1d4022d1802d0d34d03ec6cf2cb04])
                (.branch 211
                (.leaf [
                  0xf201bb01550195180291689a032dec6c03])
                (.branch 241
                (.leaf [
                  0xe1014d016c2d029a946803aa18cb9504])
                (.branch 149
                (.leaf [
                  0xf201e101d0bb49032dec02554d029168dc03])
                (.leaf [
                  0xf26cec03dcd40291b2680355cdbe4d04aa182dcb0449a3949a04,
                  0xe801e101d0bb02])
                )
                )
                )
                )
                )
                )
                (.branch 137
                (.branch 85
                (.leaf [
                  0xa101de390249d0022d1b130395c5a4cb04])
                (.branch 103
                (.leaf [
                  0xe1012501a4a102954702cbc5390313102d1b04])
                (.branch 19
                (.leaf [
                  0xf101a101e1deab03cb95a4037947024d39c503])
                (.branch 57
                (.leaf [
                  0xf10195018501a12da4037658d00379499ab804])
                (.leaf [
                  0x4d7902cba495c50404257603a1472d1b0431109ab804224958d004,
                  0xf1018501e1abde03])
                )
                )
                )
                )
                (.branch 184
                (.branch 57
                (.leaf [
                  0xda2d02766802f2e30c03d3d0f1ce04])
                (.leaf [
                  0x22042503ec2dcb03764dd0032a18da5d04f1cebcc5046c1bf20c04,
                  0xded302986802d4abe303])
                )
                (.branch 241
                (.leaf [
                  0x47602cba495aa0413221031046885949a040c5d6c2d042a1b183904,
                  0xa101e1deab034d4702])
                (.branch 77
                (.branch 108
                (.leaf [
                  0xb901b2aa02e13110032504dc039a9468bb04])
                (.branch 187
                (.leaf [
                  0x9501ece102251002aacb2d035de3ceab04])
                (.leaf [
                  0x495d02ece3dee104b295a40331229a9404aab9ceab040425132d04,
                  0xa101dc1002cb6802])
                )
                )
                (.branch 34
                (.branch 203
                (.leaf [
                  0x7601deb202a1a3027947025de3ab03])
                (.branch 152
                (.leaf [
                  0xec01a401d3de027679025dda02d4c5ab03])
                (.branch 206
                (.leaf [
                  0xde01a3a10279760268b202da1895a404])
                (.branch 149
                (.leaf [
                  0xde016801a1d302ab7976031b0cf2ec04])
                (.branch 227
                (.leaf [
                  0xb90179011801b2a302766802a1cdaad304])
                (.branch 161
                (.leaf [
                  0xda01b201ab790218de027668020cbcb903])
                (.branch 185
                (.leaf [
                  0xf2de02797602c5d402a3b2025d1802])
                (.branch 170
                (.leaf [
                  0xde01a301d4c502797602685d021becf203])
                (.branch 197
                (.leaf [
                  0xde015d01797602a3b2021bf20c03476802])
                (.branch 211
                (.leaf [
                  0xa401ab7602685d02ec0cf2031b18da03])
                (.leaf [
                  0xde01d401cd01bc01684702b2a3a4037976ab031bec0cf204185dda03])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 71
                (.branch 222
                (.leaf [
                  0xa30176011001dabc025d04251304cbc5a4e804])
                (.branch 4
                (.leaf [
                  0xf20185015801dabc0210ab023194a303c5cba46c04])
                (.branch 88
                (.leaf [
                  0xe8011801948502f20cbc03e1dc1003dac5a4cb04])
                (.branch 164
                (.leaf [
                  0x940167ab02bc0c5d03e11031038576132504])
                (.leaf [
                  0xf26c0c0385d06703e1103103185d1303dac5bccb04947625ab04,
                  0xdc01e8b2a303])
                )
                )
                )
                )
                (.branch 171
                (.leaf [
                  0xe8b26803d085d3032d1b1304049acdbebb0418da95a4040cbccb9804,
                  0xdc013101f2a12a03])
                (.branch 203
                (.leaf [
                  0xb291a30379675803e1bedc04048594debb04495d132504769a315504,
                  0xe301a101102a02])
                (.branch 93
                (.branch 154
                (.leaf [
                  0xf201c501b2d302e11bec03dcb9aaa404])
                (.branch 211
                (.leaf [
                  0xec0191011001bba40267760298f21b03])
                (.leaf [
                  0xf21b980379677603e1ecde039491a3b20410becddc04b9a4bbd004,
                  0xc501aa0185e802])
                )
                )
                (.branch 152
                (.branch 37
                (.leaf [
                  0xe10191017901daec0267de3103d4c5a4e804])
                (.branch 49
                (.leaf [
                  0x8501d4a402042d027949d303ec2adac504])
                (.leaf [
                  0xbea402584979039485de032d132a1004d4c5e8d3047667550404,
                  0xe1019101daec02])
                )
                )
                (.branch 211
                (.leaf [
                  0x103902a495da036755040313769a31040cf2e36c04182d2a1b04,
                  0xec01bb5802916802])
                (.branch 154
                (.leaf [
                  0xb258022504dc03f2e3bcce0418c52a39042daadaa4046c0cec1b04,
                  0xe101b901d4a102])
                (.branch 164
                (.leaf [
                  0x94916803e13910036785de032a1b0cec0458765531044913250404,
                  0x7901cebc02])
                (.branch 4
                (.branch 149
                (.leaf [
                  0xce01856802791002de583103a12aecf204])
                (.leaf [
                  0xcdb902791002948568032aaaa103a3583103cee36cf204dac5bcec04,
                  0xde01d401])
                )
                (.branch 108
                (.leaf [
                  0xe13102d0bcb9bb0418daaa2a04a39194b204857668e80410dccdbe04,
                  0xd40179012501])
                (.branch 187
                (.leaf [
                  0xf2cee3033918aa03796755032d251003d4c595e8040cec1b2a04,
                  0xe101da01a39102])
                (.branch 42
                (.leaf [
                  0xde850279760295e3d4e80468beb9dc045531a39404b25867d004,
                  0x91014901cecd02])
                (.branch 220
                (.leaf [
                  0xd08567032d1802e895bc0349b294a304e30cec1b043176581304,
                  0x3901f2a102])
                (.branch 49
                (.leaf [
                  0xd0b902182d02856802b2492503a1d4c503ce0cec1b04aabc95da04,
                  0x7901f2e302])
                (.branch 208
                (.leaf [
                  0xe1390268e802f2a1d403a3945503aa18da95042d2510030ce3ec1b04,
                  0x7901])
                (.branch 27
                (.leaf [
                  0x9101cdc5027967028568e803beaabc9504587625550449a394b204,
                  0xde01d401])
                (.branch 149
                (.leaf [
                  0x9101a12d02856802e13910037976675504cef20cec044958132504,
                  0xde01])
                (.branch 37
                (.branch 227
                (.leaf [
                  0xb901a101790191a30218aa02676802])
                (.branch 236
                (.leaf [
                  0xd401a39102796702aa180268e802])
                (.leaf [
                  0xf201e801e10191a30267790218de02c5d4a103b9da6803aa0ccebc04])
                )
                )
                (.branch 232
                (.leaf [
                  0xa1019101e13902499402675855032d181303cdbeb9aa04f20cecde04])
                (.branch 236
                (.leaf [
                  0xd40191017901856802cdaabe031813100349b2a394045867765504])
                (.branch 170
                (.leaf [
                  0xf201a39102e1de02794902131002c5d4e303688594035867765504])
                (.branch 85
                (.leaf [
                  0xde014901dab902a1f20239c5d403b2916803132d1803e3bcce0c04])
                (.branch 222
                (.leaf [
                  0xda01cecd02a39102794902766802a1d4c5032d101303bebcb903])
                (.leaf [
                  0xdae3d4037967584904cdc5a1032d18131004ce0cb9bc048576946804,
                  0xf201be0139e102b2a39103])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c44 :
    checkPm1HalfCert 244
      0x6510ad43968205b440e9a053282300e4059a0312122800202242409091010 10
      t_Table2Half_c44 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_44`. -/
theorem Table2Half_244_chunk_44 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6510ad43968205b440e9a053282300e4059a0312122800202242409091010 10 c = true :=
  ⟨t_Table2Half_c44, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c44⟩

private def t_Table2Half_c45 : NatCert :=
  (.branch 150
    (.leaf [
      0xe501cf01c31b022e4f02a7a9bb033ad32b5b04])
    (.branch 46
      (.leaf [
        0xa401eccf029895a70313d5c31b045b3aa903])
      (.branch 213
        (.leaf [
          0xf001a40198a795035b4c2be5041fe1100a04])
        (.branch 16
          (.leaf [
            0xec01e50191b402bba4029895a7033ad32b4c04])
          (.branch 91
            (.leaf [
              0xf001a401ecc3024f1f029895a7032d133c1b04])
            (.branch 31
              (.leaf [
                0xa401130198a79503d34c2b3a04ecb4c31b04])
              (.leaf [
                0x2db402e14fcf0395a7a4a904253a2b4c04f0e5130a04ec1b3cc304,
                0xd3019101bb9802])))))))

private theorem ok_Table2Half_c45 :
    checkPm1HalfCert 244
      0x1102200288008081002900162000000000000080090001400682088090400 9
      t_Table2Half_c45 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_45`. -/
theorem Table2Half_244_chunk_45 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x1102200288008081002900162000000000000080090001400682088090400 9 c = true :=
  ⟨t_Table2Half_c45, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c45⟩

end ForbiddenDifferences
