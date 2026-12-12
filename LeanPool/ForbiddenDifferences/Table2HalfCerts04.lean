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
# Halved Shifted-Prime Branch-and-Bound Certificates (Part 4)

Kernel-verified branch-and-bound upper-bound certificate chunks for `pm1HalfSet`.
-/

public section

namespace ForbiddenDifferences

private def t_Table2Half_c27 : NatCert :=
  (.branch 137
    (.branch 208
      (.leaf [
        0xa101900139013c2d1b03404f31033d0d422e04])
      (.branch 13
        (.leaf [
          0xd6013c01eec5b6cb04824f28036e2da1a404])
        (.branch 40
          (.leaf [
            0xcb01c74002cf908503391b6e03a1b6c5a404])
          (.branch 66
            (.leaf [
              0x401eecb0282c72203d6764f31045ee5851304])
            (.branch 199
              (.leaf [
                0xcb019001a1b6021685023c31390313042d1b04])
              (.branch 19
                (.leaf [
                  0xcf01d6cb026e3902404f3d2e04c5b6a1a404])
                (.branch 133
                (.leaf [
                  0xcb013d0131012d2e02c5b6a1a4043c041b3904])
                (.branch 49
                (.leaf [
                  0x5e3d02cbc5b603e56ea1a40416042d1b04])
                (.leaf [
                  0x4076023c39220382905e4f04c5b6a4ee04161b2d04043d2ed6e504,
                  0xcf01cb01a16e02])
                )
                )))))))
    (.branch 110
      (.branch 144
        (.leaf [
          0xd60194014801beac02281602ecb6cb03e8402203])
        (.branch 72
          (.leaf [
            0xe801f2ec02beac0298b602940d220328d64f5e04])
          (.branch 232
            (.leaf [
              0xbe0194017b013d01f2eccf03135d280398aaac03])
            (.branch 94
              (.leaf [
                0xec01d4011601312202aada0298f2e303c5b6a7cb04])
              (.branch 49
                (.leaf [
                  0xec01d4013d1602aada0204ac0298f2e303c5b6cba704])
                (.branch 93
                (.leaf [
                  0xf2019401d62e02c5ec02beac2203163d0d03aa98cb03])
                (.branch 123
                (.leaf [
                  0xd6019401e3cf02161302b6cb02beacaa03402e3d0d04])
                (.branch 167
                (.leaf [
                  0xd601940140011601e3cfd403282e4f3d041304220d04])
                (.branch 207
                (.leaf [
                  0xd601c5019401beb602402e02aa98cb032813160404])
                (.branch 4
                (.leaf [
                  0xec01d401aa019401403d2e0398f2e303dac5b6cb04])
                (.branch 203
                (.leaf [
                  0xe301ac019401400116be024f2e283d0413220d03])
                (.leaf [
                  0x4001be1602f2ece303acaa9803d4dac5b604130d2203284f2e3d04,
                  0xd6019401])
                )
                )
                )
                )
                )
                ))))))
      (.branch 167
        (.branch 13
          (.leaf [
            0xd6a3023c2d02824f2803eee3d43b04])
          (.branch 40
            (.leaf [
              0xc794028540a303e3d457cf0418393b03])
            (.branch 133
              (.leaf [
                0x3101e3d402c73d0218043957042d423c2e04])
              (.branch 199
                (.leaf [
                  0xe301310142d4022d18133c040416573904])
                (.leaf [
                  0xee3be3d4049776e5940439180416044f402e3d043c13223104,
                  0xd6012d01cf57420382a35e03])))))
        (.branch 229
          (.branch 123
            (.leaf [
              0xcf01b601aa3b022fa3ac0316423903])
            (.branch 24
              (.leaf [
                0xec014f01aca302d442f20c0422315403])
              (.branch 57
                (.leaf [
                  0x9001aca30254f2022f0c2d03664fcf03])
                (.branch 102
                (.leaf [
                  0xb60190013c013bd402aca32f03162a2d03])
                (.branch 42
                (.leaf [
                  0xd401a301ac3b029031025442980357044f03])
                (.branch 66
                (.leaf [
                  0xec01aa015d014f3b02a32f31032204ac03])
                (.leaf [
                  0x223c02a32fac9804c5d43b03904f31cf040c1b042d04b65d545704,
                  0xaa01f2ec02164802])
                )
                )
                ))))
          (.branch 87
            (.branch 199
              (.leaf [
                0xec019001dfac85033c2831032d2a1b2f04])
              (.branch 214
                (.leaf [
                  0xc50182013c01beac0294ee022d90022a1bec2f04])
                (.branch 238
                (.leaf [
                  0xc1b2023c2d2a1b04a697ac03905e8203])
                (.branch 172
                (.leaf [
                  0xec01e801940190c5bc03288231031b2d3c2a04])
                (.branch 130
                (.leaf [
                  0xbe013c1b02e876df032da43b03ec2ac5bc04])
                (.branch 232
                (.leaf [
                  0x94019001d0be022fa6023c2802ec1b2a2d04])
                (.branch 47
                (.leaf [
                  0xeb013c01c5900297762803bea4d003945e3b03])
                (.branch 40
                (.leaf [
                  0xeb0190011b01c5bcec03a6a3948504bea43b03])
                (.leaf [
                  0x3c2d1b03dfd0be0390763103ec2ac5bc04a3b2c1a40494855e3b04,
                  0xeb0197a602])
                )
                )
                )
                )
                )
                )))
            (.branch 232
              (.branch 42
                (.leaf [
                  0xb901a69402d0beac03903d82035466429804])
                (.branch 152
                (.leaf [
                  0xec01be015d019482023d48cf033c2d281304])
                (.branch 45
                (.leaf [
                  0xf2013901d0beac03a694820366483dcf04])
                (.branch 102
                (.leaf [
                  0xd0019401900139013c2802a1beac032fa68203])
                (.branch 66
                (.leaf [
                  0xd0019401ec7b025d1813032fa68203aabeac03])
                (.branch 93
                (.leaf [
                  0x9401d0ac02f2ec1b03aabeb90382a63d2f04])
                (.branch 27
                (.leaf [
                  0xbe0194019001540148aa02d0288203aca6cf3d04])
                (.leaf [
                  0xbeaca1031890cf0354281303ec0c3c7b044839b9aa04a62f823d04,
                  0xf201d0019401])
                )
                )
                )
                )
                )
                ))
              (.branch 207
                (.branch 238
                (.leaf [
                  0x8201d6a1027b54023c392e030c041b2d04])
                (.branch 45
                (.leaf [
                  0xd601c501be01400182eb0294df029839bcb604])
                (.branch 170
                (.leaf [
                  0xb601940140017bc502822f022e3c28031613041b04])
                (.branch 182
                (.leaf [
                  0xd6019482027b0c02402e023c3b021613042804])
                (.branch 4
                (.leaf [
                  0xa101948202cb54022e40023ba4c503bcb9982f04])
                (.branch 185
                (.leaf [
                  0xdf01a1018201402e023b94027b54c50316132803])
                (.branch 188
                (.leaf [
                  0xa4015401eb2e029482021ba102403b0216281303])
                (.branch 27
                (.leaf [
                  0xeb01dfc5029482024054022ed62803bea43b03])
                (.leaf [
                  0x829402eba1d6037b54c5033c392e032f0ccb9804bea43b0316132803,
                  0xdf014001])
                )
                )
                )
                )
                )
                )
                )
                )
                (.branch 238
                (.branch 4
                (.leaf [
                  0xce018201a12a025442f203a6972e3d04])
                (.branch 61
                (.leaf [
                  0xc1b202f2a102391802ce0c5d037b2d2a1b04])
                (.branch 93
                (.leaf [
                  0xd601ac01f2421b0382c1b203a6972e0d04])
                (.branch 66
                (.leaf [
                  0xd6b2027b2a1803aca6970382c15e4f04])
                (.branch 123
                (.leaf [
                  0xd6013901aca10282c1b2030d2e97a604])
                (.leaf [
                  0x483918038297a603ce0cf203c1b24fd6043c2d2a1b04665e2e0d04,
                  0x90015401aca102])
                )
                )
                )
                )
                )
                (.branch 4
                (.branch 47
                (.leaf [
                  0xdaaa02979402f2e3ce0340425403c7c5a43b04])
                (.branch 164
                (.leaf [
                  0x543d02ec2a0298cebc03312e40039485829704])
                (.branch 152
                (.leaf [
                  0xd40185012e0194823103ec2adac504403dc73b04])
                (.branch 197
                (.leaf [
                  0xf2019701b9aa02a33102403d2e03a685948204])
                (.branch 199
                (.leaf [
                  0x85013101e3da02cecb02a12ab6ec045442f2d404])
                (.branch 242
                (.leaf [
                  0xb6019701a33102aadab903403d2e03a685948204])
                (.leaf [
                  0x543102ecbccee304a12aaa03a68582940442402e3d04b9cbdab604,
                  0xa3019701d43b02])
                )
                )
                )
                )
                )
                )
                (.branch 152
                (.branch 40
                (.leaf [
                  0xec01940140850d03dad4c54804bea4c73b04])
                (.branch 49
                (.leaf [
                  0xec018501d4da023d5e022d2a1603c7c5a43b04])
                (.branch 199
                (.leaf [
                  0xec01df011685025d48d4da043c2d2a1304])
                (.branch 19
                (.leaf [
                  0xec01be019401d62e02dac5d4a404403d4f3b04])
                (.branch 59
                (.leaf [
                  0xec01df012e0182220216760d03da5d482a04])
                (.branch 13
                (.leaf [
                  0xec01d601be014801824f02c5d4a4035d3c2dda04])
                (.leaf [
                  0x822202c5d4a403405d480394df7685043c2d2ada042e3d5e4f04,
                  0xec01d601be1602])
                )
                )
                )
                )
                )
                )
                (.branch 188
                (.branch 13
                (.leaf [
                  0xd401a38202544f2803aca1eb032da43b03])
                (.branch 40
                (.leaf [
                  0xd40194011b1802aceb02a6a3a4a10440853b03])
                (.branch 133
                (.leaf [
                  0xd401b2013d540218a402312eeb031ba12d4204])
                (.leaf [
                  0x9776a6ac045ea38294042d42a1a40454312213044f402e3d04,
                  0xb2011b181603ebd43b03])
                )
                )
                )
                (.branch 164
                (.branch 49
                (.leaf [
                  0xce0197015e8502163d022aec0c1b04])
                (.branch 13
                (.leaf [
                  0xeb0148012f82023cecce03544f285d04])
                (.branch 19
                (.leaf [
                  0xce0139019794022f0cec034f403d2e04])
                (.branch 40
                (.leaf [
                  0x94016601ebce024085023948022f0c1bec04])
                (.branch 61
                (.leaf [
                  0x7601ce5d0c0322df948504ec1b392a04])
                (.branch 79
                (.leaf [
                  0xce019701df2f023c2202481639030cec1b2a04])
                (.leaf [
                  0x665402df2f02167602405e2e033cec0c1b04392a485d048294852204,
                  0x9701ebce02])
                )
                )
                )
                )
                )
                )
                (.branch 13
                (.branch 212
                (.leaf [
                  0xd001a301ec3c2db9044f822803acaabec104])
                (.branch 185
                (.leaf [
                  0x8201f27b02aca3a103c5e33b035d54284f04])
                (.branch 161
                (.leaf [
                  0xe3da02c182023c3b02d0cbce037b544f2804])
                (.branch 203
                (.leaf [
                  0x3c01ebe302a38202c1beac3b047b5d284f04])
                (.branch 59
                (.leaf [
                  0xec01a32f02d028820354dab603ce487b5d04])
                (.branch 123
                (.leaf [
                  0xe301d6d002b6eb02a32f8203aabeacc104])
                (.leaf [
                  0x3c5d02aca32f03ebd64f03542ddaaa04c5ece3ce048228d0c104,
                  0xf2014801beb602])
                )
                )
                )
                )
                )
                )
                (.branch 214
                (.branch 42
                (.leaf [
                  0x9401beac02e3660290820240544203])
                (.branch 27
                (.leaf [
                  0xbeac02948202c548025d900254402203])
                (.branch 93
                (.leaf [
                  0xf201c501beac022fec0216420294822203])
                (.leaf [
                  0xf2e39003391648032fb6ec0366541322043c0c2d4204c57bda1804,
                  0x4001beac02948202])
                )
                )
                )
                (.branch 19
                (.branch 199
                (.leaf [
                  0xe301a1017bda023942022fcbb6ec04f2ce0cd404])
                (.branch 212
                (.leaf [
                  0xec01b2019701beb9aa03a6a394033d2e404f04])
                (.branch 236
                (.leaf [
                  0xbe9702b2aa02422e02a6a394033d404f3b04])
                (.leaf [
                  0xb2a39403f2ce7b032f2ea603c542b6a1040caacbb9043d404f3b04,
                  0x3901e3da02be9702])
                )
                )
                )
                (.branch 123
                (.branch 199
                (.leaf [
                  0xe301cb01a1b60216423903ac85df2f04])
                (.leaf [
                  0x16d0be03402e3d0397948285044239b9b604b2c1aa3b04a6a32fac04,
                  0xe301dfcb02a1eb02])
                )
                (.branch 47
                (.branch 59
                (.leaf [
                  0xce019701900122015442024866da5d04d076162804])
                (.branch 93
                (.leaf [
                  0xf201c501ebaa0297947603164202d022bec704])
                (.leaf [
                  0xebcee303d01676036654daaa043c28220340c75e4f0439c5484204,
                  0xbe01f29002949702])
                )
                )
                (.branch 170
                (.branch 40
                (.leaf [
                  0x4001d4c5b603a694a38504f21bece304])
                (.branch 133
                (.leaf [
                  0xf2013d01312e02c5b6ec035de3d4033c1b4203])
                (.leaf [
                  0x5dd4e303223c02d0c5b6035ea3948204161b42032e4f403104,
                  0x7601f2ec023da69703])
                )
                )
                (.branch 66
                (.branch 199
                (.leaf [
                  0xe3013101cbec02ac85df035d2a18da04])
                (.leaf [
                  0xece3eb0322dfd0035d2a18da04be5e4f3b0431a3948204977685ac04,
                  0xcb01a601c1b202])
                )
                (.branch 93
                (.leaf [
                  0x22df02f21beccb04eb3d3b03b9c1bed004977685ac04a39482c704,
                  0xc501a62e02b21602])
                (.branch 59
                (.branch 27
                (.leaf [
                  0xa301dfd002482e02908202a69776035422283104])
                (.leaf [
                  0x97a6820366482e0316d07603ecb62ada040ccecbb9045431222804,
                  0xdf019001a3a102])
                )
                (.branch 199
                (.branch 27
                (.leaf [
                  0x900148d402dfac850354283103])
                (.branch 218
                (.leaf [
                  0xa10139310285ac02ce0cf203281602])
                (.leaf [
                  0xdfac850354312803eccee3f2041866480339b6cbd4040c3c2d2a04,
                  0xa10190011601])
                )
                )
                (.branch 40
                (.branch 236
                (.leaf [
                  0x4001beac02d4900218480294a6a38504])
                (.branch 212
                (.leaf [
                  0xb9014001acbe0218661b0394a6a38504])
                (.leaf [
                  0xda9002beaca103f20ccee30494a6a385046618c54804b6b9cb1b04,
                  0xeb0140013901])
                )
                )
                (.branch 27
                (.leaf [
                  0x48d4c503eba62e03c1bed0df04978576ac0454224031043d825e4f04,
                  0x9001b2a39403])
                (.branch 49
                (.leaf [
                  0xa6973d032d1602c5d4a103b6da182a0485d05eac040cb9eccb04,
                  0xc1b202f2e3ce03])
                (.branch 197
                (.branch 79
                (.leaf [
                  0xf2012201a3160297a6ac03b90c3c2d04])
                (.leaf [
                  0xf20c02167602c1beb9039482b2033c2d220397a62e3d0485a35eac04,
                  0xeb014001])
                )
                (.branch 185
                (.branch 133
                (.leaf [
                  0xe301b201a1013d2e02182a0254d4f203])
                (.leaf [
                  0xa101df220254f2d40318162a03a69776ac045ea38294044f402e3d04,
                  0xe301b201])
                )
                (.branch 61
                (.branch 182
                (.leaf [
                  0x76012d01b2a302f2e3ce0c0422859403])
                (.leaf [
                  0xb2a302dae30239180276d0c103a12dec2a049485df2204ce0cd4cb04,
                  0xf201be01])
                )
                (.branch 133
                (.leaf [
                  0xbea102da66e3032e3c2d03392a18480454cbd4b604cef20cec04,
                  0xeb01c1b202])
                (.branch 182
                (.leaf [
                  0x6648023c22029776ac032d1602f2e3ce0c04a6a3948204405e4f2e04,
                  0xb2019001])
                (.branch 34
                (.leaf [
                  0xc1b202ebec021676024818dacb04a3a6a103905e4f2e040ccee3d404,
                  0xf2019701])
                (.branch 72
                (.leaf [
                  0xbe01b2a302f254023c2d0cec049776a69404dfd0c1ac04904f5e8204,
                  0xeb01])
                (.branch 79
                (.leaf [
                  0x9701dfd002391602dae3ec03a3a1a6ac043c182d2a04ce0cd4cb04,
                  0xf201])
                (.branch 236
                (.leaf [
                  0x9001dfbe02b2400254d402181602a6972e03d0c1ac760494a3825e04])
                (.branch 94
                (.leaf [
                  0xb201a101e3ce0239160254da02a69776033c2d182a040cf2d4cb04,
                  0xdf01])
                (.branch 212
                (.leaf [
                  0x66014001c1be022a1802a697ac033c2d2e039482b2a30476d01603])
                (.branch 45
                (.leaf [
                  0xb2013901be9702f26602764002ebcee303a6a3948204dfd0c1ac04])
                (.branch 172
                (.leaf [
                  0x94011601e36602908202405402392e02cbce0cf2043c2ada1804])
                (.branch 118
                (.leaf [
                  0xe3013901bea102546602b282a3032eeb023c2a18da04cbce0cf204])
                (.branch 130
                (.leaf [
                  0xe301df014001a1be023c2e025466da03cbce0cf2041639182a04])
                (.branch 203
                (.branch 46
                (.leaf [
                  0xe3019401c1be022aa10216b2a303])
                (.leaf [
                  0x90014001c1be023c2a0266e302949702eba6a10316b2a303])
                )
                (.branch 42
                (.leaf [
                  0x94019001665402ebcee303dfc1bed00440a3b20397a62e03])
                (.branch 46
                (.leaf [
                  0xa1019401540118da0216b2a303e3ce0cf204dfc1bed004])
                (.leaf [
                  0x544002a1eb029794a603dfd0c1be04660ce3f2043c18da0316b2a303,
                  0xce0190013901])
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
                )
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

private theorem ok_Table2Half_c27 :
    checkPm1HalfCert 244
      0x459288451c8a2524414da0191022408404040609081053a02e50409483010 10
      t_Table2Half_c27 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_27`. -/
theorem Table2Half_244_chunk_27 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x459288451c8a2524414da0191022408404040609081053a02e50409483010 10 c = true :=
  ⟨t_Table2Half_c27, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c27⟩

private def t_Table2Half_c28 : NatCert :=
  (.branch 184
    (.leaf [0xe3018b0150423903d3cbe503ac3d2f1104])
    (.branch 80
      (.leaf [
        0xe3011301cbb602cf97acbb04e52b3d8b04])
      (.branch 229
        (.leaf [
          0xcf01aaa902b64239035511022fbbac03])
        (.branch 172
          (.leaf [
            0xe301d6015501b6cb022bc7026e4239b904])
          (.branch 185
            (.leaf [
              0xe30155012b01a9a102cf973d03139a8b03])
            (.branch 139
              (.leaf [
                0xe301c79702423902d3a1aa032fb6cb1104])
              (.branch 17
                (.leaf [
                  0xcf01394202dcd6c703bba9a1039a6eeb03])
                (.branch 199
                (.leaf [
                  0xe301d3cb029a1302423902bb2fa1b604])
                (.leaf [
                  0xcfe302396e022fcbb603a997dc032b423d03d3d6aaa104c1139abb04,
                  0xeb015501])
                ))))))))

private theorem ok_Table2Half_c28 :
    checkPm1HalfCert 244
      0x828104888820b40160204800800000040000021000422008800000a0000 9
      t_Table2Half_c28 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_28`. -/
theorem Table2Half_244_chunk_28 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x828104888820b40160204800800000040000021000422008800000a0000 9 c = true :=
  ⟨t_Table2Half_c28, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c28⟩

private def t_Table2Half_c29 : NatCert :=
  (.branch 220
    (.leaf [0xbc01461102182a02ed9ac10342543d03])
    (.branch 193
      (.leaf [0xeb01a99702da2a180342d40254463d03])
      (.branch 235
        (.leaf [
          0xda01a901d3bc024254029711022f182a03])
        (.branch 214
          (.leaf [
            0xa99a025442022a18da03114602bbaca72f04])
          (.leaf [
            0xbbac8b040473d3e5ea04b9bca7aa04463d112f049ab897a904,
            0xed01c75002d45442032a18da03])))))

private theorem ok_Table2Half_c29 :
    checkPm1HalfCert 244
      0x2c20145800821b0016800480080000080000001100442000840001020010 9
      t_Table2Half_c29 = true := by
  exact checkPm1HalfCert_of_checkNatCertWithMasks (by decide)

/-- Verified branch-and-bound certificate chunk `Table2Half_244_chunk_29`. -/
theorem Table2Half_244_chunk_29 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x2c20145800821b0016800480080000080000001100442000840001020010 9 c = true :=
  ⟨t_Table2Half_c29, checkNatCert_of_checkPm1HalfCert ok_Table2Half_c29⟩

end ForbiddenDifferences
