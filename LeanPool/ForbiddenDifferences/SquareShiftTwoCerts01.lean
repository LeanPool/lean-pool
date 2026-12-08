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
public import LeanPool.ForbiddenDifferences.SquareShiftTwoCertDefs

/-!
# Shifted-Squares $S + 2$ Branch-and-Bound Certificates (Part 1)

Kernel-verified branch-and-bound upper-bound certificate chunks for `D(S + 2, N)`.
-/

public section

namespace ForbiddenDifferences

private def t_c0_0 : NatCert :=
  (.leaf [0x0805020307040103])

private theorem ok_c0_0 :
    checkNatCert 9 sp2Diffs150 sp2Mask150
      0x1b6 2 t_c0_0 = true := by
  decide

/-- Verified branch-and-bound certificate chunk `sp2_9_chunk_0`. -/
theorem sp2_9_chunk_0 :
    ∃ c : NatCert, checkNatCert 9 sp2Diffs150 sp2Mask150
      0x1b6 2 c = true :=
  ⟨t_c0_0, ok_c0_0⟩

private def t_c1_0 : NatCert :=
  (.branch 19
    (.leaf [0x040a07030f090c03140e1103020502])
    (.leaf [0x0d0a1003070401030f0c090302080503140e1103]))

private theorem ok_c1_0 :
    checkNatCert 21 sp2Diffs150 sp2Mask150
      0x1bf7b6 5 t_c1_0 = true := by
  decide

/-- Verified branch-and-bound certificate chunk `sp2_21_chunk_1`. -/
theorem sp2_21_chunk_1 :
    ∃ c : NatCert, checkNatCert 21 sp2Diffs150 sp2Mask150
      0x1bf7b6 5 c = true :=
  ⟨t_c1_0, ok_c1_0⟩

private def t_c2_0 : NatCert :=
  (.branch 44
    (.branch 24
      (.branch 25
        (.leaf [0x0c2702020508030914020a10020401022d30021d20020f35022e3102, 0x170122282503])
        (.branch 29
          (.leaf [
            0x1016130327010c032e3431030a040703140e022d30020f3502092402,
            0x252b02221f1c03080502])
          (.leaf [
            0x050208031417020a0407032e3134030e20022d30020f3502092402,
            0x2b252803010c270313101603221c1f03])))
      (.branch 31
        (.leaf [
          0x2802020c1e0215300a030f35021d1702340e022d070213101603240902,
          0x05202b030127022e082303])
        (.branch 34
          (.leaf [
            0x2409020805021e3002270c01030f2a350320231d03130d02160402021402,
            0x0a15022b312e030e1902])
          (.branch 22
            (.leaf [
              0x0a070d032b2502200e020f1502241e02302a2d031d1702140902233502,
              0x08020503342e02270c0103])
            (.branch 23
              (.leaf [
                0x082302130d1003200e020235022a272d032e343103241e020f0902,
                0x01070403191c020a3015032b282503])
              (.leaf [
                0x191c0207010403140e02233502241e022a272d030f0c09032e343103,
                0x02080503300a1503201d02282b2503130d1003]))))))
    (.branch 39
      (.branch 34
        (.leaf [
          0x2329021a1d20032f35022b2e31030a04020e1411031e30020d18020f0902,
          0x0205080316131903])
        (.leaf [
          0x1d1a20032f35021f3102070402171411030a2530031e18020f0902,
          0x0d0228032b051003232e0803131619030e342903]))
      (.branch 19
        (.leaf [
          0x2005020e293403222d0703111c021d0228032b3102231802242102,
          0x0f351a03142f09032a1f040317320c03150a3003])
        (.branch 23
          (.leaf [
            0x0d0a10030e0802070401032e3431031e18022f2409032a302d03162102,
            0x202302150f021f1c19030235022b282503])
          (.branch 31
            (.leaf [
              0x1815020701020e342903080205032f3532032311021e242103302d02,
              0x1601100a02282b2e03201a1d030f0c0903])
            (.branch 35
              (.leaf [
                0x2f1409030a1502070401032b1005030c3202163102302a2d03241e2103,
                0x0f1a02340e021c1902020d0228222503])
              (.leaf [
                0x342902020805030e1411032f3532032b2e3103302a2d031e242103,
                0x161c1903201a1d030a100d03282225030f0c090318150207040103])))))))

private theorem ok_c2_0 :
    checkNatCert 54 sp2Diffs150 sp2Mask150
      0x37ffbff7fbf7b6 14 t_c2_0 = true := by
  decide

/-- Verified branch-and-bound certificate chunk `sp2_54_chunk_2`. -/
theorem sp2_54_chunk_2 :
    ∃ c : NatCert, checkNatCert 54 sp2Diffs150 sp2Mask150
      0x37ffbff7fbf7b6 14 c = true :=
  ⟨t_c2_0, ok_c2_0⟩

private def t_c3_0 : NatCert :=
  (.branch 39
    (.branch 26
      (.leaf [
        0x0a0702291e020437020e11020d2802033630022318020538022f0902,
        0x102b021913160334312e03221f02])
      (.branch 43
        (.leaf [
          0x0416020e0802141117030d0a0703292f2c031e30023538022318020f0902,
          0x1301021d02221f02373402])
        (.branch 15
          (.leaf [
            0x14111703343731031907020e2002292f2c030538021e1802303602,
            0x1d28020325221f030d0a1003161302232e0803])
          (.leaf [
            0x2917021631020a04070305200211372c033538021e1802303602142f0903,
            0x22251f03130d10031d280203340e1903232e0803]))))
    (.branch 23
      (.branch 10
        (.branch 56
          (.leaf [
            0x2318022a1f023137023936020e20022c2f020f09022e282b03340102,
            0x02080221241e0313191603])
          (.leaf [
            0x0e20023502021e18023936022c3702311f02242f09032a2d02340102,
            0x282b021913160308232e030f2102]))
        (.branch 24
          (.leaf [
            0x30250204010703131610030802023639020e2002212c02242f09032d3802,
            0x2b2e2803350f0237343103191f1c03])
          (.leaf [
            0x040107032b361003280d0203131e39030e2002212c02242f09032d3802,
            0x2e0823033015020f352a033734310319161c031f2502])))
      (.branch 37
        (.branch 24
          (.leaf [
            0x2f292c030208020701040316191c030510022e343103382d02363902,
            0x2124023235020f090c030e111403201d02])
          (.leaf [
            0x020508030701040316191c030d10022e3431032015022a2d02363902,
            0x1e212403383235030f090c030e111403231d022f292c03]))
        (.branch 35
          (.branch 47
            (.leaf [
              0x1e2102010c021c3702280d02030f1a0236390219340e03300a1503053802,
              0x161310032d220703312b02041f2a03])
            (.leaf [
              0x0f090c0334313703280d02032c1a02363902140e02300a1503323802,
              0x191613031f1c22030401070310052b032d2a021e242103]))
          (.branch 40
            (.branch 19
              (.leaf [
                0x0e1114032d07020f090c0324210237343103380502151802303602,
                0x3235021c0a022a041f031a20022f2c2903])
              (.leaf [
                0x1a20020508021e2421030a10023235380334373103151802363902,
                0x0e1114032a2d30031f1c19030f090c032f2c290304010703]))
            (.branch 28
              (.leaf [
                0x0e14020d10020f090c03242102353832031518020407021e133903343102,
                0x201a1d032f2c29032a2d300302050803362b02])
              (.branch 19
                (.leaf [
                0x37343103050202040a0703140e11032421022b36020f090c03151802,
                0x201d1a033001353832032a1f022d22022f2c2903])
                (.branch 22
                  (.branch 24
                    (.leaf [
                0x1a350f0322072d032f0924030c01022c113703141f02300a02363902,
                0x2e0802021d0238320205202b03340e2903])
                    (.leaf [
                0x02050803241e020f1502221f02070d0a03362b022e39020c01022c113703,
                0x2a2d30030e3429031a201d03353832032f140903]))
                  (.branch 34
                    (.leaf [
                0x0e2902201a1d032b2e31030c01022c3711031e2421030d1802363902,
                0x0f042a033538320315300a031901020508032f140903])
                    (.leaf [
                0x0e342903201a1d032b2e3103070401032c3711031e242103151802363902,
                0x2f1402353832031f19020d0a1003020508030f0c09032a302d03]))))))))))

private theorem ok_c3_0 :
    checkNatCert 58 sp2Diffs150 sp2Mask150
      0x3f7ffbff7fbf7b6 15 t_c3_0 = true := by
  decide

/-- Verified branch-and-bound certificate chunk `sp2_58_chunk_3`. -/
theorem sp2_58_chunk_3 :
    ∃ c : NatCert, checkNatCert 58 sp2Diffs150 sp2Mask150
      0x3f7ffbff7fbf7b6 15 c = true :=
  ⟨t_c3_0, ok_c3_0⟩

private def t_c4_0 : NatCert :=
  (.branch 26
    (.branch 28
      (.branch 35
        (.leaf [
          0x3805023913020d2802030704022a2d3003313c0210362b0321241e03,
          0x3a3d020e3402153b020c09022f3202])
        (.leaf [
          0x3a3d02303b1503320c020d2802031e2421032b310229340e03070402,
          0x3c36021005022d38022f09021339022a1802]))
      (.branch 39
        (.leaf [
          0x221f0204070a031e29023d373a033c31160302280d0336102b030e193403,
          0x1101092f023805021823023b3002132e02])
        (.branch 47
          (.branch 5
            (.leaf [
              0x0d28022a2d021823021e2102373d023c3936030e110230153b03010c02,
              0x1f220234312e0307040a0313161903])
            (.leaf [
              0x041f2a033c393603373d021815020d2802031e21023b3802231102010c02,
              0x300a02161013032d220703340e19032e2b3103]))
          (.branch 25
            (.leaf [
              0x222d023c3639030401021e2102293b020d2802033832020c0902231102,
              0x0510022e310215300a03373d3a032a1802])
            (.branch 30
              (.leaf [
                0x102b3603070401032a2d02153b022e2302110e020502023832023c0902,
                0x3422020d0a02281602311f023a3d3703])
              (.branch 52
                (.leaf [
                0x0d180224210205020213390230153b032a041f03323d02090c02231102,
                0x1036023c16022b28020a07022d3802])
                (.branch 42
                  (.leaf [
                0x050202070102112302323802102b36033b1502290e021621020c0902,
                0x39132e030d0a02283a023d2202373102])
                  (.branch 14
                    (.leaf [
                0x13010230153b033c36390307222d032318023832020502022421020c0902,
                0x1628023a3d37030d100a032b2e31031f0402])
                    (.leaf [
                0x363c390307222d030d18023b29023832020502022311022421020c0902,
                0x2b2e28031613100315300a031f3102373d3a03040102])))))))))
    (.branch 31
      (.branch 35
        (.leaf [
          0x2f2402131610032d27020c090f03340e0236393c032802022c3702010702,
          0x211e02383b02052b02323d1703150a3003])
        (.branch 23
          (.leaf [
            0x350f0201340224092f03200e022d38022802020a07021e18022c3702,
            0x273902153b300321163c03132e080336102b03])
          (.branch 39
            (.leaf [
              0x380502090f02163c0202281d030e2934032b3d02372c11030a07021e1802,
              0x2e08023b2002352f02101302363002])
            (.leaf [
              0x281d0203363c39032f0924030c0102323d022c3711032d07021e1802,
              0x082e02150a30033b3835032b200503290e340313101603210f02]))))
      (.branch 50
        (.branch 24
          (.leaf [
            0x2421020401020e141103293b020f090222072d0308050228021d03,
            0x131002161c19030a3025032b2e31033c36390334373a03])
          (.leaf [
            0x241e210307040103371c1103153b020f0902302a2d0302080503231d02,
            0x340e290316131903100a0d03282225032b2e31033c363903143a02]))
        (.branch 52
          (.branch 24
            (.leaf [
              0x02050803092f14032b2825032d3002161c020a040703112c02173d02,
              0x3b383503131002212724031d2002363c39030f0c02])
            (.leaf [
              0x2f0914033c363903020805031e0c022d0702161c02173d02112c02,
              0x20231d032724210313100d030a301503353b38032b2825032a0f0403]))
          (.branch 30
            (.branch 56
              (.leaf [
                0x0a250228020d030e1902201502271c0103142f09032b10360337112c03,
                0x073a022e0823030f042a033d2217033c163103])
              (.leaf [
                0x2b2e31031c1916030f0902272a2d0320153b03070401032f2c023c3602,
                0x110e1403373d3a0323350202080503171d020a100d0328222503]))
            (.branch 19
              (.branch 24
                (.leaf [
                0x2f2c2903272d02383b3503070a0403303602140e02090f0c033c3102,
                0x1722023a3d0237111c03021d280320052b03212402])
                (.leaf [
                0x0a0407031d02280311371c03212c02243602290e02090f0c033c3102,
                0x202b02143a2f03272d2a0330153b0322173d03352302380502]))
              (.branch 34
                (.leaf [
                0x161902050208032b2e31030f090c033b353803212c020d18023c363903,
                0x27242a033711020e29020a153003231d2003010402142f3a03])
                (.branch 15
                  (.branch 24
                    (.leaf [
                0x373a3d032b2e31030a2530032724022d38022f292c03363c3903070102,
                0x16191c0311141703080e020510021d2802033b2002])
                    (.leaf [
                0x373a3d031631020a2530032724022d3802292f2c03363c3903070102,
                0x191c021d17022e08230311140e032b0510030d2802033b2002]))
                  (.branch 43
                    (.leaf [
                0x1d02020a153003373a02110e1403353b3803211602170c020d18023c3902,
                0x1c01082302272a2d0304070103292c022f092403])
                    (.branch 23
                      (.leaf [
                0x07040103373a02231802080202272d2a03242f0903212c02200e02,
                0x30150238353b03161c19033c3639032e31022825020a0d1003])
                      (.branch 24
                        (.leaf [
                0x27242103100a022f2c29032e31023c363903282502373a3d03090c02,
                0x02050803070104033b383503201d020e141103161c1903302d02])
                        (.leaf [
                0x27242103020805032f2c29032e31023c363903282502373a3d03090c02,
                0x3b3015030a100d03070104032a350223201d030e141103161c1903382d02]))))))))))))

private theorem ok_c4_0 :
    checkNatCert 62 sp2Diffs150 sp2Mask150
      0x3ff7ffbff7fbf7b6 16 t_c4_0 = true := by
  decide

/-- Verified branch-and-bound certificate chunk `sp2_62_chunk_4`. -/
theorem sp2_62_chunk_4 :
    ∃ c : NatCert, checkNatCert 62 sp2Diffs150 sp2Mask150
      0x3ff7ffbff7fbf7b6 16 c = true :=
  ⟨t_c4_0, ok_c4_0⟩

end ForbiddenDifferences
