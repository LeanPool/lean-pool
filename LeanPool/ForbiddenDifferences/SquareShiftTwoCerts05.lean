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
# Shifted-Squares $S + 2$ Branch-and-Bound Certificates (Part 5)

Kernel-verified branch-and-bound upper-bound certificate chunks for `D(S + 2, N)`.
-/

public section

namespace ForbiddenDifferences

private def t_c10_0 : NatCert :=
  (.branch 7
    (.branch 35
      (.leaf [
        0x4f1c021a25024e54023015020538023c163103285b02410e0252375d03,
        0x4714022f2c0244391e03274d025502020c090f0332173d035c5902361002,
        0x4a01212402])
      (.leaf [
        0x5c595603085b02173d023025020510021518024e54023c16310337525d03,
        0x3639022f4a5503090c0f0302281d03383e024f1c0214110e0332274d03,
        0x2c29021a350244474103211e2403]))
    (.branch 55
      (.leaf [
        0x594e02555b021a1702080e02275a02161902222d0230150a03540102,
        0x5c4102021d28030c090f03380502145602363c390323183e03100d02,
        0x4d474a03444f29032f35320324211e03])
      (.branch 57
        (.branch 48
          (.leaf [
            0x3e231803192402555b0217223d03324d02594e025a5d021c0102163102,
            0x47212c03280d02030538024f2902090c0f03140e11035210025c4102,
            0x2f35024a08021a1d02])
          (.leaf [
            0x17323d0328222503181502474a4d030c4e02382d025a5d021c0102163102,
            0x231d022f2c2903140e11030a0d10033e41025c595603212402195b02,
            0x09014f555203020805031a350f03]))
        (.branch 62
          (.leaf [
            0x544e020f1502140e1103271c01035c5602302d025a5d02163c3103,
            0x195b02474a4d032436020a100d03080502554f5203292f0228021d03,
            0x1e21020c09021a350217323d03222502])
          (.leaf [
            0x1815022228250317323d035b1902302d02271c01035a5d023c163103,
            0x4f52550344291e03595602020805030a100d035c4136031a4d02544e02,
            0x2f4a2403472c2103233502381d02140e11030f0c0903])))))

private theorem ok_c10_0 :
    checkNatCert 94 sp2Diffs150 sp2Mask150
      0x3e74e49273e7b3be77f3f7a6 22 t_c10_0 = true := by
  decide

private def t_c10_1 : NatCert :=
  (.branch 16
    (.branch 8
      (.branch 62
        (.leaf [
          0x1e29022a0f350348150214171103373102281d02565c024f5502474d02,
          0x323d023c39023f2d024e54021c1f19034b3025030107025a575d03,
          0x0c09022f3a0227242103])
        (.leaf [
          0x323538031c1f1903415c02070102504d021d28023731022f3a5503,
          0x5659021e24024b2530033d48021518022d2a270314171103575a5d03,
          0x212c4703544e02393f3c030c0f0903444f2903]))
      (.branch 71
        (.leaf [
          0x373a3d032d38020f1502281d0203110e02555b025a575d030701021f3102,
          0x270c32034f1c02193f2403484e02092f025439023e1823034b302503,
          0x171a025c5602502a02291e02])
        (.branch 1
          (.leaf [
            0x44294f032d38025c5659030e41024a504d03195b02575a5d03373102,
            0x2f1409032311023c3f3903151802241e21031d2802033025024b4e4803,
            0x1f2a02173d32032c3e020f1a3503553a02])
          (.branch 41
            (.leaf [
              0x28021d03542102323d025b55021907023c573103565902371c11033e4102,
              0x4b4e48032a2d30030f0c0903251a02504a4d035a5d023f3902151802,
              0x2724021f143a03353802])
            (.branch 79
              (.leaf [
                0x4e5402565c59030e41024a504d03195b022a5d023a07023c573103,
                0x0c090f0311372c0324211e031f25021d2802031548022d38023e182303,
                0x270132352f03304b02141a1703393f02])
              (.leaf [
                0x4e5402565c59030e41021a4d0235505b032a5d023a07023c573103,
                0x44391e034b302503191f1c031d2802034815022d38023e18230332173d03,
                0x14014a552f03272124030c0f09035a3f0211372c03]))))))
    (.branch 74
      (.branch 40
        (.leaf [
          0x482d0227011c034f3d021f31020f351a030719023641023e59020501,
          0x1e2102545a570311230230150a033c0902145602290e020c3202375d5203,
          0x2c012a18024b3902])
        (.branch 57
          (.leaf [
            0x4f5202311602373d3a033532021a1d023e4102565902195b02020502,
            0x1f2225031557020e141103302a2d03070a0d030c0f09031c0102232902,
            0x5d012c2102185a02484e02])
          (.leaf [
            0x18233e030f0c0903015402291e021a1d02364102565902195b02020502,
            0x4b484e030a070d035a5d5703353202373d3a033c1631034f520214110e03,
            0x2d272a0325013015022c21021f221c03])))
      (.branch 14
        (.branch 71
          (.leaf [
            0x391e024b484e03540102280d0203323802565c0218233e03311602555b02,
            0x092f021a1d17033d3a37035a5d5703303602243f020f0c021c4f02,
            0x272a022d07020a150222251f03])
          (.branch 90
            (.leaf [
              0x3e23023c1631032a2d02555b02300a1503323835031c01021a4d02,
              0x3a3d02094b022124021e4402565c02594e0236390228020d032c375203,
              0x051702251f22032f1d020c0f02])
            (.branch 79
              (.leaf [
                0x5c59560330150a035d37023a1f020701023c3116030205021a4d02355b02,
                0x221702284e02322f2c0324211e031d3802483602575402393f0218233e03,
                0x4b2502272a2d030c0f0903])
              (.leaf [
                0x243f02540102183e23033c311603565c59033805021a4d02355b02,
                0x212c02221f1c03553a2f03155702483602391e44030a070d03375d5203,
                0x272a2d03304b2503323d17030c090f03021d02284e02]))))
        (.branch 53
          (.leaf [
            0x5c5659033c163103540102443e41034f525503281d02274d02050802,
            0x5a575d032c3711031c1f19030a070d03172902151802222d02140902,
            0x3f39024836024b3025034e0c023a3d02241e2103])
          (.branch 29
            (.branch 91
              (.leaf [
                0x3c311603070a0d034f1c0244413e031411020c090f0327324d03470502,
                0x1557022d3f025d5202484b4e035c595603373d3a031f222503540102,
                0x292c02241e2103185a02302a02393602])
              (.leaf [
                0x0a070d034f525503441e2903183e021411020c090f0327324d03050802,
                0x3c315703373a3d032d3f02484b4e03595c56031f2225035401021c191603,
                0x2c21025d5a02301502242a02414702393602]))
            (.branch 8
              (.branch 31
                (.leaf [
                0x3e18020a5d022c1137030c090f030701022d38024d50021628024f5502,
                0x214702153002292f023641023c393f0359565c035a54570332173d03,
                0x27014401241e024b4e4803])
                (.leaf [
                0x243f1903280d02150f024f5255032c4721033c163103504d023e3802,
                0x4b484e035a575d03373d3a0317141103364102300a2503565c5903,
                0x322f0227011c030c090222072d035439022a1802441e2903]))
              (.branch 26
                (.branch 90
                  (.leaf [
                0x4e5902222d022923023c16310328020d035552024705020c0102300a1503,
                0x1f3a022f0902413602323d021e2102241902394b021c371103505b02,
                0x2a01383e02445602])
                  (.branch 61
                    (.leaf [
                0x4e59025b50021f31022f29024b5d025715020d0702525502231102053802,
                0x3c2147033e18023056023f2d0219161c030c0902015402280202413602,
                0x24272a0344391e03])
                    (.leaf [
                0x364102242f09032329023c1631032154025659025b50021c371103470502,
                0x4b4e4803020d2803524f55030107020c273203182a02575d02193f02,
                0x2d2202383e0244391e033a1f02150a3003])))
                (.branch 39
                  (.leaf [
                0x0d0a07033648023c311603181e025b5002575402193f02053802090f02,
                0x472c02284e025502022f41023d4f0256595c034b25300337525d03112302,
                0x2901443e02143a1f03221702])
                  (.branch 68
                    (.leaf [
                0x303602092f140337522c03540102555b025c5902053802504d02182302,
                0x484e4b032d3f0257150224210222173d030c0f023c163103280d02,
                0x2a013a07020a25025a5d021f191c03])
                    (.branch 60
                      (.leaf [
                0x5c5659031123020c0f023e4102280d0203540102195b02053802504d02,
                0x291702322c024f1c022f553a03154802304b2503181e02375d5203,
                0x5a010a3d021f14022401222d0703])
                      (.branch 78
                        (.leaf [
                0x562302163102150a020d02020538023f3902195b02504d02070102,
                0x24211e033d3202183e02141711030f09021f2225035d5a57035c364103,
                0x4f29022c5247031c37022f553a03302a2d03])
                        (.branch 71
                        (.leaf [
                0x1e39025b50020c090f03015402231102365c021631025502023e3802,
                0x25370248150224193f033a2f025a575d034f29023d173203304b5603,
                0x18010a0702221c1f030d28022a2d02])
                        (.leaf [
                0x5c3641030c090f033e182303543902070102505b02163102053802324d02,
                0x37112c03141f3a034b30250355524f035a575d03154802565902280d0203,
                0x292f022d2a020a1c02211e02223d1703193f2403])))))))))))))

private theorem ok_c10_1 :
    checkNatCert 94 sp2Diffs150 sp2Mask150
      0x3ef5ed92f7e7b7bef7f3f7a6 23 t_c10_1 = true := by
  decide

private def t_c10_2 : NatCert :=
  .branch 69 t_c10_0 t_c10_1

private theorem ok_c10_2 :
    checkNatCert 94 sp2Diffs150 sp2Mask150
      0x3ef5edb2f7e7b7bef7f3f7a6 23 t_c10_2 = true :=
  checkNatCert_branch_cand (by decide) (by decide) (by decide) (by decide)
    ok_c10_0 ok_c10_1

/-- Verified branch-and-bound certificate chunk `sp2_94_chunk_10`. -/
theorem sp2_94_chunk_10 :
    ∃ c : NatCert, checkNatCert 94 sp2Diffs150 sp2Mask150
      0x3ef5edb2f7e7b7bef7f3f7a6 23 c = true :=
  ⟨t_c10_2, ok_c10_2⟩

end ForbiddenDifferences
