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

/-!
# Branch-and-Bound Certificates for Table1 (Part 3)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table1_c8_0 : NatCert :=
  (.branch 54
    (.leaf [
      0x0b0a023814023c233303282902392030030302023d3e02210811030e1e02,
      0x1801130f020c1c2503])
    (.branch 41
      (.leaf [
        0x0a2302081121033f0e02373302381402300c020f18023d3c02031c1303,
        0x1d1e020b0202353e02])
      (.leaf [
        0x0f18280313230a03030202210811030e1e0503333202392030033e3f02,
        0x0c0b021c3525033d3c02141d2d03383702])))

private theorem ok_Table1_c8_0 :
    checkNatCert 65 sqDiffs75 sqMask75
      0xf3ed232b711add2c 13 t_Table1_c8_0 = true := by
  decide

private def t_Table1_c8_1 : NatCert :=
  (.branch 57
    (.branch 19
      (.leaf [
        0x3e3f022602023332021f0602250c023c0b021a11021d362d03182802,
        0x0d0121010e1e0503])
      (.branch 50
        (.leaf [
          0x0b3c022111020203020f1f28030637023e3f021e05021d142d03181702,
          0x0d26020c251c03231a0a03])
        (.leaf [
          0x33233c030e1e05033f3e021d362d032111020203020f1f2803181702,
          0x140b020d26021a0a021c250c03063702])))
    (.branch 12
      (.branch 53
        (.leaf [
          0x230a1a03383c022017020f061f03141d2d03293202263f02213a02,
          0x0233021828021337020e1e0503])
        (.leaf [
          0x0f182803383c02201f021d142d0329320236263f033302023e3a02211102,
          0x1713023706020e1e05031a230a03]))
      (.branch 15
        (.leaf [
          0x0d0129320236263f033e3a021d2d14032111080302030220173003,
          0x3d3c02230a1a03373802251c35031e051503])
        (.branch 54
          (.leaf [
            0x1e15020a06021f382803020b023e3d02211108031c13030320173003,
            0x14013c18022529021a3323030e0d02])
          (.branch 62
            (.leaf [
              0x1e150503292d021f3828030a0b020e3202211108031c13030320173003,
              0x1d011418023c332303022602063702])
            (.branch 10
              (.leaf [
                0x1c253503293202180802020302263f021d2d140320173003213a02,
                0x3d3c023337021e051503110d02381f2803])
              (.branch 20
                (.leaf [
                0x1f28021c2535032932021108020203023c3d02263f0220173003213a02,
                0x371e0233231a030506020e0d02])
                (.branch 33
                  (.leaf [
                0x33231a031f3828030e0d021e051503020b022d3d02263f021c3502173002,
                0x3c01370602130302293202])
                  (.branch 28
                    (.leaf [
                0x1f3828030e0d021e051503020b022d3d02263f021108021730023a01,
                0x3c0137060233231a03293202])
                    (.branch 2
                      (.leaf [
                0x0d1d023713022932022535021808022d3d020e3f02172030033a01,
                0x233c02381f2803111a021e051503])
                      (.branch 30
                        (.leaf [
                0x1808022535023d2d02110d02283802263f021303023c0b0206013a01,
                0x33230229320217203003])
                        (.branch 17
                        (.leaf [
                0x292502333202050602261d022d3d020e3f02172030031303023c0b023a01,
                0x1f2302373802281802])
                        (.leaf [
                0x260d1d032535021808022d3d020e3f02172030031303023c0b023a01,
                0x1f38280329320237060233231a03051502])))))))))))))

private theorem ok_Table1_c8_1 :
    checkNatCert 65 sqDiffs75 sqMask75
      0xf7ed236bf5bafd6c 14 t_Table1_c8_1 = true := by
  decide

private def t_Table1_c8_2 : NatCert :=
  .branch 22 t_Table1_c8_0 t_Table1_c8_1

private theorem ok_Table1_c8_2 :
    checkNatCert 65 sqDiffs75 sqMask75
      0xf7ed236bf5fafd6c 14 t_Table1_c8_2 = true :=
  checkNatCert_branch_cand (by decide) (by decide) (by decide) (by decide)
    ok_Table1_c8_0 ok_Table1_c8_1

private def t_Table1_c8_3 : NatCert :=
  (.branch 53
    (.branch 60
      (.leaf [
        0x1f0f28031a0a021337022905022232022a213a03172007031d142d03,
        0x0616020e1e27031b120203263f2f03])
      (.leaf [
        0x1b1202033b223203262f3f032a213a0317200703290502141d2d03,
        0x1f0616030e1e27030a13021a2333033738020f281803]))
    (.branch 54
      (.branch 20
        (.leaf [
          0x233c2c031f162f033b22023334021b0202202939032a2111031a3e02,
          0x280f02060a021e270e03170702])
        (.leaf [
          0x23132c031f162f033b22023834021b0202202939032a2111031a3e02,
          0x180f2803060a020e271e033c3302170702]))
      (.branch 42
        (.leaf [
          0x3b223203170702141d2d032039020e1e05031b1202033834023f3e02,
          0x2c3c0227370228180f0313230a031f2f1603])
        (.branch 14
          (.branch 60
            (.leaf [
              0x20390202011f162f032928021a11022622023713020607023a3e021b3402,
              0x21011d142d03])
            (.leaf [
              0x260202281802373802223b02203929031b34020607023a3e02211102,
              0x331a0223132c03161f2f03142d1d03]))
          (.branch 26
            (.leaf [
              0x262f3f03060202223b32031d142d033a390217200703290502383402,
              0x1213022c3c021821021f280f03372702])
            (.branch 6
              (.leaf [
                0x1713021d142d03223b3203332f0229392003271e021b34023a3e02121102,
                0x232c3c031821023f2602382802])
              (.branch 56
                (.leaf [
                0x171b02023302292002180f022c2d0223130a031211023f3e021e0502,
                0x223b3203211d023a1602262702])
                (.branch 31
                  (.leaf [
                0x2602023c2c023727023a3902130a021211023f3e02290502170702333402,
                0x2118022d141d033b223203])
                  (.leaf [
                0x1d142d033a390223130a03211102172007033334023f3e02290502,
                0x18280f031e2737032c3c0226162f031b1202033b223203])))))))))

private theorem ok_Table1_c8_3 :
    checkNatCert 65 sqDiffs75 sqMask75
      0xdffcb7cfeddec4e4 14 t_Table1_c8_3 = true := by
  decide

private def t_Table1_c8_4 : NatCert :=
  (.branch 54
    (.branch 60
      (.leaf [
        0x1a2a11030e1e27033034021f162f032122023929020d3e021514021b0202,
        0x280f02130a02251c02])
      (.branch 35
        (.leaf [
          0x3d3e0230340211212a03280f02251c02181402162f02151e021b02023b01,
          0x0e0d02392902])
        (.branch 61
          (.leaf [
            0x2a112103302f02160d02131c2c030e1e2703252902151402223b02330202,
            0x1b1f020a1a0228180f03])
          (.leaf [
            0x3034021f162f03253e02131c2c031e0e27033929021514020a3b021b0202,
            0x1a332a030d110228180f03222102]))))
    (.branch 57
      (.branch 27
        (.leaf [
          0x2c28023b223203230a02212a11032f33021d142d03253e020e1e0503,
          0x26160d03130f02273702183c02])
        (.branch 51
          (.leaf [
            0x2125021c132c031216021d142d033f3e020d1102281f023b0a020e1e0503,
            0x22011801262702])
          (.branch 19
            (.leaf [
              0x1a2a11032728023e0d02223b3203183c021e0e05031d2d022602023401,
              0x2521023f01162f1f03])
            (.branch 38
              (.leaf [
                0x2c233c031201112102181c0237013b3202142d020e1e05031a3e023401,
                0x0a011f0f2803])
              (.branch 14
                (.leaf [
                0x1d2d14031a2a11032322022c2802253e021f162f033b370234010201,
                0x21013c01181c02])
                (.branch 30
                  (.leaf [
                0x0d3e02230a0218280f0321112a03162f02142d023b32021202023401,
                0x2c3c023f01251c02])
                  (.branch 35
                    (.leaf [
                0x253e021d142d03160d0221112a0318280f0337013b320212020205013401,
                0x2f3f021c01])
                    (.branch 59
                      (.leaf [
                0x180f02111a2a031d142d033e2502161f2f0328270212020234010501,
                0x21010d011c2c02])
                      (.branch 24
                        (.leaf [
                0x112a022f3f022d2c023e25021a0a0227370222320212020205013401,
                0x161f020d1d02])
                        (.branch 63
                        (.leaf [
                0x1c25021d2d1403281f0f032c3c021a0a0227370222320212020234010501,
                0x21112a03160d02])
                        (.leaf [
                0x162f021d2d1403281f0f032c3c021a0a0227370222320212020234010501,
                0x251c0221112a030d3e02])))))))))))
      (.branch 59
        (.branch 48
          (.leaf [
            0x112a21031415021a3323030f182803253e3503121b02032905022d3d02,
            0x131c021d0d2603161f021e0e02])
          (.leaf [
            0x0e0d022726021d2d1403161f2f03112a21031b120203290502343d02,
            0x33231a032c131c03151e023e253503180f2803]))
        (.branch 30
          (.leaf [
            0x110d023e3f022d14021b1202032a213a0329320223130a032c30023c3d02,
            0x262f16033433021c253503180f2803])
          (.branch 38
            (.branch 55
              (.leaf [
                0x28180f033c3d02231a0a032d14020e1202150502343002293202211102,
                0x1f1b023a3e022c351c03])
              (.leaf [
                0x1b1f021112021a3e021314020e0a022d3d02150502293202343002213a02,
                0x180f28032c351c0323333c03]))
            (.branch 13
              (.branch 51
                (.leaf [
                0x1c253503150502122202281f022730022d3d02130a02213a021b3f02,
                0x2c012901181402])
                (.branch 44
                  (.leaf [
                0x2232022905023f2f021f0f02151402212a3a03343d021a0a02372702,
                0x180125011b120203])
                  (.branch 61
                    (.leaf [
                0x212a3a031c2535032730021b1202032232021337021505022f3f02,
                0x2901281f0f03181402231a0a03])
                    (.leaf [
                0x183c02343002231a0a031b1202032232022737021505022f3f02212a3a03,
                0x2d2902281f0f03251c3503141302]))))
              (.branch 51
                (.leaf [
                0x1135022d141d033e3d02273002163a020e0a021222021b3f02150502,
                0x131c2c03252902211802281f02])
                (.branch 62
                  (.leaf [
                0x21112a030e0a02183c021f162f03222302150502121b0203303402273702,
                0x322902132c1c03280f02141d2d03])
                  (.branch 44
                    (.leaf [
                0x212a3a033f2f022925020f18020e0a02141d021b120203273702343d02,
                0x1a1102161f02150502223202])
                    (.branch 19
                      (.leaf [
                0x343d02212a3a030e3f022535023027022d1d02183c023222021b0202,
                0x1f162f03111a02292802150502])
                      (.leaf [
                0x231a0a033430020e3f02212a3a033c3d022232021511021b120203273702,
                0x2f161f03052902251c35031d2d140318280f03])))))))))))

private theorem ok_Table1_c8_4 :
    checkNatCert 65 sqDiffs75 sqMask75
      0xfefdb7eefd7ee424 14 t_Table1_c8_4 = true := by
  decide

private def t_Table1_c8_5 : NatCert :=
  (.branch 22
    (.branch 61
      (.leaf [
        0x2a33022925022030020b021b0321081103270e1e03143802223b02,
        0x0f1802282c02230a021c130303])
      (.leaf [
        0x082c023430023814020b021b03212a1103270e1e03223b02253e02,
        0x0f1828033c3302392029031c030223130a03]))
    (.branch 23
      (.branch 61
        (.leaf [
          0x0302022529022108021f382f030b0a021514022c1c021e2202110d02,
          0x331a2303062a02280f02])
        (.leaf [
          0x392902112108031f382f030334020b0a02151402251c021e22023e0d02,
          0x331a2a03232c3c03280f02060202]))
      (.branch 19
        (.leaf [
          0x020b1b0339202903182108032515022a0602302f023e1a02110d02223b02,
          0x3d3c023433021f3828030e1e2703])
        (.branch 42
          (.branch 37
            (.leaf [
              0x221e023c3d020b1402303920031f382f030302022c08020a3b020e0d02,
              0x341b0227230218280f03])
            (.leaf [
              0x18280f03343d02141502393020031f382f030302022c0802223b023e0d02,
              0x3c0b021c1b02270e1e030a2302]))
          (.branch 31
            (.leaf [
              0x1115020334022c3c021a0a023302023027020b14020e0d023929023b2202,
              0x1c2502210818033e3d02])
            (.branch 24
              (.leaf [
                0x020b1b03270e1e03382f02392029033403023e3d02223b020a0602110d02,
                0x231a3303152502302c02])
              (.branch 51
                (.leaf [
                0x151e02112108032829022703023e3d02223b023814020e0d020a0602,
                0x2c011c2502392030030b1b02])
                (.branch 11
                  (.leaf [
                0x392029032108021a23021115020e0d022838021c0302343d02223b020601,
                0x2c3002271e02253e02])
                  (.branch 40
                    (.leaf [
                0x221e021c2002340302211108030e0d023c3b02020602302f02151402,
                0x1b01393d021a0a23033e2502])
                    (.leaf [
                0x11210803343d02392029030302023e0d02223b02302f02060f02381402,
                0x1a0a02251502233c2c031e0e27031c1b02]))))))))))

private theorem ok_Table1_c8_5 :
    checkNatCert 65 sqDiffs75 sqMask75
      0x7b1997afddfaed4c 14 t_Table1_c8_5 = true := by
  decide

private def t_Table1_c8_6 : NatCert :=
  (.branch 41
    (.branch 22
      (.leaf [
        0x2c30021c1802233302223b021e1d023f0e02210811033e3d02343802,
        0x2737023501130302])
      (.branch 30
        (.leaf [
          0x213a02131c03031730023f3b022333021112020d26023e3d023438020601,
          0x2c3502180802])
        (.branch 61
          (.leaf [
            0x1303020e3f022717300323331a032c1c35033b3a023738021f0602111502,
            0x221202261d0d0321180803])
          (.leaf [
            0x0e3f02131c0303231a3303211808033e3a023438021f0602111502,
            0x2c3502373b02260d1d0322120227173003]))))
    (.branch 22
      (.branch 40
        (.leaf [
          0x37013323022030023908021c1303033b3f0221112a031e0e05033d3402,
          0x2d1d02353e2503223202])
        (.leaf [
          0x081802393020031c3525032703021d2d023e3f0221112a030e1e0503,
          0x3b2202343d02132c2303333202373802]))
      (.branch 53
        (.leaf [
          0x261d0d03212a3a031312021e1505033b2232030e3f022703023d2d02,
          0x0637021720300333231a031808021f382803])
        (.branch 33
          (.branch 18
            (.leaf [
              0x3e3f02381f280333231a03260d023915023b32022c1c020506023d2d02,
              0x1e370203340227301703])
            (.leaf [
              0x1f38280323331a033e3f02260d023915023b320213031c030506023d2d02,
              0x1e37022c01270e1703303402]))
          (.branch 44
            (.branch 30
              (.leaf [
                0x3b3f023e3d0238013332022625023920022a0602171802111202340302,
                0x3a010d01])
              (.branch 18
                (.leaf [
                0x373802332a1a03060502343d021525021f2002260d1d03270302171802,
                0x3e3f02393a023b3202])
                (.leaf [
                0x2a1a11033b322203060502393d021525021f2002260d1d03343302171802,
                0x0327023738023e3a020e3f02])))
            (.branch 14
              (.leaf [
                0x3d3e023706021c130303381f2803392030031115023b22021808021d2d02,
                0x34011a3323032a3a02252602])
              (.branch 39
                (.leaf [
                0x1c20023d34023b322203381f020818020605021213023e3f021d2d02,
                0x2a331a03393a02152502110d02])
                (.branch 57
                  (.leaf [
                0x1317021c2502111202223b32033e3f020334021828020605021d2d02,
                0x1e37021a332a03260d02231f02])
                  (.branch 19
                    (.leaf [
                0x050602152502263f023e3a02223b32031f3828033020020818023d2d02,
                0x1e012a1a11033433020d1d02])
                    (.leaf [
                0x1f3828033403021112021e150503223b32033e3f023d2d02180802,
                0x0637021a332303261d0d031c25022a3a0217203003]))))))))))

private theorem ok_Table1_c8_6 :
    checkNatCert 65 sqDiffs75 sqMask75
      0xefbd37eff5ee6168 14 t_Table1_c8_6 = true := by
  decide

private def t_Table1_c8_7 : NatCert :=
  (.branch 22
    (.branch 44
      (.leaf [
        0x29392003141d023e25022232021b3f023b0a0221112a033302020e1e0503,
        0x032702373802343d02180f02])
      (.branch 51
        (.leaf [
          0x1c03023e3d02210811031e0e0503130a02273002223b022838023f1b02,
          0x392920032535021801141d2d03])
        (.branch 27
          (.leaf [
            0x18280f03142d1d03253502292a023d3e02392030030e1e0503270302,
            0x3c013837022111080313230a03223b3203])
          (.leaf [
            0x23130a033f3e023920300321110803141d2d031e0e0503292a02030202,
            0x38340235251c033d3c0227370218280f033b223203]))))
    (.branch 28
      (.branch 14
        (.leaf [
          0x2322023b37023d2d023430021a3e0229280226020215140221110803,
          0x333c02393a02381f2f032a0602])
        (.branch 41
          (.leaf [
            0x3b3a02343d021f060f030212023e0d022730170311210803151402,
            0x333702221e02383c02231a0a032f263f03])
          (.branch 51
            (.leaf [
              0x151e05031f382803263f02271730033e3d02060a02221202142d02,
              0x39013b3a020d0111210803])
            (.branch 8
              (.leaf [
                0x1f280f03273017031e0515032a3a020212023e0d02142d023b223203,
                0x063702231a0a03262f3f03383c023d3402])
              (.leaf [
                0x3d34021f280f031e1505030212023e0d0227301703142d023b223203,
                0x0637023a39022a112103383c02262f3f031a230a03])))))
      (.branch 51
        (.branch 20
          (.branch 33
            (.leaf [
              0x3930021f1e020506020d26022c35020a3b022829021b12023e3d02270302,
              0x17010e3f02])
            (.leaf [
              0x0e051e033e3525033b3a02221202110d02082c020a0602393d02270302,
              0x3f2602292802173020031b1f02]))
          (.branch 44
            (.leaf [
              0x260d1d031115021718023f1b023b3a021f38020a06023e3d02270302,
              0x2125021e050e0339292003122202])
            (.leaf [
              0x17273003210818033f1b023b3a020a06021f2838033d2d02130302,
              0x15110239202903261d0d031e0e0503122202253e3503])))
        (.branch 52
          (.branch 14
            (.leaf [
              0x2d1d022515022622021413021828021a3e023b37020602021f2f02,
              0x110802212a3a032c233c0329392003])
            (.branch 23
              (.branch 13
                (.leaf [
                0x0839020212022d14023f2f021a0a021f280f03232c3c03063702223202,
                0x213a2a032925021e150503])
                (.leaf [
                0x0212021d2d1403263f2f031a0a021f280f03223202232c3c03063702,
                0x212a11032925023908021e1505033a3e02]))
              (.branch 38
                (.leaf [
                0x391502060502183c022120021e37021413023b32023a3e02111202,
                0x2d29022c0802230a1a031f0f2803])
                (.branch 33
                  (.leaf [
                0x1f280f03230a1a03142d023b3c021539020212022932023f2f023e0d02,
                0x132c020605021e372703])
                  (.branch 30
                    (.leaf [
                0x2a0602130a2303142d02110d023b3202293920033e25021202023f2f02,
                0x3c013a012c0802180f2803])
                    (.branch 6
                      (.leaf [
                0x111a023e3a021312021525023b2232030d1d02293920032827023f2f02,
                0x232c3c03142d02081802])
                      (.branch 35
                        (.leaf [
                0x3e25020d1d0218280f031505023920022932023b37021202023f2f02,
                0x110802142d023a2a02])
                        (.branch 19
                        (.leaf [
                0x292d021d0d021f20023b322203183c023e25022827021505023f2f020201,
                0x3a01390802112a1a03])
                        (.leaf [
                0x293920033b2232030d1102281f0f031a0a023727021505023f2f02120202,
                0x1808023a2a021d2d14033e25022c3c02])))))))))
          (.branch 14
            (.branch 38
              (.leaf [
                0x3c3d023e35022d29023a3b02111502392030033706021a1b02130302,
                0x2c28023814021f230208211803])
              (.leaf [
                0x392920033c3d020637021115021a1b023b2202142d1d03302f02020302,
                0x381f28032c2313032a3a0221180803253e3503]))
            (.branch 40
              (.leaf [
                0x231a0a03262f3f03021b1203110d021e1505033c3d021303023b223203,
                0x173020030637021d2d14033e253503212a3a03390802])
              (.branch 57
                (.leaf [
                0x23130a031d142d03263f2f031f0f023e0d020605023b223203020302,
                0x181702111a2a032c3c021e2737032125021b1202])
                (.branch 17
                  (.leaf [
                0x1b3f021f2f380330172003180f022905023e3a020203023c3d023b223203,
                0x1e37270313232c032d141d03262502060a02])
                  (.branch 19
                    (.leaf [
                0x3d2d020602021e0515033027023b223203261d0d033e25350321180803,
                0x1f012f3f022a3a022920021b1a023c3802])
                    (.branch 44
                      (.leaf [
                0x151e0503212a3a033e3d02021b1203061f0f033b223203261d0d03270302,
                0x2925022f3f021720023837021814021a0a02])
                      (.branch 33
                        (.leaf [
                0x141502271730032d3d021b12021f060f03293202260d020203023e3502,
                0x2f3f023b37021e0502383c02231a0a03])
                        (.branch 20
                        (.leaf [
                0x1b12022a3a022905023c3d021f060f03260d020203023e2535030801,
                0x3f2f02271e3703231a0a03173020033b223203])
                        (.leaf [
                0x2d2902021b12031f060f033b223203261d0d032703023e253503180802,
                0x3d3c022f3f02383702231a0a031e150503173020032a3a02])))))))))))))

private theorem ok_Table1_c8_7 :
    checkNatCert 65 sqDiffs75 sqMask75
      0xffbdb7effdfee56c 15 t_Table1_c8_7 = true := by
  decide

private def t_Table1_c8_8 : NatCert :=
  .branch 11 t_Table1_c8_6 t_Table1_c8_7

private theorem ok_Table1_c8_8 :
    checkNatCert 65 sqDiffs75 sqMask75
      0xffbdb7effdfeed6c 15 t_Table1_c8_8 = true :=
  checkNatCert_branch_cand (by decide) (by decide) (by decide) (by decide)
    ok_Table1_c8_6 ok_Table1_c8_7

private def t_Table1_c8_9 : NatCert :=
  .branch 54 t_Table1_c8_5 t_Table1_c8_8

private theorem ok_Table1_c8_9 :
    checkNatCert 65 sqDiffs75 sqMask75
      0xfffdb7effdfeed6c 15 t_Table1_c8_9 = true :=
  checkNatCert_branch_cand (by decide) (by decide) (by decide) (by decide)
    ok_Table1_c8_5 ok_Table1_c8_8

private def t_Table1_c8_10 : NatCert :=
  .branch 7 t_Table1_c8_4 t_Table1_c8_9

private theorem ok_Table1_c8_10 :
    checkNatCert 65 sqDiffs75 sqMask75
      0xfffdb7effdfeedec 15 t_Table1_c8_10 = true :=
  checkNatCert_branch_cand (by decide) (by decide) (by decide) (by decide)
    ok_Table1_c8_4 ok_Table1_c8_9

private def t_Table1_c8_11 : NatCert :=
  .branch 12 t_Table1_c8_3 t_Table1_c8_10

private theorem ok_Table1_c8_11 :
    checkNatCert 65 sqDiffs75 sqMask75
      0xfffdb7effdfefdec 15 t_Table1_c8_11 = true :=
  checkNatCert_branch_cand (by decide) (by decide) (by decide) (by decide)
    ok_Table1_c8_3 ok_Table1_c8_10

private def t_Table1_c8_12 : NatCert :=
  .branch 43 t_Table1_c8_2 t_Table1_c8_11

private theorem ok_Table1_c8_12 :
    checkNatCert 65 sqDiffs75 sqMask75
      0xfffdbfeffdfefdec 15 t_Table1_c8_12 = true :=
  checkNatCert_branch_cand (by decide) (by decide) (by decide) (by decide)
    ok_Table1_c8_2 ok_Table1_c8_11

/-- Verified branch-and-bound certificate chunk `Table1_65_chunk_8`. -/
theorem Table1_65_chunk_8 :
    ∃ c : NatCert, checkNatCert 65 sqDiffs75 sqMask75
      0xfffdbfeffdfefdec 15 c = true :=
  ⟨t_Table1_c8_12, ok_Table1_c8_12⟩

end ForbiddenDifferences
