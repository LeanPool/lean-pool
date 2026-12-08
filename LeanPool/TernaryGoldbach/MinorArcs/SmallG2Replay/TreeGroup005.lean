/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup002
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup003
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup004
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1953125000000000000000000000`. -/
def branch2700 : Tr ℤ :=
  (Tr.node (1953125000000000000000000000) (Tr.node (-1170960187353629976580796252) .nil .nil)
    (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2701 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969696) .nil .nil) (Tr.node (0) (Tr.node
    (-699300699300699300699300699) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2098321342925659472422062350`. -/
def branch2702 : Tr ℤ :=
  (Tr.node (-2098321342925659472422062350) (Tr.node (946969696969696969696969696) .nil .nil)
    (Tr.node (0) (Tr.node (-768049155145929339477726574) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `9967644243144686318560282413`. -/
def branch2703 : Tr ℤ :=
  (Tr.node (9967644243144686318560282413) (Tr.node (-4245664315108759553203997651) (Tr.node (0)
    (Tr.node (0) branch2461 branch2356) (Tr.node (0) branch2696 branch2579)) (Tr.node (0)
    (Tr.node (-2518315018315018315018315020) branch2697 branch2580) (Tr.node (0) branch2698
    branch2463))) (Tr.node (0) (Tr.node (4354056437389770723104056439) (Tr.node
    (2459490740740740740740740742) branch2699 branch2581) (Tr.node (0) branch2700 branch2582))
    (Tr.node (0) (Tr.node (-3055555555555555555555555556) branch2701 branch2583) (Tr.node (0)
    branch2702 branch2465))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1275510204081632653061224490`. -/
def branch2704 : Tr ℤ :=
  (Tr.node (1275510204081632653061224490) (Tr.node (-1002004008016032064128256513) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1736111111111111111111111111`. -/
def branch2705 : Tr ℤ :=
  (Tr.node (-1736111111111111111111111111) (Tr.node (1041666666666666666666666666) .nil .nil)
    (Tr.node (0) (Tr.node (-723589001447178002894356005) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1984126984126984126984126984`. -/
def branch2706 : Tr ℤ :=
  (Tr.node (-1984126984126984126984126984) (Tr.node (-868055555555555555555555555) .nil .nil)
    (Tr.node (0) (Tr.node (568181818181818181818181818) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1644736842105263157894736842`. -/
def branch2707 : Tr ℤ :=
  (Tr.node (1644736842105263157894736842) (Tr.node (859106529209621993127147766) .nil .nil)
    (Tr.node (0) (Tr.node (589622641509433962264150943) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2708 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-5900167084377610693400167086) (Tr.node (-2976190476190476190476190478)
    (Tr.node (-2536231884057971014492753624) branch2704 branch2585) (Tr.node (0) branch2705
    branch1937)) (Tr.node (0) (Tr.node (-3038194444444444444444444445) branch2586 branch2587)
    (Tr.node (0) branch2706 branch2469))) (Tr.node (0) (Tr.node (4666832010582010582010582012)
    (Tr.node (-2314814814814814814814814816) branch2707 branch2588) (Tr.node (0) branch2693
    branch2471)) (Tr.node (0) (Tr.node (3125000000000000000000000001) branch2589 branch2590)
    (Tr.node (0) branch2591 branch1566))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1785714285714285714285714285`. -/
def branch2709 : Tr ℤ :=
  (Tr.node (1785714285714285714285714285) (Tr.node (976562500000000000000000000) .nil .nil)
    (Tr.node (0) (Tr.node (534188034188034188034188034) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2710 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1048218029350104821802935010) .nil .nil) (Tr.node (0) (Tr.node
    (566893424036281179138321995) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2388535031847133757961783439`. -/
def branch2711 : Tr ℤ :=
  (Tr.node (-2388535031847133757961783439) .nil (Tr.node (0) (Tr.node
    (651041666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1420454545454545454545454545`. -/
def branch2712 : Tr ℤ :=
  (Tr.node (1420454545454545454545454545) (Tr.node (841750841750841750841750841) .nil .nil)
    (Tr.node (0) (Tr.node (500000000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1829268292682926829268292683`. -/
def branch2713 : Tr ℤ :=
  (Tr.node (-1829268292682926829268292683) (Tr.node (811688311688311688311688311) .nil .nil)
    (Tr.node (0) (Tr.node (-697350069735006973500697350) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2068557919621749408983451537`. -/
def branch2714 : Tr ℤ :=
  (Tr.node (-2068557919621749408983451537) (Tr.node (1152073732718894009216589861) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2715 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5704365079365079365079365082) (Tr.node (0) (Tr.node
    (2480158730158730158730158730) branch1568 branch2593) (Tr.node (0) branch2709 branch2595))
    (Tr.node (0) (Tr.node (2741228070175438596491228070) branch2710 branch2596) (Tr.node (0)
    branch2711 branch2476))) (Tr.node (0) (Tr.node (-3835978835978835978835978839) (Tr.node
    (2278645833333333333333333334) branch2712 branch2597) (Tr.node (0) branch2370 branch2598))
    (Tr.node (0) (Tr.node (0) branch2713 branch2600) (Tr.node (0) branch2714 branch2479))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2716 : Tr ℤ :=
  (Tr.node (0) .nil (Tr.node (0) (Tr.node (599520383693045563549160671) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2717 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1234567901234567901234567901) .nil .nil) (Tr.node (0) (Tr.node
    (-756429652042360060514372163) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1637554585152838427947598253`. -/
def branch2718 : Tr ℤ :=
  (Tr.node (-1637554585152838427947598253) (Tr.node (-694444444444444444444444444) .nil .nil)
    (Tr.node (0) (Tr.node (-674763832658569500674763832) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1953125000000000000000000000`. -/
def branch2719 : Tr ℤ :=
  (Tr.node (1953125000000000000000000000) .nil (Tr.node (0) (Tr.node
    (-496031746031746031746031746) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1893939393939393939393939393`. -/
def branch2720 : Tr ℤ :=
  (Tr.node (1893939393939393939393939393) (Tr.node (915750915750915750915750915) .nil .nil)
    (Tr.node (0) (Tr.node (649350649350649350649350649) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2721 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-4913076341647770219198790630) (Tr.node (-4402281746031746031746031747)
    (Tr.node (-2492877492877492877492877493) branch2481 branch2602) (Tr.node (0) branch2716
    branch2603)) (Tr.node (0) (Tr.node (0) branch2482 branch2604) (Tr.node (0) branch2717
    branch2483))) (Tr.node (0) (Tr.node (-3238953238953238953238953241) (Tr.node
    (2604166666666666666666666668) branch2718 branch1748) (Tr.node (0) branch2719 branch2485))
    (Tr.node (0) (Tr.node (-3321256038647342995169082127) branch2720 branch1662) (Tr.node (0)
    branch2605 branch2487))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1302083333333333333333333334`. -/
def branch2722 : Tr ℤ :=
  (Tr.node (1302083333333333333333333334) (Tr.node (-990099009900990099009900990) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2723 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1133786848072562358276643990) .nil .nil) (Tr.node (0) (Tr.node
    (625000000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1728110599078341013824884793`. -/
def branch2724 : Tr ℤ :=
  (Tr.node (-1728110599078341013824884793) .nil (Tr.node (0) (Tr.node
    (651041666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `2016129032258064516129032258`. -/
def branch2725 : Tr ℤ :=
  (Tr.node (2016129032258064516129032258) (Tr.node (1136363636363636363636363636) .nil .nil)
    (Tr.node (0) (Tr.node (563063063063063063063063063) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333333`. -/
def branch2726 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333333) (Tr.node (-1022494887525562372188139059) .nil .nil)
    (Tr.node (0) (Tr.node (-671140939597315436241610738) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2218934911242603550295857988`. -/
def branch2727 : Tr ℤ :=
  (Tr.node (-2218934911242603550295857988) (Tr.node (880281690140845070422535211) .nil .nil)
    (Tr.node (0) (Tr.node (-734214390602055800293685756) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1860119047619047619047619048`. -/
def branch2728 : Tr ℤ :=
  (Tr.node (-1860119047619047619047619048) (Tr.node (1054852320675105485232067510) .nil .nil)
    (Tr.node (0) (Tr.node (-770416024653312788906009244) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-7539391043058497589829081117`. -/
def branch2729 : Tr ℤ :=
  (Tr.node (-7539391043058497589829081117) (Tr.node (0) (Tr.node (-2662907268170426065162907268)
    (Tr.node (-2410468319559228650137741048) branch2722 branch2607) (Tr.node (0) branch2723
    branch2608)) (Tr.node (0) (Tr.node (2951388888888888888888888889) branch2724 branch2610)
    (Tr.node (0) branch2725 branch2491))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1909722222222222222222222223) branch2726 branch2380) (Tr.node (0) branch2727 branch2611))
    (Tr.node (0) (Tr.node (3472222222222222222222222223) branch2612 branch2535) (Tr.node (0)
    branch2728 branch2495))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1409774436090225563909774436`. -/
def branch2730 : Tr ℤ :=
  (Tr.node (1409774436090225563909774436) (Tr.node (753012048192771084337349397) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1785714285714285714285714285`. -/
def branch2731 : Tr ℤ :=
  (Tr.node (1785714285714285714285714285) (Tr.node (-1075268817204301075268817204) .nil .nil)
    (Tr.node (0) (Tr.node (631313131313131313131313131) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2732 : Tr ℤ :=
  (Tr.node (0) .nil (Tr.node (0) (Tr.node (700280112044817927170868347) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1666666666666666666666666667`. -/
def branch2733 : Tr ℤ :=
  (Tr.node (-1666666666666666666666666667) .nil (Tr.node (0) (Tr.node
    (508130081300813008130081300) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `2314814814814814814814814814`. -/
def branch2734 : Tr ℤ :=
  (Tr.node (2314814814814814814814814814) .nil (Tr.node (0) (Tr.node
    (617283950617283950617283950) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333334`. -/
def branch2735 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333334) (Tr.node (-744047619047619047619047619) .nil .nil)
    (Tr.node (0) (Tr.node (-709219858156028368794326241) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2736 : Tr ℤ :=
  (Tr.node (0) (Tr.node (7772499034834561150350624038) (Tr.node (-3522837706511175898931000973)
    (Tr.node (0) branch2730 branch2615) (Tr.node (0) branch2498 branch2616)) (Tr.node (0)
    (Tr.node (3038194444444444444444444445) branch2731 branch2617) (Tr.node (0) branch2732
    branch2500))) (Tr.node (0) (Tr.node (5067791005291005291005291005) (Tr.node
    (-2362542955326460481099656358) branch2733 branch2618) (Tr.node (0) branch2734 branch1852))
    (Tr.node (0) (Tr.node (3551136363636363636363636365) branch2735 branch2620) (Tr.node (0)
    branch2621 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `11562956698107433632914687183`. -/
def branch2737 : Tr ℤ :=
  (Tr.node (11562956698107433632914687183) (Tr.node (-14329957819513570215805346644) (Tr.node
    (-11065325471809584581336721295) (Tr.node (12289558399451847493203254531) branch2630
    branch2637) (Tr.node (0) branch2644 branch2653)) (Tr.node (0) (Tr.node
    (-9705777329492244150807066643) branch2661 branch2670) (Tr.node (0) branch2676 branch2682)))
    (Tr.node (0) (Tr.node (-12328417721827547569679017769) (Tr.node
    (-7255185196047980041033968895) branch2688 branch2695) (Tr.node (0) branch2703 branch2708))
    (Tr.node (0) (Tr.node (0) branch2715 branch2721) (Tr.node (0) branch2729 branch2736))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1266891891891891891891891892`. -/
def branch2738 : Tr ℤ :=
  (Tr.node (1266891891891891891891891892) (Tr.node (-651041666666666666666666666) .nil .nil)
    (Tr.node (0) (Tr.node (541125541125541125541125541) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2739 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-600961538461538461538461538) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-868055555555555555555555555) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1620370370370370370370370371`. -/
def branch2740 : Tr ℤ :=
  (Tr.node (1620370370370370370370370371) (Tr.node (899280575539568345323741007) .nil .nil)
    (Tr.node (0) (Tr.node (694444444444444444444444444) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2741 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-425170068027210884353741496) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-919117647058823529411764705) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2742 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1644736842105263157894736842) (Tr.node (534188034188034188034188034)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (668449197860962566844919786) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2743 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1344086021505376344086021505) (Tr.node (-365497076023391812865497076)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2744 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1373626373626373626373626373) (Tr.node (-637755102040816326530612244)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (786163522012578616352201257) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4910650007278296751980962509`. -/
def branch2745 : Tr ℤ :=
  (Tr.node (-4910650007278296751980962509) (Tr.node (0) (Tr.node (-2371651785714285714285714287)
    (Tr.node (-2314814814814814814814814814) branch2738 branch2503) (Tr.node (0) branch2624
    branch2739)) (Tr.node (0) (Tr.node (-2387152777777777777777777779) branch2625 branch2302)
    (Tr.node (0) branch2740 branch2741))) (Tr.node (0) (Tr.node (3455687830687830687830687833)
    (Tr.node (-2046130952380952380952380953) branch2627 branch2506) (Tr.node (0) branch1759
    branch2742)) (Tr.node (0) (Tr.node (3279320987654320987654320988) branch2628 branch2743)
    (Tr.node (0) branch2629 branch2744))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `2042483660130718954248366013`. -/
def branch2746 : Tr ℤ :=
  (Tr.node (2042483660130718954248366013) (Tr.node (1016260162601626016260162601) .nil .nil)
    (Tr.node (0) (Tr.node (-753012048192771084337349397) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2747 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1217532467532467532467532468) (Tr.node (-631313131313131313131313131)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2748 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1262626262626262626262626262) (Tr.node (-462962962962962962962962962)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-905797101449275362318840579) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2749 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1262626262626262626262626262) (Tr.node (563063063063063063063063063)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (641025641025641025641025641) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2750 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1302083333333333333333333334) (Tr.node (-434027777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-961538461538461538461538461) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2751 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-4298941798941798941798941800) (Tr.node (3641917293233082706766917293)
    (Tr.node (-1909722222222222222222222223) branch2396 branch2509) (Tr.node (0) branch2631
    branch2511)) (Tr.node (0) (Tr.node (0) branch2632 branch2513) (Tr.node (0) branch2746
    branch2747))) (Tr.node (0) (Tr.node (-3386656746031746031746031748) (Tr.node (0) branch2634
    branch2514) (Tr.node (0) branch2398 branch2748)) (Tr.node (0) (Tr.node
    (2728174603174603174603174603) branch2635 branch2749) (Tr.node (0) branch2636 branch2750))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1488095238095238095238095238`. -/
def branch2752 : Tr ℤ :=
  (Tr.node (-1488095238095238095238095238) (Tr.node (-694444444444444444444444444) .nil .nil)
    (Tr.node (0) (Tr.node (490196078431372549019607843) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2753 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1582278481012658227848101265) (Tr.node (502008032128514056224899598)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1869658119658119658119658120`. -/
def branch2754 : Tr ℤ :=
  (Tr.node (-1869658119658119658119658120) (Tr.node (-1213592233009708737864077669) .nil .nil)
    (Tr.node (0) (Tr.node (-462962962962962962962962962) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2755 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (598086124401913875598086124) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (850340136054421768707482993) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2756 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1666666666666666666666666666) (Tr.node (461254612546125461254612546)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (816993464052287581699346405) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2757 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-992063492063492063492063492) (Tr.node (516528925619834710743801652)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2758 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1157407407407407407407407407) (Tr.node (-641025641025641025641025641)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (714285714285714285714285714) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-5456130583881174779673398141`. -/
def branch2759 : Tr ℤ :=
  (Tr.node (-5456130583881174779673398141) (Tr.node (5614803791887125220458553793) (Tr.node
    (2976190476190476190476190477) (Tr.node (2083333333333333333333333334) branch2752 branch2519)
    (Tr.node (0) branch2638 branch2753)) (Tr.node (0) (Tr.node (2856182795698924731182795700)
    branch2639 branch2520) (Tr.node (0) branch2754 branch2755))) (Tr.node (0) (Tr.node
    (3733465608465608465608465612) (Tr.node (2367424242424242424242424243) branch2641 branch2521)
    (Tr.node (0) branch2642 branch2756)) (Tr.node (0) (Tr.node (-2467105263157894736842105263)
    branch2523 branch2757) (Tr.node (0) branch2643 branch2758))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1536885245901639344262295082`. -/
def branch2760 : Tr ℤ :=
  (Tr.node (-1536885245901639344262295082) .nil (Tr.node (0) (Tr.node
    (-661375661375661375661375661) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2761 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-992063492063492063492063492) (Tr.node (555555555555555555555555555)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2762 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1250000000000000000000000000) .nil .nil) (Tr.node (0) (Tr.node
    (-939849624060150375939849624) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1893939393939393939393939394`. -/
def branch2763 : Tr ℤ :=
  (Tr.node (1893939393939393939393939394) (Tr.node (-1190476190476190476190476190) .nil .nil)
    (Tr.node (0) (Tr.node (644329896907216494845360824) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2764 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1543209876543209876543209876) (Tr.node (-621890547263681592039800995)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-563063063063063063063063063) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2765 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1543209876543209876543209876) (Tr.node (448028673835125448028673835)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (806451612903225806451612903) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2766 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1436781609195402298850574712) (Tr.node (-647668393782383419689119170)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-968992248062015503875968992) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2767 : Tr ℤ :=
  (Tr.node (0) (Tr.node (6449556995844589829552235570) (Tr.node (-3319597069597069597069597072)
    (Tr.node (-2170138888888888888888888889) branch2760 branch2525) (Tr.node (0) branch2646
    branch2761)) (Tr.node (0) (Tr.node (-2728174603174603174603174603) branch2647 branch2526)
    (Tr.node (0) branch2648 branch2762))) (Tr.node (0) (Tr.node (-3184248236331569664902998237)
    (Tr.node (-2291666666666666666666666667) branch2649 branch2527) (Tr.node (0) branch2763
    branch2764)) (Tr.node (0) (Tr.node (0) branch2651 branch2765) (Tr.node (0) branch2652
    branch2766))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2768 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-980392156862745098039215686) .nil .nil) (Tr.node (0) (Tr.node
    (-652741514360313315926892950) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2769 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1302083333333333333333333333) (Tr.node (-390625000000000000000000000)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (822368421052631578947368421) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2770 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1748251748251748251748251748) (Tr.node (-462962962962962962962962962)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2771 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-614250614250614250614250614) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (744047619047619047619047619) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2772 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1388888888888888888888888888) (Tr.node (555555555555555555555555555)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2773 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-950570342205323193916349809) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2774 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3821097883597883597883597887) (Tr.node (3295068027210884353741496599)
    (Tr.node (-2314814814814814814814814815) branch2768 branch2323) (Tr.node (0) branch2654
    branch2769)) (Tr.node (0) (Tr.node (2121913580246913580246913581) branch2655 branch2533)
    (Tr.node (0) branch2656 branch2770))) (Tr.node (0) (Tr.node (4340277777777777777777777777)
    (Tr.node (2393018018018018018018018018) branch2657 branch2534) (Tr.node (0) branch2658
    branch2771)) (Tr.node (0) (Tr.node (3255208333333333333333333334) branch2659 branch2772)
    (Tr.node (0) branch2660 branch2773))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1524390243902439024390243903`. -/
def branch2775 : Tr ℤ :=
  (Tr.node (-1524390243902439024390243903) (Tr.node (925925925925925925925925925) .nil .nil)
    (Tr.node (0) (Tr.node (-408496732026143790849673202) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2776 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1612903225806451612903225806) (Tr.node (578703703703703703703703703)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-595238095238095238095238095) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2777 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1096491228070175438596491228) (Tr.node (-632911392405063291139240506)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (850340136054421768707482993) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1757028112449799196787148595`. -/
def branch2778 : Tr ℤ :=
  (Tr.node (-1757028112449799196787148595) (Tr.node (886524822695035460992907801) .nil .nil)
    (Tr.node (0) (Tr.node (612745098039215686274509803) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2779 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1431297709923664122137404580) (Tr.node (-496031746031746031746031746)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2780 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-4497512721196931723247512725) (Tr.node (-3196649029982363315696649032)
    (Tr.node (2170138888888888888888888890) branch2775 branch2537) (Tr.node (0) branch2663
    branch2776)) (Tr.node (0) (Tr.node (0) branch2664 branch2540) (Tr.node (0) branch2665
    branch2777))) (Tr.node (0) (Tr.node (0) (Tr.node (2430555555555555555555555556) branch2666
    branch2541) (Tr.node (0) branch2778 branch2430)) (Tr.node (0) (Tr.node
    (-2678571428571428571428571430) branch2668 branch2543) (Tr.node (0) branch2669 branch2779))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1500000000000000000000000000`. -/
def branch2781 : Tr ℤ :=
  (Tr.node (-1500000000000000000000000000) (Tr.node (739644970414201183431952662) .nil .nil)
    (Tr.node (0) (Tr.node (-656167979002624671916010498) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2782 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1041666666666666666666666666) (Tr.node (558035714285714285714285714)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (816993464052287581699346405) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1893939393939393939393939394`. -/
def branch2783 : Tr ℤ :=
  (Tr.node (-1893939393939393939393939394) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1827485380116959064327485380`. -/
def branch2784 : Tr ℤ :=
  (Tr.node (1827485380116959064327485380) (Tr.node (1096491228070175438596491228) .nil .nil)
    (Tr.node (0) (Tr.node (694444444444444444444444444) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2785 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1157407407407407407407407407) (Tr.node (-617283950617283950617283950)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2786 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (534188034188034188034188034) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (833333333333333333333333333) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-6484526012826721904920247079`. -/
def branch2787 : Tr ℤ :=
  (Tr.node (-6484526012826721904920247079) (Tr.node (5518353174603174603174603178) (Tr.node
    (3265542328042328042328042329) (Tr.node (0) branch2781 branch2546) (Tr.node (0) branch2547
    branch2782)) (Tr.node (0) (Tr.node (-2546296296296296296296296298) branch2672 branch2549)
    (Tr.node (0) branch2783 branch2306))) (Tr.node (0) (Tr.node (-2853363567649281934996220711)
    (Tr.node (-2161949685534591194968553461) branch2673 branch2550) (Tr.node (0) branch2784
    branch2785)) (Tr.node (0) (Tr.node (0) branch2675 branch2552) (Tr.node (0) branch2553
    branch2786))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333333`. -/
def branch2788 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333333) (Tr.node (833333333333333333333333333) .nil .nil)
    (Tr.node (0) (Tr.node (603864734299516908212560386) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2789 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1488095238095238095238095238) (Tr.node (-378787878787878787878787878)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-889679715302491103202846975) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2790 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-588235294117647058823529411) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-841750841750841750841750841) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2791 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1368613138686131386861313868) (Tr.node (-636132315521628498727735368)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (706214689265536723163841807) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1620370370370370370370370371`. -/
def branch2792 : Tr ℤ :=
  (Tr.node (1620370370370370370370370371) (Tr.node (992063492063492063492063492) .nil .nil)
    (Tr.node (0) (Tr.node (555555555555555555555555555) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2793 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1288659793814432989690721649) (Tr.node (543478260869565217391304347)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-915750915750915750915750915) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2794 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1552795031055900621118012422) (Tr.node (-599520383693045563549160671)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (434027777777777777777777777) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2795 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1201923076923076923076923077) .nil .nil) (Tr.node (0) (Tr.node
    (892857142857142857142857142) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2796 : Tr ℤ :=
  (Tr.node (0) (Tr.node (6842439511025037340826814514) (Tr.node (0) (Tr.node
    (-2010233918128654970760233918) branch2788 branch2337) (Tr.node (0) branch2677 branch2789))
    (Tr.node (0) (Tr.node (-2794715447154471544715447155) branch2678 branch2790) (Tr.node (0)
    branch2679 branch2791))) (Tr.node (0) (Tr.node (-3371556956115779645191409900) (Tr.node
    (-2604166666666666666666666667) branch1564 branch2558) (Tr.node (0) branch2792 branch2793))
    (Tr.node (0) (Tr.node (-2840909090909090909090909093) branch2681 branch2794) (Tr.node (0)
    branch2560 branch2795))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1470588235294117647058823529`. -/
def branch2797 : Tr ℤ :=
  (Tr.node (-1470588235294117647058823529) (Tr.node (-978473581213307240704500978) .nil .nil)
    (Tr.node (0) (Tr.node (-422297297297297297297297297) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2798 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (548245614035087719298245614) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (651041666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1834381551362683438155136269`. -/
def branch2799 : Tr ℤ :=
  (Tr.node (-1834381551362683438155136269) (Tr.node (-1204819277108433734939759036) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2800 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1302083333333333333333333333) (Tr.node (-625782227784730913642052565)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-651041666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2801 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969696) .nil .nil) (Tr.node (0) (Tr.node
    (625000000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2802 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1116071428571428571428571428) (Tr.node (-590318772136953955135773317)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-846023688663282571912013536) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2803 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1383763837638376383763837638) (Tr.node (530785562632696390658174097)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-6187100748504257276187100752`. -/
def branch2804 : Tr ℤ :=
  (Tr.node (-6187100748504257276187100752) (Tr.node (-3697836661546338965693804405) (Tr.node (0)
    (Tr.node (2025462962962962962962962964) branch2797 branch2562) (Tr.node (0) branch2683
    branch2798)) (Tr.node (0) (Tr.node (0) branch2684 branch2564) (Tr.node (0) branch2799
    branch2800))) (Tr.node (0) (Tr.node (3890749007936507936507936510) (Tr.node
    (1818783068783068783068783069) branch2801 branch2565) (Tr.node (0) branch2685 branch2566))
    (Tr.node (0) (Tr.node (-2900843881856540084388185656) branch2686 branch2802) (Tr.node (0)
    branch2687 branch2803))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1388888888888888888888888889`. -/
def branch2805 : Tr ℤ :=
  (Tr.node (1388888888888888888888888889) (Tr.node (-612745098039215686274509803) .nil .nil)
    (Tr.node (0) (Tr.node (626566416040100250626566416) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2806 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-434027777777777777777777777) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (801282051282051282051282051) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1657196969696969696969696970`. -/
def branch2807 : Tr ℤ :=
  (Tr.node (1657196969696969696969696970) (Tr.node (919117647058823529411764705) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2808 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1344086021505376344086021505) (Tr.node (-434027777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-934579439252336448598130841) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2809 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1562500000000000000000000000) (Tr.node (-619578686493184634448574969)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (679347826086956521739130434) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2810 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1529051987767584097859327217) (Tr.node (-405844155844155844155844155)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (712250712250712250712250712) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2811 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-645161290322580645161290322) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (896057347670250896057347670) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2812 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-3138528138528138528138528139) (Tr.node
    (2213541666666666666666666667) branch2805 branch2570) (Tr.node (0) branch2690 branch2806))
    (Tr.node (0) (Tr.node (-2634099616858237547892720307) branch2691 branch2219) (Tr.node (0)
    branch2807 branch2808))) (Tr.node (0) (Tr.node (4666832010582010582010582011) (Tr.node
    (2480158730158730158730158730) branch2692 branch2572) (Tr.node (0) branch2693 branch2809))
    (Tr.node (0) (Tr.node (3255208333333333333333333335) branch2574 branch2810) (Tr.node (0)
    branch2694 branch2811))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2813 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1461988304093567251461988304) (Tr.node (-416666666666666666666666666)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (762195121951219512195121951) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `2003205128205128205128205128`. -/
def branch2814 : Tr ℤ :=
  (Tr.node (2003205128205128205128205128) (Tr.node (-1216545012165450121654501216) .nil .nil)
    (Tr.node (0) (Tr.node (710227272727272727272727272) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2815 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1096491228070175438596491228) (Tr.node (548245614035087719298245614)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (694444444444444444444444444) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2816 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1250000000000000000000000000) (Tr.node (-616522811344019728729963008)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-900900900900900900900900900) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2817 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1510574018126888217522658610) (Tr.node (493096646942800788954635108)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-578703703703703703703703703) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2818 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1275510204081632653061224490) .nil .nil) (Tr.node (0) (Tr.node
    (-694444444444444444444444444) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `9154721945847389021262985116`. -/
def branch2819 : Tr ℤ :=
  (Tr.node (9154721945847389021262985116) (Tr.node (-3049676660787771898883009998) (Tr.node (0)
    (Tr.node (0) branch2461 branch2356) (Tr.node (0) branch2696 branch2813)) (Tr.node (0)
    (Tr.node (-2518315018315018315018315020) branch2697 branch2580) (Tr.node (0) branch2814
    branch2815))) (Tr.node (0) (Tr.node (3891093474426807760141093477) (Tr.node
    (2459490740740740740740740742) branch2699 branch2581) (Tr.node (0) branch2700 branch2816))
    (Tr.node (0) (Tr.node (-2500000000000000000000000001) branch2701 branch2817) (Tr.node (0)
    branch2702 branch2818))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1275510204081632653061224490`. -/
def branch2820 : Tr ℤ :=
  (Tr.node (1275510204081632653061224490) (Tr.node (-1002004008016032064128256513) .nil .nil)
    (Tr.node (0) (Tr.node (496031746031746031746031746) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2821 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1628664495114006514657980456) (Tr.node (-610500610500610500610500610)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2822 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1488095238095238095238095238) (Tr.node (-385802469135802469135802469)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-914076782449725776965265082) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2823 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-946969696969696969696969696) (Tr.node (-598802395209580838323353293)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (793650793650793650793650793) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2824 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1302083333333333333333333334) (Tr.node (612745098039215686274509803)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2825 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-4675514543935596567175514546) (Tr.node (-3384687208216619981325863680)
    (Tr.node (-1992753623188405797101449277) branch2820 branch2585) (Tr.node (0) branch2705
    branch2821)) (Tr.node (0) (Tr.node (-3038194444444444444444444445) branch2586 branch2587)
    (Tr.node (0) branch2706 branch2469))) (Tr.node (0) (Tr.node (4666832010582010582010582012)
    (Tr.node (-2314814814814814814814814816) branch2707 branch2588) (Tr.node (0) branch2693
    branch2822)) (Tr.node (0) (Tr.node (3125000000000000000000000001) branch2589 branch2823)
    (Tr.node (0) branch2591 branch2824))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1225490196078431372549019608`. -/
def branch2826 : Tr ℤ :=
  (Tr.node (1225490196078431372549019608) .nil (Tr.node (0) (Tr.node
    (595238095238095238095238095) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2827 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1179245283018867924528301886) (Tr.node (-603136308805790108564535585)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (724637681159420289855072463) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1857749469214437367303609342`. -/
def branch2828 : Tr ℤ :=
  (Tr.node (-1857749469214437367303609342) .nil (Tr.node (0) (Tr.node
    (651041666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2829 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1041666666666666666666666666) (Tr.node (443262411347517730496453900)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (771604938271604938271604938) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2830 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1388888888888888888888888888) (Tr.node (558035714285714285714285714)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-952380952380952380952380952) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2831 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5287698412698412698412698416) (Tr.node (0) (Tr.node
    (2480158730158730158730158730) branch2826 branch2593) (Tr.node (0) branch2709 branch2827))
    (Tr.node (0) (Tr.node (2741228070175438596491228070) branch2710 branch2596) (Tr.node (0)
    branch2828 branch2476))) (Tr.node (0) (Tr.node (-2663139329805996472663139334) (Tr.node
    (2278645833333333333333333334) branch2712 branch2597) (Tr.node (0) branch2370 branch2598))
    (Tr.node (0) (Tr.node (0) branch2713 branch2829) (Tr.node (0) branch2714 branch2830))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1524390243902439024390243902`. -/
def branch2832 : Tr ℤ :=
  (Tr.node (1524390243902439024390243902) (Tr.node (-744047619047619047619047619) .nil .nil)
    (Tr.node (0) (Tr.node (617283950617283950617283950) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2833 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1618122977346278317152103559) (Tr.node (456204379562043795620437956)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-884955752212389380530973451) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2834 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1171875000000000000000000000) (Tr.node (595238095238095238095238095)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-578703703703703703703703703) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1519097222222222222222222223`. -/
def branch2835 : Tr ℤ :=
  (Tr.node (1519097222222222222222222223) .nil (Tr.node (0) (Tr.node
    (-496031746031746031746031746) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2836 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-621118012422360248447204968) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-910746812386156648451730418) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2837 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1388888888888888888888888888) (Tr.node (520833333333333333333333333)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2838 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1436781609195402298850574713) (Tr.node (-400641025641025641025641025)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-967117988394584139264990328) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2839 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-4711679993634880852925965710) (Tr.node (-4402281746031746031746031747)
    (Tr.node (-1958689458689458689458689459) branch2832 branch2602) (Tr.node (0) branch2716
    branch2833)) (Tr.node (0) (Tr.node (0) branch2482 branch2604) (Tr.node (0) branch2717
    branch2834))) (Tr.node (0) (Tr.node (-3098187473187473187473187475) (Tr.node
    (2604166666666666666666666668) branch2718 branch1748) (Tr.node (0) branch2835 branch2836))
    (Tr.node (0) (Tr.node (-2717391304347826086956521741) branch2720 branch2837) (Tr.node (0)
    branch2605 branch2838))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2840 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (566893424036281179138321995) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (657894736842105263157894736) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2841 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1157407407407407407407407407) (Tr.node (524109014675052410901467505)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (877192982456140350877192982) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1725838264299802761341222880`. -/
def branch2842 : Tr ℤ :=
  (Tr.node (-1725838264299802761341222880) (Tr.node (880281690140845070422535211) .nil .nil)
    (Tr.node (0) (Tr.node (-734214390602055800293685756) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2843 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-643500643500643500643500643) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (718390804597701149425287356) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-7748236155177419232560247657`. -/
def branch2844 : Tr ℤ :=
  (Tr.node (-7748236155177419232560247657) (Tr.node (0) (Tr.node (-3028404344193817878028404344)
    (Tr.node (-1893939393939393939393939396) branch2722 branch2607) (Tr.node (0) branch2723
    branch2840)) (Tr.node (0) (Tr.node (2951388888888888888888888889) branch2724 branch2610)
    (Tr.node (0) branch2725 branch2841))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1909722222222222222222222223) branch2726 branch2380) (Tr.node (0) branch2842 branch2611))
    (Tr.node (0) (Tr.node (3009259259259259259259259261) branch2612 branch2535) (Tr.node (0)
    branch2728 branch2843))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1409774436090225563909774436`. -/
def branch2845 : Tr ℤ :=
  (Tr.node (1409774436090225563909774436) (Tr.node (753012048192771084337349397) .nil .nil)
    (Tr.node (0) (Tr.node (-473484848484848484848484848) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2846 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1041666666666666666666666666) (Tr.node (578703703703703703703703703)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (833333333333333333333333333) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2847 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1483679525222551928783382789) (Tr.node (-588928150765606595995288574)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-520833333333333333333333333) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2848 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1136363636363636363636363637) (Tr.node (477099236641221374045801526)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (822368421052631578947368421) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1929012345679012345679012345`. -/
def branch2849 : Tr ℤ :=
  (Tr.node (1929012345679012345679012345) .nil (Tr.node (0) (Tr.node
    (617283950617283950617283950) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2850 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1730103806228373702422145328) (Tr.node (-624219725343320848938826466)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2851 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (617283950617283950617283950) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2852 : Tr ℤ :=
  (Tr.node (0) (Tr.node (7338471257056783372572846261) (Tr.node (-2955944282474894719792678978)
    (Tr.node (0) branch2845 branch2615) (Tr.node (0) branch2498 branch2846)) (Tr.node (0)
    (Tr.node (3038194444444444444444444445) branch2731 branch2847) (Tr.node (0) branch2732
    branch2848))) (Tr.node (0) (Tr.node (5067791005291005291005291005) (Tr.node
    (-2362542955326460481099656358) branch2733 branch2618) (Tr.node (0) branch2849 branch2850))
    (Tr.node (0) (Tr.node (3145292207792207792207792210) branch2735 branch2620) (Tr.node (0)
    branch2621 branch2851))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `7632489234936214797172611289`. -/
def branch2853 : Tr ℤ :=
  (Tr.node (7632489234936214797172611289) (Tr.node (-15446837403058412475761375873) (Tr.node
    (-10060482259069684718491154269) (Tr.node (10350333217837604991447852881) branch2745
    branch2751) (Tr.node (0) branch2759 branch2767)) (Tr.node (0) (Tr.node
    (-8299864071104729470386207732) branch2774 branch2780) (Tr.node (0) branch2787 branch2796)))
    (Tr.node (0) (Tr.node (-12975768623937703299672118085) (Tr.node
    (-8024195451665378515575300578) branch2804 branch2812) (Tr.node (0) branch2819 branch2825))
    (Tr.node (0) (Tr.node (0) branch2831 branch2839) (Tr.node (0) branch2844 branch2852))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2854 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1315789473684210526315789473) (Tr.node (527426160337552742616033755)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1620370370370370370370370371`. -/
def branch2855 : Tr ℤ :=
  (Tr.node (1620370370370370370370370371) (Tr.node (899280575539568345323741007) (Tr.node
    (-385802469135802469135802469) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (694444444444444444444444444) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2856 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-568181818181818181818181818) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (757575757575757575757575757) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2857 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1157407407407407407407407407) (Tr.node (-365497076023391812865497076)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2858 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1233552631578947368421052632) (Tr.node (534188034188034188034188034)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (668449197860962566844919786) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1736111111111111111111111111`. -/
def branch2859 : Tr ℤ :=
  (Tr.node (1736111111111111111111111111) (Tr.node (1157407407407407407407407407) (Tr.node
    (-548245614035087719298245614) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4710437193658225067393148889`. -/
def branch2860 : Tr ℤ :=
  (Tr.node (-4710437193658225067393148889) (Tr.node (0) (Tr.node (-2371651785714285714285714287)
    (Tr.node (-2025462962962962962962962963) branch2738 branch2503) (Tr.node (0) branch2624
    branch2739)) (Tr.node (0) (Tr.node (-2387152777777777777777777779) branch2625 branch2854)
    (Tr.node (0) branch2855 branch2741))) (Tr.node (0) (Tr.node (3455687830687830687830687833)
    (Tr.node (-2046130952380952380952380953) branch2627 branch2856) (Tr.node (0) branch2857
    branch2858)) (Tr.node (0) (Tr.node (2893518518518518518518518519) branch2628 branch2743)
    (Tr.node (0) branch2859 branch2744))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1585144927536231884057971016`. -/
def branch2861 : Tr ℤ :=
  (Tr.node (-1585144927536231884057971016) (Tr.node (850340136054421768707482993) .nil .nil)
    (Tr.node (0) (Tr.node (661375661375661375661375661) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2862 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666666) .nil .nil) (Tr.node (0) (Tr.node
    (730994152046783625730994152) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2863 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1086956521739130434782608695) (Tr.node (555555555555555555555555555)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (757575757575757575757575757) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `2042483660130718954248366013`. -/
def branch2864 : Tr ℤ :=
  (Tr.node (2042483660130718954248366013) (Tr.node (1016260162601626016260162601) (Tr.node
    (407166123778501628664495114) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-753012048192771084337349397) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2865 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1388888888888888888888888888) (Tr.node (-372023809523809523809523809)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-811688311688311688311688311) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1838235294117647058823529412`. -/
def branch2866 : Tr ℤ :=
  (Tr.node (1838235294117647058823529412) (Tr.node (0) (Tr.node (-534188034188034188034188034)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1685049019607843137254901963`. -/
def branch2867 : Tr ℤ :=
  (Tr.node (-1685049019607843137254901963) (Tr.node (0) (Tr.node (510204081632653061224489795)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-548245614035087719298245614) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2868 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-4122719994430520746310219995) (Tr.node (3276420217209690893901420217)
    (Tr.node (-1909722222222222222222222223) branch2396 branch2509) (Tr.node (0) branch2861
    branch2862)) (Tr.node (0) (Tr.node (0) branch2632 branch2863) (Tr.node (0) branch2864
    branch2747))) (Tr.node (0) (Tr.node (-2865823412698412698412698415) (Tr.node (0) branch2634
    branch2865) (Tr.node (0) branch2866 branch2748)) (Tr.node (0) (Tr.node
    (2728174603174603174603174603) branch2635 branch2749) (Tr.node (0) branch2867 branch2750))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2869 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (-560538116591928251121076233)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (744047619047619047619047619) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2870 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1186708860759493670886075949) (Tr.node (502008032128514056224899598)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1869658119658119658119658120`. -/
def branch2871 : Tr ℤ :=
  (Tr.node (-1869658119658119658119658120) (Tr.node (-1213592233009708737864077669) (Tr.node
    (-541125541125541125541125541) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2872 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1373626373626373626373626373) (Tr.node (534188034188034188034188034)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-520833333333333333333333333) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2873 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-531914893617021276595744680) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-730994152046783625730994152) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2874 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1250000000000000000000000000) (Tr.node (461254612546125461254612546)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (816993464052287581699346405) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-5369325028325619224117842585`. -/
def branch2875 : Tr ℤ :=
  (Tr.node (-5369325028325619224117842585) (Tr.node (5180776014109347442680776016) (Tr.node
    (3265542328042328042328042328) (Tr.node (1636904761904761904761904763) branch2752 branch2869)
    (Tr.node (0) branch2638 branch2870)) (Tr.node (0) (Tr.node (2856182795698924731182795700)
    branch2639 branch2520) (Tr.node (0) branch2871 branch2755))) (Tr.node (0) (Tr.node
    (3733465608465608465608465612) (Tr.node (2367424242424242424242424243) branch2641 branch2872)
    (Tr.node (0) branch2873 branch2874)) (Tr.node (0) (Tr.node (-2467105263157894736842105263)
    branch2523 branch2757) (Tr.node (0) branch2643 branch2758))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2876 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1344086021505376344086021505) (Tr.node (-390625000000000000000000000)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (661375661375661375661375661) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1620370370370370370370370371`. -/
def branch2877 : Tr ℤ :=
  (Tr.node (-1620370370370370370370370371) (Tr.node (1050420168067226890756302521) (Tr.node
    (438596491228070175438596491) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (541125541125541125541125541) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2878 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1275510204081632653061224489) (Tr.node (541125541125541125541125541)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (628140703517587939698492462) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `2083333333333333333333333333`. -/
def branch2879 : Tr ℤ :=
  (Tr.node (2083333333333333333333333333) (Tr.node (925925925925925925925925925) (Tr.node
    (-545851528384279475982532751) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-757575757575757575757575757) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2880 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-816993464052287581699346405) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2881 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1157407407407407407407407407) (Tr.node (-621890547263681592039800995)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-563063063063063063063063063) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1736111111111111111111111112`. -/
def branch2882 : Tr ℤ :=
  (Tr.node (-1736111111111111111111111112) (Tr.node (0) (Tr.node (484496124031007751937984496)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2883 : Tr ℤ :=
  (Tr.node (0) (Tr.node (6077533186320780305742711761) (Tr.node (-2785409035409035409035409038)
    (Tr.node (-2170138888888888888888888889) branch2760 branch2876) (Tr.node (0) branch2877
    branch2761)) (Tr.node (0) (Tr.node (-2232142857142857142857142857) branch2647 branch2878)
    (Tr.node (0) branch2879 branch2762))) (Tr.node (0) (Tr.node (-3184248236331569664902998237)
    (Tr.node (-2291666666666666666666666667) branch2649 branch2880) (Tr.node (0) branch2763
    branch2881)) (Tr.node (0) (Tr.node (0) branch2651 branch2765) (Tr.node (0) branch2882
    branch2766))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2884 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1136363636363636363636363636) (Tr.node (-559284116331096196868008948)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1535087719298245614035087720`. -/
def branch2885 : Tr ℤ :=
  (Tr.node (-1535087719298245614035087720) .nil (Tr.node (0) (Tr.node
    (672043010752688172043010752) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2886 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1068376068376068376068376068) (Tr.node (-580046403712296983758700696)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (718390804597701149425287356) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2887 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1207729468599033816425120772) (Tr.node (404530744336569579288025889)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (686813186813186813186813186) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2888 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1311188811188811188811188811) (Tr.node (-462962962962962962962962962)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1676245210727969348659003832`. -/
def branch2889 : Tr ℤ :=
  (Tr.node (-1676245210727969348659003832) (Tr.node (-1162790697674418604651162790) (Tr.node
    (462962962962962962962962962) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (545851528384279475982532751) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2053990610328638497652582160`. -/
def branch2890 : Tr ℤ :=
  (Tr.node (-2053990610328638497652582160) (Tr.node (-771604938271604938271604938) (Tr.node
    (514403292181069958847736625) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-764525993883792048929663608) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2891 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2744708994708994708994708999) (Tr.node (3295068027210884353741496599)
    (Tr.node (-1818783068783068783068783069) branch2768 branch2884) (Tr.node (0) branch2885
    branch2769)) (Tr.node (0) (Tr.node (2121913580246913580246913581) branch2655 branch2886)
    (Tr.node (0) branch2887 branch2888))) (Tr.node (0) (Tr.node (3893849206349206349206349206)
    (Tr.node (2393018018018018018018018018) branch2657 branch2534) (Tr.node (0) branch2889
    branch2771)) (Tr.node (0) (Tr.node (2821180555555555555555555557) branch2659 branch2772)
    (Tr.node (0) branch2890 branch2773))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2892 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-434027777777777777777777777) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-793650793650793650793650793) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2893 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1209677419354838709677419355) (Tr.node (578703703703703703703703703)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-595238095238095238095238095) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2894 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1461988304093567251461988304) (Tr.node (438596491228070175438596491)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (694444444444444444444444444) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1736111111111111111111111111`. -/
def branch2895 : Tr ℤ :=
  (Tr.node (1736111111111111111111111111) (Tr.node (-1231527093596059113300492610) (Tr.node
    (452898550724637681159420289) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2896 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-992063492063492063492063492) (Tr.node (548245614035087719298245614)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (609756097560975609756097560) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1757028112449799196787148595`. -/
def branch2897 : Tr ℤ :=
  (Tr.node (-1757028112449799196787148595) (Tr.node (886524822695035460992907801) (Tr.node
    (-535331905781584582441113490) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (612745098039215686274509803) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2898 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1275510204081632653061224490) .nil .nil) (Tr.node (0) (Tr.node
    (791139240506329113924050632) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1967592592592592592592592593`. -/
def branch2899 : Tr ℤ :=
  (Tr.node (1967592592592592592592592593) (Tr.node (1190476190476190476190476190) (Tr.node
    (415282392026578073089700996) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-773993808049535603715170278) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2900 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3956387180071390597706387184) (Tr.node (-2682245737801293356848912407)
    (Tr.node (2170138888888888888888888890) branch2775 branch2892) (Tr.node (0) branch2663
    branch2893)) (Tr.node (0) (Tr.node (0) branch2664 branch2894) (Tr.node (0) branch2895
    branch2777))) (Tr.node (0) (Tr.node (0) (Tr.node (2430555555555555555555555556) branch2666
    branch2896) (Tr.node (0) branch2897 branch2898)) (Tr.node (0) (Tr.node
    (-2168367346938775510204081635) branch2668 branch2543) (Tr.node (0) branch2899 branch2779))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2901 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1096491228070175438596491228) (Tr.node (420875420875420875420875420)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (686813186813186813186813186) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1350308641975308641975308642`. -/
def branch2902 : Tr ℤ :=
  (Tr.node (1350308641975308641975308642) (Tr.node (-1131221719457013574660633484) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1893939393939393939393939394`. -/
def branch2903 : Tr ℤ :=
  (Tr.node (-1893939393939393939393939394) (Tr.node (0) (Tr.node (510204081632653061224489795)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2904 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1033057851239669421487603305) (Tr.node (-572082379862700228832951945)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-595238095238095238095238095) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2905 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (-617283950617283950617283950)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2906 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1269035532994923857868020304) (Tr.node (-551876379690949227373068432)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (576036866359447004608294930) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-6811375502622640272267185855`. -/
def branch2907 : Tr ℤ :=
  (Tr.node (-6811375502622640272267185855) (Tr.node (5442207950431634642160957953) (Tr.node
    (3265542328042328042328042329) (Tr.node (0) branch2781 branch2901) (Tr.node (0) branch2902
    branch2782)) (Tr.node (0) (Tr.node (-2546296296296296296296296298) branch2672 branch2549)
    (Tr.node (0) branch2903 branch2306))) (Tr.node (0) (Tr.node (-3225387377173091458805744520)
    (Tr.node (-2161949685534591194968553461) branch2673 branch2904) (Tr.node (0) branch2784
    branch2905)) (Tr.node (0) (Tr.node (0) branch2675 branch2552) (Tr.node (0) branch2906
    branch2786))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2908 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1351351351351351351351351351) (Tr.node (541125541125541125541125541)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1736111111111111111111111111`. -/
def branch2909 : Tr ℤ :=
  (Tr.node (1736111111111111111111111111) (Tr.node (0) (Tr.node (504032258064516129032258064)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (631313131313131313131313131) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2910 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1116071428571428571428571429) (Tr.node (-378787878787878787878787878)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-889679715302491103202846975) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2911 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1225490196078431372549019607) (Tr.node (432525951557093425605536332)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (771604938271604938271604938) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1918859649122807017543859649`. -/
def branch2912 : Tr ℤ :=
  (Tr.node (1918859649122807017543859649) (Tr.node (968992248062015503875968992) (Tr.node
    (462962962962962962962962962) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-778816199376947040498442367) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2913 : Tr ℤ :=
  (Tr.node (0) (Tr.node (6745988893741086723542863896) (Tr.node (0) (Tr.node
    (-2010233918128654970760233918) branch2788 branch2908) (Tr.node (0) branch2909 branch2910))
    (Tr.node (0) (Tr.node (-2286585365853658536585365855) branch2678 branch2790) (Tr.node (0)
    branch2679 branch2791))) (Tr.node (0) (Tr.node (-3371556956115779645191409900) (Tr.node
    (-2604166666666666666666666667) branch1564 branch2911) (Tr.node (0) branch2792 branch2793))
    (Tr.node (0) (Tr.node (-2299783549783549783549783552) branch2681 branch2794) (Tr.node (0)
    branch2912 branch2795))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2914 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-558659217877094972067039106) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-782472613458528951486697965) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1834381551362683438155136269`. -/
def branch2915 : Tr ℤ :=
  (Tr.node (-1834381551362683438155136269) (Tr.node (-1204819277108433734939759036) (Tr.node
    (505050505050505050505050505) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2916 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1362397820163487738419618528) (Tr.node (496031746031746031746031746)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-496031746031746031746031746) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1666666666666666666666666667`. -/
def branch2917 : Tr ℤ :=
  (Tr.node (-1666666666666666666666666667) (Tr.node (-744047619047619047619047619) (Tr.node
    (-396825396825396825396825396) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-727802037845705967976710334) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2083333333333333333333333333`. -/
def branch2918 : Tr ℤ :=
  (Tr.node (-2083333333333333333333333333) (Tr.node (-1253132832080200501253132832) (Tr.node
    (411184210526315789473684210) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-5490736181171948008393961991`. -/
def branch2919 : Tr ℤ :=
  (Tr.node (-5490736181171948008393961991) (Tr.node (-2656169994879672299027137739) (Tr.node (0)
    (Tr.node (1591435185185185185185185187) branch2797 branch2914) (Tr.node (0) branch2683
    branch2798)) (Tr.node (0) (Tr.node (0) branch2684 branch2564) (Tr.node (0) branch2915
    branch2800))) (Tr.node (0) (Tr.node (3500124007936507936507936510) (Tr.node
    (1818783068783068783068783069) branch2801 branch2916) (Tr.node (0) branch2917 branch2566))
    (Tr.node (0) (Tr.node (-2373417721518987341772151901) branch2686 branch2802) (Tr.node (0)
    branch2918 branch2803))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2920 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1207729468599033816425120772) (Tr.node (-584795321637426900584795321)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1657196969696969696969696970`. -/
def branch2921 : Tr ℤ :=
  (Tr.node (1657196969696969696969696970) (Tr.node (919117647058823529411764705) (Tr.node
    (496031746031746031746031746) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2922 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666666) (Tr.node (-574052812858783008036739380)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-813008130081300813008130081) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2923 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (694444444444444444444444444) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2924 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1171875000000000000000000000) (Tr.node (-619578686493184634448574969)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (679347826086956521739130434) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1697530864197530864197530866`. -/
def branch2925 : Tr ℤ :=
  (Tr.node (-1697530864197530864197530866) (Tr.node (1157407407407407407407407407) .nil .nil)
    (Tr.node (0) (Tr.node (578703703703703703703703703) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2926 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-2633477633477633477633477634) (Tr.node
    (2213541666666666666666666667) branch2805 branch2570) (Tr.node (0) branch2690 branch2806))
    (Tr.node (0) (Tr.node (-2634099616858237547892720307) branch2691 branch2920) (Tr.node (0)
    branch2921 branch2808))) (Tr.node (0) (Tr.node (4232804232804232804232804234) (Tr.node
    (2480158730158730158730158730) branch2692 branch2922) (Tr.node (0) branch2923 branch2924))
    (Tr.node (0) (Tr.node (2883184523809523809523809526) branch2574 branch2810) (Tr.node (0)
    branch2925 branch2811))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2927 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1319261213720316622691292875) (Tr.node (517598343685300207039337474)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1559714795008912655971479501`. -/
def branch2928 : Tr ℤ :=
  (Tr.node (-1559714795008912655971479501) (Tr.node (-694444444444444444444444444) .nil .nil)
    (Tr.node (0) (Tr.node (651041666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2929 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1096491228070175438596491228) (Tr.node (-416666666666666666666666666)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (762195121951219512195121951) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2930 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (544662309368191721132897603) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (688705234159779614325068870) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2931 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-385802469135802469135802469) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-807754442649434571890145395) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1519097222222222222222222223`. -/
def branch2932 : Tr ℤ :=
  (Tr.node (1519097222222222222222222223) (Tr.node (-1170960187353629976580796252) (Tr.node
    (-532481363152289669861554845) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (372023809523809523809523809) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `8724827765953209127083090936`. -/
def branch2933 : Tr ℤ :=
  (Tr.node (8724827765953209127083090936) (Tr.node (-3821281599059376837154614936) (Tr.node (0)
    (Tr.node (0) branch2461 branch2927) (Tr.node (0) branch2928 branch2929)) (Tr.node (0)
    (Tr.node (-2518315018315018315018315020) branch2697 branch2930) (Tr.node (0) branch2814
    branch2815))) (Tr.node (0) (Tr.node (4180445326278659611992945328) (Tr.node
    (2459490740740740740740740742) branch2699 branch2931) (Tr.node (0) branch2932 branch2816))
    (Tr.node (0) (Tr.node (-2500000000000000000000000001) branch2701 branch2817) (Tr.node (0)
    branch2702 branch2818))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2934 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-892857142857142857142857142) (Tr.node (470809792843691148775894538)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (694444444444444444444444444) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1446759259259259259259259260`. -/
def branch2935 : Tr ℤ :=
  (Tr.node (-1446759259259259259259259260) (Tr.node (1041666666666666666666666666) (Tr.node
    (395569620253164556962025316) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-723589001447178002894356005) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2936 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1221498371335504885993485342) (Tr.node (-610500610500610500610500610)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1984126984126984126984126984`. -/
def branch2937 : Tr ℤ :=
  (Tr.node (-1984126984126984126984126984) (Tr.node (-868055555555555555555555555) (Tr.node
    (520833333333333333333333333) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (568181818181818181818181818) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2938 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1408450704225352112676056338) (Tr.node (-576701268742791234140715109)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-548245614035087719298245614) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2939 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-537056928034371643394199785) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (694444444444444444444444444) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2940 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1116071428571428571428571429) (Tr.node (-385802469135802469135802469)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-914076782449725776965265082) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2941 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1291989664082687338501291989) (Tr.node (416666666666666666666666666)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (645994832041343669250645994) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2942 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-4492766005923900660742766008) (Tr.node (-2840024898848428260192966077)
    (Tr.node (-1992753623188405797101449277) branch2820 branch2934) (Tr.node (0) branch2935
    branch2936)) (Tr.node (0) (Tr.node (-3038194444444444444444444445) branch2586 branch2587)
    (Tr.node (0) branch2937 branch2469))) (Tr.node (0) (Tr.node (4666832010582010582010582012)
    (Tr.node (-2314814814814814814814814816) branch2707 branch2938) (Tr.node (0) branch2939
    branch2940)) (Tr.node (0) (Tr.node (2678571428571428571428571430) branch2589 branch2823)
    (Tr.node (0) branch2941 branch2824))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2943 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1312335958005249343832020997) (Tr.node (289351851851851851851851851)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (735294117647058823529411764) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1388888888888888888888888889`. -/
def branch2944 : Tr ℤ :=
  (Tr.node (1388888888888888888888888889) (Tr.node (976562500000000000000000000) .nil .nil)
    (Tr.node (0) (Tr.node (534188034188034188034188034) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2945 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1322751322751322751322751322) (Tr.node (-580720092915214866434378629)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-558035714285714285714285714) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2946 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1315789473684210526315789473) .nil .nil) (Tr.node (0) (Tr.node
    (868055555555555555555555555) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2947 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-570125427594070695553021664) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (750750750750750750750750750) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2948 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1245847176079734219269102990) .nil .nil) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2068557919621749408983451537`. -/
def branch2949 : Tr ℤ :=
  (Tr.node (-2068557919621749408983451537) (Tr.node (1152073732718894009216589861) (Tr.node
    (520833333333333333333333333) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2950 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4897073412698412698412698416) (Tr.node (0) (Tr.node
    (2108134920634920634920634921) branch2826 branch2943) (Tr.node (0) branch2944 branch2827))
    (Tr.node (0) (Tr.node (2741228070175438596491228070) branch2710 branch2945) (Tr.node (0)
    branch2828 branch2946))) (Tr.node (0) (Tr.node (-3010361552028218694885361556) (Tr.node
    (2278645833333333333333333334) branch2712 branch2947) (Tr.node (0) branch2370 branch2948))
    (Tr.node (0) (Tr.node (0) branch2713 branch2829) (Tr.node (0) branch2949 branch2830))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2951 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1111111111111111111111111111) (Tr.node (537634408602150537634408602)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (595238095238095238095238095) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2952 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (459558823529411764705882352) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (599520383693045563549160671) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2953 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1213592233009708737864077670) (Tr.node (456204379562043795620437956)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-884955752212389380530973451) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2954 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1096491228070175438596491228) (Tr.node (-434027777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-837520938023450586264656616) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2955 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1234567901234567901234567901) (Tr.node (-372023809523809523809523809)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-756429652042360060514372163) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1519097222222222222222222223`. -/
def branch2956 : Tr ℤ :=
  (Tr.node (1519097222222222222222222223) (Tr.node (0) (Tr.node (445632798573975044563279857)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-496031746031746031746031746) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1929012345679012345679012346`. -/
def branch2957 : Tr ℤ :=
  (Tr.node (1929012345679012345679012346) (Tr.node (-822368421052631578947368421) (Tr.node
    (-554938956714761376248612652) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-775193798449612403100775193) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2958 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-4170554452509339727384840169) (Tr.node (-4112929894179894179894179896)
    (Tr.node (-1958689458689458689458689459) branch2832 branch2951) (Tr.node (0) branch2952
    branch2953)) (Tr.node (0) (Tr.node (0) branch2482 branch2954) (Tr.node (0) branch2955
    branch2834))) (Tr.node (0) (Tr.node (-3098187473187473187473187475) (Tr.node
    (2604166666666666666666666668) branch2718 branch1748) (Tr.node (0) branch2956 branch2836))
    (Tr.node (0) (Tr.node (-2199792960662525879917184267) branch2720 branch2837) (Tr.node (0)
    branch2957 branch2838))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2959 : Tr ℤ :=
  (Tr.node (0) (Tr.node (992063492063492063492063492) (Tr.node (-562429696287964004499437570)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-578703703703703703703703703) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2960 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1322751322751322751322751322) (Tr.node (437062937062937062937062937)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-831946755407653910149750415) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `2016129032258064516129032258`. -/
def branch2961 : Tr ℤ :=
  (Tr.node (2016129032258064516129032258) (Tr.node (1136363636363636363636363636) (Tr.node
    (473484848484848484848484848) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (563063063063063063063063063) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2962 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1201923076923076923076923076) (Tr.node (476190476190476190476190476)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1725838264299802761341222880`. -/
def branch2963 : Tr ℤ :=
  (Tr.node (-1725838264299802761341222880) (Tr.node (880281690140845070422535211) (Tr.node
    (-533617929562433297758804695) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-734214390602055800293685756) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2964 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1262626262626262626262626263) .nil .nil) (Tr.node (0) (Tr.node
    (-661375661375661375661375661) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-5726077238561158275054020115`. -/
def branch2965 : Tr ℤ :=
  (Tr.node (-5726077238561158275054020115) (Tr.node (0) (Tr.node (-3028404344193817878028404344)
    (Tr.node (-1893939393939393939393939396) branch2722 branch2959) (Tr.node (0) branch2723
    branch2840)) (Tr.node (0) (Tr.node (2951388888888888888888888889) branch2724 branch2960)
    (Tr.node (0) branch2961 branch2841))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1909722222222222222222222223) branch2726 branch2962) (Tr.node (0) branch2963 branch2964))
    (Tr.node (0) (Tr.node (2612433862433862433862433865) branch2612 branch2535) (Tr.node (0)
    branch2728 branch2843))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2966 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1225490196078431372549019607) (Tr.node (425170068027210884353741496)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-800000000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1647834274952919020715630886`. -/
def branch2967 : Tr ℤ :=
  (Tr.node (-1647834274952919020715630886) (Tr.node (957854406130268199233716475) (Tr.node
    (-529100529100529100529100529) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2968 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (-446428571428571428571428571)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-821018062397372742200328407) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1929012345679012345679012345`. -/
def branch2969 : Tr ℤ :=
  (Tr.node (1929012345679012345679012345) (Tr.node (0) (Tr.node (403225806451612903225806451)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (617283950617283950617283950) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2970 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1297577854671280276816608996) (Tr.node (-624219725343320848938826466)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1776485788113695090439276486`. -/
def branch2971 : Tr ℤ :=
  (Tr.node (-1776485788113695090439276486) (Tr.node (-1298701298701298701298701298) (Tr.node
    (508130081300813008130081300) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-504032258064516129032258064) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2972 : Tr ℤ :=
  (Tr.node (0) (Tr.node (6952668787920980903437043792) (Tr.node (-2445740200842241658568189183)
    (Tr.node (0) branch2845 branch2966) (Tr.node (0) branch2967 branch2846)) (Tr.node (0)
    (Tr.node (2604166666666666666666666668) branch2731 branch2847) (Tr.node (0) branch2732
    branch2848))) (Tr.node (0) (Tr.node (4670965608465608465608465609) (Tr.node
    (-2362542955326460481099656358) branch2733 branch2968) (Tr.node (0) branch2969 branch2970))
    (Tr.node (0) (Tr.node (3145292207792207792207792210) branch2735 branch2620) (Tr.node (0)
    branch2971 branch2851))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `10315881865436280421839433085`. -/
def branch2973 : Tr ℤ :=
  (Tr.node (10315881865436280421839433085) (Tr.node (-12382823504845454554625876089) (Tr.node
    (-9380100752266039291954710862) (Tr.node (10639685069689456843299704732) branch2860
    branch2868) (Tr.node (0) branch2875 branch2883)) (Tr.node (0) (Tr.node
    (-8022134108125975712585418954) branch2891 branch2900) (Tr.node (0) branch2907 branch2913)))
    (Tr.node (0) (Tr.node (-10677054140235881217137469026) (Tr.node
    (-7670545262999661899548125544) branch2919 branch2926) (Tr.node (0) branch2933 branch2942))
    (Tr.node (0) (Tr.node (0) branch2950 branch2958) (Tr.node (0) branch2965 branch2972))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1266891891891891891891891892`. -/
def branch2974 : Tr ℤ :=
  (Tr.node (1266891891891891891891891892) (Tr.node (-651041666666666666666666666) (Tr.node
    (462962962962962962962962962) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (541125541125541125541125541) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1519097222222222222222222223`. -/
def branch2975 : Tr ℤ :=
  (Tr.node (-1519097222222222222222222223) (Tr.node (925925925925925925925925925) (Tr.node
    (490196078431372549019607843) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-459558823529411764705882352) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1666666666666666666666666666`. -/
def branch2976 : Tr ℤ :=
  (Tr.node (1666666666666666666666666666) (Tr.node (905797101449275362318840579) (Tr.node
    (377643504531722054380664652) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-679347826086956521739130434) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1562500000000000000000000000`. -/
def branch2977 : Tr ℤ :=
  (Tr.node (-1562500000000000000000000000) (Tr.node (-1008064516129032258064516129) (Tr.node
    (-372023809523809523809523809) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1488095238095238095238095238`. -/
def branch2978 : Tr ℤ :=
  (Tr.node (1488095238095238095238095238) (Tr.node (0) (Tr.node (-512295081967213114754098360)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-694444444444444444444444444) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2979 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1008064516129032258064516129) (Tr.node (-365497076023391812865497076)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4622902179652622826496790346`. -/
def branch2980 : Tr ℤ :=
  (Tr.node (-4622902179652622826496790346) (Tr.node (0) (Tr.node (-2697172619047619047619047620)
    (Tr.node (-2025462962962962962962962963) branch2974 branch2503) (Tr.node (0) branch2975
    branch2739)) (Tr.node (0) (Tr.node (-2387152777777777777777777779) branch2976 branch2854)
    (Tr.node (0) branch2855 branch2741))) (Tr.node (0) (Tr.node (3716104497354497354497354499)
    (Tr.node (-2046130952380952380952380953) branch2977 branch2856) (Tr.node (0) branch2857
    branch2858)) (Tr.node (0) (Tr.node (2562830687830687830687830689) branch2978 branch2979)
    (Tr.node (0) branch2859 branch2744))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2981 : Tr ℤ :=
  (Tr.node (0) (Tr.node (925925925925925925925925925) (Tr.node (368731563421828908554572271) .nil
    .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1585144927536231884057971016`. -/
def branch2982 : Tr ℤ :=
  (Tr.node (-1585144927536231884057971016) (Tr.node (850340136054421768707482993) (Tr.node
    (478927203065134099616858237) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (661375661375661375661375661) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1736111111111111111111111111`. -/
def branch2983 : Tr ℤ :=
  (Tr.node (-1736111111111111111111111111) (Tr.node (992063492063492063492063492) (Tr.node
    (443262411347517730496453900) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-425170068027210884353741496) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2984 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1217532467532467532467532468) (Tr.node (-631313131313131313131313131)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (396825396825396825396825396) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1616379310344827586206896551`. -/
def branch2985 : Tr ℤ :=
  (Tr.node (-1616379310344827586206896551) (Tr.node (0) (Tr.node (-500000000000000000000000000)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-672043010752688172043010752) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333334`. -/
def branch2986 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333334) (Tr.node (-1096491228070175438596491228) .nil .nil)
    (Tr.node (0) (Tr.node (-702247191011235955056179775) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2987 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969697) (Tr.node (563063063063063063063063063) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (641025641025641025641025641) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2988 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1302083333333333333333333334) (Tr.node (-434027777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-961538461538461538461538461) .nil .nil) (Tr.node (0)
    (Tr.node (-484496124031007751937984496) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2989 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3153203399913926229715703401) (Tr.node (3276420217209690893901420217)
    (Tr.node (-1909722222222222222222222223) branch2981 branch2509) (Tr.node (0) branch2982
    branch2862)) (Tr.node (0) (Tr.node (0) branch2983 branch2863) (Tr.node (0) branch2864
    branch2984))) (Tr.node (0) (Tr.node (-2865823412698412698412698415) (Tr.node (0) branch2985
    branch2865) (Tr.node (0) branch2866 branch2748)) (Tr.node (0) (Tr.node
    (2728174603174603174603174603) branch2986 branch2987) (Tr.node (0) branch2867 branch2988))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1488095238095238095238095238`. -/
def branch2990 : Tr ℤ :=
  (Tr.node (-1488095238095238095238095238) (Tr.node (-694444444444444444444444444) (Tr.node
    (-490196078431372549019607843) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (490196078431372549019607843) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2991 : Tr ℤ :=
  (Tr.node (0) (Tr.node (892857142857142857142857143) .nil .nil) (Tr.node (0) (Tr.node
    (771604938271604938271604938) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1279239766081871345029239766`. -/
def branch2992 : Tr ℤ :=
  (Tr.node (1279239766081871345029239766) (Tr.node (-1086956521739130434782608695) (Tr.node
    (490196078431372549019607843) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2993 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1157407407407407407407407407) (Tr.node (-641025641025641025641025641)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (714285714285714285714285714) .nil .nil) (Tr.node (0)
    (Tr.node (454545454545454545454545454) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-5515378820212744444576396377`. -/
def branch2994 : Tr ℤ :=
  (Tr.node (-5515378820212744444576396377) (Tr.node (4815278938085955629815278940) (Tr.node
    (3265542328042328042328042328) (Tr.node (1636904761904761904761904763) branch2990 branch2869)
    (Tr.node (0) branch2638 branch2870)) (Tr.node (0) (Tr.node (2520161290322580645161290324)
    branch2639 branch2991) (Tr.node (0) branch2871 branch2755))) (Tr.node (0) (Tr.node
    (3386243386243386243386243390) (Tr.node (2367424242424242424242424243) branch2641 branch2872)
    (Tr.node (0) branch2873 branch2874)) (Tr.node (0) (Tr.node (-1997180451127819548872180451)
    branch2992 branch2757) (Tr.node (0) branch2643 branch2993))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2995 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-771604938271604938271604938) (Tr.node (382262996941896024464831804)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-690607734806629834254143646) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2996 : Tr ℤ :=
  (Tr.node (0) (Tr.node (956632653061224489795918367) (Tr.node (541125541125541125541125541) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (628140703517587939698492462) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1736111111111111111111111111`. -/
def branch2997 : Tr ℤ :=
  (Tr.node (1736111111111111111111111111) (Tr.node (925925925925925925925925925) (Tr.node
    (-545851528384279475982532751) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-757575757575757575757575757) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch2998 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1250000000000000000000000000) .nil .nil) (Tr.node (0) (Tr.node
    (-939849624060150375939849624) .nil .nil) (Tr.node (0) (Tr.node
    (-478927203065134099616858237) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1116071428571428571428571429`. -/
def branch2999 : Tr ℤ :=
  (Tr.node (-1116071428571428571428571429) (Tr.node (-1033057851239669421487603305) (Tr.node
    (457875457875457875457875457) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1350308641975308641975308642`. -/
def branch3000 : Tr ℤ :=
  (Tr.node (1350308641975308641975308642) (Tr.node (-710227272727272727272727272) (Tr.node
    (496031746031746031746031746) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (586854460093896713615023474) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3001 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1157407407407407407407407407) (Tr.node (448028673835125448028673835)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (806451612903225806451612903) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3002 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1436781609195402298850574712) (Tr.node (-647668393782383419689119170)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-968992248062015503875968992) .nil .nil) (Tr.node (0)
    (Tr.node (-301932367149758454106280193) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3003 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5746845355632949617912023931) (Tr.node (-2304639804639804639804639808)
    (Tr.node (-2170138888888888888888888889) branch2760 branch2876) (Tr.node (0) branch2877
    branch2761)) (Tr.node (0) (Tr.node (-2232142857142857142857142857) branch2995 branch2996)
    (Tr.node (0) branch2997 branch2998))) (Tr.node (0) (Tr.node (-2721285273368606701940035275)
    (Tr.node (-2291666666666666666666666667) branch2999 branch2880) (Tr.node (0) branch2763
    branch2881)) (Tr.node (0) (Tr.node (0) branch3000 branch3001) (Tr.node (0) branch2882
    branch3002))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1535087719298245614035087720`. -/
def branch3004 : Tr ℤ :=
  (Tr.node (-1535087719298245614035087720) (Tr.node (0) (Tr.node (434027777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (672043010752688172043010752) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3005 : Tr ℤ :=
  (Tr.node (0) (Tr.node (976562500000000000000000000) (Tr.node (-390625000000000000000000000)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (822368421052631578947368421) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1689189189189189189189189189`. -/
def branch3006 : Tr ℤ :=
  (Tr.node (-1689189189189189189189189189) (Tr.node (868055555555555555555555555) (Tr.node
    (-505050505050505050505050505) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3007 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-651041666666666666666666666) (Tr.node (-497017892644135188866799204)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-666666666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1509661835748792270531400966`. -/
def branch3008 : Tr ℤ :=
  (Tr.node (1509661835748792270531400966) (Tr.node (992063492063492063492063492) (Tr.node
    (-347222222222222222222222222) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3009 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666666) (Tr.node (555555555555555555555555555)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1613849765258215962441314555`. -/
def branch3010 : Tr ℤ :=
  (Tr.node (-1613849765258215962441314555) (Tr.node (-771604938271604938271604938) (Tr.node
    (514403292181069958847736625) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-764525993883792048929663608) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3011 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3439153439153439153439153443) (Tr.node (2964380196523053665910808769)
    (Tr.node (-1818783068783068783068783069) branch2768 branch2884) (Tr.node (0) branch3004
    branch3005)) (Tr.node (0) (Tr.node (2121913580246913580246913581) branch3006 branch2886)
    (Tr.node (0) branch2887 branch2888))) (Tr.node (0) (Tr.node (3521825396825396825396825397)
    (Tr.node (2393018018018018018018018018) branch3007 branch2534) (Tr.node (0) branch2889
    branch2771)) (Tr.node (0) (Tr.node (2449156746031746031746031748) branch3008 branch3009)
    (Tr.node (0) branch3010 branch2773))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1524390243902439024390243903`. -/
def branch3012 : Tr ℤ :=
  (Tr.node (-1524390243902439024390243903) (Tr.node (925925925925925925925925925) (Tr.node
    (-493096646942800788954635108) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-408496732026143790849673202) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1512096774193548387096774194`. -/
def branch3013 : Tr ℤ :=
  (Tr.node (1512096774193548387096774194) (Tr.node (796178343949044585987261146) (Tr.node
    (469924812030075187969924812) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-688705234159779614325068870) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3014 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1096491228070175438596491228) (Tr.node (438596491228070175438596491)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (694444444444444444444444444) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1364087301587301587301587302`. -/
def branch3015 : Tr ℤ :=
  (Tr.node (1364087301587301587301587302) (Tr.node (-1231527093596059113300492610) (Tr.node
    (452898550724637681159420289) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3016 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1096491228070175438596491228) (Tr.node (-632911392405063291139240506)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (850340136054421768707482993) .nil .nil) (Tr.node (0)
    (Tr.node (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3017 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1028806584362139917695473251) (Tr.node (260416666666666666666666666)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-673854447439353099730458221) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1562500000000000000000000000`. -/
def branch3018 : Tr ℤ :=
  (Tr.node (1562500000000000000000000000) (Tr.node (-1101321585903083700440528634) (Tr.node
    (-517598343685300207039337474) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-473484848484848484848484848) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3019 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1431297709923664122137404580) (Tr.node (-496031746031746031746031746)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (462962962962962962962962962) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3020 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3482902331586542112857902336) (Tr.node (-2219282774838330393885949445)
    (Tr.node (2170138888888888888888888890) branch3012 branch2892) (Tr.node (0) branch2663
    branch2893)) (Tr.node (0) (Tr.node (0) branch3013 branch3014) (Tr.node (0) branch3015
    branch3016))) (Tr.node (0) (Tr.node (0) (Tr.node (2430555555555555555555555556) branch3017
    branch2896) (Tr.node (0) branch2897 branch2898)) (Tr.node (0) (Tr.node
    (-2465986394557823129251700682) branch3018 branch2543) (Tr.node (0) branch2899 branch3019))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1500000000000000000000000000`. -/
def branch3021 : Tr ℤ :=
  (Tr.node (-1500000000000000000000000000) (Tr.node (739644970414201183431952662) (Tr.node
    (-365497076023391812865497076) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-656167979002624671916010498) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1350308641975308641975308642`. -/
def branch3022 : Tr ℤ :=
  (Tr.node (1350308641975308641975308642) (Tr.node (-1131221719457013574660633484) (Tr.node
    (-524109014675052410901467505) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3023 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1083815028901734104046242775) .nil .nil) (Tr.node (0) (Tr.node
    (621890547263681592039800995) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3024 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1329787234042553191489361702) .nil .nil) (Tr.node (0) .nil (Tr.node (0)
    (Tr.node (-476190476190476190476190476) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1602564102564102564102564102`. -/
def branch3025 : Tr ℤ :=
  (Tr.node (-1602564102564102564102564102) (Tr.node (925925925925925925925925925) (Tr.node
    (-499001996007984031936127744) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-434027777777777777777777777) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1302083333333333333333333334`. -/
def branch3026 : Tr ℤ :=
  (Tr.node (1302083333333333333333333334) (Tr.node (-672043010752688172043010752) (Tr.node
    (449640287769784172661870503) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-700280112044817927170868347) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3027 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1136363636363636363636363637) .nil .nil) (Tr.node (0) (Tr.node
    (-853242320819112627986348122) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3028 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (534188034188034188034188034) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (833333333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node
    (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4662485109246952778932633700`. -/
def branch3029 : Tr ℤ :=
  (Tr.node (-4662485109246952778932633700) (Tr.node (5111520119743803954330270123) (Tr.node
    (2879739858906525573192239860) (Tr.node (0) branch3021 branch2901) (Tr.node (0) branch3022
    branch2782)) (Tr.node (0) (Tr.node (-2083333333333333333333333336) branch2672 branch3023)
    (Tr.node (0) branch2903 branch3024))) (Tr.node (0) (Tr.node (-2729355631141345427059712774)
    (Tr.node (-2161949685534591194968553461) branch3025 branch2904) (Tr.node (0) branch2784
    branch2905)) (Tr.node (0) (Tr.node (0) branch3026 branch3027) (Tr.node (0) branch2906
    branch3028))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333333`. -/
def branch3030 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333333) (Tr.node (833333333333333333333333333) (Tr.node
    (370919881305637982195845697) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (603864734299516908212560386) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1388888888888888888888888889`. -/
def branch3031 : Tr ℤ :=
  (Tr.node (-1388888888888888888888888889) (Tr.node (0) (Tr.node (-385802469135802469135802469)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-469924812030075187969924812) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1806972789115646258503401361`. -/
def branch3032 : Tr ℤ :=
  (Tr.node (1806972789115646258503401361) (Tr.node (1126126126126126126126126126) .nil .nil)
    (Tr.node (0) (Tr.node (631313131313131313131313131) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3033 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1368613138686131386861313868) (Tr.node (-636132315521628498727735368)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (706214689265536723163841807) .nil .nil) (Tr.node (0)
    (Tr.node (-479846449136276391554702495) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1488095238095238095238095238`. -/
def branch3034 : Tr ℤ :=
  (Tr.node (1488095238095238095238095238) (Tr.node (0) (Tr.node (-503018108651911468812877263)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3035 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666666) (Tr.node (389408099688473520249221183)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (661375661375661375661375661) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3036 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1164596273291925465838509317) (Tr.node (-599520383693045563549160671)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (434027777777777777777777777) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3037 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1201923076923076923076923077) .nil .nil) (Tr.node (0) (Tr.node
    (892857142857142857142857142) .nil .nil) (Tr.node (0) (Tr.node (425170068027210884353741496)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3038 : Tr ℤ :=
  (Tr.node (0) (Tr.node (6659183338185531167987308340) (Tr.node (0) (Tr.node
    (-2010233918128654970760233918) branch3030 branch2908) (Tr.node (0) branch2909 branch2910))
    (Tr.node (0) (Tr.node (-2286585365853658536585365855) branch3031 branch2790) (Tr.node (0)
    branch3032 branch3033))) (Tr.node (0) (Tr.node (-2421802054154995331465919705) (Tr.node
    (-2604166666666666666666666667) branch3034 branch2911) (Tr.node (0) branch2792 branch2793))
    (Tr.node (0) (Tr.node (-2615440115440115440115440117) branch3035 branch3036) (Tr.node (0)
    branch2912 branch3037))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1470588235294117647058823529`. -/
def branch3039 : Tr ℤ :=
  (Tr.node (-1470588235294117647058823529) (Tr.node (-978473581213307240704500978) (Tr.node
    (406504065040650406504065040) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-422297297297297297297297297) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1627604166666666666666666667`. -/
def branch3040 : Tr ℤ :=
  (Tr.node (1627604166666666666666666667) (Tr.node (1041666666666666666666666666) .nil .nil)
    (Tr.node (0) (Tr.node (591016548463356973995271867) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1388888888888888888888888889`. -/
def branch3041 : Tr ℤ :=
  (Tr.node (1388888888888888888888888889) (Tr.node (-694444444444444444444444444) (Tr.node
    (440140845070422535211267605) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (626566416040100250626566416) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3042 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969696) (Tr.node (-336021505376344086021505376)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (625000000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1215277777777777777777777778`. -/
def branch3043 : Tr ℤ :=
  (Tr.node (1215277777777777777777777778) (Tr.node (0) (Tr.node (-512820512820512820512820512)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (520833333333333333333333333) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1822916666666666666666666667`. -/
def branch3044 : Tr ℤ :=
  (Tr.node (-1822916666666666666666666667) (Tr.node (-1253132832080200501253132832) (Tr.node
    (411184210526315789473684210) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3045 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1383763837638376383763837638) (Tr.node (530785562632696390658174097)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (459558823529411764705882352) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4884799361999834718633613408`. -/
def branch3046 : Tr ℤ :=
  (Tr.node (-4884799361999834718633613408) (Tr.node (-2992191500256016385048643115) (Tr.node (0)
    (Tr.node (1591435185185185185185185187) branch3039 branch2914) (Tr.node (0) branch3040
    branch2798)) (Tr.node (0) (Tr.node (0) branch3041 branch2564) (Tr.node (0) branch2915
    branch2800))) (Tr.node (0) (Tr.node (3500124007936507936507936510) (Tr.node
    (1818783068783068783068783069) branch3042 branch2916) (Tr.node (0) branch2917 branch2566))
    (Tr.node (0) (Tr.node (-1921338155515370705244122968) branch3043 branch2802) (Tr.node (0)
    branch3044 branch3045))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1388888888888888888888888889`. -/
def branch3047 : Tr ℤ :=
  (Tr.node (1388888888888888888888888889) (Tr.node (-612745098039215686274509803) (Tr.node
    (-492610837438423645320197044) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (626566416040100250626566416) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1689189189189189189189189189`. -/
def branch3048 : Tr ℤ :=
  (Tr.node (1689189189189189189189189189) (Tr.node (-1138952164009111617312072892) (Tr.node
    (-525762355415352260778128286) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (538793103448275862068965517) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1488095238095238095238095238`. -/
def branch3049 : Tr ℤ :=
  (Tr.node (-1488095238095238095238095238) (Tr.node (-1061571125265392781316348195) (Tr.node
    (-315656565656565656565656565) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-687757909215955983493810178) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3050 : Tr ℤ :=
  (Tr.node (0) (Tr.node (905797101449275362318840579) (Tr.node (-584795321637426900584795321)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3051 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1344086021505376344086021505) (Tr.node (-434027777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-934579439252336448598130841) .nil .nil) (Tr.node (0)
    (Tr.node (-372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1623376623376623376623376623`. -/
def branch3052 : Tr ℤ :=
  (Tr.node (-1623376623376623376623376623) (Tr.node (892857142857142857142857142) (Tr.node
    (-500500500500500500500500500) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1465661641541038525963149079`. -/
def branch3053 : Tr ℤ :=
  (Tr.node (-1465661641541038525963149079) (Tr.node (0) (Tr.node (-517063081695966907962771458)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3054 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1146788990825688073394495413) (Tr.node (-405844155844155844155844155)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (712250712250712250712250712) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3055 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-2178932178932178932178932180) (Tr.node
    (2213541666666666666666666667) branch3047 branch2570) (Tr.node (0) branch3048 branch2806))
    (Tr.node (0) (Tr.node (-2155172413793103448275862070) branch3049 branch3050) (Tr.node (0)
    branch2921 branch3051))) (Tr.node (0) (Tr.node (4232804232804232804232804234) (Tr.node
    (2480158730158730158730158730) branch3052 branch2922) (Tr.node (0) branch2923 branch2924))
    (Tr.node (0) (Tr.node (2883184523809523809523809526) branch3053 branch3054) (Tr.node (0)
    branch2925 branch2811))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1488095238095238095238095238`. -/
def branch3056 : Tr ℤ :=
  (Tr.node (1488095238095238095238095238) (Tr.node (-986193293885601577909270216) (Tr.node
    (-318877551020408163265306122) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1559714795008912655971479501`. -/
def branch3057 : Tr ℤ :=
  (Tr.node (-1559714795008912655971479501) (Tr.node (-694444444444444444444444444) (Tr.node
    (496031746031746031746031746) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (651041666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1562500000000000000000000000`. -/
def branch3058 : Tr ℤ :=
  (Tr.node (1562500000000000000000000000) (Tr.node (965250965250965250965250965) (Tr.node
    (-506585612968591691995947315) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (512295081967213114754098360) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1378676470588235294117647059`. -/
def branch3059 : Tr ℤ :=
  (Tr.node (1378676470588235294117647059) (Tr.node (0) (Tr.node (414593698175787728026533996)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-669344042838018741633199464) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3060 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969696) (Tr.node (385802469135802469135802469) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-699300699300699300699300699) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3061 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1132930513595166163141993958) (Tr.node (493096646942800788954635108)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-578703703703703703703703703) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1648681055155875299760191847`. -/
def branch3062 : Tr ℤ :=
  (Tr.node (-1648681055155875299760191847) (Tr.node (946969696969696969696969696) .nil .nil)
    (Tr.node (0) (Tr.node (-768049155145929339477726574) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3063 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1275510204081632653061224490) .nil .nil) (Tr.node (0) (Tr.node
    (-694444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node
    (-483091787439613526570048309) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `8666366881599467630484451480`. -/
def branch3064 : Tr ℤ :=
  (Tr.node (8666366881599467630484451480) (Tr.node (-3664639995049351774497973332) (Tr.node (0)
    (Tr.node (0) branch3056 branch2927) (Tr.node (0) branch3057 branch2929)) (Tr.node (0)
    (Tr.node (-2060439560439560439560439563) branch3058 branch2930) (Tr.node (0) branch2814
    branch2815))) (Tr.node (0) (Tr.node (3794642857142857142857142859) (Tr.node
    (2459490740740740740740740742) branch3059 branch2931) (Tr.node (0) branch2932 branch2816))
    (Tr.node (0) (Tr.node (-2023809523809523809523809525) branch3060 branch3061) (Tr.node (0)
    branch3062 branch3063))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1275510204081632653061224490`. -/
def branch3065 : Tr ℤ :=
  (Tr.node (1275510204081632653061224490) (Tr.node (-1002004008016032064128256513) (Tr.node
    (473484848484848484848484848) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (496031746031746031746031746) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1777251184834123222748815166`. -/
def branch3066 : Tr ℤ :=
  (Tr.node (-1777251184834123222748815166) (Tr.node (801282051282051282051282051) (Tr.node
    (480769230769230769230769230) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3067 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1106194690265486725663716814) .nil .nil) (Tr.node (0) (Tr.node
    (793650793650793650793650793) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1558956916099773242630385488`. -/
def branch3068 : Tr ℤ :=
  (Tr.node (-1558956916099773242630385488) (Tr.node (-868055555555555555555555555) (Tr.node
    (520833333333333333333333333) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (568181818181818181818181818) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3069 : Tr ℤ :=
  (Tr.node (0) .nil (Tr.node (0) (Tr.node (-941619585687382297551789077) .nil .nil) (Tr.node (0)
    (Tr.node (-297619047619047619047619047) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1495726495726495726495726496`. -/
def branch3070 : Tr ℤ :=
  (Tr.node (-1495726495726495726495726496) (Tr.node (1028806584362139917695473251) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3071 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1302083333333333333333333334) (Tr.node (612745098039215686274509803)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-486854917234664070107108081) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3072 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-4370933647249436723120933650) (Tr.node (-2349828820417055711173358234)
    (Tr.node (-1992753623188405797101449277) branch3065 branch2934) (Tr.node (0) branch2935
    branch2936)) (Tr.node (0) (Tr.node (-3038194444444444444444444445) branch3066 branch3067)
    (Tr.node (0) branch3068 branch3069))) (Tr.node (0) (Tr.node (4319609788359788359788359790)
    (Tr.node (-2314814814814814814814814816) branch2707 branch2938) (Tr.node (0) branch2939
    branch2940)) (Tr.node (0) (Tr.node (2938988095238095238095238096) branch3070 branch2823)
    (Tr.node (0) branch2941 branch3071))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1225490196078431372549019608`. -/
def branch3073 : Tr ℤ :=
  (Tr.node (1225490196078431372549019608) (Tr.node (0) (Tr.node (452079566003616636528028933)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (595238095238095238095238095) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1388888888888888888888888889`. -/
def branch3074 : Tr ℤ :=
  (Tr.node (1388888888888888888888888889) (Tr.node (976562500000000000000000000) (Tr.node
    (-522466039707419017763845350) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (534188034188034188034188034) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3075 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1048218029350104821802935010) (Tr.node (378787878787878787878787878)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (566893424036281179138321995) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3076 : Tr ℤ :=
  (Tr.node (0) (Tr.node (992063492063492063492063492) (Tr.node (-580720092915214866434378629)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-558035714285714285714285714) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1422764227642276422764227643`. -/
def branch3077 : Tr ℤ :=
  (Tr.node (-1422764227642276422764227643) (Tr.node (811688311688311688311688311) (Tr.node
    (427350427350427350427350427) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-697350069735006973500697350) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3078 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-781250000000000000000000000) (Tr.node (443262411347517730496453900)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (771604938271604938271604938) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1625295508274231678486997637`. -/
def branch3079 : Tr ℤ :=
  (Tr.node (-1625295508274231678486997637) (Tr.node (1152073732718894009216589861) (Tr.node
    (520833333333333333333333333) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3080 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1388888888888888888888888888) (Tr.node (558035714285714285714285714)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-952380952380952380952380952) .nil .nil) (Tr.node (0)
    (Tr.node (361271676300578034682080924) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3081 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5157490079365079365079365082) (Tr.node (0) (Tr.node
    (2108134920634920634920634921) branch3073 branch2943) (Tr.node (0) branch3074 branch2827))
    (Tr.node (0) (Tr.node (2375730994152046783625730994) branch3075 branch3076) (Tr.node (0)
    branch2828 branch2946))) (Tr.node (0) (Tr.node (-2547398589065255731922398594) (Tr.node
    (2278645833333333333333333334) branch2712 branch2947) (Tr.node (0) branch2370 branch2948))
    (Tr.node (0) (Tr.node (0) branch3077 branch3078) (Tr.node (0) branch3079 branch3080))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3082 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1066098081023454157782515991) (Tr.node (487329434697855750487329434)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3083 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1171875000000000000000000000) (Tr.node (595238095238095238095238095)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-578703703703703703703703703) .nil .nil) (Tr.node (0)
    (Tr.node (-478468899521531100478468899) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1637554585152838427947598253`. -/
def branch3084 : Tr ℤ :=
  (Tr.node (-1637554585152838427947598253) (Tr.node (-694444444444444444444444444) (Tr.node
    (-501504513540621865596790371) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-674763832658569500674763832) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1578282828282828282828282828`. -/
def branch3085 : Tr ℤ :=
  (Tr.node (1578282828282828282828282828) (Tr.node (915750915750915750915750915) (Tr.node
    (388198757763975155279503105) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (649350649350649350649350649) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3086 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666666) (Tr.node (520833333333333333333333333)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3087 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-4005210537165424383469496253) (Tr.node (-3852513227513227513227513230)
    (Tr.node (-1958689458689458689458689459) branch2832 branch2951) (Tr.node (0) branch2952
    branch2953)) (Tr.node (0) (Tr.node (0) branch3082 branch2954) (Tr.node (0) branch2955
    branch3083))) (Tr.node (0) (Tr.node (-3098187473187473187473187475) (Tr.node
    (2604166666666666666666666668) branch3084 branch1748) (Tr.node (0) branch2956 branch2836))
    (Tr.node (0) (Tr.node (-2501725327812284334023464460) branch3085 branch3086) (Tr.node (0)
    branch2957 branch2838))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1302083333333333333333333334`. -/
def branch3088 : Tr ℤ :=
  (Tr.node (1302083333333333333333333334) (Tr.node (-990099009900990099009900990) (Tr.node
    (462962962962962962962962962) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3089 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1133786848072562358276643990) (Tr.node (-325520833333333333333333333)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (625000000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1728110599078341013824884793`. -/
def branch3090 : Tr ℤ :=
  (Tr.node (-1728110599078341013824884793) (Tr.node (0) (Tr.node (462962962962962962962962962)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (651041666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3091 : Tr ℤ :=
  (Tr.node (0) (Tr.node (992063492063492063492063492) (Tr.node (437062937062937062937062937) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-831946755407653910149750415) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333333`. -/
def branch3092 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333333) (Tr.node (-1022494887525562372188139059) (Tr.node
    (-347222222222222222222222222) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-671140939597315436241610738) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1451077943615257048092868989`. -/
def branch3093 : Tr ℤ :=
  (Tr.node (-1451077943615257048092868989) (Tr.node (992063492063492063492063492) (Tr.node
    (476190476190476190476190476) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3094 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-643500643500643500643500643) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (718390804597701149425287356) .nil .nil) (Tr.node (0) (Tr.node
    (-347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-5955238103686935681533180980`. -/
def branch3095 : Tr ℤ :=
  (Tr.node (-5955238103686935681533180980) (Tr.node (0) (Tr.node (-2541074909495962127541074910)
    (Tr.node (-1893939393939393939393939396) branch3088 branch2959) (Tr.node (0) branch3089
    branch2840)) (Tr.node (0) (Tr.node (2604166666666666666666666667) branch3090 branch3091)
    (Tr.node (0) branch2961 branch2841))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1909722222222222222222222223) branch3092 branch2962) (Tr.node (0) branch2963 branch2964))
    (Tr.node (0) (Tr.node (2612433862433862433862433865) branch3093 branch2535) (Tr.node (0)
    branch2728 branch3094))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1409774436090225563909774436`. -/
def branch3096 : Tr ℤ :=
  (Tr.node (1409774436090225563909774436) (Tr.node (753012048192771084337349397) (Tr.node
    (-495540138751238850346878097) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-473484848484848484848484848) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1488095238095238095238095238`. -/
def branch3097 : Tr ℤ :=
  (Tr.node (1488095238095238095238095238) (Tr.node (-1075268817204301075268817204) .nil .nil)
    (Tr.node (0) (Tr.node (631313131313131313131313131) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3098 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1112759643916913946587537092) (Tr.node (-588928150765606595995288574)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-520833333333333333333333333) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3099 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1136363636363636363636363637) (Tr.node (477099236641221374045801526)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (822368421052631578947368421) .nil .nil) (Tr.node (0)
    (Tr.node (-480307396733909702209414024) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1666666666666666666666666667`. -/
def branch3100 : Tr ℤ :=
  (Tr.node (-1666666666666666666666666667) (Tr.node (0) (Tr.node (418760469011725293132328308)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (508130081300813008130081300) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333334`. -/
def branch3101 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333334) (Tr.node (-744047619047619047619047619) (Tr.node
    (487329434697855750487329434) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-709219858156028368794326241) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3102 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1168224299065420560747663552) .nil .nil) (Tr.node (0) (Tr.node
    (-866551126516464471403812824) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3103 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (617283950617283950617283950) .nil .nil) .nil) (Tr.node (0)
    .nil (Tr.node (0) (Tr.node (365497076023391812865497076) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3104 : Tr ℤ :=
  (Tr.node (0) (Tr.node (6269425060322414595193316194) (Tr.node (-2764617751862649821833495305)
    (Tr.node (0) branch3096 branch2966) (Tr.node (0) branch2967 branch2846)) (Tr.node (0)
    (Tr.node (2232142857142857142857142859) branch3097 branch3098) (Tr.node (0) branch2732
    branch3099))) (Tr.node (0) (Tr.node (4298941798941798941798941800) (Tr.node
    (-2362542955326460481099656358) branch3100 branch2968) (Tr.node (0) branch2969 branch2970))
    (Tr.node (0) (Tr.node (3145292207792207792207792210) branch3101 branch3102) (Tr.node (0)
    branch2971 branch3103))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `9044982248416224722020725870`. -/
def branch3105 : Tr ℤ :=
  (Tr.node (9044982248416224722020725870) (Tr.node (-11605330910253166270717923104) (Tr.node
    (-8399594056150877211861762845) (Tr.node (9659372922597418446913482260) branch2980
    branch2989) (Tr.node (0) branch2994 branch3003)) (Tr.node (0) (Tr.node
    (-7671109287844378895656946972) branch3011 branch3020) (Tr.node (0) branch3029 branch3038)))
    (Tr.node (0) (Tr.node (-10629850030051380260291856130) (Tr.node
    (-7347085858510943620023716771) branch3046 branch3055) (Tr.node (0) branch3064 branch3072))
    (Tr.node (0) (Tr.node (0) branch3081 branch3087) (Tr.node (0) branch3095 branch3104))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1388888888888888888888888889`. -/
def branch3106 : Tr ℤ :=
  (Tr.node (1388888888888888888888888889) (Tr.node (905797101449275362318840579) (Tr.node
    (377643504531722054380664652) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-679347826086956521739130434) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3107 : Tr ℤ :=
  (Tr.node (0) (Tr.node (986842105263157894736842105) (Tr.node (527426160337552742616033755) .nil
    .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-446428571428571428571428571) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1273148148148148148148148149`. -/
def branch3108 : Tr ℤ :=
  (Tr.node (1273148148148148148148148149) (Tr.node (899280575539568345323741007) (Tr.node
    (-385802469135802469135802469) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (694444444444444444444444444) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3109 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-425170068027210884353741496) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-919117647058823529411764705) .nil .nil) (Tr.node (0) (Tr.node
    (-473484848484848484848484848) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3110 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-568181818181818181818181818) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (757575757575757575757575757) .nil .nil) (Tr.node (0) (Tr.node
    (329815303430079155672823218) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3111 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1233552631578947368421052632) (Tr.node (534188034188034188034188034)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (668449197860962566844919786) .nil .nil) (Tr.node (0)
    (Tr.node (-466417910447761194029850746) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3112 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1008064516129032258064516129) (Tr.node (-365497076023391812865497076)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-452898550724637681159420289) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4092097937910881084755048605`. -/
def branch3113 : Tr ℤ :=
  (Tr.node (-4092097937910881084755048605) (Tr.node (0) (Tr.node (-2263144841269841269841269843)
    (Tr.node (-2025462962962962962962962963) branch2974 branch2503) (Tr.node (0) branch2975
    branch2739)) (Tr.node (0) (Tr.node (-1953125000000000000000000002) branch3106 branch3107)
    (Tr.node (0) branch3108 branch3109))) (Tr.node (0) (Tr.node (3368882275132275132275132277)
    (Tr.node (-2046130952380952380952380953) branch2977 branch3110) (Tr.node (0) branch2857
    branch3111)) (Tr.node (0) (Tr.node (2562830687830687830687830689) branch2978 branch3112)
    (Tr.node (0) branch2859 branch2744))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3114 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-997340425531914893617021277) .nil .nil) (Tr.node (0) (Tr.node
    (592417061611374407582938388) .nil .nil) (Tr.node (0) (Tr.node (-437062937062937062937062937)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3115 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666666) .nil .nil) (Tr.node (0) (Tr.node
    (730994152046783625730994152) .nil .nil) (Tr.node (0) (Tr.node (434027777777777777777777777)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1350308641975308641975308642`. -/
def branch3116 : Tr ℤ :=
  (Tr.node (-1350308641975308641975308642) (Tr.node (992063492063492063492063492) (Tr.node
    (443262411347517730496453900) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-425170068027210884353741496) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1736111111111111111111111112`. -/
def branch3117 : Tr ℤ :=
  (Tr.node (1736111111111111111111111112) (Tr.node (1016260162601626016260162601) (Tr.node
    (407166123778501628664495114) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-753012048192771084337349397) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3118 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1041666666666666666666666666) (Tr.node (-372023809523809523809523809)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-811688311688311688311688311) .nil .nil) (Tr.node (0)
    (Tr.node (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3119 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1262626262626262626262626262) (Tr.node (-462962962962962962962962962)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-905797101449275362318840579) .nil .nil) (Tr.node (0)
    (Tr.node (352112676056338028169014084) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3120 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969697) (Tr.node (563063063063063063063063063) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (641025641025641025641025641) .nil .nil) (Tr.node (0)
    (Tr.node (398089171974522292993630573) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3121 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3153203399913926229715703401) (Tr.node (2947472848788638262322472849)
    (Tr.node (-1909722222222222222222222223) branch2981 branch3114) (Tr.node (0) branch2982
    branch3115)) (Tr.node (0) (Tr.node (0) branch3116 branch2863) (Tr.node (0) branch3117
    branch2984))) (Tr.node (0) (Tr.node (-2449156746031746031746031749) (Tr.node (0) branch2985
    branch3118) (Tr.node (0) branch2866 branch3119)) (Tr.node (0) (Tr.node
    (2976190476190476190476190476) branch2986 branch3120) (Tr.node (0) branch2867 branch2988))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3122 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1186708860759493670886075949) (Tr.node (502008032128514056224899598)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (420875420875420875420875420) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1325757575757575757575757576`. -/
def branch3123 : Tr ℤ :=
  (Tr.node (-1325757575757575757575757576) (Tr.node (786163522012578616352201257) .nil .nil)
    (Tr.node (0) (Tr.node (-520833333333333333333333333) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3124 : Tr ℤ :=
  (Tr.node (0) (Tr.node (892857142857142857142857143) .nil .nil) (Tr.node (0) (Tr.node
    (771604938271604938271604938) .nil .nil) (Tr.node (0) (Tr.node (425170068027210884353741496)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1469017094017094017094017095`. -/
def branch3125 : Tr ℤ :=
  (Tr.node (-1469017094017094017094017095) (Tr.node (-1213592233009708737864077669) (Tr.node
    (-541125541125541125541125541) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3126 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (598086124401913875598086124) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (850340136054421768707482993) .nil .nil) (Tr.node (0) (Tr.node
    (356125356125356125356125356) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3127 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1030219780219780219780219780) (Tr.node (534188034188034188034188034)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-520833333333333333333333333) .nil .nil) (Tr.node (0)
    (Tr.node (422297297297297297297297297) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3128 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1250000000000000000000000000) (Tr.node (461254612546125461254612546)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (816993464052287581699346405) .nil .nil) (Tr.node (0)
    (Tr.node (-336021505376344086021505376) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3129 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-992063492063492063492063492) (Tr.node (516528925619834710743801652)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (340599455040871934604904632) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-5762951807741089115778210436`. -/
def branch3130 : Tr ℤ :=
  (Tr.node (-5762951807741089115778210436) (Tr.node (4732606980413997957857606983) (Tr.node
    (2918320105820105820105820106) (Tr.node (1636904761904761904761904763) branch2990 branch2869)
    (Tr.node (0) branch2638 branch3122)) (Tr.node (0) (Tr.node (2520161290322580645161290324)
    branch3123 branch3124) (Tr.node (0) branch3125 branch3126))) (Tr.node (0) (Tr.node
    (3386243386243386243386243390) (Tr.node (2367424242424242424242424243) branch2641 branch3127)
    (Tr.node (0) branch2873 branch3128)) (Tr.node (0) (Tr.node (-2271303258145363408521303258)
    branch2992 branch3129) (Tr.node (0) branch2643 branch2993))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3131 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1008064516129032258064516129) (Tr.node (-390625000000000000000000000)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (661375661375661375661375661) .nil .nil) (Tr.node (0)
    (Tr.node (420875420875420875420875420) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3132 : Tr ℤ :=
  (Tr.node (0) (Tr.node (956632653061224489795918367) (Tr.node (541125541125541125541125541) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (628140703517587939698492462) .nil .nil) (Tr.node (0)
    (Tr.node (375375375375375375375375375) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3133 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-816993464052287581699346405) .nil .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1609848484848484848484848485`. -/
def branch3134 : Tr ℤ :=
  (Tr.node (1609848484848484848484848485) (Tr.node (-1190476190476190476190476190) .nil .nil)
    (Tr.node (0) (Tr.node (644329896907216494845360824) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3135 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1157407407407407407407407407) (Tr.node (-621890547263681592039800995)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-563063063063063063063063063) .nil .nil) (Tr.node (0)
    (Tr.node (435540069686411149825783972) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3136 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1157407407407407407407407407) (Tr.node (448028673835125448028673835)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (806451612903225806451612903) .nil .nil) (Tr.node (0)
    (Tr.node (438596491228070175438596491) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3137 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5994861228648822633785039804) (Tr.node (-2605120573870573870573870577)
    (Tr.node (-2170138888888888888888888889) branch2760 branch3131) (Tr.node (0) branch2877
    branch2761)) (Tr.node (0) (Tr.node (-1806972789115646258503401361) branch2995 branch3132)
    (Tr.node (0) branch2997 branch2998))) (Tr.node (0) (Tr.node (-2287257495590828924162257498)
    (Tr.node (-1875000000000000000000000001) branch2999 branch3133) (Tr.node (0) branch3134
    branch3135)) (Tr.node (0) (Tr.node (0) branch3000 branch3136) (Tr.node (0) branch2882
    branch3002))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3138 : Tr ℤ :=
  (Tr.node (0) (Tr.node (852272727272727272727272727) (Tr.node (-559284116331096196868008948)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3139 : Tr ℤ :=
  (Tr.node (0) (Tr.node (976562500000000000000000000) (Tr.node (-390625000000000000000000000)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (822368421052631578947368421) .nil .nil) (Tr.node (0)
    (Tr.node (425170068027210884353741496) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1313813813813813813813813814`. -/
def branch3140 : Tr ℤ :=
  (Tr.node (-1313813813813813813813813814) (Tr.node (868055555555555555555555555) (Tr.node
    (-505050505050505050505050505) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3141 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1068376068376068376068376068) (Tr.node (-580046403712296983758700696)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (718390804597701149425287356) .nil .nil) (Tr.node (0)
    (Tr.node (-277777777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3142 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969697) .nil .nil) (Tr.node (0) (Tr.node
    (730994152046783625730994152) .nil .nil) (Tr.node (0) (Tr.node (-440917107583774250440917107)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3143 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-614250614250614250614250614) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (744047619047619047619047619) .nil .nil) (Tr.node (0) (Tr.node
    (-325520833333333333333333333) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3144 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666666) (Tr.node (555555555555555555555555555)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-453720508166969147005444646) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3145 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3000556947925368978000556952) (Tr.node (2964380196523053665910808769)
    (Tr.node (-1818783068783068783068783069) branch2768 branch3138) (Tr.node (0) branch3004
    branch3139)) (Tr.node (0) (Tr.node (2121913580246913580246913581) branch3140 branch3141)
    (Tr.node (0) branch2887 branch2888))) (Tr.node (0) (Tr.node (3521825396825396825396825397)
    (Tr.node (2393018018018018018018018018) branch3007 branch3142) (Tr.node (0) branch2889
    branch3143)) (Tr.node (0) (Tr.node (2449156746031746031746031748) branch3008 branch3144)
    (Tr.node (0) branch3010 branch2773))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3146 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-434027777777777777777777777) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-793650793650793650793650793) .nil .nil) (Tr.node (0) (Tr.node
    (328083989501312335958005249) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3147 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1209677419354838709677419355) (Tr.node (578703703703703703703703703)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-595238095238095238095238095) .nil .nil) (Tr.node (0)
    (Tr.node (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1176075268817204301075268818`. -/
def branch3148 : Tr ℤ :=
  (Tr.node (1176075268817204301075268818) (Tr.node (796178343949044585987261146) (Tr.node
    (469924812030075187969924812) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-688705234159779614325068870) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3149 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1096491228070175438596491228) (Tr.node (438596491228070175438596491)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (694444444444444444444444444) .nil .nil) (Tr.node (0)
    (Tr.node (393081761006289308176100628) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3150 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-744047619047619047619047619) (Tr.node (548245614035087719298245614)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (609756097560975609756097560) .nil .nil) (Tr.node (0)
    (Tr.node (-444049733570159857904085257) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3151 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1275510204081632653061224490) .nil .nil) (Tr.node (0) (Tr.node
    (791139240506329113924050632) .nil .nil) (Tr.node (0) (Tr.node (429553264604810996563573883)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3152 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3377683476367686894002683481) (Tr.node (-2508634626690182245737801296)
    (Tr.node (2170138888888888888888888890) branch3012 branch3146) (Tr.node (0) branch2663
    branch3147)) (Tr.node (0) (Tr.node (0) branch3148 branch3149) (Tr.node (0) branch3015
    branch3016))) (Tr.node (0) (Tr.node (0) (Tr.node (2083333333333333333333333334) branch3017
    branch3150) (Tr.node (0) branch2897 branch3151)) (Tr.node (0) (Tr.node
    (-2465986394557823129251700682) branch3018 branch2543) (Tr.node (0) branch2899 branch3019))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3153 : Tr ℤ :=
  (Tr.node (0) (Tr.node (822368421052631578947368421) (Tr.node (420875420875420875420875420) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (686813186813186813186813186) .nil .nil) (Tr.node (0)
    (Tr.node (416666666666666666666666666) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3154 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1041666666666666666666666666) (Tr.node (558035714285714285714285714)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (816993464052287581699346405) .nil .nil) (Tr.node (0)
    (Tr.node (-300480769230769230769230769) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3155 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1083815028901734104046242775) .nil .nil) (Tr.node (0) (Tr.node
    (621890547263681592039800995) .nil .nil) (Tr.node (0) (Tr.node (420875420875420875420875420)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1488095238095238095238095239`. -/
def branch3156 : Tr ℤ :=
  (Tr.node (-1488095238095238095238095239) (Tr.node (0) (Tr.node (510204081632653061224489795)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3157 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (-617283950617283950617283950)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-469043151969981238273921200) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3158 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1136363636363636363636363637) .nil .nil) (Tr.node (0) (Tr.node
    (-853242320819112627986348122) .nil .nil) (Tr.node (0) (Tr.node (378787878787878787878787878)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-5247280430884379679517429021`. -/
def branch3159 : Tr ℤ :=
  (Tr.node (-5247280430884379679517429021) (Tr.node (4795863554087238297764613558) (Tr.node
    (2532517636684303350970017638) (Tr.node (0) branch3021 branch3153) (Tr.node (0) branch3022
    branch3154)) (Tr.node (0) (Tr.node (-2083333333333333333333333336) branch2672 branch3155)
    (Tr.node (0) branch3156 branch3024))) (Tr.node (0) (Tr.node (-2729355631141345427059712774)
    (Tr.node (-2161949685534591194968553461) branch3025 branch2904) (Tr.node (0) branch2784
    branch3157)) (Tr.node (0) (Tr.node (0) branch3026 branch3158) (Tr.node (0) branch2906
    branch3028))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3160 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1013513513513513513513513514) (Tr.node (541125541125541125541125541)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3161 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1116071428571428571428571429) (Tr.node (-378787878787878787878787878)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-889679715302491103202846975) .nil .nil) (Tr.node (0)
    (Tr.node (438596491228070175438596491) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3162 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-588235294117647058823529411) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-841750841750841750841750841) .nil .nil) (Tr.node (0) (Tr.node
    (-306372549019607843137254901) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1157407407407407407407407408`. -/
def branch3163 : Tr ℤ :=
  (Tr.node (1157407407407407407407407408) (Tr.node (0) (Tr.node (-503018108651911468812877263)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3164 : Tr ℤ :=
  (Tr.node (0) (Tr.node (919117647058823529411764706) (Tr.node (432525951557093425605536332) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (771604938271604938271604938) .nil .nil) (Tr.node (0)
    (Tr.node (-445632798573975044563279857) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1273148148148148148148148149`. -/
def branch3165 : Tr ℤ :=
  (Tr.node (1273148148148148148148148149) (Tr.node (992063492063492063492063492) .nil .nil)
    (Tr.node (0) (Tr.node (555555555555555555555555555) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3166 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1164596273291925465838509317) (Tr.node (-599520383693045563549160671)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (434027777777777777777777777) .nil .nil) (Tr.node (0)
    (Tr.node (-458715596330275229357798165) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3167 : Tr ℤ :=
  (Tr.node (0) (Tr.node (6323161832809187081965802964) (Tr.node (0) (Tr.node
    (-2010233918128654970760233918) branch3030 branch3160) (Tr.node (0) branch2909 branch3161))
    (Tr.node (0) (Tr.node (-1851045296167247386759581883) branch3031 branch3162) (Tr.node (0)
    branch3032 branch3033))) (Tr.node (0) (Tr.node (-2728174603174603174603174606) (Tr.node
    (-2356150793650793650793650794) branch3163 branch3164) (Tr.node (0) branch3165 branch2793))
    (Tr.node (0) (Tr.node (-2194564694564694564694564697) branch3035 branch3166) (Tr.node (0)
    branch2912 branch3037))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3168 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (548245614035087719298245614) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (651041666666666666666666666) .nil .nil) (Tr.node (0) (Tr.node
    (440917107583774250440917107) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3169 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1068376068376068376068376068) .nil .nil) (Tr.node (0) (Tr.node
    (-823723228995057660626029654) .nil .nil) (Tr.node (0) (Tr.node
    (-446827524575513851653261840) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1441299790356394129979035641`. -/
def branch3170 : Tr ℤ :=
  (Tr.node (-1441299790356394129979035641) (Tr.node (-1204819277108433734939759036) (Tr.node
    (505050505050505050505050505) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3171 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1302083333333333333333333333) (Tr.node (-625782227784730913642052565)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-651041666666666666666666666) .nil .nil) (Tr.node (0)
    (Tr.node (-328947368421052631578947368) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3172 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1021798365122615803814713896) (Tr.node (496031746031746031746031746)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-496031746031746031746031746) .nil .nil) (Tr.node (0)
    (Tr.node (-440528634361233480176211453) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3173 : Tr ℤ :=
  (Tr.node (0) .nil (Tr.node (0) (Tr.node (-894454382826475849731663685) .nil .nil) (Tr.node (0)
    (Tr.node (-466853408029878618113912231) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4364904467104939823738718514`. -/
def branch3174 : Tr ℤ :=
  (Tr.node (-4364904467104939823738718514) (Tr.node (-2903764788314873204516668016) (Tr.node (0)
    (Tr.node (1591435185185185185185185187) branch3039 branch2914) (Tr.node (0) branch3040
    branch3168)) (Tr.node (0) (Tr.node (0) branch3041 branch3169) (Tr.node (0) branch3170
    branch3171))) (Tr.node (0) (Tr.node (3174603174603174603174603177) (Tr.node
    (1818783068783068783068783069) branch3042 branch3172) (Tr.node (0) branch2917 branch3173))
    (Tr.node (0) (Tr.node (-1921338155515370705244122968) branch3043 branch2802) (Tr.node (0)
    branch3044 branch3045))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3175 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) .nil .nil) (Tr.node (0) (Tr.node
    (728862973760932944606413994) .nil .nil) (Tr.node (0) (Tr.node (363901018922852983988355167)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3176 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-434027777777777777777777777) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (801282051282051282051282051) .nil .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1240079365079365079365079365`. -/
def branch3177 : Tr ℤ :=
  (Tr.node (-1240079365079365079365079365) (Tr.node (-1061571125265392781316348195) (Tr.node
    (-315656565656565656565656565) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-687757909215955983493810178) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3178 : Tr ℤ :=
  (Tr.node (0) (Tr.node (905797101449275362318840579) (Tr.node (-584795321637426900584795321)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-450045004500450045004500450) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3179 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666666) (Tr.node (-574052812858783008036739380)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-813008130081300813008130081) .nil .nil) (Tr.node (0)
    (Tr.node (332446808510638297872340425) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3180 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1146788990825688073394495413) (Tr.node (-405844155844155844155844155)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (712250712250712250712250712) .nil .nil) (Tr.node (0)
    (Tr.node (416666666666666666666666666) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3181 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-2463023088023088023088023089) (Tr.node
    (2213541666666666666666666667) branch3047 branch3175) (Tr.node (0) branch3048 branch3176))
    (Tr.node (0) (Tr.node (-1744663382594417077175697867) branch3177 branch3178) (Tr.node (0)
    branch2921 branch3051))) (Tr.node (0) (Tr.node (3885582010582010582010582012) (Tr.node
    (2149470899470899470899470900) branch3052 branch3179) (Tr.node (0) branch2923 branch2924))
    (Tr.node (0) (Tr.node (2883184523809523809523809526) branch3053 branch3180) (Tr.node (0)
    branch2925 branch2811))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3182 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-989445910290237467018469657) (Tr.node (517598343685300207039337474)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-435919790758500435919790758) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3183 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1096491228070175438596491228) (Tr.node (-416666666666666666666666666)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (762195121951219512195121951) .nil .nil) (Tr.node (0)
    (Tr.node (384024577572964669738863287) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1215277777777777777777777778`. -/
def branch3184 : Tr ℤ :=
  (Tr.node (1215277777777777777777777778) (Tr.node (965250965250965250965250965) (Tr.node
    (-506585612968591691995947315) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (512295081967213114754098360) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3185 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (544662309368191721132897603) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (688705234159779614325068870) .nil .nil) (Tr.node (0) (Tr.node
    (336021505376344086021505376) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1702724358974358974358974359`. -/
def branch3186 : Tr ℤ :=
  (Tr.node (1702724358974358974358974359) (Tr.node (-1216545012165450121654501216) .nil .nil)
    (Tr.node (0) (Tr.node (710227272727272727272727272) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3187 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1096491228070175438596491228) (Tr.node (548245614035087719298245614)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (694444444444444444444444444) .nil .nil) (Tr.node (0)
    (Tr.node (434027777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3188 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-385802469135802469135802469) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-807754442649434571890145395) .nil .nil) (Tr.node (0) (Tr.node
    (-347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `7486070802406329613817023050`. -/
def branch3189 : Tr ℤ :=
  (Tr.node (7486070802406329613817023050) (Tr.node (-2802847466590156648636180805) (Tr.node (0)
    (Tr.node (0) branch3056 branch3182) (Tr.node (0) branch3057 branch3183)) (Tr.node (0)
    (Tr.node (-2060439560439560439560439563) branch3184 branch3185) (Tr.node (0) branch3186
    branch3187))) (Tr.node (0) (Tr.node (3794642857142857142857142859) (Tr.node
    (2459490740740740740740740742) branch3059 branch3188) (Tr.node (0) branch2932 branch2816))
    (Tr.node (0) (Tr.node (-2301587301587301587301587302) branch3060 branch3061) (Tr.node (0)
    branch3062 branch3063))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3190 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1221498371335504885993485342) (Tr.node (-610500610500610500610500610)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (405844155844155844155844155) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1382306477093206951026856241`. -/
def branch3191 : Tr ℤ :=
  (Tr.node (-1382306477093206951026856241) (Tr.node (801282051282051282051282051) (Tr.node
    (480769230769230769230769230) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3192 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1106194690265486725663716814) .nil .nil) (Tr.node (0) (Tr.node
    (793650793650793650793650793) .nil .nil) (Tr.node (0) (Tr.node (-451671183378500451671183378)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1370614035087719298245614035`. -/
def branch3193 : Tr ℤ :=
  (Tr.node (1370614035087719298245614035) (Tr.node (859106529209621993127147766) .nil .nil)
    (Tr.node (0) (Tr.node (589622641509433962264150943) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3194 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1056338028169014084507042254) (Tr.node (-576701268742791234140715109)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-548245614035087719298245614) .nil .nil) (Tr.node (0)
    (Tr.node (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3195 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1116071428571428571428571429) (Tr.node (-385802469135802469135802469)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-914076782449725776965265082) .nil .nil) (Tr.node (0)
    (Tr.node (450450450450450450450450450) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3196 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-946969696969696969696969696) (Tr.node (-598802395209580838323353293)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (793650793650793650793650793) .nil .nil) (Tr.node (0)
    (Tr.node (343406593406593406593406593) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3197 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3836836307124931912707804052) (Tr.node (-2656201369436663554310613135)
    (Tr.node (-1992753623188405797101449277) branch3065 branch2934) (Tr.node (0) branch2935
    branch3190)) (Tr.node (0) (Tr.node (-2790178571428571428571428572) branch3191 branch3192)
    (Tr.node (0) branch3068 branch3069))) (Tr.node (0) (Tr.node (3994088955026455026455026457)
    (Tr.node (-1893939393939393939393939396) branch3193 branch3194) (Tr.node (0) branch2939
    branch3195)) (Tr.node (0) (Tr.node (2591765873015873015873015874) branch3070 branch3196)
    (Tr.node (0) branch2941 branch3071))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3198 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-984251968503937007874015748) (Tr.node (289351851851851851851851851)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (735294117647058823529411764) .nil .nil) (Tr.node (0)
    (Tr.node (-435161009573542210617928633) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3199 : Tr ℤ :=
  (Tr.node (0) (Tr.node (992063492063492063492063492) (Tr.node (-580720092915214866434378629)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-558035714285714285714285714) .nil .nil) (Tr.node (0)
    (Tr.node (-347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1459660297239915074309978769`. -/
def branch3200 : Tr ℤ :=
  (Tr.node (-1459660297239915074309978769) .nil (Tr.node (0) (Tr.node
    (651041666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3201 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1315789473684210526315789473) .nil .nil) (Tr.node (0) (Tr.node
    (868055555555555555555555555) .nil .nil) (Tr.node (0) (Tr.node (394944707740916271721958925)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3202 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-570125427594070695553021664) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (750750750750750750750750750) .nil .nil) (Tr.node (0) (Tr.node
    (-274122807017543859649122807) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3203 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1245847176079734219269102990) .nil .nil) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) .nil .nil) (Tr.node (0) (Tr.node
    (-467726847521047708138447146) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3204 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-781250000000000000000000000) (Tr.node (443262411347517730496453900)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (771604938271604938271604938) .nil .nil) (Tr.node (0)
    (Tr.node (434027777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3205 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4828542710944026733500417714) (Tr.node (0) (Tr.node
    (2108134920634920634920634921) branch3073 branch3198) (Tr.node (0) branch3074 branch2827))
    (Tr.node (0) (Tr.node (2375730994152046783625730994) branch3075 branch3199) (Tr.node (0)
    branch3200 branch3201))) (Tr.node (0) (Tr.node (-2547398589065255731922398594) (Tr.node
    (2278645833333333333333333334) branch2712 branch3202) (Tr.node (0) branch2370 branch3203))
    (Tr.node (0) (Tr.node (0) branch3077 branch3204) (Tr.node (0) branch3079 branch3080))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3206 : Tr ℤ :=
  (Tr.node (0) (Tr.node (833333333333333333333333334) (Tr.node (537634408602150537634408602) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (595238095238095238095238095) .nil .nil) (Tr.node (0)
    (Tr.node (-438212094653812445223488168) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3207 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1213592233009708737864077670) (Tr.node (456204379562043795620437956)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-884955752212389380530973451) .nil .nil) (Tr.node (0)
    (Tr.node (-464252553389043639740018570) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3208 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1096491228070175438596491228) (Tr.node (-434027777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-837520938023450586264656616) .nil .nil) (Tr.node (0)
    (Tr.node (337837837837837837837837837) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1273653566229985443959243086`. -/
def branch3209 : Tr ℤ :=
  (Tr.node (-1273653566229985443959243086) (Tr.node (-694444444444444444444444444) (Tr.node
    (-501504513540621865596790371) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-674763832658569500674763832) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3210 : Tr ℤ :=
  (Tr.node (0) (Tr.node (976562500000000000000000000) .nil .nil) (Tr.node (0) .nil (Tr.node (0)
    (Tr.node (410509031198686371100164203) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3211 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-621118012422360248447204968) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-910746812386156648451730418) .nil .nil) (Tr.node (0) (Tr.node
    (-306372549019607843137254901) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3212 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666666) (Tr.node (520833333333333333333333333)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3213 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3894981260269480820859266976) (Tr.node (-3852513227513227513227513230)
    (Tr.node (-1958689458689458689458689459) branch2832 branch3206) (Tr.node (0) branch2952
    branch3207)) (Tr.node (0) (Tr.node (0) branch3082 branch3208) (Tr.node (0) branch2955
    branch3083))) (Tr.node (0) (Tr.node (-2225439725439725439725439728) (Tr.node
    (2297794117647058823529411767) branch3209 branch3210) (Tr.node (0) branch2956 branch3211))
    (Tr.node (0) (Tr.node (-2501725327812284334023464460) branch3085 branch3212) (Tr.node (0)
    branch2957 branch2838))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3214 : Tr ℤ :=
  (Tr.node (0) (Tr.node (992063492063492063492063492) (Tr.node (-562429696287964004499437570)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-578703703703703703703703703) .nil .nil) (Tr.node (0)
    (Tr.node (-284090909090909090909090909) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3215 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (566893424036281179138321995) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (657894736842105263157894736) .nil .nil) (Tr.node (0) (Tr.node
    (-462534690101757631822386679) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1344086021505376344086021506`. -/
def branch3216 : Tr ℤ :=
  (Tr.node (-1344086021505376344086021506) (Tr.node (0) (Tr.node (462962962962962962962962962)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (651041666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1680107526881720430107526882`. -/
def branch3217 : Tr ℤ :=
  (Tr.node (1680107526881720430107526882) (Tr.node (1136363636363636363636363636) (Tr.node
    (473484848484848484848484848) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (563063063063063063063063063) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3218 : Tr ℤ :=
  (Tr.node (0) (Tr.node (901442307692307692307692307) (Tr.node (476190476190476190476190476) .nil
    .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (424448217317487266553480475) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3219 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1262626262626262626262626263) .nil .nil) (Tr.node (0) (Tr.node
    (-661375661375661375661375661) .nil .nil) (Tr.node (0) (Tr.node
    (-469483568075117370892018779) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3220 : Tr ℤ :=
  (Tr.node (0) .nil (Tr.node (0) (Tr.node (744047619047619047619047619) .nil .nil) (Tr.node (0)
    (Tr.node (-315656565656565656565656565) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-5763213692912524907122406570`. -/
def branch3221 : Tr ℤ :=
  (Tr.node (-5763213692912524907122406570) (Tr.node (0) (Tr.node (-2102478418267891952102478419)
    (Tr.node (-1893939393939393939393939396) branch3088 branch3214) (Tr.node (0) branch3089
    branch3215)) (Tr.node (0) (Tr.node (2604166666666666666666666667) branch3216 branch3091)
    (Tr.node (0) branch3217 branch2841))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1909722222222222222222222223) branch3092 branch3218) (Tr.node (0) branch2963 branch3219))
    (Tr.node (0) (Tr.node (2612433862433862433862433865) branch3093 branch3220) (Tr.node (0)
    branch2728 branch3094))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3222 : Tr ℤ :=
  (Tr.node (0) (Tr.node (919117647058823529411764706) (Tr.node (425170068027210884353741496) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-800000000000000000000000000) .nil .nil) (Tr.node (0)
    (Tr.node (-439753737906772207563764291) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3223 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1041666666666666666666666666) (Tr.node (578703703703703703703703703)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (833333333333333333333333333) .nil .nil) (Tr.node (0)
    (Tr.node (248015873015873015873015873) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1296296296296296296296296297`. -/
def branch3224 : Tr ℤ :=
  (Tr.node (-1296296296296296296296296297) (Tr.node (0) (Tr.node (418760469011725293132328308)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (508130081300813008130081300) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1639660493827160493827160494`. -/
def branch3225 : Tr ℤ :=
  (Tr.node (1639660493827160493827160494) (Tr.node (0) (Tr.node (403225806451612903225806451)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (617283950617283950617283950) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3226 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1297577854671280276816608996) (Tr.node (-624219725343320848938826466)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-473036896877956480605487228) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3227 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1168224299065420560747663552) .nil .nil) (Tr.node (0) (Tr.node
    (-866551126516464471403812824) .nil .nil) (Tr.node (0) (Tr.node (400641025641025641025641025)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3228 : Tr ℤ :=
  (Tr.node (0) (Tr.node (6211068384318679767929077166) (Tr.node (-2339447683835438937479753809)
    (Tr.node (0) branch3096 branch3222) (Tr.node (0) branch2967 branch3223)) (Tr.node (0)
    (Tr.node (2232142857142857142857142859) branch3097 branch3098) (Tr.node (0) branch2732
    branch3099))) (Tr.node (0) (Tr.node (4546957671957671957671957673) (Tr.node
    (-1932989690721649484536082475) branch3224 branch2968) (Tr.node (0) branch3225 branch3226))
    (Tr.node (0) (Tr.node (2829635642135642135642135645) branch3101 branch3227) (Tr.node (0)
    branch2971 branch3103))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `9039375226057376622045818591`. -/
def branch3229 : Tr ℤ :=
  (Tr.node (9039375226057376622045818591) (Tr.node (-10962337270148718943246243420) (Tr.node
    (-9012699970698810672643924714) (Tr.node (9355488210817969825359597549) branch3113
    branch3121) (Tr.node (0) branch3130 branch3137)) (Tr.node (0) (Tr.node
    (-6706252886833490316545202306) branch3145 branch3152) (Tr.node (0) branch3159 branch3167)))
    (Tr.node (0) (Tr.node (-9294459902211064949710642798) (Tr.node
    (-5827850816582762198871011227) branch3174 branch3181) (Tr.node (0) branch3189 branch3197))
    (Tr.node (0) (Tr.node (0) branch3205 branch3213) (Tr.node (0) branch3221 branch3228))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3230 : Tr ℤ :=
  (Tr.node (0) (Tr.node (892857142857142857142857143) .nil .nil) (Tr.node (0) (Tr.node
    (-781250000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1519097222222222222222222223`. -/
def branch3231 : Tr ℤ :=
  (Tr.node (-1519097222222222222222222223) (Tr.node (925925925925925925925925925) (Tr.node
    (490196078431372549019607843) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-459558823529411764705882352) .nil .nil) (Tr.node (0) (Tr.node
    (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1388888888888888888888888889`. -/
def branch3232 : Tr ℤ :=
  (Tr.node (1388888888888888888888888889) (Tr.node (905797101449275362318840579) (Tr.node
    (377643504531722054380664652) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-679347826086956521739130434) .nil .nil) (Tr.node (0) (Tr.node (333333333333333333333333333)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1215277777777777777777777778`. -/
def branch3233 : Tr ℤ :=
  (Tr.node (-1215277777777777777777777778) (Tr.node (-1008064516129032258064516129) (Tr.node
    (-372023809523809523809523809) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3234 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1157407407407407407407407407) (Tr.node (-365497076023391812865497076)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-416666666666666666666666666) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1488095238095238095238095238`. -/
def branch3235 : Tr ℤ :=
  (Tr.node (1488095238095238095238095238) (Tr.node (0) (Tr.node (-512295081967213114754098360)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-694444444444444444444444444) .nil .nil) (Tr.node (0)
    (Tr.node (304136253041362530413625304) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1736111111111111111111111111`. -/
def branch3236 : Tr ℤ :=
  (Tr.node (1736111111111111111111111111) (Tr.node (868055555555555555555555556) (Tr.node
    (-548245614035087719298245614) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node (356125356125356125356125356)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4026993771244214418088381938`. -/
def branch3237 : Tr ℤ :=
  (Tr.node (-4026993771244214418088381938) (Tr.node (0) (Tr.node (-1872519841269841269841269843)
    (Tr.node (-2025462962962962962962962963) branch2974 branch3230) (Tr.node (0) branch3231
    branch2739)) (Tr.node (0) (Tr.node (-1581101190476190476190476193) branch3232 branch3107)
    (Tr.node (0) branch3108 branch3109))) (Tr.node (0) (Tr.node (3368882275132275132275132277)
    (Tr.node (-1674107142857142857142857144) branch3233 branch3110) (Tr.node (0) branch3234
    branch3111)) (Tr.node (0) (Tr.node (2562830687830687830687830689) branch3235 branch3112)
    (Tr.node (0) branch3236 branch2744))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1585144927536231884057971016`. -/
def branch3238 : Tr ℤ :=
  (Tr.node (-1585144927536231884057971016) (Tr.node (850340136054421768707482993) (Tr.node
    (478927203065134099616858237) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (661375661375661375661375661) .nil .nil) (Tr.node (0) (Tr.node (217013888888888888888888888)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1350308641975308641975308642`. -/
def branch3239 : Tr ℤ :=
  (Tr.node (-1350308641975308641975308642) (Tr.node (992063492063492063492063492) (Tr.node
    (443262411347517730496453900) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-425170068027210884353741496) .nil .nil) (Tr.node (0) (Tr.node (386996904024767801857585139)
    .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.SmallG2
