/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves3
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3

/-! # Quad Cut3r1x0 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut3r1x0_cuts_t0` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t0 : List Nat := [539177,1918409,469280,2762017]
/-- Ordered certificate data `quadCut3r1x0_cuts_t1` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t1 : List Nat :=
  [3709025, 2018851, 2004358, 2430147, 1837408, 2498888, 737703, 3880425, 694566, 623969, 526862]
/-- Ordered certificate data `quadCut3r1x0_cuts_t2` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t2 : List Nat :=
  [3076226, 950692, 1971623, 2163809, 2361859, 333315, 797024, 3029252, 2566403, 1984872, 842246,
    2828808, 2927110, 3987976, 3813729, 2964840, 1611873, 2591208, 972259, 966120, 469510, 702982,
    165059]
/-- Ordered certificate data `quadCut3r1x0_cuts_t3` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t3 : List Nat :=
  [4396129, 2659425, 533955, 828708, 1418304, 3447041, 2559236, 466370, 3035620, 336392, 662724,
    2996484, 668129, 911820]
/-- Ordered certificate data `quadCut3r1x0_cuts_t4` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t4 : List Nat :=
  [504233, 1773761, 659681, 2763072, 2724065, 738625, 2566368, 1714272, 561377, 4051207, 669152,
    3061216, 3028196, 3028452, 4124133, 426471, 655847, 4051431, 3042792, 672993, 2265601, 675075,
    971233, 264707, 831817, 1885513, 1769858, 632320, 1791462]
/-- Ordered certificate data `quadCut3r1x0_cuts_t5` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t5 : List Nat :=
  [2898341, 2898469, 802210, 867618, 3849769, 3652143, 802274, 3946989, 3948066, 2898479, 3948079,
    798245, 2434569, 667136, 797219, 6051872, 844065, 2926887, 2893088, 3902917, 462318, 1510861,
    2964968, 855302, 675200, 665120, 658982]
/-- Ordered certificate data `quadCut3r1x0_cuts_t6` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t6 : List Nat :=
  [399654, 808133, 1443365, 722469, 436649, 4827655, 335370, 5003780, 335168, 803329, 557615,
    702656]
/-- Ordered certificate data `quadCut3r1x0_cuts_t7` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t7 : List Nat := [3029412,3002851,872744]
/-- Ordered certificate data `quadCut3r1x0_cuts_t8` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t8 : List Nat := [3002624,3032391,906734]
/-- Ordered certificate data `quadCut3r1x0_cuts_t9` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t9 : List Nat :=
  [875717, 1673766, 821798, 632261, 267683, 4593156, 5037575, 267789, 595402, 869539, 769538,
    462376]
/-- Ordered certificate data `quadCut3r1x0_cuts_t10` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t10 : List Nat :=
  [2868550, 2868774, 770369, 704961, 3719720, 4014638, 770305, 2868552, 3916321, 3916328, 2868776,
    758310, 5037154, 889347, 759328, 2857411, 2823620, 776642, 2299406, 557352, 3932454, 1605961,
    688613, 3850728, 885285, 897379, 891427]
/-- Ordered certificate data `quadCut3r1x0_cuts_t11` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t11 : List Nat :=
  [639434, 1879202, 2659459, 2501762, 896130, 2987427, 833954, 470146, 2468354, 1938528, 3033316,
    593156, 888068, 3033351, 897504, 4084200, 978178, 4051204, 4116742, 4051428, 903427, 3066115,
    899202, 1871201, 1926405, 399875, 230912, 1784269, 740813]
/-- Ordered certificate data `quadCut3r1x0_cuts_t12` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t12 : List Nat :=
  [497952, 5579840, 3614784, 1249377, 727495, 2770407, 235023, 3042567, 893157, 904450, 2654695,
    3447266, 565537, 708969]
/-- Ordered certificate data `quadCut3r1x0_cuts_t13` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t13 : List Nat :=
  [3076321, 953671, 1976644, 759171, 333312, 2328064, 2163776, 2659808, 3032551, 1979884, 842245,
    2921999, 2823685, 3987983, 329888, 562693, 869893, 2802156, 4050306, 977152, 967144, 2622952,
    1516608]
/-- Ordered certificate data `quadCut3r1x0_cuts_t14` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t14 : List Nat :=
  [2565184, 834884, 2727405, 1803651, 2430112, 2009445, 2011680, 2935240, 861637, 493065, 395650]
/-- Ordered certificate data `quadCut3r1x0_cuts_t15` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t15 : List Nat := [572974,562627,1751497,2988482]
/-- Ordered certificate data `quadCut3r1x0_cuts_t16` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t16 : List Nat :=
  [67117, 663972, 336292, 958693, 540207, 4083212, 940556, 741900]
/-- Ordered certificate data `quadCut3r1x0_cuts_t17` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t17 : List Nat :=
  [460261, 2732547, 955952, 4111906, 1614305, 1868261, 1868266]
/-- Ordered certificate data `quadCut3r1x0_cuts_t18` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t18 : List Nat :=
  [559366, 2732544, 4112929, 961072, 1772806, 1772968, 1514754]
/-- Ordered certificate data `quadCut3r1x0_cuts_t19` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t19 : List Nat :=
  [67114, 957636, 892231, 234823, 910859, 943627, 540200, 4076043]
/-- Ordered certificate data `quadCut3r1x0_cuts_t20` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t20 : List Nat :=
  [901600, 3008963, 2970819, 2787459, 2625893, 3678437, 2495909, 604710, 921796, 2328806, 132260,
    561348, 132293, 1318374, 1812928, 4889026, 1907138, 1972674, 939458, 596417, 2431424, 794090,
    3841511, 4122721, 1482218, 972289, 793922, 695361, 873537, 2791489, 1906786, 466242, 5052867,
    867878, 3748386, 1722921, 2754089]
/-- Ordered certificate data `quadCut3r1x0_cuts_t21` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t21 : List Nat :=
  [1444390, 1881444, 801261, 365859, 5054529, 3769568, 2961795, 2010176, 979008, 2366978, 1416706,
    1450345, 3575237, 1908897, 1791265, 2872609, 6116641, 776481, 875809, 1740229, 5677447,
    3875211, 2985412, 1148260, 888264]
/-- Ordered certificate data `quadCut3r1x0_cuts_t22` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t22 : List Nat :=
  [771400, 1672741, 1788295, 1678796, 2366977, 2003041, 1315329, 979041, 2805088, 3541123,
    4889665, 332224, 5840228, 2923915, 2752807, 1114503, 655849, 808386, 3735846, 1900838, 844226,
    2974146, 1926594, 1744066, 5068226]
/-- Ordered certificate data `quadCut3r1x0_cuts_t23` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_t23 : List Nat :=
  [2730310, 570917, 670979, 2806048, 2970784, 2950368, 2600326, 2596036, 1318149, 362693, 470245,
    362726, 2360484, 928997, 1840419, 2397475, 5055777, 1975585, 944417, 435490, 1746209, 860225,
    565665, 4006977, 1745952, 4891936, 762280, 4006148, 762273, 977410, 1647016, 3068992, 873537,
    2984494, 3782177, 1947182, 705061]

private theorem ok_t0 : validCell 18 30 moves L1 L2 0 0 quadCut3r1x0_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 30 moves L1 L2 0 1 quadCut3r1x0_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 30 moves L1 L2 0 2 quadCut3r1x0_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 30 moves L1 L2 0 3 quadCut3r1x0_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 30 moves L1 L2 0 4 quadCut3r1x0_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 30 moves L1 L2 0 5 quadCut3r1x0_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 30 moves L1 L2 0 6 quadCut3r1x0_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 30 moves L1 L2 0 7 quadCut3r1x0_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 30 moves L1 L2 0 8 quadCut3r1x0_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 30 moves L1 L2 0 9 quadCut3r1x0_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 30 moves L1 L2 0 10 quadCut3r1x0_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 30 moves L1 L2 0 11 quadCut3r1x0_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 30 moves L1 L2 0 12 quadCut3r1x0_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 30 moves L1 L2 0 13 quadCut3r1x0_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 30 moves L1 L2 0 14 quadCut3r1x0_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 30 moves L1 L2 0 15 quadCut3r1x0_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 30 moves L1 L2 0 16 quadCut3r1x0_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 30 moves L1 L2 0 17 quadCut3r1x0_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 30 moves L1 L2 0 18 quadCut3r1x0_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 30 moves L1 L2 0 19 quadCut3r1x0_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 30 moves L1 L2 0 20 quadCut3r1x0_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 30 moves L1 L2 0 21 quadCut3r1x0_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 30 moves L1 L2 0 22 quadCut3r1x0_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 30 moves L1 L2 0 23 quadCut3r1x0_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r1x0_cuts_r1_x0` for the quad cut3r1x0 case. -/
noncomputable def quadCut3r1x0_cuts_r1_x0 : List (List Nat) :=
  [quadCut3r1x0_cuts_t0, quadCut3r1x0_cuts_t1, quadCut3r1x0_cuts_t2, quadCut3r1x0_cuts_t3,
    quadCut3r1x0_cuts_t4, quadCut3r1x0_cuts_t5, quadCut3r1x0_cuts_t6, quadCut3r1x0_cuts_t7,
    quadCut3r1x0_cuts_t8, quadCut3r1x0_cuts_t9,
    quadCut3r1x0_cuts_t10, quadCut3r1x0_cuts_t11, quadCut3r1x0_cuts_t12, quadCut3r1x0_cuts_t13,
      quadCut3r1x0_cuts_t14, quadCut3r1x0_cuts_t15, quadCut3r1x0_cuts_t16, quadCut3r1x0_cuts_t17,
      quadCut3r1x0_cuts_t18,
    quadCut3r1x0_cuts_t19, quadCut3r1x0_cuts_t20, quadCut3r1x0_cuts_t21, quadCut3r1x0_cuts_t22,
      quadCut3r1x0_cuts_t23]

theorem cut_r1_x0 : validRepRound 18 30 moves L1 L2 0 quadCut3r1x0_cuts_r1_x0 = true := by
  unfold validRepRound
  rw [List.all_eq_true]
  intro t ht
  rw [List.mem_range] at ht
  have h24 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t =
    10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨
    t = 21 ∨ t = 22 ∨ t = 23 := by omega
  rcases h24 with rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl|
    rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl
  · exact ok_t0
  · exact ok_t1
  · exact ok_t2
  · exact ok_t3
  · exact ok_t4
  · exact ok_t5
  · exact ok_t6
  · exact ok_t7
  · exact ok_t8
  · exact ok_t9
  · exact ok_t10
  · exact ok_t11
  · exact ok_t12
  · exact ok_t13
  · exact ok_t14
  · exact ok_t15
  · exact ok_t16
  · exact ok_t17
  · exact ok_t18
  · exact ok_t19
  · exact ok_t20
  · exact ok_t21
  · exact ok_t22
  · exact ok_t23

end Sun273568.Quad.Prune3
