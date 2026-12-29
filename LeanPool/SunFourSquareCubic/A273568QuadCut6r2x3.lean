/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6

/-! # Quad Cut6r2x3 -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut6r2x3_cuts_t0` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t0 : List Nat :=
  [877930, 3032491, 3032523, 1918411, 4081002, 6163882, 6178218, 6178250, 1882662, 1510959,
    2858600, 843265, 2929217, 976449, 3547727, 466179, 4037895, 2924099, 269891, 5125580, 909828,
    3009028, 3076620, 1991182, 1925668, 4077100, 429614, 931374, 942638, 1925680, 3039792, 975374,
    3076622, 4010500, 400976, 3041796, 942631, 3028356, 1856011, 1857035, 2332174, 2006542,
    738732, 941514, 2803114, 6019500, 2972043]
/-- Ordered certificate data `quadCut6r2x3_cuts_t1` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t1 : List Nat :=
  [661797, 295208, 2956804, 5411273, 3311118, 2494528, 3577454, 3540066, 2986434, 2262531]
/-- Ordered certificate data `quadCut6r2x3_cuts_t2` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t2 : List Nat :=
  [1652166, 2771495, 1781163, 5743904, 3052992, 1653220, 844331, 1346976, 1640802, 4293034]
/-- Ordered certificate data `quadCut6r2x3_cuts_t3` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t3 : List Nat :=
  [3983814, 855434, 628103, 772646, 2919616, 4361600, 759175, 838080, 2688454, 820678, 2918854,
    3787072, 591296, 796169, 3905798, 3989030, 2918594, 1818818, 2918754, 1884514, 2918758,
    821830, 5036194, 3816008, 3984736, 1870274, 3738050, 1886658, 3738059, 3846671, 3060073,
    955785, 796041, 864745, 792073, 2492898, 1246833, 3546738, 1449584, 398960]
/-- Ordered certificate data `quadCut6r2x3_cuts_t4` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t4 : List Nat :=
  [1617984, 1618048, 808460, 824929, 976481, 6007336, 822753, 2855471, 2562339]
/-- Ordered certificate data `quadCut6r2x3_cuts_t5` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t5 : List Nat :=
  [2966659, 5800420, 869860, 852462, 3902754, 6196841, 538854, 1936673, 526886, 1774913, 737606,
    3782919, 5880037, 3905731, 200901, 2870501, 1817095, 670245, 3905763, 2857189, 4967719,
    1823269, 4967975, 2726085, 5102882, 3772966, 633029, 633125, 2870565, 3001635, 2965956,
    502054, 3783974, 1719715, 872867]
/-- Ordered certificate data `quadCut6r2x3_cuts_t6` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t6 : List Nat :=
  [5812352, 2501762, 3845515, 1858020, 1617291, 1754507, 1757644, 873932, 3846594, 864548, 864713,
    3613098, 3610122, 2564621, 3610026, 1709482, 3313165, 2561549]
/-- Ordered certificate data `quadCut6r2x3_cuts_t7` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t7 : List Nat :=
  [869859, 852453, 557216, 3715232, 869861, 2665828, 1720897, 5980737, 5984833, 737864, 1720899,
    2630049, 3922500]
/-- Ordered certificate data `quadCut6r2x3_cuts_t8` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t8 : List Nat := [655722,2769354,2771402,300622,2467401]
/-- Ordered certificate data `quadCut6r2x3_cuts_t9` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t9 : List Nat :=
  [2433572, 2468388, 369196, 764002, 2599107, 502979, 769219, 1452322, 2599203, 503075, 3516710,
    5614118, 1878147, 4697638, 4530720, 1550883, 6072868, 3976740, 2697504, 3028512, 3582500,
    3583524, 833060, 5055780, 1910148, 1910153, 664864, 402816, 664960, 668032, 337190, 3057958,
    3058150, 2427075, 370882, 370978, 3514662, 2597158, 3000615, 4688265, 6143272, 886184,
    2597414, 594215, 5612070, 2597417, 2009350, 4104486, 4686249, 4096294, 3023142, 928040,
    917926, 4079017, 3481728, 4008196, 2959656, 1311137, 802220, 2721031, 3707207, 721324,
    2663808, 730496, 738688, 1903908]
/-- Ordered certificate data `quadCut6r2x3_cuts_t10` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t10 : List Nat :=
  [2468395, 366158, 2954734, 164431, 3473955, 370947, 4001281, 2963949, 5909024, 2964045, 965197,
    977485, 2965071, 2434440, 328072]
/-- Ordered certificate data `quadCut6r2x3_cuts_t11` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t11 : List Nat :=
  [3642828, 2264454, 3640710, 3548544, 300320, 2827657, 1573354]
/-- Ordered certificate data `quadCut6r2x3_cuts_t12` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t12 : List Nat :=
  [1988801, 4080963, 3034627, 4834563, 892529, 967939, 2803011, 3037505, 842218, 1825089, 2023018,
    1746243, 468163, 1477952, 701536, 3575178, 429440, 734595]
/-- Ordered certificate data `quadCut6r2x3_cuts_t13` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t13 : List Nat :=
  [896291, 2229576, 2295306, 1217130, 2298179, 2791747, 2986595, 133379, 133443, 1739075, 2556000]
/-- Ordered certificate data `quadCut6r2x3_cuts_t14` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t14 : List Nat := [1719680,889193,1311048]
/-- Ordered certificate data `quadCut6r2x3_cuts_t15` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t15 : List Nat :=
  [5083427, 919875, 938307, 2691427, 4031907, 3042627, 4047076, 1937961, 728653, 3769805, 2720997,
    4081986, 919874, 2230627, 659779, 4919619, 2837831, 4788586, 6183402, 2018631, 2691395,
    2721152, 559595, 2704745, 2296290, 4932175]
/-- Ordered certificate data `quadCut6r2x3_cuts_t16` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t16 : List Nat :=
  [2854316, 265643, 336299, 691627, 3844458, 726561, 907809, 6183393, 3023407, 729569, 3839491,
    4831744, 2668771, 5133639, 3986915, 462944, 6182375, 3543631, 265641, 3844451, 5122410]
/-- Ordered certificate data `quadCut6r2x3_cuts_t17` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t17 : List Nat :=
  [2800867, 706919, 200101, 699715, 2866599, 2790723, 265571, 698730, 2754853, 100578, 690402,
    3737959, 690690, 1673735, 5933575, 2984455, 4052487, 690240, 100706, 100711, 2702695, 100875,
    922944, 167265, 3313057, 3017248, 923178, 3017280, 2603269, 638213, 4919621, 689248, 100709,
    2791939, 2561184, 6011109, 167269, 464384, 464389, 167435, 6018275, 264551, 265575, 3837347,
    500071, 167331, 628229, 2299405, 1817827, 1182208, 2464265, 757091, 2869607, 702720, 2603271,
    1444363, 4327680, 3778917, 2984160, 4085059, 3606789, 1791402, 559264, 571552, 727625, 730539,
    2329056, 2828800, 731744, 4926064, 3921283, 6215080, 393507, 2969857, 2758081, 655617, 852225,
    655622, 852230, 3312801, 2490563, 3539238, 3604867, 466413, 4665769, 3846569, 5157289,
    4110761, 2963948, 673025]
/-- Ordered certificate data `quadCut6r2x3_cuts_t18` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t18 : List Nat :=
  [265643, 2856166, 3908011, 2659777, 4969895, 2007591, 658720, 5814625, 1820006, 469345, 1742273,
    1754561, 666883, 5909800, 807208, 3515648, 2764032, 1518880, 2764064, 702857, 6050048]
/-- Ordered certificate data `quadCut6r2x3_cuts_t19` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t19 : List Nat :=
  [330186, 3476940, 436682, 436548, 436612, 4361606, 5016966, 3007916, 2830629, 5769345, 6144225,
    2984455, 4721217, 2591300, 1720548, 3770887, 3030597, 4688455, 493925, 5980577, 2637387,
    1968549, 1971621, 500295, 4721060, 920132, 933444, 2758149, 4786699, 166368, 3773957, 3279241,
    4033024, 955909, 4116997, 641547, 4087077, 6130240, 2754720, 1824929, 2983201, 3888545,
    4052545, 2699845, 3751493, 3033669, 3650119, 700999, 2802253, 4694407, 1982023, 2591308,
    4064841, 6143559, 906823, 791845, 1945001, 2363785]
/-- Ordered certificate data `quadCut6r2x3_cuts_t20` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t20 : List Nat :=
  [954952, 872513, 5543363, 3053059, 4067852, 1217038, 905604]
/-- Ordered certificate data `quadCut6r2x3_cuts_t21` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t21 : List Nat :=
  [641254, 1953031, 2494790, 2699622, 2732390, 641383, 2494826, 336064, 767428, 865732, 4021700,
    565701, 864708, 829998, 333422, 436846, 830062, 830065, 1616262, 3408064, 4012161, 1814785,
    2564512, 860352, 1908929, 1442048, 499744, 867713, 5056900, 1311136, 1507744, 5056940,
    5644448, 5644449, 567846, 1911174]
/-- Ordered certificate data `quadCut6r2x3_cuts_t22` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t22 : List Nat := [2556321,768417,754218,426241,436481,1850889]
/-- Ordered certificate data `quadCut6r2x3_cuts_t23` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_t23 : List Nat := [4832486,4121861,979205,525858]

private theorem ok_t0 : validCell 20 30 moves L2 L3 3 0 quadCut6r2x3_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 20 30 moves L2 L3 3 1 quadCut6r2x3_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 20 30 moves L2 L3 3 2 quadCut6r2x3_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 20 30 moves L2 L3 3 3 quadCut6r2x3_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 20 30 moves L2 L3 3 4 quadCut6r2x3_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 20 30 moves L2 L3 3 5 quadCut6r2x3_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 20 30 moves L2 L3 3 6 quadCut6r2x3_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 20 30 moves L2 L3 3 7 quadCut6r2x3_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 20 30 moves L2 L3 3 8 quadCut6r2x3_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 20 30 moves L2 L3 3 9 quadCut6r2x3_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 20 30 moves L2 L3 3 10 quadCut6r2x3_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 20 30 moves L2 L3 3 11 quadCut6r2x3_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 20 30 moves L2 L3 3 12 quadCut6r2x3_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 20 30 moves L2 L3 3 13 quadCut6r2x3_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 20 30 moves L2 L3 3 14 quadCut6r2x3_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 20 30 moves L2 L3 3 15 quadCut6r2x3_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 20 30 moves L2 L3 3 16 quadCut6r2x3_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 20 30 moves L2 L3 3 17 quadCut6r2x3_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 20 30 moves L2 L3 3 18 quadCut6r2x3_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 20 30 moves L2 L3 3 19 quadCut6r2x3_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 20 30 moves L2 L3 3 20 quadCut6r2x3_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 20 30 moves L2 L3 3 21 quadCut6r2x3_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 20 30 moves L2 L3 3 22 quadCut6r2x3_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 20 30 moves L2 L3 3 23 quadCut6r2x3_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r2x3_cuts_r2_x3` for the quad cut6r2x3 case. -/
noncomputable def quadCut6r2x3_cuts_r2_x3 : List (List Nat) :=
  [quadCut6r2x3_cuts_t0, quadCut6r2x3_cuts_t1, quadCut6r2x3_cuts_t2, quadCut6r2x3_cuts_t3,
    quadCut6r2x3_cuts_t4, quadCut6r2x3_cuts_t5, quadCut6r2x3_cuts_t6, quadCut6r2x3_cuts_t7,
    quadCut6r2x3_cuts_t8, quadCut6r2x3_cuts_t9,
    quadCut6r2x3_cuts_t10, quadCut6r2x3_cuts_t11, quadCut6r2x3_cuts_t12, quadCut6r2x3_cuts_t13,
      quadCut6r2x3_cuts_t14, quadCut6r2x3_cuts_t15, quadCut6r2x3_cuts_t16, quadCut6r2x3_cuts_t17,
      quadCut6r2x3_cuts_t18,
    quadCut6r2x3_cuts_t19, quadCut6r2x3_cuts_t20, quadCut6r2x3_cuts_t21, quadCut6r2x3_cuts_t22,
      quadCut6r2x3_cuts_t23]

theorem cut_r2_x3 : validRepRound 20 30 moves L2 L3 3 quadCut6r2x3_cuts_r2_x3 = true := by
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

end Sun273568.Quad.Prune6
