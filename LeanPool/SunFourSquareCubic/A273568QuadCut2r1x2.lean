/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves2
public import LeanPool.SunFourSquareCubic.A273568QuadLayers2

/-! # Quad Cut2r1x2 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut2r1x2_cuts_t0` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t0 : List Nat :=
  [2295138, 236002, 4696458, 4823554, 4902413, 628130, 2333058, 5740930, 236012, 630274, 628226,
    202242, 298501, 398819, 2229377, 3707236, 398851, 5639695, 2264549, 2264581, 398499, 2758145,
    471201, 5677570, 599490, 435714, 599566, 134209, 462050, 369058, 4461092, 561281, 1609988,
    298469, 438535, 132417, 1081697, 461090, 688481, 628237, 234914, 533860, 625153]
/-- Ordered certificate data `quadCut2r1x2_cuts_t1` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t1 : List Nat :=
  [197990, 199051, 2669893, 2828835, 330283, 2426403, 2819619, 532960]
/-- Ordered certificate data `quadCut2r1x2_cuts_t2` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t2 : List Nat :=
  [4395237, 1248549, 2690341, 594213, 560423, 625952, 462245, 1613319, 1686692, 626949, 2728197,
    634276, 1674533, 572743, 1542471, 566597, 494916, 493030, 65857, 3672385, 754186, 2499045,
    2362786, 265666, 2362829, 428194, 3408130, 657925, 2400741, 762304, 500160, 1444390]
/-- Ordered certificate data `quadCut2r1x2_cuts_t3` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t3 : List Nat :=
  [1684710, 3476807, 2592202, 401729, 762177, 5867717, 3782156, 3581379, 2733574, 4458946,
    3705282, 565698, 401890, 559558, 4753602, 3473603, 295107, 337091, 295008, 164294, 333254,
    464326, 2566598, 3580355, 2531392, 435298, 2531776, 1712576, 3580354, 5813698, 2531424,
    435650, 1312832, 1476672, 2525280, 1476706, 2400354, 2762176, 1780259, 5977184, 5813696,
    4622786, 2261090, 295200, 3843433, 702757]
/-- Ordered certificate data `quadCut2r1x2_cuts_t4` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t4 : List Nat :=
  [465121, 2688129, 2564455, 4394471, 756966, 760038, 756963, 2871744, 2624640, 525632, 2631204,
    1582624, 2859425, 3915905, 2703489, 472423, 437675, 1486119, 667081, 594338, 1651213, 3681828,
    535650, 3714475, 472424, 1486179, 2691330, 332034, 600322, 331180, 1805740, 764332, 1816968,
    1821064, 1641924, 1656226, 3707138, 2704642, 331176, 2694530, 1641864]
/-- Ordered certificate data `quadCut2r1x2_cuts_t5` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t5 : List Nat :=
  [4827629, 33323, 3746215, 670816, 670119, 501856, 1719712, 671139, 2599427, 633317, 2687534,
    491881, 595503, 66021, 1739237, 564777, 463139, 2557223, 2668839, 4293128, 231808, 132226,
    232776]
/-- Ordered certificate data `quadCut2r1x2_cuts_t6` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t6 : List Nat :=
  [596128, 596132, 759972, 4966693, 2534821, 2624705, 765089, 2529633, 2299139, 2688195, 525699,
    2491910, 1443331, 369101, 1415626, 1248714, 459840, 1515936, 498026, 1644906, 605546, 495042,
    2788802, 703938, 369061, 467371, 3343553, 2196673, 2556331, 1516005, 464360, 691554, 3606022,
    1347115, 3834306, 2195906, 1641930, 2821442, 1147234, 605643, 1641734]
/-- Ordered certificate data `quadCut2r1x2_cuts_t7` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t7 : List Nat :=
  [501856, 1381731, 333152, 2599456, 332896, 365925, 3640677, 5736809, 573965, 721423, 699872,
    2458085, 2633189, 4802094, 740675, 704706, 739788, 493863, 2657800, 567789, 658953, 640295,
    1675559]
/-- Ordered certificate data `quadCut2r1x2_cuts_t8` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t8 : List Nat :=
  [770310, 2625729, 767432, 2636993, 2867393, 1819105, 1819110, 755908, 767236, 4961732, 4950276,
    776454, 6012033, 3900774, 2637281, 1818081, 6012388, 2637286, 1818086, 4227430, 3670374,
    3671398, 2557290, 465354, 1584651, 2622945, 2590177, 530918, 66853, 2595302, 3639780, 2365956,
    2833765, 1780069, 2588901, 501989, 721189, 3647845, 2532876, 437772, 3581451, 298343, 603648,
    2568257]
/-- Ordered certificate data `quadCut2r1x2_cuts_t9` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t9 : List Nat :=
  [770438, 601482, 1671593, 360809, 2870630, 1573289, 2736553, 1673644, 2738604, 4664677, 534659,
    2726018, 2726082, 3774660, 2726114, 5871844, 2726118, 202242, 1671426, 2726242, 2726246,
    605477, 2429352, 3775019, 773668, 199211, 2722347, 1677826, 3774980, 1247751, 432356, 465412,
    590118, 605513, 1247362, 657797, 4819431, 633281, 1674465, 2723297, 4295143, 3771879, 2737607,
    400802, 569890, 2660912, 1246755, 755235, 400482]
/-- Ordered certificate data `quadCut2r1x2_cuts_t10` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t10 : List Nat :=
  [639463, 2426148, 754980, 2861348, 3778854, 3676580, 2294913, 2425985, 4528321, 1246497,
    2426145, 1382689, 1246500, 1382692, 4528422, 765320, 2633132, 1508909, 5872070, 2622753,
    2631969, 3671460, 3704228, 5816740, 5511430, 235972, 268742, 268744, 198084, 628932, 2786433,
    1547687, 3647911, 501989, 3713253, 2432423, 564711, 2864678, 2499114, 467498, 3547693, 602533,
    265763, 2466881]
/-- Ordered certificate data `quadCut2r1x2_cuts_t11` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t11 : List Nat :=
  [1673578, 492736, 2197866, 5713319, 1608171, 2296228, 2164203, 1607147, 462218, 571885, 197956,
    2853060, 2853284, 1821890, 3849675, 560612, 331239, 331244, 4950213, 2853058, 1804834, 774690,
    3901990, 1822245, 765478, 199174, 762053, 3901965, 2722317, 773645, 2852994, 2853282, 1608130,
    2853026, 2853028, 5867813, 493825, 1640609, 2689313, 3737893, 4835621, 2162949, 628039,
    730466, 530944, 1819136, 295426, 2851376, 730176]
/-- Ordered certificate data `quadCut2r1x2_cuts_t12` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t12 : List Nat :=
  [461158, 2690535, 1821159, 601447, 2525639, 1640935, 690631, 1378534, 4969701, 590309, 691687,
    1770021, 592355, 1681797, 563756, 3769729, 640385, 534820, 393607, 600454, 328069, 2532647,
    2535719, 432387, 436483, 2700648, 603394, 2700642, 631010, 3716546, 628263, 1680900]
/-- Ordered certificate data `quadCut2r1x2_cuts_t13` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t13 : List Nat :=
  [3768578, 5865602, 622852, 426242, 5879042, 435490, 4819172, 2361892, 3410474, 3547392, 1312932,
    432513, 435585, 3751301, 2697608, 3718272, 503936, 569472, 569440, 2600196, 666884, 670980,
    673028, 3580160, 401472, 3580002, 4456706, 3580162, 1479939, 2531587, 3580000, 401666,
    1679424, 3584064, 2728032, 1679458, 1684578, 2495747, 1547776, 4463712, 5873922, 4456707,
    3818560, 569827, 365031, 2494957]
/-- Ordered certificate data `quadCut2r1x2_cuts_t14` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t14 : List Nat :=
  [2867618, 776482, 2873666, 776521, 5745034, 774690, 657762, 4327979, 657954, 4958530, 723490,
    4950562, 602663, 664864, 2801857, 3834278, 665120, 4793897, 2771239, 2771495, 664800, 2758177,
    369889, 4629026, 396546, 401954, 396840, 602407, 1737158, 706625, 601250, 472418, 688321,
    4896262, 303557, 634338, 704897, 561569, 1622433, 394662, 625185, 657963, 741730]
/-- Ordered certificate data `quadCut2r1x2_cuts_t15` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t15 : List Nat :=
  [2425223, 770468, 773546, 2596352, 638477, 2629120, 2637312, 427299]
/-- Ordered certificate data `quadCut2r1x2_cuts_t16` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t16 : List Nat :=
  [2820641, 2195811, 1246768, 2868641, 131425, 2818497, 132257, 1573282]
/-- Ordered certificate data `quadCut2r1x2_cuts_t17` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t17 : List Nat :=
  [2567653, 3639688, 66984, 2755116, 528646, 202082, 532743, 434663, 636391, 2467301, 1807909,
    3905063, 2725383, 755247, 675305, 6004962, 4456674, 1679587, 3875043, 1789155, 2728419,
    3869923, 1821959, 1822184, 4459747, 2821575, 1687815, 1674467, 2821447, 500194, 1678823]
/-- Ordered certificate data `quadCut2r1x2_cuts_t18` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t18 : List Nat :=
  [464416, 464429, 2832933, 5980513, 430505, 672170, 3883329, 2835809, 1791201, 4891044, 2755017,
    1739209, 3916336, 1442210, 3907074, 1585709, 2798114, 2624930, 603458, 1739906, 464230,
    464069, 464229, 2788546, 2788802, 1776866, 2556261, 688578, 2796896, 2796576, 4430215, 563744]
/-- Ordered certificate data `quadCut2r1x2_cuts_t19` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t19 : List Nat :=
  [3380387, 2790563, 695459, 4855176, 1719688, 2833667, 365925, 365829, 527783, 528811, 534954,
    2703682, 1577155, 527587, 737510, 2231715, 2330019, 1577382, 626947, 233699, 5774563, 233895,
    725187, 1786051, 403945, 2395395, 2792805]
/-- Ordered certificate data `quadCut2r1x2_cuts_t20` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t20 : List Nat :=
  [2465287, 667139, 667147, 1282209, 3376513, 2326945, 5473697, 165259, 696811, 667044, 5673318,
    2725352, 1675752, 2295344, 1615202, 1345035, 3873314, 2396674, 2688354, 265602, 1642690,
    666852, 667047, 2665895, 2691202, 561410, 2691330, 1776802, 2560419, 2560097, 6019397, 754179]
/-- Ordered certificate data `quadCut2r1x2_cuts_t21` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t21 : List Nat :=
  [670119, 670151, 1381834, 5903818, 2432448, 2756832, 725216, 3887328, 2196866, 1737856, 591008,
    230564, 2804064, 2836832, 1738084, 591205, 492939, 689579, 501225, 2699712, 690624, 4916384,
    742560, 742757, 1279104, 695424, 2822567]
/-- Ordered certificate data `quadCut2r1x2_cuts_t22` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t22 : List Nat :=
  [2704800, 2727425, 1819184, 2294113, 704737, 2661633, 705953, 1607010]
/-- Ordered certificate data `quadCut2r1x2_cuts_t23` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_t23 : List Nat :=
  [2730442, 2567463, 2725386, 639435, 774562, 264485, 434469, 427461, 689604, 2568487, 3807749,
    1710599, 2755109, 530953, 166377, 4626594, 5813410, 1280160, 1476768, 3579040, 2525472,
    3742880, 1247685, 1247689, 4797600, 2694405, 1115589, 1640608, 2694533, 436514, 1771813]

private theorem ok_t0 : validCell 18 24 moves L1 L2 2 0 quadCut2r1x2_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 24 moves L1 L2 2 1 quadCut2r1x2_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 24 moves L1 L2 2 2 quadCut2r1x2_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 24 moves L1 L2 2 3 quadCut2r1x2_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 24 moves L1 L2 2 4 quadCut2r1x2_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 24 moves L1 L2 2 5 quadCut2r1x2_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 24 moves L1 L2 2 6 quadCut2r1x2_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 24 moves L1 L2 2 7 quadCut2r1x2_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 24 moves L1 L2 2 8 quadCut2r1x2_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 24 moves L1 L2 2 9 quadCut2r1x2_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 24 moves L1 L2 2 10 quadCut2r1x2_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 24 moves L1 L2 2 11 quadCut2r1x2_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 24 moves L1 L2 2 12 quadCut2r1x2_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 24 moves L1 L2 2 13 quadCut2r1x2_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 24 moves L1 L2 2 14 quadCut2r1x2_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 24 moves L1 L2 2 15 quadCut2r1x2_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 24 moves L1 L2 2 16 quadCut2r1x2_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 24 moves L1 L2 2 17 quadCut2r1x2_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 24 moves L1 L2 2 18 quadCut2r1x2_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 24 moves L1 L2 2 19 quadCut2r1x2_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 24 moves L1 L2 2 20 quadCut2r1x2_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 24 moves L1 L2 2 21 quadCut2r1x2_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 24 moves L1 L2 2 22 quadCut2r1x2_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 24 moves L1 L2 2 23 quadCut2r1x2_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r1x2_cuts_r1_x2` for the quad cut2r1x2 case. -/
noncomputable def quadCut2r1x2_cuts_r1_x2 : List (List Nat) :=
  [quadCut2r1x2_cuts_t0, quadCut2r1x2_cuts_t1, quadCut2r1x2_cuts_t2, quadCut2r1x2_cuts_t3,
    quadCut2r1x2_cuts_t4, quadCut2r1x2_cuts_t5, quadCut2r1x2_cuts_t6, quadCut2r1x2_cuts_t7,
    quadCut2r1x2_cuts_t8, quadCut2r1x2_cuts_t9,
    quadCut2r1x2_cuts_t10, quadCut2r1x2_cuts_t11, quadCut2r1x2_cuts_t12, quadCut2r1x2_cuts_t13,
      quadCut2r1x2_cuts_t14, quadCut2r1x2_cuts_t15, quadCut2r1x2_cuts_t16, quadCut2r1x2_cuts_t17,
      quadCut2r1x2_cuts_t18,
    quadCut2r1x2_cuts_t19, quadCut2r1x2_cuts_t20, quadCut2r1x2_cuts_t21, quadCut2r1x2_cuts_t22,
      quadCut2r1x2_cuts_t23]

theorem cut_r1_x2 : validRepRound 18 24 moves L1 L2 2 quadCut2r1x2_cuts_r1_x2 = true := by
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

end Sun273568.Quad.Prune2
