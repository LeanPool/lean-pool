/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves2
public import LeanPool.SunFourSquareCubic.A273568QuadLayers2

/-! # Quad Cut2r1x6 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut2r1x6_cuts_t0` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t0 : List Nat :=
  [3912172, 366883, 1682725, 1682917, 536073, 732681, 737805, 268707, 405004, 1316359, 5538848,
    296480, 3442209, 328098, 2195618, 557605, 294944, 3178817, 262304, 1772706, 1279521, 1740167,
    329248, 536044, 5603808, 328868, 1148294]
/-- Ordered certificate data `quadCut2r1x6_cuts_t1` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t1 : List Nat :=
  [773600, 662691, 1579236, 1580261, 2332935, 229733, 1580389, 4724866, 530658, 232804, 197952,
    361920, 464226, 506212, 494948, 567525]
/-- Ordered certificate data `quadCut2r1x6_cuts_t2` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t2 : List Nat :=
  [462351, 4962831, 472455, 2631904, 533632, 731360, 2462021, 524577, 2702728, 597541, 761381,
    3579205, 437573, 164297, 495942, 659782, 671046, 3818625]
/-- Ordered certificate data `quadCut2r1x6_cuts_t3` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t3 : List Nat :=
  [631296, 1609956, 266470, 533536, 534048, 534049, 2366789, 368010, 2265248, 266560, 168165,
    4497664, 1413445, 2465093, 2363552, 595237, 371170]
/-- Ordered certificate data `quadCut2r1x6_cuts_t4` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t4 : List Nat :=
  [491881, 738562, 738818, 531878, 2756804, 5868933, 2528748, 603626, 2701703, 464364, 674151]
/-- Ordered certificate data `quadCut2r1x6_cuts_t5` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t5 : List Nat :=
  [2332037, 400773, 400844, 428525, 1744325, 3380684, 2837601, 635041, 499045, 4587973, 2624642,
    2624866, 757090, 1543524, 2821476, 1588580, 2833764, 1449413, 4424133, 2329959]
/-- Ordered certificate data `quadCut2r1x6_cuts_t6` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t6 : List Nat :=
  [229826, 229922, 567789, 4786503, 3809609, 265609, 2460997, 666953, 167333, 2790596, 722276]
/-- Ordered certificate data `quadCut2r1x6_cuts_t7` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t7 : List Nat :=
  [2838856, 2838855, 1773831, 730440, 631145, 730439, 731559, 5809415, 2688194, 2688418, 596386,
    1377702, 2432422, 2694566, 1649062, 1778951, 4932871, 2836901, 2328608, 297185]
/-- Ordered certificate data `quadCut2r1x6_cuts_t8` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t8 : List Nat :=
  [230755, 400771, 400773, 2627040, 232611, 363877, 4723113, 1622305, 229669, 524713, 5771680,
    2331845, 1707463, 3884523, 1707502, 3706347, 200194, 571882, 563562, 571754, 1510759, 3808484,
    696780, 528512, 463328, 607264, 674017, 571872, 2557248, 2622791, 1574214]
/-- Ordered certificate data `quadCut2r1x6_cuts_t9` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t9 : List Nat :=
  [2759874, 3906754, 2871490, 1215585, 1447297, 1216001, 1445377, 1447425, 300553, 2753730,
    2852034, 2720032, 3801376, 1215905, 3309857, 674337, 2392353, 3542561, 1642017, 396320,
    398625, 2397545, 300555, 1179776, 1715361, 3804705, 560679, 1618476, 2661472, 674339, 1545539,
    593354, 2264618, 2732129, 2428455, 404804, 398730, 2766082, 4359427, 625889]
/-- Ordered certificate data `quadCut2r1x6_cuts_t10` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t10 : List Nat :=
  [2753827, 739552, 730432, 730439, 737696, 1643781, 2326953, 1643816, 2687401, 772642, 360841,
    360876, 754092, 1650085, 2823365, 430408, 604583, 5932523, 1081825, 738791, 558571, 4883811,
    2838756, 98401, 167073, 360739, 2633091, 1574276, 699683, 2622853, 689347]
/-- Ordered certificate data `quadCut2r1x6_cuts_t11` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t11 : List Nat :=
  [1714560, 593288, 2771468, 1344010, 1722400, 1713473, 2656739, 167424, 167425, 1641985, 3741185,
    3745281, 2818144, 1512673, 590341, 1754307, 3813869, 1648161, 1713697, 1722913, 668205,
    668207, 3818977, 3708387, 665057, 599137, 1722721, 2666977, 2299010, 2626690, 2627714,
    2823298, 3872898, 2702853, 468358, 664970, 2394144, 4866496, 2364866, 592033]
/-- Ordered certificate data `quadCut2r1x6_cuts_t12` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t12 : List Nat :=
  [2589859, 498851, 394435, 368965, 4561449, 601641, 2800007, 2428362, 558561, 724487, 727559,
    467335, 3875207, 673256, 333188, 693636, 698756, 3309761]
/-- Ordered certificate data `quadCut2r1x6_cuts_t13` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t13 : List Nat :=
  [394755, 394337, 394753, 701604, 1736901, 428579, 2831751, 735626, 2805987, 701827, 708837,
    4633027, 1751431, 2832775, 2798819, 658919, 506146]
/-- Ordered certificate data `quadCut2r1x6_cuts_t14` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t14 : List Nat :=
  [767328, 460335, 1509671, 230955, 466479, 768480, 1509863, 2398537, 4730977, 3682817, 537091,
    572770, 2704610, 557575, 569441, 3719553, 1645794, 570595, 1786369, 1642821, 468522, 1717797,
    540163, 1655108, 460105, 539878, 4765987]
/-- Ordered certificate data `quadCut2r1x6_cuts_t15` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t15 : List Nat :=
  [198947, 1803461, 726240, 1770725, 1770919, 738727, 2873797, 754850, 4949186, 739750, 770435,
    600486, 667042, 371110, 538883, 491749]
/-- Ordered certificate data `quadCut2r1x6_cuts_t16` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t16 : List Nat :=
  [367082, 1409353, 491840, 196933, 3735877, 3440963, 2392618, 738400, 671267, 736803, 741923,
    664108, 500265, 705792, 557381, 1343584, 1344032, 3843299, 295299, 468359, 2832775, 2818442,
    2792676, 2397728, 2659874, 2792839, 2825607, 4897228, 2825767, 2561415, 4887943, 2823559,
    462284, 691660, 2332036, 722183, 560612, 4491776, 729615, 724098, 98693, 336364]
/-- Ordered certificate data `quadCut2r1x6_cuts_t17` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t17 : List Nat :=
  [1723712, 2798983, 5472805, 4424236, 1719392, 671043, 3309955, 709061, 3736101, 5603489, 728453,
    328067, 3808485, 2792677, 5951717, 1791205, 229733, 262501, 393573, 3546469, 5931397, 1791365,
    688292, 697733, 1711495, 3617217, 2792839, 742919, 400548, 300579]
/-- Ordered certificate data `quadCut2r1x6_cuts_t18` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t18 : List Nat :=
  [5810723, 633027, 1412522, 756899, 2624741, 628130, 2392608, 295008, 1606187, 1412421, 2462981,
    2862506, 370981, 368933, 361801]
/-- Ordered certificate data `quadCut2r1x6_cuts_t19` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t19 : List Nat :=
  [2621536, 622912, 675136, 336003, 164387, 2392611, 300579, 2719840, 2736224, 1671266, 2720067,
    2294304, 2294313, 3736105, 367145, 601641, 4497539, 590115, 596512, 2762176, 2761825, 3907746,
    3908034, 2859461, 664672, 663683, 1790212, 2762177, 2762179, 1577446, 637482]
/-- Ordered certificate data `quadCut2r1x6_cuts_t20` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t20 : List Nat :=
  [4686336, 2667011, 569440, 1606157, 493696, 1653131, 596192, 2688229, 657762, 1653127, 506343,
    472551, 539116, 2767303, 2562443]
/-- Ordered certificate data `quadCut2r1x6_cuts_t21` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t21 : List Nat :=
  [505024, 2495747, 560608, 2667008, 2868739, 3706383, 2868751, 2163808, 2656640, 668160, 673280,
    462351, 768527, 5681344, 757251, 1607744, 2655328, 2656352, 166275, 559491, 2495520, 3578082,
    3578114, 2529543, 398432, 431296, 2495744, 2495745, 1283526, 363020, 1738020]
/-- Ordered certificate data `quadCut2r1x6_cuts_t22` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t22 : List Nat :=
  [3715456, 2667020, 3706247, 771463, 567683, 768393, 1620460, 557447, 1618016, 1618435, 3543200,
    569664, 2465093, 404805, 3710346, 2822341, 2753026, 2765315, 2822469, 2825541, 5607752,
    2825733, 5902661, 2760005, 2764101, 594248, 601416, 2838854, 590118, 531909, 5878307, 433705,
    597186, 229472, 235008, 333312, 335360, 431626, 436751, 131523, 607559, 505161]
/-- Ordered certificate data `quadCut2r1x6_cuts_t23` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_t23 : List Nat :=
  [4933130, 5981703, 4765921, 3706375, 168199, 3818816, 1381472, 333184, 1214851, 2363717, 728391,
    572736, 4362469, 1282277, 2822373, 2823397, 1282375, 4755783, 566695, 3876263, 570791, 738727,
    561382, 397639, 3515649, 1774917, 2822469, 234021, 730342, 668160]

private theorem ok_t0 : validCell 18 24 moves L1 L2 6 0 quadCut2r1x6_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 24 moves L1 L2 6 1 quadCut2r1x6_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 24 moves L1 L2 6 2 quadCut2r1x6_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 24 moves L1 L2 6 3 quadCut2r1x6_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 24 moves L1 L2 6 4 quadCut2r1x6_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 24 moves L1 L2 6 5 quadCut2r1x6_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 24 moves L1 L2 6 6 quadCut2r1x6_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 24 moves L1 L2 6 7 quadCut2r1x6_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 24 moves L1 L2 6 8 quadCut2r1x6_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 24 moves L1 L2 6 9 quadCut2r1x6_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 24 moves L1 L2 6 10 quadCut2r1x6_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 24 moves L1 L2 6 11 quadCut2r1x6_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 24 moves L1 L2 6 12 quadCut2r1x6_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 24 moves L1 L2 6 13 quadCut2r1x6_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 24 moves L1 L2 6 14 quadCut2r1x6_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 24 moves L1 L2 6 15 quadCut2r1x6_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 24 moves L1 L2 6 16 quadCut2r1x6_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 24 moves L1 L2 6 17 quadCut2r1x6_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 24 moves L1 L2 6 18 quadCut2r1x6_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 24 moves L1 L2 6 19 quadCut2r1x6_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 24 moves L1 L2 6 20 quadCut2r1x6_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 24 moves L1 L2 6 21 quadCut2r1x6_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 24 moves L1 L2 6 22 quadCut2r1x6_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 24 moves L1 L2 6 23 quadCut2r1x6_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r1x6_cuts_r1_x6` for the quad cut2r1x6 case. -/
noncomputable def quadCut2r1x6_cuts_r1_x6 : List (List Nat) :=
  [quadCut2r1x6_cuts_t0, quadCut2r1x6_cuts_t1, quadCut2r1x6_cuts_t2, quadCut2r1x6_cuts_t3,
    quadCut2r1x6_cuts_t4, quadCut2r1x6_cuts_t5, quadCut2r1x6_cuts_t6, quadCut2r1x6_cuts_t7,
    quadCut2r1x6_cuts_t8, quadCut2r1x6_cuts_t9,
    quadCut2r1x6_cuts_t10, quadCut2r1x6_cuts_t11, quadCut2r1x6_cuts_t12, quadCut2r1x6_cuts_t13,
      quadCut2r1x6_cuts_t14, quadCut2r1x6_cuts_t15, quadCut2r1x6_cuts_t16, quadCut2r1x6_cuts_t17,
      quadCut2r1x6_cuts_t18,
    quadCut2r1x6_cuts_t19, quadCut2r1x6_cuts_t20, quadCut2r1x6_cuts_t21, quadCut2r1x6_cuts_t22,
      quadCut2r1x6_cuts_t23]

theorem cut_r1_x6 : validRepRound 18 24 moves L1 L2 6 quadCut2r1x6_cuts_r1_x6 = true := by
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
