/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves5
public import LeanPool.SunFourSquareCubic.A273568QuadLayers5

/-! # Quad Cut5r0x9a -/

@[expose] public section

namespace Sun273568.Quad.Prune5
open Sun273568.Quad Sun273568.Quad.Lite



/-- Balanced list of cuts `cutsR0X9T0Batch` for the quad cut5r0x9a case. -/
noncomputable def cutsR0X9T0Batch_part_0000 : CutBatch := (.leaf [
          563393, 497953, 563489, 572705, 399654, 563494, 569638, 2497766, 400678, 400679,
          397508, 3835137, 689408, 601348, 4916739, 1149191, 493064, 67112, 1345072, 3606017,
          658657, 4689153, 99848, 666849, 656641, 670977])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T0Batch_part_0001 : CutBatch := (.leaf [
          99841, 495105, 5833988, 2494592, 5637380, 4796676, 5375556, 4654664, 2495072,
          2495076, 701032, 1314944, 1450112, 2462276, 460036, 604420, 134720, 460356, 463428,
          1643108, 1651300, 1755752, 4725063, 4823367, 5882183, 3886474])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T0Batch_part_0002 : CutBatch := (.branch cutsR0X9T0Batch_part_0000
    cutsR0X9T0Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T0Batch_part_0003 : CutBatch := (.leaf [
          5983456, 4826496, 3843456, 2860416, 3919232, 2872704, 3675527, 2725255, 5876800,
          163905, 360513, 365633, 4817218, 2294084, 524612, 234881, 2725250, 627296, 4823658,
          3877920, 2624676, 2657444, 2670756, 2663684, 2670852, 2670853])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T0Batch_part_0004 : CutBatch := (.leaf [
          571523, 4659459, 563459, 571651, 1516804, 3607812, 2624772, 2624773, 3607844,
          199973, 2559272, 2723112, 2734376, 2569475, 432611, 465379, 2569699, 4628968,
          3613160, 5715432, 465385, 1608964, 1608965, 4733412, 636392, 4733416])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T0Batch_part_0005 : CutBatch := (.branch cutsR0X9T0Batch_part_0003
    cutsR0X9T0Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T0Batch_part_0006 : CutBatch := (.branch cutsR0X9T0Batch_part_0002
    cutsR0X9T0Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T0Batch_part_0007 : CutBatch := (.leaf [
          637416, 3785192, 4626691, 268549, 4724997, 4727045, 4727269, 4727272, 601508,
          1380973, 365165, 371309, 601572, 471496, 4789668, 3544520, 366029, 2670981, 3807626,
          2671045, 2431432, 2295242, 3676620, 2660812, 3719628, 2671173])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T0Batch_part_0008 : CutBatch := (.leaf [
          3719756, 2426446, 2623054, 2655822, 2632270, 2665038, 2671182, 3447176, 671907,
          524611, 2752835, 672067, 4725064, 4954727, 531048, 5872232, 639592, 531050, 1579271,
          693634, 1678728, 1744396, 202343, 2725484, 5950988, 628322])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T0Batch_part_0009 : CutBatch := (.branch cutsR0X9T0Batch_part_0007
    cutsR0X9T0Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T0Batch_part_0010 : CutBatch := (.leaf [
          775692, 1822316, 535813, 4921671, 2818634, 3578084, 6002916, 2864356, 2758980,
          734791, 3887429, 727366, 5773704, 4833672, 197062, 3676616, 737861, 566533, 563592,
          573832, 640392, 3778024, 3679813, 1615429, 563784, 3679816])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T0Batch_part_0011 : CutBatch := (.leaf [
          566856, 574024, 531020, 563788, 435791, 675203, 4725130, 530890, 639468, 2831940,
          538191, 1575172, 461060, 1317192, 1513800, 1677640, 3613000, 1581384, 4825416,
          1587528, 2734408, 1687880, 4823434, 1723786, 1582469, 538084])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T0Batch_part_0012 : CutBatch := (.branch cutsR0X9T0Batch_part_0010
    cutsR0X9T0Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T0Batch_part_0013 : CutBatch := (.branch cutsR0X9T0Batch_part_0009
    cutsR0X9T0Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T0Batch_part_0014 : CutBatch := (.branch cutsR0X9T0Batch_part_0006
    cutsR0X9T0Batch_part_0013)

noncomputable def cutsR0X9T0Batch : CutBatch := cutsR0X9T0Batch_part_0014
/-- Ordered certificate data `cutsR0X9T0` for the quad cut5r0x9a case. -/
noncomputable def cutsR0X9T0 : List Nat := cutsR0X9T0Batch.toList
/-- Balanced list of cuts `cutsR0X9T1Batch` for the quad cut5r0x9a case. -/
noncomputable def cutsR0X9T1Batch_part_0000 : CutBatch := (.leaf [
            1216775, 1217064, 2823752, 201985, 202273, 398887, 399913, 563745, 398564, 401636,
            1442183, 1450375, 3541385, 4456675, 398599, 5608711, 3676713, 2462950])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0001 : CutBatch := (.leaf [
            4599408, 2628209, 2634353, 536175, 2497131, 3545441, 362726, 395879, 399716,
            3682852, 3539499, 2464356, 2497124, 2628196, 471588, 4733476, 5713508, 5714532,
            3684964])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0002 : CutBatch := (.branch cutsR0X9T1Batch_part_0000
    cutsR0X9T1Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0003 : CutBatch := (.leaf [
            5714545, 3684977, 4456835, 3768707, 3776899, 3408292, 3506596, 4563364, 5509543,
            3510695, 2691495, 4563367, 4792743, 2462317, 2695393, 3739876, 2695585, 3510852,
            2462322])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0004 : CutBatch := (.leaf [
            1643649, 1646721, 1315044, 3413409, 131492, 3309988, 590244, 4362660, 4460964,
            3510692, 1642916, 3413412, 1643940, 4792740, 397892, 394825, 1217124, 4530599,
            1414756])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0005 : CutBatch := (.branch cutsR0X9T1Batch_part_0003
    cutsR0X9T1Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0006 : CutBatch := (.branch cutsR0X9T1Batch_part_0002
    cutsR0X9T1Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0007 : CutBatch := (.leaf [
            1447524, 591393, 595492, 405060, 5849217, 606753, 602660, 606756, 5849697,
            5844580, 5845604, 5849700, 601703, 602737, 606833, 1650285, 1651108, 1655204])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0008 : CutBatch := (.leaf [
            2493028, 3902052, 3912292, 1740928, 3541122, 4950146, 6008962, 494082, 4884996,
            1756678, 4590178, 2830947, 1673840, 3877984, 2839648, 1738883, 2590946, 2820323,
            632327])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0009 : CutBatch := (.branch cutsR0X9T1Batch_part_0007
    cutsR0X9T1Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0010 : CutBatch := (.leaf [
            2797699, 2590916, 329127, 329287, 329293, 2197063, 3805772, 4592236, 3674732,
            3547488, 1679719, 1716608, 1712704, 1314375, 4530759, 2756995, 2760073, 3542241,
            1445185])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0011 : CutBatch := (.leaf [
            1445191, 658761, 700772, 4592001, 134721, 2757187, 2756931, 3846506, 2231681,
            3673479, 1520036, 265793, 3854922, 659020, 626785, 2231585, 2362657, 625953,
            3412257])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0012 : CutBatch := (.branch cutsR0X9T1Batch_part_0010
    cutsR0X9T1Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0013 : CutBatch := (.branch cutsR0X9T1Batch_part_0009
    cutsR0X9T1Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0014 : CutBatch := (.branch cutsR0X9T1Batch_part_0006
    cutsR0X9T1Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0015 : CutBatch := (.leaf [
            626977, 631073, 626979, 3673476, 2231689, 462052, 538852, 637219, 462116, 462119,
            539044, 539047, 631361, 637507, 637513, 269344, 662912, 1282433])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0016 : CutBatch := (.leaf [
            1544586, 2666916, 2765185, 2492769, 2492737, 2492778, 1688065, 4721160, 100673,
            527687, 527754, 4853130, 459377, 2622065, 4721828, 661827, 626177, 4722181,
            1149450])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0017 : CutBatch := (.branch cutsR0X9T1Batch_part_0015
    cutsR0X9T1Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0018 : CutBatch := (.leaf [
            1576065, 1576097, 1576449, 2736649, 629321, 527620, 527621, 662083, 197827,
            1777794, 2820674, 3550692, 3878116, 2231911, 3509863, 2230727, 1215017, 742626,
            1751527])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0019 : CutBatch := (.leaf [
            1750562, 1751591, 1751599, 5608046, 593058, 2862404, 2862532, 2698562, 404868,
            404874, 2862628, 765482, 4959790, 5644416, 266656, 733668, 3478087, 1315431,
            1417837])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0020 : CutBatch := (.branch cutsR0X9T1Batch_part_0018
    cutsR0X9T1Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0021 : CutBatch := (.branch cutsR0X9T1Batch_part_0017
    cutsR0X9T1Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0022 : CutBatch := (.leaf [
            5644896, 4464193, 4529735, 3280098, 134594, 757186, 758210, 4593092, 2856388,
            3912132, 134599, 396782, 5411140, 4592964, 4526407, 4593034, 4593098, 4593100])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0023 : CutBatch := (.leaf [
            1413474, 2462146, 366020, 404932, 404938, 365003, 1446510, 168065, 397668, 266724,
            397796, 397803, 397935, 4829312, 2731364, 4829632, 2725316, 1485127, 631136])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0024 : CutBatch := (.branch cutsR0X9T1Batch_part_0022
    cutsR0X9T1Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0025 : CutBatch := (.leaf [
            266849, 369259, 402027, 268416, 399488, 529857, 268896, 399968, 2366052, 667019,
            765388, 1448549, 4393318, 694656, 399749, 661893, 668037, 2726278, 432576])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0026 : CutBatch := (.leaf [
            563648, 570816, 661957, 661964, 432736, 694880, 702048, 3840620, 4393582, 4622958,
            4627054, 4393414, 3574286, 2525808, 2792544, 2825312, 2792960, 2792963, 4393570])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0027 : CutBatch := (.branch cutsR0X9T1Batch_part_0025
    cutsR0X9T1Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0028 : CutBatch := (.branch cutsR0X9T1Batch_part_0024
    cutsR0X9T1Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0029 : CutBatch := (.branch cutsR0X9T1Batch_part_0021
    cutsR0X9T1Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T1Batch_part_0030 : CutBatch := (.branch cutsR0X9T1Batch_part_0014
    cutsR0X9T1Batch_part_0029)

noncomputable def cutsR0X9T1Batch : CutBatch := cutsR0X9T1Batch_part_0030
/-- Ordered certificate data `cutsR0X9T1` for the quad cut5r0x9a case. -/
noncomputable def cutsR0X9T1 : List Nat := cutsR0X9T1Batch.toList
/-- Balanced list of cuts `cutsR0X9T2Batch` for the quad cut5r0x9a case. -/
noncomputable def cutsR0X9T2Batch_part_0000 : CutBatch := (.leaf [
          267526, 505384, 430337, 430657, 3576392, 704081, 3412230, 692808, 266435, 168195,
          266499, 267523, 2230851, 4360771, 3314243, 168520, 3839560, 1279493, 4692552,
          497921, 2331136, 2637384, 1413712, 2297094, 134662, 1379848])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T2Batch_part_0001 : CutBatch := (.leaf [
          131654, 197190, 201286, 2628168, 4227553, 3684840, 3179009, 3615240, 3179023,
          3277327, 3605007, 5375503, 3606031, 3609103, 2621999, 2626095, 2228784, 2626127,
          2626129, 2599170, 2426370, 2428422, 1149510, 495811, 2787525, 495875, 2593030])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T2Batch_part_0002 : CutBatch := (.branch cutsR0X9T2Batch_part_0000
    cutsR0X9T2Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T2Batch_part_0003 : CutBatch := (.leaf [
          2396742, 3838342, 2264643, 4295240, 4328008, 2789964, 1543686, 1550856, 67141,
          1543750, 99920, 493136, 1543760, 99841, 134726, 2592328, 527944, 134736, 5507269,
          2597126, 2820677, 2230854, 2591302, 2593350, 432385, 467201])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T2Batch_part_0004 : CutBatch := (.leaf [
          4530433, 4917537, 2596133, 4884870, 3784197, 2726410, 3375136, 1756678, 494092,
          690700, 3853837, 761024, 2851136, 2197763, 1746214, 2198083, 1746505, 625165,
          690701, 1678693, 2328707, 2852995, 3906691, 2432163, 2596004, 2427171, 4688164])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T2Batch_part_0005 : CutBatch := (.branch cutsR0X9T2Batch_part_0003
    cutsR0X9T2Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T2Batch_part_0006 : CutBatch := (.branch cutsR0X9T2Batch_part_0002
    cutsR0X9T2Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T2Batch_part_0007 : CutBatch := (.leaf [
          2599205, 2497956, 2329187, 2853475, 4955747, 2329188, 2853476, 2858596, 3312009,
          2858597, 2560589, 3481825, 2331207, 2363975, 3415623, 4657778, 597216, 594343,
          641447, 3412545, 463431, 463463, 2466210, 2463141, 757824, 725408])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T2Batch_part_0008 : CutBatch := (.leaf [
          726440, 601506, 724192, 756960, 776416, 2363815, 430503, 2531751, 767527, 431661,
          2495784, 332199, 336295, 333224, 2496104, 2496105, 336296, 467368, 403880, 471464,
          3617060, 3617064, 2433287, 2695431, 2697479, 5714536, 2560621])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T2Batch_part_0009 : CutBatch := (.branch cutsR0X9T2Batch_part_0007
    cutsR0X9T2Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T2Batch_part_0010 : CutBatch := (.leaf [
          766016, 766080, 766082, 3379426, 3412194, 757986, 761058, 762082, 733440, 1450274,
          233890, 269730, 235943, 268711, 269735, 400994, 236135, 202349, 235117, 236141,
          595073, 598241, 595201, 2495748, 595204, 602372, 2495780])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T2Batch_part_0011 : CutBatch := (.leaf [
          2496100, 2265513, 2363817, 768230, 768326, 461127, 756039, 768327, 199178, 1752448,
          1817984, 1824128, 1686917, 1819018, 5946880, 1687052, 3853836, 499077, 494084,
          2558276, 3685573, 1582469, 3679493, 1587656, 1508810, 1582565, 1582568])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T2Batch_part_0012 : CutBatch := (.branch cutsR0X9T2Batch_part_0010
    cutsR0X9T2Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T2Batch_part_0013 : CutBatch := (.branch cutsR0X9T2Batch_part_0009
    cutsR0X9T2Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T2Batch_part_0014 : CutBatch := (.branch cutsR0X9T2Batch_part_0006
    cutsR0X9T2Batch_part_0013)

noncomputable def cutsR0X9T2Batch : CutBatch := cutsR0X9T2Batch_part_0014
/-- Ordered certificate data `cutsR0X9T2` for the quad cut5r0x9a case. -/
noncomputable def cutsR0X9T2 : List Nat := cutsR0X9T2Batch.toList
/-- Balanced list of cuts `cutsR0X9T3Batch` for the quad cut5r0x9a case. -/
noncomputable def cutsR0X9T3Batch_part_0000 : CutBatch := (.leaf [
            233031, 3478048, 3543584, 98887, 5646961, 2261222, 3647840, 4665969, 2670176,
            2599531, 5712497, 567360, 2430144, 400928, 567906, 5647985, 2502176, 466496])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0001 : CutBatch := (.leaf [
            5614176, 2502240, 2600544, 2666080, 2428518, 2130279, 2426471, 362091, 394859,
            5647979, 3606130, 5639296, 99556, 4227659, 3516768, 5570919, 2130503, 2468459,
            3313223])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0002 : CutBatch := (.branch cutsR0X9T3Batch_part_0000
    cutsR0X9T3Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0003 : CutBatch := (.leaf [
            4886085, 3245644, 164423, 3543334, 695878, 4654667, 2567787, 4665963, 561446,
            695879, 134560, 2603599, 2697408, 501956, 3312000, 2656640, 2659712, 2692480])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0004 : CutBatch := (.leaf [
            2722979, 5877157, 5341763, 2261571, 1216067, 2427008, 3639424, 5744768, 2669728,
            501952, 2669760, 4799680, 3647685, 3778757, 2669765, 4832453, 5883077, 2825828,
            2873956])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0005 : CutBatch := (.branch cutsR0X9T3Batch_part_0003
    cutsR0X9T3Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0006 : CutBatch := (.branch cutsR0X9T3Batch_part_0002
    cutsR0X9T3Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0007 : CutBatch := (.leaf [
            2868837, 2730598, 2661996, 2727532, 4591712, 4755552, 5640576, 3279904, 4754464,
            3706912, 2658401, 5640320, 1183040, 397632, 134465, 4591939, 5640516, 5639552])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0008 : CutBatch := (.leaf [
            134529, 5640580, 1183114, 1445258, 2567780, 2601347, 3444867, 626819, 4596867,
            631939, 635011, 3548387, 632035, 635107, 3548388, 3777764, 1585380, 2732260,
            2736356])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0009 : CutBatch := (.branch cutsR0X9T3Batch_part_0007
    cutsR0X9T3Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0010 : CutBatch := (.leaf [
            659776, 364868, 2789700, 404804, 699716, 2797892, 634212, 666986, 2755968,
            3805568, 5542275, 4597123, 2598275, 2396548, 364932, 2625924, 370052, 4597124])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0011 : CutBatch := (.leaf [
            4728196, 404868, 535940, 2634116, 2499975, 1582471, 1585543, 364938, 3805578,
            404874, 667018, 3813770, 2764171, 4728388, 4892228, 2802244, 1582663, 3854922,
            4728396])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0012 : CutBatch := (.branch cutsR0X9T3Batch_part_0010
    cutsR0X9T3Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0013 : CutBatch := (.branch cutsR0X9T3Batch_part_0009
    cutsR0X9T3Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0014 : CutBatch := (.branch cutsR0X9T3Batch_part_0006
    cutsR0X9T3Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0015 : CutBatch := (.leaf [
            2762316, 2769484, 536164, 2636388, 536172, 2565700, 2636356, 2636402, 1750276,
            704836, 573767, 1517156, 4728420, 697956, 1751652, 1753700, 5776999, 5778023])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0016 : CutBatch := (.leaf [
            705130, 5646720, 1452588, 334368, 3605106, 2297152, 3545408, 337280, 4597120,
            4761188, 337516, 4597356, 2392690, 99360, 558112, 5645440, 296160, 328928, 296512])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0017 : CutBatch := (.branch cutsR0X9T3Batch_part_0015
    cutsR0X9T3Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0018 : CutBatch := (.leaf [
            296519, 4597348, 396612, 2568812, 4492320, 3712032, 330880, 560256, 337024,
            567424, 298113, 560257, 2663553, 2365768, 2664033, 337508, 567908, 4662892])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0019 : CutBatch := (.leaf [
            1612035, 2365763, 2631265, 1622625, 1613920, 4629760, 566528, 1619200, 566529,
            5508416, 566888, 298368, 1478016, 435584, 298369, 527754, 467491, 1583655, 533034])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0020 : CutBatch := (.branch cutsR0X9T3Batch_part_0018
    cutsR0X9T3Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0021 : CutBatch := (.branch cutsR0X9T3Batch_part_0017
    cutsR0X9T3Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0022 : CutBatch := (.leaf [
            1582700, 1583729, 1587825, 631937, 640129, 632065, 632068, 303496, 2365699,
            1477888, 1314120, 566891, 1346816, 5868873, 1385664, 3441222, 3545413, 691786])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0023 : CutBatch := (.leaf [
            703050, 1618533, 5639786, 298610, 471200, 1688832, 635488, 2737768, 702784,
            708928, 3581536, 697952, 3582560, 698976, 4765280, 702048, 706144, 4629536,
            3717280])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0024 : CutBatch := (.branch cutsR0X9T3Batch_part_0022
    cutsR0X9T3Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0025 : CutBatch := (.leaf [
            563461, 3782240, 3581537, 1619560, 2824355, 1787493, 461418, 5912902, 202055,
            464199, 5708103, 431616, 202247, 202250, 671908, 670916, 497892, 2603238])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0026 : CutBatch := (.leaf [
            530756, 661828, 672068, 2832711, 498180, 1553926, 498183, 465354, 675424, 662122,
            727658, 741994, 459971, 730273, 3679717, 3612996, 532804, 538948, 1687877])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0027 : CutBatch := (.branch cutsR0X9T3Batch_part_0025
    cutsR0X9T3Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0028 : CutBatch := (.branch cutsR0X9T3Batch_part_0024
    cutsR0X9T3Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0029 : CutBatch := (.branch cutsR0X9T3Batch_part_0021
    cutsR0X9T3Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T3Batch_part_0030 : CutBatch := (.branch cutsR0X9T3Batch_part_0014
    cutsR0X9T3Batch_part_0029)

noncomputable def cutsR0X9T3Batch : CutBatch := cutsR0X9T3Batch_part_0030
/-- Ordered certificate data `cutsR0X9T3` for the quad cut5r0x9a case. -/
noncomputable def cutsR0X9T3 : List Nat := cutsR0X9T3Batch.toList
/-- Balanced list of cuts `cutsR0X9T4Batch` for the quad cut5r0x9a case. -/
noncomputable def cutsR0X9T4Batch_part_0000 : CutBatch := (.leaf [
            432321, 3511491, 2528451, 1486019, 734433, 5608707, 2495747, 2528515, 4599043,
            4631811, 2535683, 2462982, 2790662, 4631814, 2796806, 1750278, 2495971, 2790886,
            5641704, 3846632, 505345])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0001 : CutBatch := (.leaf [
            734721, 736769, 432225, 427169, 437411, 1284289, 433345, 201923, 366787, 432323,
            437445, 427265, 361733, 2524421, 2534661, 728545, 3376641, 3573249, 3868161,
            433665, 728577, 2524677])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0002 : CutBatch := (.branch cutsR0X9T4Batch_part_0000
    cutsR0X9T4Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0003 : CutBatch := (.leaf [
            3579398, 3573256, 5944577, 605697, 460296, 367777, 433313, 437409, 433377,
            2766049, 4627685, 437505, 2764097, 368097, 2596321, 503265, 667105, 2768353,
            368101, 366056, 404968, 667114])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0004 : CutBatch := (.leaf [
            1481989, 498977, 400679, 400871, 668135, 231913, 3541481, 400873, 2755050, 236065,
            400935, 400937, 400943, 532015, 537135, 3639785, 5747177, 3584520, 3541513,
            395791, 504929, 2635075])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0005 : CutBatch := (.branch cutsR0X9T4Batch_part_0003
    cutsR0X9T4Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0006 : CutBatch := (.branch cutsR0X9T4Batch_part_0002
    cutsR0X9T4Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0007 : CutBatch := (.leaf [
            538115, 1477130, 1575434, 1586698, 537136, 530945, 3674629, 668929, 668935,
            668993, 668999, 669000, 526826, 672234, 2767969, 3674435, 1708355, 1720643,
            3674437, 1708360, 3674627])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0008 : CutBatch := (.leaf [
            1577482, 2828613, 2427208, 3508552, 2825706, 3480904, 3513672, 2630126, 729573,
            2458881, 2590209, 2596353, 3868165, 2839018, 1377797, 1780229, 1377800, 436744,
            1780234, 737807, 361633, 732485])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0009 : CutBatch := (.branch cutsR0X9T4Batch_part_0007
    cutsR0X9T4Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0010 : CutBatch := (.leaf [
            2831877, 3579399, 759271, 496936, 4887848, 703784, 1675587, 1687875, 1675786,
            398632, 528995, 397928, 397936, 3641603, 505091, 431367, 759079, 1651937, 755939,
            707174, 5869762, 1653262])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0011 : CutBatch := (.leaf [
            3784898, 1752358, 771680, 1343872, 2663852, 394693, 641538, 394757, 394766,
            3412162, 3678402, 2363654, 3842310, 2767233, 4854151, 2767361, 659975, 5902860,
            3815948, 696578, 704770, 761921])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0012 : CutBatch := (.branch cutsR0X9T4Batch_part_0010
    cutsR0X9T4Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0013 : CutBatch := (.branch cutsR0X9T4Batch_part_0009
    cutsR0X9T4Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0014 : CutBatch := (.branch cutsR0X9T4Batch_part_0006
    cutsR0X9T4Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0015 : CutBatch := (.leaf [
            4869217, 770210, 774529, 758149, 626785, 639107, 626849, 4726946, 626851, 639139,
            639140, 4854145, 3412065, 3678306, 560291, 266433, 134339, 265411, 527555, 560323,
            266435])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0016 : CutBatch := (.leaf [
            3707075, 532675, 565443, 5816515, 527557, 560325, 134403, 265475, 527619, 658691,
            2363651, 2629891, 2231558, 265478, 2629894, 3280066, 1576130, 2872578, 2658758,
            528482, 2231814, 3280392])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0017 : CutBatch := (.branch cutsR0X9T4Batch_part_0015
    cutsR0X9T4Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0018 : CutBatch := (.leaf [
            3821059, 3813895, 3813896, 668172, 637025, 1718369, 637057, 637059, 467201,
            669953, 463107, 669955, 5706115, 2767235, 463240, 670088, 2752737, 1685889,
            1723777, 1675653, 1718753, 2767331])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0019 : CutBatch := (.leaf [
            5913068, 4869345, 4821221, 3782820, 538884, 463109, 467205, 266272, 134240,
            1511555, 134304, 1313952, 266400, 2559139, 1511588, 266496, 4722948, 626951,
            675079, 134432, 1183011, 1183013])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0020 : CutBatch := (.branch cutsR0X9T4Batch_part_0018
    cutsR0X9T4Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0021 : CutBatch := (.branch cutsR0X9T4Batch_part_0017
    cutsR0X9T4Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0022 : CutBatch := (.leaf [
            1516005, 2657540, 2657444, 3706117, 1708321, 3805480, 2872802, 2795938, 2790822,
            2796002, 3615247, 5574914, 2795778, 4958466, 168422, 692710, 1217000, 431597,
            3582445, 2804930, 6001096, 3314120])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0023 : CutBatch := (.leaf [
            3904968, 3610060, 3904972, 2533794, 2799010, 431532, 4328930, 4525538, 4623842,
            4885986, 4951522, 2527714, 2533858, 2799074, 6010348, 3914220, 768494, 430498,
            692642, 692648, 430573, 692717])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0024 : CutBatch := (.branch cutsR0X9T4Batch_part_0022
    cutsR0X9T4Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0025 : CutBatch := (.leaf [
            332038, 333192, 764296, 3279464, 5605864, 660069, 2427468, 363087, 166508, 166050,
            198914, 65922, 2261378, 166274, 166277, 330117, 333189, 202178, 333253, 3478988,
            4391426, 330309])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0026 : CutBatch := (.leaf [
            395845, 3549765, 3475022, 166498, 166501, 2523522, 1606018, 2528642, 1611138,
            1619330, 431554, 432578, 431564, 2523650, 2529794, 3572236, 432654, 426562,
            721474, 734786, 426572, 426576])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0027 : CutBatch := (.branch cutsR0X9T4Batch_part_0025
    cutsR0X9T4Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0028 : CutBatch := (.branch cutsR0X9T4Batch_part_0024
    cutsR0X9T4Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0029 : CutBatch := (.branch cutsR0X9T4Batch_part_0021
    cutsR0X9T4Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T4Batch_part_0030 : CutBatch := (.branch cutsR0X9T4Batch_part_0014
    cutsR0X9T4Batch_part_0029)

noncomputable def cutsR0X9T4Batch : CutBatch := cutsR0X9T4Batch_part_0030
/-- Ordered certificate data `cutsR0X9T4` for the quad cut5r0x9a case. -/
noncomputable def cutsR0X9T4 : List Nat := cutsR0X9T4Batch.toList
/-- Balanced list of cuts `cutsR0X9T5Batch` for the quad cut5r0x9a case. -/
noncomputable def cutsR0X9T5Batch_part_0000 : CutBatch := (.leaf [
            2463210, 5884482, 641607, 633415, 4527690, 628298, 5576271, 4794959, 1682922,
            5871183, 4795655, 3516743, 2468330, 5872705, 4934721, 627809, 1645697, 5872865,
            5884129, 5675235, 4830435, 4789569, 4822337, 726337, 739649, 5983553])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0001 : CutBatch := (.leaf [
            2299203, 4823363, 4790599, 4823367, 4429281, 627971, 4665960, 231554, 3872994,
            3880162, 3342563, 1474787, 592196, 2824519, 5873121, 628195, 4666626, 1684738,
            5846114, 4795490, 603363, 596291, 641347, 2665034, 1656394, 3749127])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0002 : CutBatch := (.branch cutsR0X9T5Batch_part_0000
    cutsR0X9T5Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0003 : CutBatch := (.leaf [
            3787015, 2431303, 2738504, 3582535, 2700872, 5643393, 1453679, 1519215, 2591010,
            199138, 4426210, 4655586, 2591202, 4430306, 4659682, 498146, 2498023, 2591209,
            399919, 530991, 5780015, 3643682, 2725122, 2725186, 1575401, 1588713])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0004 : CutBatch := (.leaf [
            2628074, 3611906, 3611908, 3676484, 496994, 202090, 2563560, 2230566, 1448420,
            1579492, 397871, 528943, 2595307, 3379458, 1282308, 1511684, 2230562, 3377442,
            3379490, 3379492, 3377446, 2330920, 2230754, 5376489, 4690409, 3541615, 2624111])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0005 : CutBatch := (.branch cutsR0X9T5Batch_part_0003
    cutsR0X9T5Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0006 : CutBatch := (.branch cutsR0X9T5Batch_part_0002
    cutsR0X9T5Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0007 : CutBatch := (.leaf [
            729378, 3410242, 1640770, 2564418, 1646914, 2826562, 1649986, 1781058, 1788226,
            3410249, 723273, 729417, 1646023, 1649098, 2792674, 2792930, 2564578, 3842530,
            2800098, 3841511, 690466, 742690, 2800226, 723008, 65728, 327872])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0008 : CutBatch := (.leaf [
            329920, 733472, 731456, 3415234, 2326758, 1318210, 269638, 269766, 269770,
            1383882, 3482058, 2366950, 1318378, 708071, 431431, 2692423, 2725191, 2526535,
            3738951, 4820295, 5771394, 5774466, 1575234, 4657775, 4723311, 2329065])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0009 : CutBatch := (.branch cutsR0X9T5Batch_part_0007
    cutsR0X9T5Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0010 : CutBatch := (.leaf [
            2331113, 2596329, 3672554, 2263266, 2263330, 168226, 496931, 3311911, 2263362,
            3311943, 2263369, 3642723, 497001, 4592239, 1282671, 627810, 461026, 624866,
            464098, 627938, 637154, 627939, 464135, 1676551, 637191, 2689351])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0011 : CutBatch := (.leaf [
            2722119, 604775, 2526663, 3575242, 536706, 2231522, 4427234, 4656610, 3673570,
            2526695, 2526702, 536772, 3670400, 2670976, 2671200, 2671212, 738688, 562784,
            1545840, 397828, 2228352, 2228608, 2658688, 2228612, 1217024, 4935247, 1281518])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0012 : CutBatch := (.branch cutsR0X9T5Batch_part_0010
    cutsR0X9T5Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0013 : CutBatch := (.branch cutsR0X9T5Batch_part_0009
    cutsR0X9T5Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0014 : CutBatch := (.branch cutsR0X9T5Batch_part_0006
    cutsR0X9T5Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0015 : CutBatch := (.leaf [
            5832802, 5603426, 5971438, 1507426, 1518690, 1518883, 3749282, 365765, 3741986,
            605474, 641314, 658887, 658919, 724455, 637221, 232903, 464357, 2725349, 4831717,
            5883471, 4820453, 739847, 738831, 4831394, 4656613, 1722882])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0016 : CutBatch := (.leaf [
            1790471, 4426146, 428450, 4786594, 3579298, 4791714, 4791757, 4791789, 3475881,
            2432461, 1649101, 2695650, 1383917, 1649133, 2730478, 2861550, 3919342, 360642,
            634182, 295333, 739752, 623109, 721421, 1546856, 4592240, 1806960])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0017 : CutBatch := (.branch cutsR0X9T5Batch_part_0015
    cutsR0X9T5Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0018 : CutBatch := (.leaf [
            1815152, 1442308, 3684802, 6011330, 6013378, 2636270, 2636398, 4727008, 2231426,
            1281154, 3542146, 3280100, 1577188, 528711, 528871, 233860, 400772, 5902730,
            3543204, 1511588, 1519780, 1585380, 2494853, 2765191, 536999, 1585767])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0019 : CutBatch := (.leaf [
            1741125, 1749413, 1751493, 2495077, 2631182, 266565, 3817895, 3445348, 2631268,
            1609859, 1609891, 299204, 1315139, 561507, 5804388, 2629216, 234086, 3673602,
            4721890, 3547456, 3673607, 400992, 2230598, 2230758, 133610, 2396454, 3608964])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0020 : CutBatch := (.branch cutsR0X9T5Batch_part_0018
    cutsR0X9T5Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0021 : CutBatch := (.branch cutsR0X9T5Batch_part_0017
    cutsR0X9T5Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0022 : CutBatch := (.leaf [
            3617156, 297574, 4260266, 539140, 524845, 262730, 66154, 66157, 4719213, 534128,
            524913, 3674500, 133738, 1149155, 100675, 134469, 100679, 100931, 3673614, 134756,
            527984, 560259, 265379, 560291, 565411, 560355])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0023 : CutBatch := (.leaf [
            266560, 265795, 659011, 265797, 528992, 2231427, 527588, 299332, 299626, 2737476,
            634311, 3812846, 4789834, 2557250, 3736898, 2557410, 1213930, 1377770, 3812839,
            3815714, 1719586, 2562341, 3807527, 571717, 2297285, 1412549])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0024 : CutBatch := (.branch cutsR0X9T5Batch_part_0022
    cutsR0X9T5Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0025 : CutBatch := (.leaf [
            1415621, 1148389, 1410533, 1508837, 1412581, 1519077, 2767337, 571909, 2767369,
            3717642, 371143, 5578210, 4663778, 371182, 471554, 399886, 3617090, 366983,
            367052, 399820, 404940, 364012, 200204, 560652, 2660876, 597313])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0026 : CutBatch := (.leaf [
            603617, 3749351, 597482, 3749354, 2700879, 3902914, 3673582, 767569, 2563137,
            1580097, 1587265, 2636225, 2563553, 5774817, 2636257, 2563681, 1812930, 4958690,
            2854382, 4951522, 593390, 1379778, 4525538, 1609230, 3478119, 1789312, 1822208])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0027 : CutBatch := (.branch cutsR0X9T5Batch_part_0025
    cutsR0X9T5Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0028 : CutBatch := (.branch cutsR0X9T5Batch_part_0024
    cutsR0X9T5Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0029 : CutBatch := (.branch cutsR0X9T5Batch_part_0021
    cutsR0X9T5Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T5Batch_part_0030 : CutBatch := (.branch cutsR0X9T5Batch_part_0014
    cutsR0X9T5Batch_part_0029)

noncomputable def cutsR0X9T5Batch : CutBatch := cutsR0X9T5Batch_part_0030
/-- Ordered certificate data `cutsR0X9T5` for the quad cut5r0x9a case. -/
noncomputable def cutsR0X9T5 : List Nat := cutsR0X9T5Batch.toList
/-- Balanced list of cuts `cutsR0X9T6Batch` for the quad cut5r0x9a case. -/
noncomputable def cutsR0X9T6Batch_part_0000 : CutBatch := (.leaf [
            695489, 1750273, 3511558, 2790662, 2796806, 2463048, 2831952, 3540033, 4359425,
            773382, 3573249, 3868161, 3880449, 4632641, 5976641, 3381442, 3343841, 3638753,
            4692449, 4725217])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0001 : CutBatch := (.leaf [
            3343842, 3638754, 3343845, 3683841, 3573250, 3573253, 2593856, 3579168, 3650848,
            3650849, 4693282, 2594272, 5309922, 3311074, 4360674, 4393442, 4688354, 4721122,
            4396514, 3642850, 3675618])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0002 : CutBatch := (.branch cutsR0X9T6Batch_part_0000
    cutsR0X9T6Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0003 : CutBatch := (.leaf [
            3311077, 3683617, 4734241, 1580322, 1588514, 1588713, 525826, 538121, 4626464,
            2594848, 235712, 1579201, 3674639, 3672591, 5670337, 3740175, 591375, 629954,
            1821262, 3577153, 2864577])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0004 : CutBatch := (.leaf [
            2602442, 591374, 2296928, 4623488, 5966913, 432416, 563488, 570656, 694563,
            200096, 429472, 432544, 200099, 396707, 399779, 429476, 432553, 429536, 560608,
            5813728, 331233])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0005 : CutBatch := (.branch cutsR0X9T6Batch_part_0003
    cutsR0X9T6Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0006 : CutBatch := (.branch cutsR0X9T6Batch_part_0002
    cutsR0X9T6Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0007 : CutBatch := (.leaf [
            429540, 436713, 567785, 570857, 429549, 562368, 1550529, 3577120, 234790, 333094,
            335142, 431520, 431529, 5805536, 568803, 234982, 333286, 562662, 335334, 564710,
            4762086])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0008 : CutBatch := (.leaf [
            234985, 333289, 431593, 335337, 433641, 431597, 1777260, 3440800, 465412, 3703168,
            491908, 499078, 564614, 572806, 335462, 499302, 502374, 236140, 498284, 727660,
            1547884])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0009 : CutBatch := (.branch cutsR0X9T6Batch_part_0007
    cutsR0X9T6Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0010 : CutBatch := (.leaf [
            1785452, 360768, 568704, 1772673, 3673217, 1785985, 1786273, 1786276, 2867777,
            1806927, 1821263, 3547329, 2695750, 2859592, 1580320, 1588512, 3817953, 2754049,
            3817985, 3805711, 2769423])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0011 : CutBatch := (.leaf [
            269504, 4726976, 3415296, 269574, 4727104, 532806, 532928, 532929, 3805761,
            5907009, 3818049, 674376, 533070, 3805775, 5902829, 594509, 606797, 594541,
            594546, 269344, 531488])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0012 : CutBatch := (.branch cutsR0X9T6Batch_part_0010
    cutsR0X9T6Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0013 : CutBatch := (.branch cutsR0X9T6Batch_part_0009
    cutsR0X9T6Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0014 : CutBatch := (.branch cutsR0X9T6Batch_part_0006
    cutsR0X9T6Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0015 : CutBatch := (.leaf [
            269569, 662785, 597608, 2625958, 2626118, 1643078, 2498592, 2498752, 2498880,
            2498886, 2621961, 5376513, 3672577, 3674625, 3672582, 5771855, 2228816, 2622032,
            2626128, 524865])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0016 : CutBatch := (.leaf [
            98889, 5775616, 657921, 3805697, 672264, 3211789, 3277325, 4327949, 3818056,
            3277389, 655952, 660048, 672336, 133729, 1182317, 133744, 4260257, 131585, 524801,
            3211873, 3211885])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0017 : CutBatch := (.branch cutsR0X9T6Batch_part_0015
    cutsR0X9T6Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0018 : CutBatch := (.leaf [
            657825, 133709, 657997, 1708621, 1720909, 133746, 3674721, 3817960, 529007,
            2662728, 269376, 663617, 1614081, 1721601, 663810, 565569, 1622337, 3415616,
            269890, 5841224, 606536])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0019 : CutBatch := (.leaf [
            1280416, 1575328, 606632, 2703786, 1280576, 264768, 1575488, 3377741, 2694765,
            3839169, 3839393, 3872161, 742817, 2790822, 4625921, 4920833, 726541, 3544641,
            3577409, 3584577, 3577424])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0020 : CutBatch := (.branch cutsR0X9T6Batch_part_0018
    cutsR0X9T6Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0021 : CutBatch := (.branch cutsR0X9T6Batch_part_0017
    cutsR0X9T6Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0022 : CutBatch := (.leaf [
            5969473, 3880513, 3584578, 5985537, 2799878, 4962566, 3921158, 2561350, 2796966,
            2561542, 1512970, 2466018, 3612930, 3875079, 2564424, 732583, 742824, 3610849,
            3881185, 3615970, 463138])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0023 : CutBatch := (.leaf [
            3805474, 1718562, 774468, 1718601, 4888993, 1479873, 1750209, 1486018, 2297057,
            3869921, 200071, 3872001, 2859266, 2364744, 2561352, 2823592, 396742, 1578209,
            1578401, 1216935, 2625959])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0024 : CutBatch := (.branch cutsR0X9T6Batch_part_0022
    cutsR0X9T6Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0025 : CutBatch := (.leaf [
            1578407, 3314247, 2626119, 1578567, 4953672, 1217101, 1578573, 3544257, 700609,
            397506, 2362594, 5644610, 471362, 3610026, 2493890, 462274, 757186, 471490,
            766402, 768450, 768456])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0026 : CutBatch := (.leaf [
            471498, 3617857, 266466, 735585, 465313, 702881, 465345, 465357, 134370, 3413249,
            3413255, 529601, 333062, 168358, 529830, 4598374, 1718434, 1717412, 1513701,
            669989, 1783012])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0027 : CutBatch := (.branch cutsR0X9T6Batch_part_0025
    cutsR0X9T6Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0028 : CutBatch := (.branch cutsR0X9T6Batch_part_0024
    cutsR0X9T6Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0029 : CutBatch := (.branch cutsR0X9T6Batch_part_0021
    cutsR0X9T6Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T6Batch_part_0030 : CutBatch := (.branch cutsR0X9T6Batch_part_0014
    cutsR0X9T6Batch_part_0029)

noncomputable def cutsR0X9T6Batch : CutBatch := cutsR0X9T6Batch_part_0030
/-- Ordered certificate data `cutsR0X9T6` for the quad cut5r0x9a case. -/
noncomputable def cutsR0X9T6 : List Nat := cutsR0X9T6Batch.toList
/-- Balanced list of cuts `cutsR0X9T7Batch` for the quad cut5r0x9a case. -/
noncomputable def cutsR0X9T7Batch_part_0000 : CutBatch := (.leaf [
              1249605, 530757, 3670342, 1147209, 1179977, 1249637, 1249642, 3346917, 1513957,
              201194, 530922, 201195, 1249829, 530981, 396841, 1446441, 1248810, 1249834,
              530986, 1249835, 201263, 530991, 531972, 3670534, 2621962, 5476900, 4726308,
              532016])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0001 : CutBatch := (.leaf [
                2464962, 2792642, 2792674, 2468102, 4463938, 2432326, 3380551, 2432454,
                4595142, 5578186, 5579210, 2432518, 3481098, 3481102])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0002 : CutBatch := (.leaf [
                2593090, 2593122, 2637154, 2593130, 2592866, 2636898, 5476608, 5476610,
                5476612, 5640480, 2637155, 1282594, 1580578, 5476904, 397929])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0003 : CutBatch := (.branch cutsR0X9T7Batch_part_0001
    cutsR0X9T7Batch_part_0002)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0004 : CutBatch := (.branch cutsR0X9T7Batch_part_0000
    cutsR0X9T7Batch_part_0003)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0005 : CutBatch := (.leaf [
              3641667, 2867687, 2867751, 2855471, 2867759, 2855503, 2867791, 3904081, 4795779,
              4894083, 5949827, 2195619, 491683, 494755, 134339, 494787, 3641539, 494789,
              4885795, 232742, 491907, 2687363, 605571, 491909, 2195875, 2195877, 754085,
              757157])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0006 : CutBatch := (.leaf [
                298406, 2264489, 2362793, 4461993, 2195939, 492003, 4882915, 495075, 703971,
                2195941, 492005, 754149, 495077, 757221])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0007 : CutBatch := (.leaf [
                769509, 298470, 495078, 501222, 4885993, 492012, 5341677, 754157, 2395629,
                757229, 763373, 3834403, 3839529, 2261549, 3834415])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0008 : CutBatch := (.branch cutsR0X9T7Batch_part_0006
    cutsR0X9T7Batch_part_0007)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0009 : CutBatch := (.branch cutsR0X9T7Batch_part_0005
    cutsR0X9T7Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0010 : CutBatch := (.branch cutsR0X9T7Batch_part_0004
    cutsR0X9T7Batch_part_0009)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0011 : CutBatch := (.leaf [
              134723, 2461251, 5836355, 1740355, 365123, 594499, 692803, 5844547, 1748547,
              3852867, 134726, 2362953, 1740361, 3842633, 1740367, 603526, 1316397, 98402,
              98466, 164003, 167075, 429346, 167203, 2790691, 167205, 527653, 529701, 426370])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0012 : CutBatch := (.leaf [
                164227, 360835, 1414531, 1643907, 164229, 1316233, 3577225, 1483145, 98722,
                1343906, 298402, 164259, 167331, 164261])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0013 : CutBatch := (.leaf [
                167333, 164268, 1311148, 1316268, 98786, 1343970, 298466, 524773, 527845,
                527849, 705001, 98850, 98851, 164387, 167459])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0014 : CutBatch := (.branch cutsR0X9T7Batch_part_0012
    cutsR0X9T7Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0015 : CutBatch := (.branch cutsR0X9T7Batch_part_0011
    cutsR0X9T7Batch_part_0014)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0016 : CutBatch := (.leaf [
                98853, 164389, 524837, 167461, 527909, 529957, 2264617, 529961, 164396,
                3244589, 2264621, 3244591, 524847, 527919])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0017 : CutBatch := (.leaf [
                369228, 1647180, 601676, 1654316, 3579174, 433542, 499078, 3650950, 235913,
                432521, 433545, 6005161, 202281, 3413545, 268841])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0018 : CutBatch := (.branch cutsR0X9T7Batch_part_0016
    cutsR0X9T7Batch_part_0017)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0019 : CutBatch := (.leaf [
                498220, 727596, 736812, 4828324, 3508709, 1771009, 5834255, 5965327, 739855,
                1822948, 667108, 1651149, 2599530, 1649262])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0020 : CutBatch := (.leaf [
                2821538, 5982829, 360546, 557154, 622690, 363618, 560226, 625762, 568418,
                633954, 640098, 4902082, 568578, 3845378, 705794])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0021 : CutBatch := (.branch cutsR0X9T7Batch_part_0019
    cutsR0X9T7Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0022 : CutBatch := (.branch cutsR0X9T7Batch_part_0018
    cutsR0X9T7Batch_part_0021)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0023 : CutBatch := (.branch cutsR0X9T7Batch_part_0015
    cutsR0X9T7Batch_part_0022)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0024 : CutBatch := (.branch cutsR0X9T7Batch_part_0010
    cutsR0X9T7Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0025 : CutBatch := (.leaf [
              437507, 568579, 601347, 570627, 603395, 607491, 593315, 641539, 738914, 570979,
              603747, 607843, 570984, 603752, 607848, 1383752, 1383944, 4691562, 531784,
              605800, 1717476, 4961508, 2870401, 2623943, 3850798, 2867783, 1806560, 3916000])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0026 : CutBatch := (.leaf [
                538849, 4733281, 463207, 538983, 4733313, 4731266, 539015, 1806887, 2658534,
                2658822, 2658823, 4733537, 2560619, 1806400])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0027 : CutBatch := (.leaf [
                2628672, 1809472, 1818688, 1580160, 5705988, 466180, 2634016, 2622759,
                2622823, 5640576, 2634112, 2593154, 2637186, 5738883, 2637187])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0028 : CutBatch := (.branch cutsR0X9T7Batch_part_0026
    cutsR0X9T7Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0029 : CutBatch := (.branch cutsR0X9T7Batch_part_0025
    cutsR0X9T7Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0030 : CutBatch := (.leaf [
                4731273, 2593162, 5738891, 4734347, 3903968, 3916256, 1806818, 1819106,
                1806848, 1819136, 1806850, 1819138, 1806863, 1819151])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0031 : CutBatch := (.leaf [
                1806882, 1819170, 1806896, 1819184, 3904064, 1806914, 1819202, 1806928,
                2867792, 5476672, 1282372, 1580356, 5476680, 1148263, 4722057])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0032 : CutBatch := (.branch cutsR0X9T7Batch_part_0030
    cutsR0X9T7Batch_part_0031)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0033 : CutBatch := (.leaf [
                4328842, 4722058, 234026, 532010, 2229473, 3671265, 463105, 2229537, 2229543,
                2229601, 2229607, 397728, 536992, 5640640])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0034 : CutBatch := (.leaf [
                5640672, 537056, 5640685, 4731373, 5640686, 2229825, 3671617, 2229831,
                2623047, 3671625, 4326987, 3671627, 2628640, 4725825, 2789635])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0035 : CutBatch := (.branch cutsR0X9T7Batch_part_0033
    cutsR0X9T7Batch_part_0034)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0036 : CutBatch := (.branch cutsR0X9T7Batch_part_0032
    cutsR0X9T7Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0037 : CutBatch := (.branch cutsR0X9T7Batch_part_0029
    cutsR0X9T7Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0038 : CutBatch := (.leaf [
              1806656, 1818944, 2789699, 3850563, 3838280, 3608968, 2789827, 2789834, 1806826,
              1819114, 2560492, 2789923, 3850787, 2789930, 1806890, 2802218, 1819178, 1824298,
              1806922, 1819210, 5476417, 3444834, 3679330, 1347715, 397474, 536738, 1446114,
              1585378])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0039 : CutBatch := (.leaf [
                1446117, 1585381, 4726018, 704771, 397602, 536866, 5640485, 4731173, 1446183,
                1585447, 704840, 2623847, 397698, 397701])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0040 : CutBatch := (.leaf [
                536965, 397703, 1585543, 397705, 1282465, 1580449, 5476770, 1446306, 1449378,
                4726178, 1585570, 692643, 704931, 5640613, 4731301])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0041 : CutBatch := (.branch cutsR0X9T7Batch_part_0039
    cutsR0X9T7Batch_part_0040)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0042 : CutBatch := (.branch cutsR0X9T7Batch_part_0038
    cutsR0X9T7Batch_part_0041)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0043 : CutBatch := (.leaf [
                1446311, 1585575, 692648, 695720, 704936, 692650, 704938, 397740, 1585580,
                1451458, 3679682, 2396611, 2631107, 697795])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0044 : CutBatch := (.leaf [
                5542340, 5640645, 4731333, 395719, 1446343, 1585607, 704968, 704970, 692685,
                700877, 704973, 3679746, 2396675, 2631171, 1348100])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0045 : CutBatch := (.branch cutsR0X9T7Batch_part_0043
    cutsR0X9T7Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0046 : CutBatch := (.leaf [
                133639, 526855, 1182219, 1575435, 4327950, 3443214, 4721166, 5542414, 2631182,
                2624039, 705064, 1182251, 1575467, 692781])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0047 : CutBatch := (.leaf [
                705069, 3836462, 5542082, 4728002, 266435, 2396355, 303299, 532675, 2630851,
                134340, 527556, 3412227, 3678467, 1315078, 1581318])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0048 : CutBatch := (.branch cutsR0X9T7Batch_part_0046
    cutsR0X9T7Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0049 : CutBatch := (.branch cutsR0X9T7Batch_part_0045
    cutsR0X9T7Batch_part_0048)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0050 : CutBatch := (.branch cutsR0X9T7Batch_part_0042
    cutsR0X9T7Batch_part_0049)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0051 : CutBatch := (.branch cutsR0X9T7Batch_part_0037
    cutsR0X9T7Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0052 : CutBatch := (.branch cutsR0X9T7Batch_part_0024
    cutsR0X9T7Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0053 : CutBatch := (.leaf [
              299298, 1582370, 299299, 533795, 2624804, 4328742, 298278, 4721958, 299302,
              533798, 3752257, 1806658, 1818946, 5509443, 4727107, 1315142, 1581382, 2363720,
              2629960, 134500, 2624868, 134502, 527718, 758176, 770464, 758178, 770466, 758186])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0054 : CutBatch := (.leaf [
                770474, 3740097, 3752385, 3740106, 2703818, 2396643, 303587, 1581539, 2631139,
                1315302, 5542374, 303590, 1581542, 4728294])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0055 : CutBatch := (.leaf [
                2363880, 2630120, 2396649, 5542406, 3679750, 1348105, 1582601, 3679759,
                1581603, 1315366, 1581606, 2363944, 1581608, 5509674, 1581610])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0056 : CutBatch := (.branch cutsR0X9T7Batch_part_0054
    cutsR0X9T7Batch_part_0055)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0057 : CutBatch := (.branch cutsR0X9T7Batch_part_0053
    cutsR0X9T7Batch_part_0056)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0058 : CutBatch := (.leaf [
              762410, 758317, 770605, 1581615, 3740225, 3752513, 299586, 534082, 763458,
              299587, 534083, 299590, 534086, 299593, 534089, 3740234, 2703946, 1821258,
              758349, 770637, 2691662, 2703950, 299599, 534095, 299600, 534096, 3740257,
              3740266])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0059 : CutBatch := (.leaf [
                2703978, 2691694, 2703982, 2691698, 2703986, 3739745, 527488, 3679362, 626819,
                639107, 626851, 639139, 626852, 639140])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0060 : CutBatch := (.leaf [
                2756833, 3817697, 3817698, 626915, 639203, 3772644, 626917, 2736357, 626947,
                639235, 5869828, 5882116, 626949, 639237, 2724103])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0061 : CutBatch := (.branch cutsR0X9T7Batch_part_0059
    cutsR0X9T7Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0062 : CutBatch := (.branch cutsR0X9T7Batch_part_0058
    cutsR0X9T7Batch_part_0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0063 : CutBatch := (.branch cutsR0X9T7Batch_part_0057
    cutsR0X9T7Batch_part_0062)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0064 : CutBatch := (.leaf [
              3739937, 3752225, 2691363, 626979, 606499, 639267, 641315, 625956, 626980,
              639268, 626981, 639269, 626983, 639271, 626984, 639272, 2691395, 606531,
              2691401, 2703689, 100704, 527712, 2769255, 3740065, 3752353, 594339, 606627,
              2691497])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0065 : CutBatch := (.leaf [
                2703785, 3740074, 2703786, 594371, 627139, 606659, 639427, 641475, 3772868,
                3785156, 627141, 639429, 2724295, 3785159])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0066 : CutBatch := (.leaf [
                3772872, 3785160, 2691529, 627145, 2703817, 639433, 641481, 2691533, 2703821,
                5542372, 100896, 4327968, 100907, 133676, 2757185])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0067 : CutBatch := (.branch cutsR0X9T7Batch_part_0065
    cutsR0X9T7Batch_part_0066)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0068 : CutBatch := (.branch cutsR0X9T7Batch_part_0064
    cutsR0X9T7Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0069 : CutBatch := (.leaf [
                1722945, 606787, 5902919, 2769479, 2691657, 2703945, 594509, 606797, 133728,
                526944, 4728418, 2691683, 5849699, 3445348])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0070 : CutBatch := (.leaf [
                2631268, 2691689, 2703977, 3279468, 2691693, 2703981, 3279470, 5835374,
                3445359, 3279473, 2756673, 4856897, 3379297, 3677281, 3379298])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0071 : CutBatch := (.branch cutsR0X9T7Batch_part_0069
    cutsR0X9T7Batch_part_0070)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0072 : CutBatch := (.leaf [
                3677282, 3672288, 2330883, 2628867, 657767, 533890, 533964, 5476961, 4726369,
                2331235, 2629219, 5476968, 4726376, 5476973])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0073 : CutBatch := (.leaf [
                4726381, 4721184, 402562, 402818, 2499972, 332195, 2632099, 403884, 1452418,
                2429346, 1615300, 4328841, 393833, 4328838, 4722054])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0074 : CutBatch := (.branch cutsR0X9T7Batch_part_0072
    cutsR0X9T7Batch_part_0073)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0075 : CutBatch := (.branch cutsR0X9T7Batch_part_0071
    cutsR0X9T7Batch_part_0074)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0076 : CutBatch := (.branch cutsR0X9T7Batch_part_0068
    cutsR0X9T7Batch_part_0075)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0077 : CutBatch := (.branch cutsR0X9T7Batch_part_0063
    cutsR0X9T7Batch_part_0076)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0078 : CutBatch := (.leaf [
              2500192, 2229409, 459937, 4719777, 463009, 538785, 402720, 4326693, 4719909,
              4326757, 4719973, 1508929, 4326981, 460357, 3671621, 463429, 539205, 403049,
              3277094, 2621633, 2621697, 3670278, 295201, 5341478, 2556481, 2622017, 3670598,
              2622024])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0079 : CutBatch := (.leaf [
                2562639, 3676751, 538881, 1515779, 4733188, 2362922, 4728425, 3346853,
                3347013, 2298445, 200933, 2230657, 201127, 2230721])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0080 : CutBatch := (.leaf [
                299489, 1582561, 463341, 531015, 465485, 637188, 463300, 539076, 637380,
                463304, 539080, 637384, 468452, 463342, 627268])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0081 : CutBatch := (.branch cutsR0X9T7Batch_part_0079
    cutsR0X9T7Batch_part_0080)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0082 : CutBatch := (.branch cutsR0X9T7Batch_part_0078
    cutsR0X9T7Batch_part_0081)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0083 : CutBatch := (.leaf [
                637508, 3785284, 627271, 3785287, 627272, 637512, 3785288, 1575499, 1182284,
                1575500, 1182286, 461390, 526926, 625230])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0084 : CutBatch := (.leaf [
                463438, 627278, 539214, 637518, 2736718, 1575538, 466499, 561409, 573896,
                561665, 561672, 573960, 559630, 2671118, 561249])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0085 : CutBatch := (.branch cutsR0X9T7Batch_part_0083
    cutsR0X9T7Batch_part_0084)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0086 : CutBatch := (.leaf [
                331874, 334946, 534626, 561411, 564483, 573699, 561667, 573955, 2631843,
                3673344, 659745, 672033, 674081, 659746])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0087 : CutBatch := (.leaf [
                672034, 134440, 527656, 2632101, 533762, 299268, 1580354, 233795, 597315,
                3905764, 2562278, 2562342, 2562343, 3807527, 2569543])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0088 : CutBatch := (.branch cutsR0X9T7Batch_part_0086
    cutsR0X9T7Batch_part_0087)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0089 : CutBatch := (.branch cutsR0X9T7Batch_part_0085
    cutsR0X9T7Batch_part_0088)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0090 : CutBatch := (.branch cutsR0X9T7Batch_part_0082
    cutsR0X9T7Batch_part_0089)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0091 : CutBatch := (.leaf [
              1717575, 1815879, 1718599, 1816903, 1823047, 1718601, 3815911, 3815913, 3605994,
              1705450, 1718762, 2824705, 2562566, 2562567, 2557455, 2832911, 1710305, 1513761,
              1710369, 669985, 1803588, 1448393, 670177, 1784289, 1790433, 1513985, 1784321,
              1246724])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0092 : CutBatch := (.leaf [
                1448462, 463073, 1783012, 741604, 1824996, 1410532, 656868, 1770980, 1781220,
                741860, 659943, 725479, 1790439, 1771012])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0093 : CutBatch := (.leaf [
                5983808, 624192, 722496, 740448, 570528, 4491426, 4753570, 5900451, 570720,
                133474, 559458, 561506, 428389, 559461, 2667877])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0094 : CutBatch := (.branch cutsR0X9T7Batch_part_0092
    cutsR0X9T7Batch_part_0093)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0095 : CutBatch := (.branch cutsR0X9T7Batch_part_0091
    cutsR0X9T7Batch_part_0094)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0096 : CutBatch := (.leaf [
                570784, 133538, 3705250, 561570, 428453, 3705253, 570789, 133547, 428459,
                3705259, 430507, 561579, 570795, 431552])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0097 : CutBatch := (.leaf [
                132546, 133570, 3803587, 2525637, 3803589, 4863429, 428491, 430539, 133581,
                428493, 430541, 2561550, 3786304, 738880, 5310018])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0098 : CutBatch := (.branch cutsR0X9T7Batch_part_0096
    cutsR0X9T7Batch_part_0097)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0099 : CutBatch := (.leaf [
                5801538, 3705410, 625219, 3869251, 740931, 3705413, 3705419, 2656845, 165312,
                628224, 4953600, 773632, 1181262, 427598])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0100 : CutBatch := (.leaf [
                430670, 2868288, 558434, 656835, 427467, 3909122, 771648, 773696, 755266,
                771650, 525891, 624195, 639555, 558667, 2766283])
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0101 : CutBatch := (.branch cutsR0X9T7Batch_part_0099
    cutsR0X9T7Batch_part_0100)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0102 : CutBatch := (.branch cutsR0X9T7Batch_part_0098
    cutsR0X9T7Batch_part_0101)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0103 : CutBatch := (.branch cutsR0X9T7Batch_part_0095
    cutsR0X9T7Batch_part_0102)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0104 : CutBatch := (.branch cutsR0X9T7Batch_part_0090
    cutsR0X9T7Batch_part_0103)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0105 : CutBatch := (.branch cutsR0X9T7Batch_part_0077
    cutsR0X9T7Batch_part_0104)
/-- Generated certificate helper. -/
noncomputable def cutsR0X9T7Batch_part_0106 : CutBatch := (.branch cutsR0X9T7Batch_part_0052
    cutsR0X9T7Batch_part_0105)

noncomputable def cutsR0X9T7Batch : CutBatch := cutsR0X9T7Batch_part_0106
/-- Ordered certificate data `cutsR0X9T7` for the quad cut5r0x9a case. -/
noncomputable def cutsR0X9T7 : List Nat := cutsR0X9T7Batch.toList

theorem ok_r0_x9_t0 :
    validCell 20 24 moves L0 L1 9 0 cutsR0X9T0 = true := by
  exact validCell_of_batch 20 24 moves L0 L1 9 0
    cutsR0X9T0Batch (by decide +kernel)
theorem ok_r0_x9_t1 :
    validCell 20 24 moves L0 L1 9 1 cutsR0X9T1 = true := by
  exact validCell_of_batch 20 24 moves L0 L1 9 1
    cutsR0X9T1Batch (by decide +kernel)
theorem ok_r0_x9_t2 :
    validCell 20 24 moves L0 L1 9 2 cutsR0X9T2 = true := by
  exact validCell_of_batch 20 24 moves L0 L1 9 2
    cutsR0X9T2Batch (by decide +kernel)
theorem ok_r0_x9_t3 :
    validCell 20 24 moves L0 L1 9 3 cutsR0X9T3 = true := by
  exact validCell_of_batch 20 24 moves L0 L1 9 3
    cutsR0X9T3Batch (by decide +kernel)
theorem ok_r0_x9_t4 :
    validCell 20 24 moves L0 L1 9 4 cutsR0X9T4 = true := by
  exact validCell_of_batch 20 24 moves L0 L1 9 4
    cutsR0X9T4Batch (by decide +kernel)
theorem ok_r0_x9_t5 :
    validCell 20 24 moves L0 L1 9 5 cutsR0X9T5 = true := by
  exact validCell_of_batch 20 24 moves L0 L1 9 5
    cutsR0X9T5Batch (by decide +kernel)
theorem ok_r0_x9_t6 :
    validCell 20 24 moves L0 L1 9 6 cutsR0X9T6 = true := by
  exact validCell_of_batch 20 24 moves L0 L1 9 6
    cutsR0X9T6Batch (by decide +kernel)
theorem ok_r0_x9_t7 :
    validCell 20 24 moves L0 L1 9 7 cutsR0X9T7 = true := by
  exact validCell_of_batch 20 24 moves L0 L1 9 7
    cutsR0X9T7Batch (by decide +kernel)

end Sun273568.Quad.Prune5
