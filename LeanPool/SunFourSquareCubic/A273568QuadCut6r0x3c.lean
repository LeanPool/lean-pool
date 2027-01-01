/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6

/-! # Quad Cut6r0x3c -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite



/-- Balanced list of cuts `cutsR0X3T16Batch` for the quad cut6r0x3c case. -/
noncomputable def cutsR0X3T16Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            2558275, 335172, 761156, 6007108, 862666, 531946, 859626, 868842, 1911108,
            1924420, 5056964, 336356, 762340, 860644, 1911268, 1924580, 6007274, 1911274,
            1924586, 265709, 3476973, 336365, 1616366, 1911278, 3574083, 2569539, 2864452])
          (.leaf [
            429475, 888227, 4044195, 3582372, 767396, 436650, 764330, 767402, 869834, 771562,
            869866, 757229, 534954, 330186, 854474, 2859428, 428490, 3705290, 570826, 5508524,
            495019, 757163, 769451, 865732, 3476875, 3804555, 3811723, 2428332]))
        (.branch
          (.leaf [
            5737900, 4694444, 769409, 5508491, 4530571, 4963745, 4530604, 4956588, 2599340,
            2866604, 3246467, 297354, 198948, 399940, 1645129, 1776201, 1788489, 592165,
            499076, 66985, 722345, 723369, 499140, 499148, 592453, 592457, 723529, 723533])
          (.leaf [
            4036097, 2987568, 3020299, 5117441, 3042817, 924175, 6166049, 4086319, 5020138,
            5118442, 3040746, 4086305, 833728, 943430, 3023334, 834080, 467494, 827942,
            3023398, 834086, 932390, 943654, 3040810, 834112, 965184, 2433606, 467526, 827974])))
      (.branch
        (.branch
          (.leaf [
            469574, 830022, 834118, 467537, 729681, 735825, 834129, 842321, 932454, 1513073,
            5117553, 932465, 3039722, 729633, 5117482, 735791, 266817, 397889, 923242, 300577,
            3048004, 2921034, 4068705, 919911, 920071, 166411, 690699])
          (.leaf [
            920075, 1742347, 1988107, 926055, 694755, 5948675, 2868515, 5937411, 560488,
            631200, 825763, 200104, 822699, 827819, 2789632, 3613024, 5847563, 2658567,
            2789639, 5948679, 4761891, 5129511, 2789703, 3019079, 2804039, 692552, 2789863,
            2804199]))
        (.branch
          (.leaf [
            2789864, 4798983, 4110432, 2935904, 969824, 4121696, 3412192, 3608832, 3717379,
            2662695, 637443, 1775105, 1989121, 1988106, 3888655, 1988111, 1989135, 2823728,
            3969120, 4100192, 2920931, 463424, 168515, 463427, 464451, 971873, 776385, 958688])
          (.leaf [
            972001, 972003, 775649, 776673, 776678, 3037670, 941542, 740902, 700743, 266720,
            827872, 842211, 2826726, 401895, 696807, 700903, 3846634, 266816, 827968, 2921027,
            2826822, 401991, 823887, 827983, 832079, 842319, 4067951, 936166]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            3979648, 833923, 4958601, 463328, 834016, 463331, 702947, 834019, 768492, 834028,
            843244, 3614211, 697859, 702979, 936454, 1755655, 936455, 939527, 604684, 702991,
            932367, 3970595, 3608835, 2658563, 936423, 463336, 941545])
          (.leaf [
            604687, 2730275, 3786019, 2434371, 2698727, 699879, 4826627, 2696714, 3714311,
            1970500, 468513, 889418, 910922, 3021124, 4089156, 303649, 976452, 926321, 402561,
            2994497, 831812, 930116, 3039558, 930276, 2892262, 3039718, 2896362, 397892]))
        (.branch
          (.leaf [
            832068, 467535, 471631, 4930127, 336465, 469585, 729185, 3875009, 729283, 925891,
            940227, 831808, 943427, 266723, 922083, 729571, 926179, 940515, 827939, 926243,
            943651, 824874, 832064, 266819, 729667, 827971, 3877446, 922211])
          (.leaf [
            4016451, 870691, 600162, 862306, 870498, 870530, 870531, 865571, 936259, 944451,
            4019523, 4492865, 2596034, 231974, 4917798, 728614, 298177, 724161, 730305,
            730625, 301574, 465414, 727558, 825862, 468486, 730630, 828934, 735750])))
      (.branch
        (.branch
          (.leaf [
            834054, 842246, 461350, 735782, 735792, 396814, 3870241, 100801, 2231822, 2198049,
            100910, 632321, 6101510, 861702, 2497038, 858634, 396848, 799280, 864816, 2428265,
            2428329, 5579177, 4958633, 1681761, 4459913, 2428297, 4951433, 5579145])
          (.leaf [
            6005129, 2861347, 2805088, 2657641, 2861443, 3921283, 3746186, 3852682, 3746187,
            3852683, 2861475, 6018467, 2793900, 2872748, 3986851, 5022124, 3575169, 1517921,
            1685857, 462177, 331137, 331169, 2861473, 3851723, 2009411, 2020675, 3848587,
            3029387]))
        (.branch
          (.leaf [
            4835851, 269705, 335241, 3779083, 927809, 436321, 764001, 767073, 331041, 429345,
            436513, 336162, 2533667, 928129, 928130, 331265, 429569, 436737, 1384962, 2533891,
            265737, 2428425, 5672457, 336393, 434697, 2533897, 604647, 2688519])
          (.leaf [
            2721289, 3539139, 3715299, 3748070, 3539235, 229670, 2490662, 4030758, 400678,
            892198, 4043046, 2164007, 2491687, 2721063, 2492711, 3770663, 2732327, 2164231,
            2721287, 2689543, 3770887, 2738695, 2722313, 663078, 3705383, 2329129, 1451203,
            2983497])))))

/-- Ordered certificate data `cutsR0X3T16` for the quad cut6r0x3c case. -/
noncomputable def cutsR0X3T16 : List Nat := cutsR0X3T16Batch.toList
/-- Balanced list of cuts `cutsR0X3T17Batch` for the quad cut6r0x3c case. -/
noncomputable def cutsR0X3T17Batch_part_0000 : CutBatch := (.leaf [
                624961, 100737, 362890, 1903050, 1911242, 1902986, 2967947, 3476900, 2656705,
                2722241, 3771841, 625098, 633290, 871882, 2428365, 854506, 854508])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0001 : CutBatch := (.leaf [
                4000238, 4001262, 1869188, 1916321, 1550756, 5704866, 5704930, 4896994,
                3345637, 3610853, 596263, 5934434, 99683, 689507, 5934435, 5841257, 3999139])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0002 : CutBatch := (.branch cutsR0X3T17Batch_part_0000
    cutsR0X3T17Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0003 : CutBatch := (.leaf [
                2952611, 2297255, 99755, 5739649, 2468164, 495012, 4756705, 371011, 698691,
                4887879, 2428259, 3509379, 3968131, 3976323, 1740132, 1747300, 5015939])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0004 : CutBatch := (.leaf [
                1740235, 464097, 3717345, 1545443, 333089, 2433385, 3511619, 5939555, 495015,
                4786273, 5342339, 66755, 2695523, 4786563, 4295107, 626116, 2665732])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0005 : CutBatch := (.branch cutsR0X3T17Batch_part_0003
    cutsR0X3T17Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0006 : CutBatch := (.branch cutsR0X3T17Batch_part_0002
    cutsR0X3T17Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0007 : CutBatch := (.leaf [
                1412388, 1641764, 2665860, 5811592, 2659908, 503177, 497228, 2467177, 1715593,
                3246376, 4080997, 1656224, 1654180, 566720, 599488, 607680, 607693])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0008 : CutBatch := (.leaf [
                566752, 1621485, 566766, 738893, 599648, 3745390, 568448, 601216, 607360,
                503172, 804256, 902560, 805280, 903584, 909728, 607652, 600486])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0009 : CutBatch := (.branch cutsR0X3T17Batch_part_0007
    cutsR0X3T17Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0010 : CutBatch := (.leaf [
                332204, 601536, 896448, 903616, 601540, 365004, 594381, 889293, 903629,
                572900, 804416, 731718, 567885, 797261, 804429, 600678, 332396])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0011 : CutBatch := (.leaf [
                332397, 594541, 600685, 299630, 594542, 2819587, 2558114, 4721889, 5082337,
                5095649, 5836071, 2632033, 3673505, 3673511, 1609217, 1936897, 2999809,
                1509890])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0012 : CutBatch := (.branch cutsR0X3T17Batch_part_0010
    cutsR0X3T17Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0013 : CutBatch := (.branch cutsR0X3T17Batch_part_0009
    cutsR0X3T17Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0014 : CutBatch := (.branch cutsR0X3T17Batch_part_0006
    cutsR0X3T17Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0015 : CutBatch := (.leaf [
                1510914, 1751554, 3852807, 1952263, 1953287, 5836297, 2693641, 4082187,
                2950669, 2952717, 3640679, 3673515, 5342720, 5343744, 4886016, 2493953,
                3018251])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0016 : CutBatch := (.leaf [
                1115680, 1148448, 1149472, 1576481, 1936929, 1149474, 1509925, 1149479,
                1575463, 1935911, 1576487, 1936935, 1149483, 1968683, 1576491, 1969707,
                1983019])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0017 : CutBatch := (.branch cutsR0X3T17Batch_part_0015
    cutsR0X3T17Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0018 : CutBatch := (.leaf [
                1148461, 1574445, 1576493, 1115696, 1148464, 1508912, 1967664, 1149488,
                1509936, 1968688, 1510960, 1969712, 1980976, 4361248, 2590882, 788642, 801954])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0019 : CutBatch := (.leaf [
                1543394, 789730, 802018, 808162, 802021, 167232, 920896, 167233, 396609,
                724297, 3311968, 2626913, 2591074, 1543522, 3311973, 3642725, 167274, 3246496])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0020 : CutBatch := (.branch cutsR0X3T17Batch_part_0018
    cutsR0X3T17Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0021 : CutBatch := (.branch cutsR0X3T17Batch_part_0017
    cutsR0X3T17Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0022 : CutBatch := (.leaf [
                2626977, 3246498, 167338, 3246507, 2263467, 5409312, 1216032, 1969696,
                5117472, 1216033, 2627105, 4036129, 5409317, 1512997, 3806757, 1718821,
                1148457])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0023 : CutBatch := (.leaf [
                167466, 921130, 2263595, 1216043, 3675691, 1149485, 5409325, 1216045, 3675693,
                1739328, 1988160, 5780033, 4047425, 1739330, 1509957, 3869253, 1784389])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0024 : CutBatch := (.branch cutsR0X3T17Batch_part_0022
    cutsR0X3T17Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0025 : CutBatch := (.leaf [
                705095, 4047431, 1955399, 5769805, 1509969, 4033105, 1587793, 1948241,
                1981009, 4047441, 3031633, 1741856, 906272, 952482, 965794, 965858, 965861])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0026 : CutBatch := (.leaf [
                3313921, 3313925, 3772677, 1685765, 939296, 1738023, 1446209, 168261, 168264,
                722249, 3770720, 3770725, 3642728, 1739200, 1968576, 1988032, 1542594, 2001346])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0027 : CutBatch := (.branch cutsR0X3T17Batch_part_0025
    cutsR0X3T17Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0028 : CutBatch := (.branch cutsR0X3T17Batch_part_0024
    cutsR0X3T17Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0029 : CutBatch := (.branch cutsR0X3T17Batch_part_0021
    cutsR0X3T17Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0030 : CutBatch := (.branch cutsR0X3T17Batch_part_0014
    cutsR0X3T17Batch_part_0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0031 : CutBatch := (.leaf [
                966082, 1542597, 1771973, 952773, 1785285, 966085, 973253, 703943, 966087,
                972231, 1791433, 939465, 940489, 1989066, 1542603, 723405, 6130208])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0032 : CutBatch := (.leaf [
                4036128, 3042848, 1513000, 1968686, 4033088, 1955392, 3042880, 1749569,
                1955393, 1791561, 939593, 3869261, 1739342, 1772110, 1968718, 1791566, 1988174])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0033 : CutBatch := (.branch cutsR0X3T17Batch_part_0031
    cutsR0X3T17Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0034 : CutBatch := (.leaf [
                1989198, 5342304, 4885600, 2558112, 2558176, 268579, 920871, 936231, 3836256,
                5934432, 3836258, 3836263, 919911, 920935, 1753447, 934247, 936295])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0035 : CutBatch := (.leaf [
                939367, 1314153, 1641833, 4066665, 926057, 936297, 6101411, 2557440, 2558464,
                4656640, 2952707, 563715, 626181, 920071, 921095, 1653255, 932359])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0036 : CutBatch := (.branch cutsR0X3T17Batch_part_0034
    cutsR0X3T17Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0037 : CutBatch := (.branch cutsR0X3T17Batch_part_0033
    cutsR0X3T17Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0038 : CutBatch := (.leaf [
                936455, 939527, 6163977, 4069897, 936457, 2787851, 5934603, 1755659, 1988107,
                4361312, 4887648, 562273, 572513, 3901602, 2854050, 2669793, 2854114])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0039 : CutBatch := (.leaf [
                2853093, 2954563, 5707077, 560547, 869795, 3706279, 4361728, 3708417, 562691,
                2954755, 5802503, 5803527, 2669063, 4900359, 4003338, 866826, 2263563])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0040 : CutBatch := (.branch cutsR0X3T17Batch_part_0038
    cutsR0X3T17Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0041 : CutBatch := (.leaf [
                5801485, 2657805, 3709453, 5064205, 2853986, 3905699, 3750215, 3711335,
                573799, 2692458, 3835296, 4885922, 573863, 4899239, 3706283, 573867, 5736967])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0042 : CutBatch := (.leaf [
                3640839, 3652103, 4898311, 5094919, 2786829, 660641, 3311008, 1611169,
                1622433, 660993, 1721857, 1954305, 3806725, 3020299, 2262541, 3708429, 132608,
                2231808])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0043 : CutBatch := (.branch cutsR0X3T17Batch_part_0041
    cutsR0X3T17Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0044 : CutBatch := (.branch cutsR0X3T17Batch_part_0040
    cutsR0X3T17Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0045 : CutBatch := (.branch cutsR0X3T17Batch_part_0037
    cutsR0X3T17Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0046 : CutBatch := (.leaf [
                2560512, 3838464, 3845635, 5606917, 5609989, 2297351, 2562567, 2791943,
                3345635, 4692195, 3840227, 3905763, 2560256, 4045127, 702792, 2791847, 3616261])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0047 : CutBatch := (.leaf [
                2296327, 692744, 702984, 4098112, 2873506, 4110560, 2820322, 3049698, 2839778,
                2873570, 973026, 3071202, 3717349, 5978341, 4932837, 4965605, 4970725])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0048 : CutBatch := (.branch cutsR0X3T17Batch_part_0046
    cutsR0X3T17Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0049 : CutBatch := (.leaf [
                2558208, 690432, 690434, 461063, 690439, 2839874, 2829637, 2836807, 2839879,
                330088, 3049986, 5604869, 956935, 3062279, 461320, 4892928, 702848])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0050 : CutBatch := (.leaf [
                4897159, 735623, 768391, 742791, 776583, 2839975, 2795811, 694665, 2500965,
                2863461, 2830725, 2863493, 4970885, 1216544, 1937440, 3019873, 4123872,
                2866405])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0051 : CutBatch := (.branch cutsR0X3T17Batch_part_0049
    cutsR0X3T17Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0052 : CutBatch := (.branch cutsR0X3T17Batch_part_0048
    cutsR0X3T17Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0053 : CutBatch := (.leaf [
                775458, 923939, 775463, 3020097, 3020099, 3839392, 3839395, 4721063, 690599,
                3839402, 4118016, 923137, 4118018, 3020291, 924163, 6182403, 4118023])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0054 : CutBatch := (.leaf [
                694793, 5133833, 6166026, 6182410, 4360717, 199181, 4885005, 2790925, 2265344,
                735557, 464200, 2427237, 2599273, 887296, 890368, 899584, 906752])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0055 : CutBatch := (.branch cutsR0X3T17Batch_part_0053
    cutsR0X3T17Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0056 : CutBatch := (.leaf [
                978432, 2164229, 165381, 978439, 464392, 690498, 2853221, 559525, 625061,
                640421, 738725, 2837925, 625067, 3279424, 4035136, 5999170, 2853445])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0057 : CutBatch := (.leaf [
                3922501, 133704, 592458, 3869258, 3410507, 3738187, 756299, 3908171, 3918411,
                199245, 727629, 165952, 693313, 693345, 939105, 693346, 5900448, 2265248])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0058 : CutBatch := (.branch cutsR0X3T17Batch_part_0056
    cutsR0X3T17Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0059 : CutBatch := (.branch cutsR0X3T17Batch_part_0055
    cutsR0X3T17Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0060 : CutBatch := (.branch cutsR0X3T17Batch_part_0052
    cutsR0X3T17Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0061 : CutBatch := (.branch cutsR0X3T17Batch_part_0045
    cutsR0X3T17Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0062 : CutBatch := (.branch cutsR0X3T17Batch_part_0030
    cutsR0X3T17Batch_part_0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0063 : CutBatch := (.leaf [
                2560160, 626848, 2756768, 5903520, 637088, 5912736, 674976, 166050, 496802,
                758946, 769186, 769250, 166144, 166146, 2590978, 496898, 166149])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0064 : CutBatch := (.leaf [
                693569, 939329, 693570, 165189, 166242, 496994, 166248, 3839393, 166306,
                693666, 166312, 6188609, 1821255, 5098055, 4087369, 936522, 1942593])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0065 : CutBatch := (.branch cutsR0X3T17Batch_part_0063
    cutsR0X3T17Batch_part_0064)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0066 : CutBatch := (.leaf [
                1347681, 1942625, 894050, 1773731, 3019009, 738597, 5935425, 3019073, 1642819,
                725315, 739651, 2164037, 5376328, 919880, 921928, 1345890, 1811810])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0067 : CutBatch := (.leaf [
                1647971, 559520, 1746337, 1345954, 1779107, 738729, 3443115, 5088801, 3024417,
                6188577, 297506, 894498, 1943075, 3017256, 1987112, 920106, 2394669])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0068 : CutBatch := (.branch cutsR0X3T17Batch_part_0066
    cutsR0X3T17Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0069 : CutBatch := (.branch cutsR0X3T17Batch_part_0065
    cutsR0X3T17Batch_part_0068)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0070 : CutBatch := (.leaf [
                4033090, 4053571, 1968712, 395850, 920138, 2770080, 2756864, 5912832, 3717504,
                769410, 3717509, 3914117, 3917189, 670208, 697859, 670216, 3006018])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0071 : CutBatch := (.leaf [
                3906124, 572805, 4923878, 6134304, 741926, 727593, 742959, 697904, 4037184,
                897600, 727633, 4037201, 907857, 890912, 772161, 903233, 4054081])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0072 : CutBatch := (.branch cutsR0X3T17Batch_part_0070
    cutsR0X3T17Batch_part_0071)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0073 : CutBatch := (.leaf [
                598209, 729281, 739521, 727329, 201057, 5542241, 725345, 3903841, 301409,
                596321, 727393, 760161, 3745121, 730465, 3908961, 739681, 6015329])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0074 : CutBatch := (.leaf [
                776545, 772450, 727401, 201089, 594305, 596353, 605570, 558469, 496008,
                201099, 594315, 596363, 730529, 696801, 762337, 775649, 301601, 596513])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0075 : CutBatch := (.branch cutsR0X3T17Batch_part_0073
    cutsR0X3T17Batch_part_0074)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0076 : CutBatch := (.branch cutsR0X3T17Batch_part_0072
    cutsR0X3T17Batch_part_0075)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0077 : CutBatch := (.branch cutsR0X3T17Batch_part_0069
    cutsR0X3T17Batch_part_0076)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0078 : CutBatch := (.leaf [
                694817, 891425, 599585, 4892193, 707105, 903713, 903714, 301611, 596523,
                599595, 596524, 268865, 727617, 891457, 729665, 893505, 907841])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0079 : CutBatch := (.leaf [
                897602, 727627, 1951328, 893537, 900706, 1607269, 493164, 558700, 573036,
                1942130, 2695530, 4970981, 2695658, 2793962, 2826730, 4901354, 3885546])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0080 : CutBatch := (.branch cutsR0X3T17Batch_part_0078
    cutsR0X3T17Batch_part_0079)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0081 : CutBatch := (.leaf [
                3744235, 762347, 3918315, 2865644, 776684, 2830917, 2863685, 266826, 4788810,
                4919882, 4035146, 598602, 729674, 893514, 6146634, 4053578, 3912267])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0082 : CutBatch := (.leaf [
                2497100, 3912268, 776780, 2695759, 3908175, 2837071, 2869839, 3922511, 637320,
                899328, 4051200, 3713312, 3545472, 2666880, 5904928, 1714720, 6138400, 5100064])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0083 : CutBatch := (.branch cutsR0X3T17Batch_part_0081
    cutsR0X3T17Batch_part_0082)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0084 : CutBatch := (.branch cutsR0X3T17Batch_part_0080
    cutsR0X3T17Batch_part_0083)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0085 : CutBatch := (.leaf [
                3002920, 4528681, 731689, 727596, 886880, 919648, 945248, 723107, 903395,
                133379, 730403, 927011, 940323, 921923, 168289, 133475, 592227])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0086 : CutBatch := (.leaf [
                723299, 594275, 725347, 739683, 723301, 726373, 5376360, 168298, 297379,
                723363, 166336, 923072, 168385, 1741249, 133571, 920003, 922051])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0087 : CutBatch := (.branch cutsR0X3T17Batch_part_0085
    cutsR0X3T17Batch_part_0086)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0088 : CutBatch := (.leaf [
                166341, 133576, 168394, 1970634, 923082, 133579, 166347, 168395, 300577,
                693793, 297507, 887331, 920099, 927267, 945699, 1955367, 3024425])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0089 : CutBatch := (.leaf [
                166446, 690734, 693806, 923182, 939566, 723523, 887363, 920131, 940611,
                945731, 3869259, 1739345, 1955409, 1988177, 2534856, 2960840, 2962888, 798312])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0090 : CutBatch := (.branch cutsR0X3T17Batch_part_0088
    cutsR0X3T17Batch_part_0089)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0091 : CutBatch := (.branch cutsR0X3T17Batch_part_0087
    cutsR0X3T17Batch_part_0090)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0092 : CutBatch := (.branch cutsR0X3T17Batch_part_0084
    cutsR0X3T17Batch_part_0091)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0093 : CutBatch := (.branch cutsR0X3T17Batch_part_0077
    cutsR0X3T17Batch_part_0092)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0094 : CutBatch := (.leaf [
                364140, 1977836, 630153, 3246373, 3836197, 3837221, 2806053, 3803621, 3803625,
                5343717, 1707493, 4066789, 4084197, 2806149, 692288, 302372, 463298])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0095 : CutBatch := (.leaf [
                5116354, 932290, 466372, 695808, 742912, 709122, 741895, 5126690, 297508,
                5704228, 468516, 932398, 939618, 927345, 331906, 231716, 201154])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0096 : CutBatch := (.branch cutsR0X3T17Batch_part_0094
    cutsR0X3T17Batch_part_0095)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0097 : CutBatch := (.leaf [
                332226, 334274, 924098, 928194, 1282500, 332228, 335300, 235977, 334338,
                858626, 862722, 3481092, 236041, 236046, 334350, 335374, 944674])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0098 : CutBatch := (.leaf [
                3934756, 1979950, 1972834, 6037092, 1284713, 236142, 432750, 924270, 433774,
                925294, 1980014, 236144, 694896, 695920, 2897521, 5137009, 3478784])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0099 : CutBatch := (.branch cutsR0X3T17Batch_part_0097
    cutsR0X3T17Batch_part_0098)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0100 : CutBatch := (.branch cutsR0X3T17Batch_part_0096
    cutsR0X3T17Batch_part_0099)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0101 : CutBatch := (.leaf [
                3481088, 4429408, 4527712, 335460, 2894436, 2430568, 335472, 3477632, 3478016,
                4428292, 2429444, 166176, 2525737, 2528873, 2265376, 856356, 3871232])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0102 : CutBatch := (.leaf [
                856580, 862724, 4002313, 3869216, 854564, 877092, 2962985, 2972208, 3872352,
                728672, 728687, 925295, 940655, 4565283, 3844192, 2861411, 757095])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0103 : CutBatch := (.branch cutsR0X3T17Batch_part_0101
    cutsR0X3T17Batch_part_0102)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0104 : CutBatch := (.leaf [
                3853737, 4888007, 2821539, 1791395, 4885965, 2986247, 6149383, 6149448,
                6214952, 972168, 972169, 972204, 3854664, 674154, 3853705, 3853706, 1736769])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0105 : CutBatch := (.leaf [
                2785473, 1736898, 2785537, 1736962, 2523398, 2785542, 2798854, 962854,
                1757377, 1757441, 6181121, 939265, 1757446, 972038, 939297, 972070, 3036456,
                979240])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0106 : CutBatch := (.branch cutsR0X3T17Batch_part_0104
    cutsR0X3T17Batch_part_0105)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0107 : CutBatch := (.branch cutsR0X3T17Batch_part_0103
    cutsR0X3T17Batch_part_0106)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0108 : CutBatch := (.branch cutsR0X3T17Batch_part_0100
    cutsR0X3T17Batch_part_0107)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0109 : CutBatch := (.leaf [
                939393, 939400, 939401, 709025, 709030, 972198, 709032, 3839169, 3839172,
                691620, 2790854, 557121, 2528452, 2526660, 2528708, 2523590, 2528710])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0110 : CutBatch := (.leaf [
                4620744, 1704392, 3998152, 1717704, 6160641, 944385, 1986849, 872865, 1986977,
                944545, 872870, 872872, 1986984, 874920, 1989032, 944552, 658857])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0111 : CutBatch := (.branch cutsR0X3T17Batch_part_0109
    cutsR0X3T17Batch_part_0110)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0112 : CutBatch := (.leaf [
                921001, 1986985, 4855241, 6098081, 6100129, 5051845, 4022529, 2533896,
                4018337, 2970053, 431561, 2772230, 2732326, 3813798, 4115718, 2772294, 2800009])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0113 : CutBatch := (.leaf [
                3060134, 2800041, 667910, 4116806, 1721672, 864678, 977318, 3813800, 733608,
                3068330, 5983624, 740840, 230889, 624105, 466409, 630249, 637417, 3783148])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0114 : CutBatch := (.branch cutsR0X3T17Batch_part_0112
    cutsR0X3T17Batch_part_0113)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0115 : CutBatch := (.branch cutsR0X3T17Batch_part_0111
    cutsR0X3T17Batch_part_0114)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0116 : CutBatch := (.leaf [
                3886572, 4017644, 4005357, 4116966, 3540457, 3617257, 3617261, 1716717,
                4010477, 4108781, 1718765, 4110829, 1921517, 971245, 977389, 2837894, 2760237])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0117 : CutBatch := (.leaf [
                6117964, 6115917, 3617251, 3546605, 3715619, 3546669, 2765357, 2498095,
                230888, 3802600, 663016, 557635, 572995, 1721928, 1721896, 3808815, 3813935])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0118 : CutBatch := (.branch cutsR0X3T17Batch_part_0116
    cutsR0X3T17Batch_part_0117)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0119 : CutBatch := (.leaf [
                2970191, 557313, 869633, 3607977, 3815713, 2666753, 4862209, 2568481, 2568609,
                2568673, 4862433, 4108777, 4110825, 569921, 569928, 963145, 963149])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0120 : CutBatch := (.leaf [
                963151, 4661673, 3056041, 804097, 670145, 801217, 2904513, 467401, 664009,
                670153, 462113, 670185, 3541288, 1618337, 3717537, 3715496, 396584, 401833])
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0121 : CutBatch := (.branch cutsR0X3T17Batch_part_0119
    cutsR0X3T17Batch_part_0120)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0122 : CutBatch := (.branch cutsR0X3T17Batch_part_0118
    cutsR0X3T17Batch_part_0121)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0123 : CutBatch := (.branch cutsR0X3T17Batch_part_0115
    cutsR0X3T17Batch_part_0122)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0124 : CutBatch := (.branch cutsR0X3T17Batch_part_0108
    cutsR0X3T17Batch_part_0123)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0125 : CutBatch := (.branch cutsR0X3T17Batch_part_0093
    cutsR0X3T17Batch_part_0124)
/-- Generated certificate helper. -/
noncomputable def cutsR0X3T17Batch_part_0126 : CutBatch := (.branch cutsR0X3T17Batch_part_0062
    cutsR0X3T17Batch_part_0125)

noncomputable def cutsR0X3T17Batch : CutBatch := cutsR0X3T17Batch_part_0126
/-- Ordered certificate data `cutsR0X3T17` for the quad cut6r0x3c case. -/
noncomputable def cutsR0X3T17 : List Nat := cutsR0X3T17Batch.toList
/-- Balanced list of cuts `cutsR0X3T18Batch` for the quad cut6r0x3c case. -/
noncomputable def cutsR0X3T18Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            3607649, 5835873, 4798561, 4754625, 2664678, 4958438, 3917030, 461121, 559425,
            624961, 571713, 5880129, 640321, 465219, 2432326, 564550, 1809734, 567622,
            4958534, 771398, 2632007, 567623, 573767, 2867527])
          (.leaf [
            771399, 1281382, 2428262, 1383782, 2632039, 2366826, 2432362, 2628970, 3678570,
            2632042, 3739009, 3313027, 3739011, 3741059, 2329990, 2428294, 2432390, 3478919,
            2366858, 2432394, 4530570, 5475723, 5574027, 2366859, 2432395]))
        (.branch
          (.leaf [
            5579147, 200099, 2985382, 2867623, 268714, 530858, 760234, 956842, 3678634,
            2859434, 958890, 3916202, 967082, 974250, 2624939, 2630059, 4459948, 2656705,
            592321, 607681, 3741123, 2659783, 559562, 1643980, 641505])
          (.leaf [
            531946, 630250, 639466, 531947, 597484, 462241, 2854315, 888003, 3577062, 3708134,
            3716326, 2864358, 559430, 756038, 2362721, 757094, 2362785, 2526630, 2864550,
            4961703, 2263494, 2525638, 2656710, 3577286, 3716550])))
      (.branch
        (.branch
          (.leaf [
            2528711, 2667975, 463969, 595041, 232835, 234883, 2559395, 595393, 3708129,
            3648039, 3613089, 3914155, 2798822, 2802918, 2872742, 2803142, 2803143, 768426,
            3005867, 773579, 2872550, 640225, 1348838, 1746150, 1811686])
          (.leaf [
            690630, 2656449, 633191, 1645128, 669992, 461192, 670088, 3717515, 3812745,
            3542080, 3542304, 2493730, 100640, 395552, 592160, 593184, 602400, 602688, 602697,
            394828, 2699554, 404930, 601538, 602562, 366025]))
        (.branch
          (.leaf [
            398793, 595401, 404937, 601545, 602569, 641414, 2691488, 364964, 1690022, 601516,
            634284, 641452, 460164, 558498, 591266, 607650, 591426, 591437, 641282, 624034,
            641442, 132516, 558500, 561572, 641448])
          (.leaf [
            641602, 641608, 641613, 1410436, 1879460, 2794722, 2791651, 2937188, 3409383,
            951783, 958951, 2630191, 959023, 967215, 2925127, 5410379, 2899520, 2264656,
            790089, 2893056, 4492640, 2657632, 4121161, 2770304, 2901568]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            1346848, 3810592, 2893088, 1346921, 2806144, 2567563, 2567560, 2755874, 789794,
            807202, 3804224, 5507332, 1843460, 2197767, 5081351, 2985223, 3244328, 6150471,
            2990408, 5507588, 3803652, 4858372, 2198023, 4918791])
          (.leaf [
            5343752, 5507592, 5736968, 3411464, 495112, 1548808, 4596234, 3875338, 4928010,
            4459044, 100903, 100904, 1313320, 4460072, 100912, 4459056, 2362928, 3952996,
            5775908, 978475, 723172, 952548, 973028, 2525444, 952580]))
        (.branch
          (.leaf [
            3945732, 963844, 975108, 952583, 2826564, 900424, 2525700, 723460, 788996, 952836,
            2531844, 2826756, 4989444, 958980, 2831876, 964100, 2906628, 973316, 975364,
            952839, 973319, 4260360, 4620808, 3637768, 4981256])
          (.leaf [
            950792, 5671432, 789000, 952840, 3651080, 2897416, 964104, 802312, 966152, 975368,
            2597386, 2833930, 952868, 959012, 952871, 4033064, 952872, 978472, 952880, 959024,
            2326824, 741732, 938340, 809316, 940388])))
      (.branch
        (.branch
          (.leaf [
            942436, 2596354, 2839044, 3987975, 2366984, 2601482, 741899, 2985511, 2367016,
            4038184, 2990632, 3415600, 734338, 910566, 2838852, 734722, 1381601, 939431,
            941479, 928263, 335399, 925223, 928295, 928304, 459169])
          (.leaf [
            688552, 3413185, 3711169, 2864486, 2859430, 3615275, 3914283, 2865709, 303526,
            697766, 3615265, 327777, 267713, 3413505, 333313, 336385, 267790, 738763, 661793,
            668968, 202177, 563649, 694721, 333153, 899552]))
        (.branch
          (.leaf [
            604640, 491811, 459331, 4798024, 5715535, 655457, 655617, 295171, 360707, 426243,
            655619, 435459, 2761987, 2534659, 668931, 688417, 360739, 426275, 950563, 2534691,
            961827, 963875, 360744, 426280, 3583272])
          (.leaf [
            2770017, 5909795, 472643, 734787, 4930115, 468064, 664672, 730208, 3815520,
            2838624, 730688, 1779267, 2802720, 4762720, 4926560, 2835552, 797952, 2796928,
            2760995, 2769952, 5951777, 4664704, 369952, 468256, 797984])))))

/-- Ordered certificate data `cutsR0X3T18` for the quad cut6r0x3c case. -/
noncomputable def cutsR0X3T18 : List Nat := cutsR0X3T18Batch.toList
/-- Balanced list of cuts `cutsR0X3T19Batch` for the quad cut6r0x3c case. -/
noncomputable def cutsR0X3T19Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              235748, 334052, 335076, 335236, 957828, 960900, 331142, 335239, 331206, 5836236,
              2697676, 956900, 1412582, 953836, 2533703, 2533767, 6105482, 865674, 436679,
              2730439])
            (.leaf [
              636359, 6097354, 1911242, 865738, 2526668, 4001228, 6105548, 603596, 6108620,
              870860, 2697772, 2697774, 2467142, 5745028, 5748100, 2952582, 1906054, 2975110,
              2997676, 3651012, 2950598]))
          (.branch
            (.leaf [
              1904070, 1906118, 1906124, 3651020, 4013516, 2566468, 2569540, 5737860, 3516810,
              506276, 470442, 2600364, 5025196, 5090732, 3980716, 2928038, 863626, 492996,
              3806537, 2690409, 4295106])
            (.leaf [
              2591170, 4689346, 2690505, 2702793, 3481995, 3746187, 1886668, 2463046, 3741132,
              1709351, 1709383, 1681636, 2434375, 4293990, 4526439, 265611, 4525451, 638404,
              2702796, 336427, 336428])))
        (.branch
          (.branch
            (.leaf [
              598572, 600423, 366848, 3616032, 404776, 369728, 3944608, 3881253, 471525,
              471529, 4564320, 5969060, 809253, 365924, 301344, 399648, 5612898, 3581282,
              4631906, 726309, 4594153])
            (.leaf [
              5834912, 2885792, 3950752, 594304, 1853861, 2691520, 3936704, 3951040, 599493,
              6038981, 805317, 3510732, 594380, 601548, 3951053, 2296288, 1837536, 793056,
              1837541, 1844709, 796142]))
          (.branch
            (.leaf [
              596224, 371080, 2822537, 3878281, 3941797, 600488, 633260, 601544, 3510729,
              2696653, 2893261, 435682, 1643104, 1648237, 1348206, 1643118, 3745390, 435823,
              599333, 3443301, 592485])
            (.leaf [
              599653, 1648233, 3443311, 4046977, 2998500, 887332, 166448, 264752, 887344,
              267824, 890416, 893488, 920144, 265776, 888368, 2736487, 4065803, 903785,
              901415, 527721, 934249]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              918985, 1543659, 3246594, 658953, 888329, 1149451, 1674763, 1216015, 592226,
              1548647, 598375, 703943, 3642853, 3882469, 737857, 723525, 736837, 940613,
              4688459, 4721227])
            (.leaf [
              723533, 737869, 933454, 736847, 5834914, 591045, 656581, 722117, 2771141,
              2836677, 2838725, 704737, 5100769, 4687077, 263398, 592229, 605541, 934312,
              3031624, 6064290, 2941090]))
          (.branch
            (.leaf [
              264417, 532705, 6031586, 66789, 3933413, 788709, 3949127, 786596, 917668,
              5038341, 3981575, 492101, 787013, 918085, 5087777, 5867872, 919904, 937312,
              936297, 532907, 1706503])
            (.leaf [
              2590946, 2361703, 2362727, 527719, 532903, 168416, 2361831, 4458987, 267757,
              4360709, 4852229, 5409295, 2590882, 1986853, 2591074, 494946, 6162789, 6176101,
              6180197, 4819461, 900386])))
        (.branch
          (.branch
            (.leaf [
              2873506, 3005730, 2852133, 2853218, 3907943, 2859403, 2787623, 4950377, 2361735,
              4458891, 4589963, 4950411, 2872745, 766341, 4098277, 4111589, 3850535, 2787751,
              2802089, 966085, 979397])
            (.leaf [
              966087, 1654219, 1772005, 2001381, 6198757, 6216165, 2001383, 166381, 723437,
              3001856, 5147141, 970245, 3049991, 969230, 2001423, 5150223, 2853026, 3806469,
              4068613, 4083973, 3031336]))
          (.branch
            (.leaf [
              2870629, 639336, 2626984, 887362, 3063367, 674976, 3867809, 2852001, 3914914,
              675008, 675013, 740549, 773317, 969925, 4968645, 970949, 972997, 974021, 958694,
              660736, 675072])
            (.leaf [
              675078, 525601, 2852129, 770337, 3005729, 2591298, 959046, 3064391, 1653922,
              1820834, 1820866, 2869445, 1574181, 1818917, 1982757, 769378, 2637157, 2866533,
              770405, 529829, 1786277])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              1641026, 1654338, 2634309, 2637381, 1983045, 3744326, 2499143, 3836493, 4085325,
              889920, 4075749, 769410, 2630022, 3916169, 493963, 4721035, 540043, 769419,
              3916171, 4932006])
            (.leaf [
              657920, 900674, 2630214, 930375, 592464, 1716421, 3911877, 2498790, 4964646,
              2866565, 6005126, 3916166, 395840, 4589125, 4687429, 2499142, 2634310, 395328,
              897088, 908353, 569504]))
          (.branch
            (.leaf [
              739489, 772257, 4698274, 2863266, 598209, 2859201, 739521, 772289, 2863298,
              2633925, 602309, 606405, 2834629, 4964549, 569568, 5939425, 2666725, 3718373,
              756002, 887074, 3705216])
            (.leaf [
              762241, 493954, 756098, 540037, 3718533, 573829, 770437, 2868613, 5808519,
              2669959, 897600, 598593, 4891201, 5087809, 707137, 903745, 2492994, 4698690,
              897602, 602694, 606790])))
        (.branch
          (.branch
            (.leaf [
              945736, 920137, 4459083, 640163, 640259, 640261, 3344745, 2722184, 629251,
              2722312, 3344905, 2296331, 5868044, 733413, 5972198, 5972358, 4931974, 6086820,
              5137572, 2932996, 5933185])
            (.leaf [
              5947521, 526497, 526500, 788644, 821412, 919716, 1851556, 835748, 934052,
              943364, 4089093, 526689, 526692, 788836, 821604, 3948900, 2933092, 3989860,
              2623845, 6031717, 6045029]))
          (.branch
            (.leaf [
              3948901, 3989861, 919972, 934308, 2623909, 887361, 1958471, 4983371, 6045259,
              493632, 503872, 395424, 493728, 821408, 3016864, 398496, 496800, 824480,
              3019936, 503968, 831648])
            (.leaf [
              929952, 834720, 933024, 943264, 395426, 504032, 897248, 900320, 943360, 493920,
              821600, 834912, 1786209, 821664, 3017120, 824736, 3020192, 943520, 821669,
              824741, 836005]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              1992101, 1992104, 821675, 1786283, 836011, 842155, 494144, 3017280, 504384,
              930368, 900672, 933440, 3042880, 533057, 705089, 901697, 395845, 526917, 801253,
              1848901])
            (.leaf [
              798287, 942656, 431685, 792133, 431691, 464357, 795936, 3952868, 5087745,
              921136, 926256, 945712, 921169, 5120625, 2433537, 2992641, 5101070, 2433633,
              3940964, 2433648, 4055303]))
          (.branch
            (.leaf [
              4056327, 3023396, 3932420, 2800072, 2996680, 336388, 6149640, 2365985, 2988577,
              3801668, 3953220, 2904647, 2884168, 3953252, 2904679, 807538, 1843329, 1802820,
              3808836, 1809988, 794180])
            (.leaf [
              1823300, 810564, 2687565, 2694733, 795233, 797281, 1811044, 810596, 810610,
              459172, 466340, 2854466, 768610, 2904193, 807137, 1954017, 909537, 662756,
              793828, 3006721, 4423940])))
        (.branch
          (.branch
            (.leaf [
              793863, 826631, 892167, 232871, 4424104, 2589096, 4693416, 2985479, 2801160,
              2997768, 2592269, 666209, 807521, 2892929, 796929, 895233, 459012, 466180,
              801028, 894273, 900424])
            (.leaf [
              894401, 468420, 894410, 797185, 909825, 4696584, 2796040, 4991496, 895496,
              3948040, 2905608, 909832, 900618, 337505, 664608, 795680, 806944, 664704,
              795776, 807040, 703744]))
          (.branch
            (.leaf [
              802048, 808192, 501056, 302404, 1547592, 802208, 786852, 794020, 786856, 794024,
              802216, 499114, 704000, 802304, 808448, 331272, 495112, 691720, 790024, 802317,
              1945002])
            (.leaf [
              431431, 431495, 431559, 3516841, 762151, 2859369, 3881351, 3914119, 776583,
              2494857, 401801, 2859401, 766345, 3550729, 369001, 535979, 926089, 932233,
              929193, 298180, 429444]))))))

/-- Ordered certificate data `cutsR0X3T19` for the quad cut6r0x3c case. -/
noncomputable def cutsR0X3T19 : List Nat := cutsR0X3T19Batch.toList
/-- Balanced list of cuts `cutsR0X3T20Batch` for the quad cut6r0x3c case. -/
noncomputable def cutsR0X3T20Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            1870275, 836042, 2934880, 5671235, 1477059, 1477066, 5028163, 6064586, 2598340,
            1484228, 4921664, 725546, 5444170, 2857551, 6001233, 234056, 3938895, 810575,
            3839233, 2397729, 3839521, 2795041, 2790952, 4052520])
          (.leaf [
            3936840, 737706, 727520, 3346922, 1774058, 727530, 725551, 4952623, 776751,
            197856, 394464, 399584, 197952, 197959, 399936, 399943, 630376, 3713320, 737609,
            1756680, 2838026, 3922447, 534857, 633161]))
        (.branch
          (.leaf [
            639305, 503047, 3778854, 2735399, 2599207, 3778855, 628900, 727364, 891204,
            907588, 760133, 792901, 810309, 399844, 793061, 2890218, 764453, 797221, 810533,
            698920, 895528, 810538, 908842, 909866])
          (.leaf [
            808495, 793157, 2890314, 2496992, 1743407, 1808943, 3921455, 2765252, 4033028,
            5172748, 2459201, 2491972, 361601, 3812482, 896130, 721154, 1781122, 1956226,
            2993540, 726408, 2495944, 2459169, 3506722, 3801634, 1770018])))
      (.branch
        (.branch
          (.leaf [
            6095394, 4031010, 3812898, 1781282, 6106658, 6139426, 1790498, 4018722, 1954338,
            1923618, 1956386, 3009058, 6108707, 2459172, 2557476, 3802660, 5080612, 3616292,
            2764324, 2993700, 2767396, 2996772, 1954340, 164392])
          (.leaf [
            393768, 459304, 721448, 2496040, 2823720, 2568744, 2830888, 2832936, 2463276,
            1775148, 6133292, 1781292, 5090860, 1956396, 3806766, 3813934, 2464321, 399944,
            5647953, 5678467, 3712387, 2667907, 5158275, 4113795]))
        (.branch
          (.leaf [
            1713609, 2016771, 2016780, 2535971, 1618467, 2961955, 1619491, 1918499, 1607204,
            673316, 1921577, 1619500, 673922, 903298, 674082, 870690, 674084, 2796929,
            3003778, 590274, 674242, 1722820, 599497, 674249])
          (.leaf [
            1617284, 568868, 571940, 1480236, 562732, 1486380, 568876, 435491, 865571, 435593,
            637414, 787016, 4096584, 4121160, 637122, 964802, 969922, 460034, 951554, 964866,
            964870, 3999042, 2983240, 623970, 951650]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            970082, 3067238, 2130280, 3048808, 2491754, 801256, 899560, 970306, 3067462,
            5866059, 4096587, 4116043, 791848, 955688, 975144, 786792, 787816, 975208, 975209,
            810569, 974409, 975433, 1835595, 2024011])
          (.leaf [
            464066, 1926730, 868417, 496834, 2987202, 2997442, 629057, 858433, 871745, 165378,
            464390, 198154, 820746, 825866, 877121, 1921217, 1719490, 5061826, 4018370,
            4051138, 3008706, 872673, 1708258, 1904866]))
        (.branch
          (.leaf [
            1937634, 1954018, 911586, 2759910, 859366, 1940710, 6200550, 872678, 1954022,
            2019558, 911590, 977126, 2026726, 672129, 3641730, 3805570, 2986370, 2768258,
            2997634, 1719686, 2997638, 3063174, 3002758, 2019718])
          (.leaf [
            3075462, 3805575, 1937799, 5149063, 1954183, 2026887, 820816, 1707394, 1936770,
            1936834, 3280332, 3444172, 2493900, 2494924, 2500044, 4043212, 6133262, 2970689,
            2960609, 2806146, 133511, 4557191, 3803527, 3017095, 3049863])))
      (.branch
        (.branch
          (.leaf [
            4559239, 3019143, 3812743, 3026311, 4084103, 3076487, 4030914, 4358595, 4489667,
            3279303, 133580, 4491724, 3541452, 5081548, 3003906, 3019271, 5149191, 3076615,
            5935628, 6132236, 5101068, 3036684, 4118028, 5139980])
          (.leaf [
            6132238, 2502220, 364932, 3805572, 2764164, 3026308, 4084100, 3577283, 3581379,
            2557444, 2560516, 2996740, 3029508, 2459204, 5053634, 2759906, 859362, 98690,
            655746, 954823, 953804, 954828, 963020, 2464257]))
        (.branch
          (.leaf [
            2262534, 919046, 923142, 962055, 929292, 962060, 2299406, 955918, 956942, 2459216,
            4327652, 4851940, 3016932, 952548, 4853988, 4067556, 954596, 5132516, 970980,
            979172, 299396, 954756, 664964, 5088644])
          (.leaf [
            927108, 959876, 971140, 978308, 979332, 299460, 694785, 951812, 979460, 2429380,
            2763204, 2527692, 3581388, 2434500, 469382, 2828678, 735622, 2599303, 2832870,
            735724, 2597255, 1385031, 1548871, 1550919, 1548876])))))

/-- Ordered certificate data `cutsR0X3T20` for the quad cut6r0x3c case. -/
noncomputable def cutsR0X3T20 : List Nat := cutsR0X3T20Batch.toList
/-- Balanced list of cuts `cutsR0X3T21Batch` for the quad cut6r0x3c case. -/
noncomputable def cutsR0X3T21Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              2500835, 877888, 2918858, 870944, 866858, 329923, 2492611, 403651, 1216708,
              333030, 398566, 660710, 403686, 665830, 2765030, 3580228, 431524, 472490,
              2427331, 330182])
            (.leaf [
              4852166, 666054, 2763207, 1477066, 1881546, 2363940, 3805734, 3613226, 860714,
              4012353, 463393, 2465921, 1778084, 1515946, 3613229, 2931114, 1882666, 1876525,
              1882669, 3246372, 1542436]))
          (.branch
            (.leaf [
              3640612, 4013348, 2362660, 3645732, 4497701, 4596005, 303392, 860448, 861472,
              3449408, 3941952, 4007488, 2974272, 303689, 500297, 860745, 501321, 861769,
              867913, 689248, 670880])
            (.leaf [
              755874, 952482, 973986, 133283, 394432, 3278019, 594117, 626885, 757957,
              2738373, 772293, 773317, 471264, 504032, 506080, 899296, 900320, 605413, 638181,
              769253, 641253])))
        (.branch
          (.branch
            (.leaf [
              772325, 773349, 3780838, 766182, 772326, 773350, 1751296, 1947904, 690435,
              624901, 637191, 899335, 2022722, 201029, 758085, 954693, 760133, 956741, 974149,
              766279, 394592])
            (.leaf [
              492896, 504160, 66915, 1181027, 3279203, 133477, 493925, 592229, 624997, 495973,
              594277, 627045, 2702693, 5881189, 2738533, 1181030, 394598, 2688358, 2721126,
              3740006, 3772774]))
          (.branch
            (.leaf [
              2732391, 625000, 1555008, 670272, 1751616, 671296, 3849792, 709184, 756290,
              133699, 690755, 5935683, 133701, 199237, 494149, 657989, 756293, 201285, 496197,
              660037, 758341])
            (.leaf [
              760389, 769605, 774725, 758342, 506439, 768583, 769607, 461384, 690760, 1751624,
              758346, 760394, 133707, 494155, 3641931, 956578, 3671235, 2625731, 2736390,
              2622822, 2736486]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              939456, 956866, 956869, 3030592, 4085312, 531010, 2626115, 2626118, 705096,
              3685963, 1743438, 1972814, 1988174, 1753666, 957570, 531714, 133379, 630020,
              235844, 957794, 499044])
            (.leaf [
              630116, 957796, 638308, 965988, 970084, 630120, 920131, 922179, 133704, 2496704,
              1804482, 690434, 887042, 906498, 399680, 5443910, 2496838, 2857286, 3279206,
              4589926, 4786534]))
          (.branch
            (.leaf [
              4819302, 1954336, 756258, 1935906, 908834, 756262, 887336, 1935424, 1247424,
              395456, 773314, 399584, 1939680, 399590, 1954048, 1953026, 1642822, 1651014,
              772422, 602439, 395616])
            (.leaf [
              624994, 756066, 773474, 756070, 758118, 766310, 772454, 773478, 1642858, 758122,
              1651050, 766314, 772458, 1247776, 1706528, 1935904, 1710624, 1940000, 1247782,
              760358, 1940007])))
        (.branch
          (.branch
            (.leaf [
              1954344, 756267, 1317056, 3346662, 3739878, 2593031, 2986247, 3346918, 3740134,
              1645030, 2298343, 1642983, 5839335, 4052520, 2857519, 401600, 635074, 504064,
              897282, 397574, 268838])
            (.leaf [
              268847, 3613152, 3717600, 3736771, 3772678, 692483, 3740003, 2724200, 2392490,
              1648128, 1344010, 2869774, 472516, 398789, 562629, 2668674, 768130, 2963586,
              771202, 875650, 472514]))
          (.branch
            (.leaf [
              570818, 767426, 571842, 768450, 866754, 771522, 869826, 875970, 571844, 768452,
              3548613, 2663877, 3714212, 3910820, 771236, 766405, 771525, 404997, 1414373,
              4592869, 1453285])
            (.leaf [
              4592803, 3514532, 3908036, 2395429, 2362532, 4590885, 2394407, 4013508, 1348837,
              3548389, 656705, 524610, 2930114, 2328074, 835682, 836034, 868802, 832963,
              836035, 595438, 674286])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              296451, 820739, 828931, 4733058, 1587362, 1620130, 833698, 1622178, 835746,
              836770, 1587364, 1620132, 1622180, 538882, 833794, 835842, 538884, 464133,
              529669, 824581])
            (.leaf [
              538885, 833797, 835845, 300485, 824773, 828869, 831941, 824776, 3541450, 832005,
              832014, 4732002, 1348771, 529571, 1451171, 533667, 536739, 1451459, 435651,
              1487299, 537922]))
          (.branch
            (.leaf [
              438730, 603721, 894561, 945778, 951657, 492971, 833097, 838217, 198157, 230925,
              656909, 236045, 662029, 663053, 930381, 537169, 930413, 693872, 701041, 930418,
              302368])
            (.leaf [
              3985703, 971047, 976167, 976327, 2024905, 939488, 165376, 230912, 689664,
              235008, 693760, 695808, 3985927, 2760201, 1875465, 2937353, 694799, 705056,
              300640, 693856, 923232])))
        (.branch
          (.branch
            (.leaf [
              697952, 927328, 939616, 939631, 3448100, 3054884, 3056932, 2922791, 4728201,
              2922951, 4037063, 4056519, 3971529, 2528716, 236041, 431628, 202254, 431630,
              432654, 2398825, 4494956])
            (.leaf [
              2528876, 4630124, 2299502, 6133358, 1481326, 2988654, 6141550, 202352, 431728,
              432752, 231716, 2923815, 300419, 431491, 435587, 840071, 2394505, 5769609,
              821641, 828809, 835977]))
          (.branch
            (.leaf [
              2430403, 824780, 832972, 938476, 663047, 661004, 836140, 934444, 943660,
              2430563, 3986023, 2926185, 661100, 824940, 665196, 829036, 669292, 833132,
              840300, 5903984, 2632132])
            (.leaf [
              535076, 328238, 524846, 819758, 5777966, 5030446, 2930119, 1983023, 297252,
              2924039, 337508, 2930279, 824944, 2632131, 661102, 666222, 669294, 840302,
              893120, 899264, 903360]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              895238, 721280, 2599302, 2669958, 2735494, 688320, 696512, 702656, 706752,
              3912225, 2425258, 3748448, 1802861, 491552, 426246, 605728, 504353, 769569,
              3912232, 2963488, 3582308])
            (.leaf [
              2963872, 328107, 870592, 1900737, 491776, 6095104, 6107392, 867584, 6095105,
              6107393, 852230, 867712, 502152, 862600, 867720, 504352, 1552936, 769153,
              590080, 602368, 605440]))
          (.branch
            (.leaf [
              491777, 504065, 769281, 867585, 1924353, 337156, 500996, 763140, 861444, 502020,
              764164, 862468, 769284, 867588, 875780, 3915137, 4021633, 502148, 764292,
              769412, 867716])
            (.leaf [
              875908, 764296, 769416, 875912, 3607969, 295336, 328104, 5046696, 337320,
              861608, 862632, 598176, 602272, 1515681, 1519777, 1515941, 3912289, 602725,
              2898337, 6053281, 2565540])))
        (.branch
          (.branch
            (.leaf [
              3483140, 3909124, 2425354, 3483149, 3909133, 3408032, 295072, 4587680, 295328,
              6037921, 5071265, 2359717, 2392485, 3449344, 500224, 501248, 500225, 6005249,
              769537, 303621, 3449357])
            (.leaf [
              4530701, 3612801, 1810561, 2400420, 2433444, 2564516, 1909185, 434628, 5644801,
              4960769, 2400772, 2433540, 402949, 4956685, 467430, 604646, 3884416, 706080,
              1376451, 5876099, 1616263]))
          (.branch
            (.leaf [
              1688967, 567847, 665795, 1852800, 502147, 2768451, 1712710, 2899532, 303296,
              566464, 2963648, 458945, 557249, 467137, 565441, 571585, 866497, 869569,
              4020608, 869761, 2974080])
            (.leaf [
              2565536, 269729, 466337, 859553, 1857920, 1385030, 3942988, 2564548, 467405,
              565709, 571853, 866765, 869837, 663968, 872864, 869804, 3953216, 1921600,
              6105676, 6110796, 3410049]))))))

/-- Ordered certificate data `cutsR0X3T21` for the quad cut6r0x3c case. -/
noncomputable def cutsR0X3T21 : List Nat := cutsR0X3T21Batch.toList
/-- Balanced list of cuts `cutsR0X3T22Batch` for the quad cut6r0x3c case. -/
noncomputable def cutsR0X3T22Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            567622, 573994, 569902, 5911086, 5917230, 3577255, 1477062, 559558, 570822,
            1717702, 673222, 1477066, 3786849, 2699715, 2699811, 1783111])
          (.leaf [
            436454, 436551, 754189, 402949, 2394407, 395559, 402727, 1550594, 2009346,
            2014466, 966082, 4110790, 2593224, 4100552, 966088, 796136]))
        (.branch
          (.leaf [
            2497002, 2428418, 5737986, 1550850, 5028358, 866822, 878086, 2427400, 1542664,
            2599432, 2491914, 4064778, 3027466, 1554958, 4078094, 4079118])
          (.leaf [
            2632226, 2009634, 5161506, 3483176, 2991656, 3057192, 4106792, 3075624, 4099330,
            527682, 494920, 855368, 867656, 493002, 933322, 1147400])))
      (.branch
        (.branch
          (.leaf [
            1475080, 1540616, 590344, 786952, 3575304, 4689416, 4787720, 2887176, 3651080,
            605704, 802312, 2902536, 99850, 2590218, 495114, 921098])
          (.leaf [
            4079114, 3409422, 4687374, 4064782, 3645966, 4071950, 4088335, 2628138, 4110598,
            2363848, 5706184, 467400, 4993512, 3040774, 2765320, 2601482]))
        (.branch
          (.leaf [
            5055750, 2991366, 4105478, 4057350, 977158, 3075334, 3974662, 3581448, 2991654,
            3075622, 3941928, 4055592, 3072552, 3938863, 3941936, 502152])
          (.leaf [
            3604801, 3914049, 2392490, 2556330, 2818474, 2565546, 4924842, 2860458, 2865578,
            2458145, 3605025, 4948513, 2862625, 3914273, 2556458, 2865706, 3605037]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            4948525, 3914285, 3637793, 2600481, 3652129, 3915297, 2862689, 3899649, 459105,
            491873, 506209, 491880, 459179, 2818475, 735659, 2428417])
          (.leaf [
            2526721, 1485313, 3582472, 757249, 769537, 3616353, 3914337, 468589, 763501,
            3914349, 3909232, 295336, 786856, 3941800, 501256, 3944872]))
        (.branch
          (.leaf [
            766378, 3548680, 2699784, 766474, 330115, 467464, 1717840, 262401, 295169, 303361,
            336129, 434433, 337153, 435457, 1147169, 1474849])
          (.leaf [
            1540385, 2526497, 3640609, 3650849, 1474856, 1550721, 1911169, 5062017, 265729,
            434689, 500225, 3651073, 2526729, 2592265, 2602505, 295457])))
      (.branch
        (.branch
          (.leaf [
            295464, 3645729, 3947913, 3940777, 801196, 1915308, 303400, 1483048, 794920,
            435496, 795944, 800040, 797064, 795144, 1483273, 1843721])
          (.leaf [
            800265, 1849868, 435784, 435785, 2598473, 927305, 505417, 931401, 1982025, 867916,
            2964044, 1923661, 2958929, 4497829, 2952769, 2395717]))
        (.branch
          (.leaf [
            3941960, 2893389, 5071437, 3745192, 2902440, 3745352, 2902600, 2696781, 2902605,
            1919565, 2564389, 2597193, 1510981, 1517125, 2603529, 665128])
          (.leaf [
            501289, 3614280, 3614281, 2603593, 1772109, 3246672, 3607120, 2591312, 2603600,
            501329, 664872, 2767144, 807208, 501065, 4656648, 494090, 2598474])))))

/-- Ordered certificate data `cutsR0X3T22` for the quad cut6r0x3c case. -/
noncomputable def cutsR0X3T22 : List Nat := cutsR0X3T22Batch.toList
/-- Balanced list of cuts `cutsR0X3T23Batch` for the quad cut6r0x3c case. -/
noncomputable def cutsR0X3T23Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            4868647, 2527460, 1708583, 500928, 894176, 1484004, 4854310, 463399, 592035,
            657571, 3967139, 4098211, 673955, 739491, 837795, 936099, 968867, 741539, 839843,
            938147, 970915, 6084771, 972963, 5137571, 5170339, 6221987])
          (.leaf [
            673987, 837827, 839875, 3474629, 591045, 656581, 2599109, 600261, 665797, 2926789,
            3751109, 670917, 673989, 2934981, 839877, 604387, 1980643, 936163, 2702566,
            6012134, 2738406, 772326, 6016230, 1882371, 932099, 964867]))
        (.branch
          (.leaf [
            6219011, 6222083, 4424965, 5014789, 5113093, 5145861, 5020933, 4070661, 3054853,
            4818182, 5014790, 637191, 932103, 4925733, 3875235, 3874213, 3212773, 3376613,
            2329061, 755174, 3376616, 2366957, 2894021, 3947717, 3989701, 3410371])
          (.leaf [
            461251, 3836355, 467395, 702915, 3212741, 1672646, 624072, 2164206, 2360814,
            2361838, 3769838, 4039215, 199077, 6182339, 2393541, 4064709, 3024325, 2393573,
            3966437, 2394597, 2918885, 2926053, 3442158, 5546478, 3967136, 4098208])))
      (.branch
        (.branch
          (.leaf [
            2427072, 657600, 952512, 665792, 1878208, 960704, 839872, 970944, 976064, 493765,
            821445, 952517, 965829, 976069, 965861, 979173, 965862, 968934, 969958, 3605760,
            3802368, 6194432, 669952, 3979520, 4045056, 4110592])
          (.leaf [
            1888512, 905472, 971008, 6219008, 6221056, 675078, 969990, 839942, 971014, 976134,
            969991, 979207, 731424, 2992416, 907680, 4053417, 3212768, 723429, 2492608,
            403648, 831680, 602342, 2735301, 3605824, 1705280, 6128960]))
        (.branch
          (.leaf [
            670016, 3881280, 4045120, 741696, 1954112, 6150464, 4818245, 4916549, 2837829,
            4792647, 1705288, 4925769, 1943881, 1956169, 3883433, 1950121, 4053418, 2360810,
            4916714, 2852330, 2826730, 4956650, 2873834, 3779078, 535049, 2566666])
          (.leaf [
            3779082, 764426, 768522, 773642, 930022, 1943872, 336199, 600391, 1777125,
            1973733, 1989093, 941542, 1974759, 492704, 504000, 936133, 427488, 505408, 736837,
            434767, 696911, 702031, 3606848, 3868992, 4032832, 3475782]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            3770694, 2361834, 2820586, 2853354, 2468362, 2567690, 2731530, 2669797, 2704613,
            5129445, 833731, 932035, 5137603, 4073669, 4088005, 940291, 940293, 934150,
            937222, 796965, 809253, 796966, 3004712, 723363, 723365, 737704])
          (.leaf [
            4050376, 3836387, 5939694, 657504, 821344, 919648, 952416, 839776, 938080, 970848,
            943200, 975968, 979040, 656544, 3015840, 493728, 657568, 3016864, 670880, 834720,
            933024, 965792, 839840, 938144, 970912, 3040416]))
        (.branch
          (.leaf [
            979104, 834752, 3042560, 979200, 934147, 966915, 531880, 470178, 2499747, 435363,
            2958499, 438435, 2961571, 865443, 470466, 568770, 732610, 571842, 735682, 738754,
            398787, 431555, 857539, 438723, 864707, 865731])
          (.leaf [
            404933, 437701, 470469, 765381, 863685, 438725, 471493, 766405, 864709, 472517,
            767429, 865733, 768453, 866757, 875973, 2397763, 970850, 673090, 360706, 366120,
            569936, 367185, 437794, 574000, 202321, 398929])))
      (.branch
        (.branch
          (.leaf [
            562769, 399953, 563793, 569937, 972898, 398915, 403011, 403013, 566853, 569925,
            398926, 1508846, 2854409, 3018249, 3038729, 1953295, 3038825, 3006064, 3038832,
            3042928, 923081, 464366, 460290, 3989001, 932366, 899599])
          (.leaf [
            2983472, 759401, 923241, 923246, 890479, 2992753, 2561474, 1214050, 493154,
            497250, 492866, 886082, 900418, 2735530, 886274, 888322, 2919945, 886282, 1967626,
            904714, 1986058, 945674, 806413, 886306, 901666, 886314]))
        (.branch
          (.leaf [
            886370, 890466, 886378, 919146, 945770, 300654, 1934960, 1967728, 1934961, 230826,
            492970, 624042, 499114, 630186, 230922, 630282, 230925, 624141, 630285, 98594,
            524578, 3673378, 819529, 836137, 3681828, 819522])
          (.leaf [
            398862, 367137, 836130, 534592, 98626, 3375426, 232770, 529792, 1147266, 1573250,
            3673474, 2624905, 98698, 393610, 396682, 2498058, 536096, 98850, 524834, 3673634,
            2625065, 98858, 98860, 524844, 2625068, 534658, 534659])))))

/-- Ordered certificate data `cutsR0X3T23` for the quad cut6r0x3c case. -/
noncomputable def cutsR0X3T23 : List Nat := cutsR0X3T23Batch.toList

theorem ok_r0_x3_t16 :
    validCell 20 30 moves L0 L1 3 16 cutsR0X3T16 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 3 16
    cutsR0X3T16Batch (by decide +kernel)
theorem ok_r0_x3_t17 :
    validCell 20 30 moves L0 L1 3 17 cutsR0X3T17 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 3 17
    cutsR0X3T17Batch (by decide +kernel)
theorem ok_r0_x3_t18 :
    validCell 20 30 moves L0 L1 3 18 cutsR0X3T18 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 3 18
    cutsR0X3T18Batch (by decide +kernel)
theorem ok_r0_x3_t19 :
    validCell 20 30 moves L0 L1 3 19 cutsR0X3T19 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 3 19
    cutsR0X3T19Batch (by decide +kernel)
theorem ok_r0_x3_t20 :
    validCell 20 30 moves L0 L1 3 20 cutsR0X3T20 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 3 20
    cutsR0X3T20Batch (by decide +kernel)
theorem ok_r0_x3_t21 :
    validCell 20 30 moves L0 L1 3 21 cutsR0X3T21 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 3 21
    cutsR0X3T21Batch (by decide +kernel)
theorem ok_r0_x3_t22 :
    validCell 20 30 moves L0 L1 3 22 cutsR0X3T22 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 3 22
    cutsR0X3T22Batch (by decide +kernel)
theorem ok_r0_x3_t23 :
    validCell 20 30 moves L0 L1 3 23 cutsR0X3T23 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 3 23
    cutsR0X3T23Batch (by decide +kernel)

end Sun273568.Quad.Prune6
