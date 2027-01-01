/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6

/-! # Quad Cut6r0x4a -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite



/-- Balanced list of cuts `cutsR0X4T0Batch` for the quad cut6r0x4a case. -/
noncomputable def cutsR0X4T0Batch_part_0000 : CutBatch := (.leaf [
                3049760, 6115624, 2934152, 2966920, 6115720, 2975112, 2968168, 568712, 667016,
                863624, 896064, 977984, 911616, 3074336, 2999656, 3002728, 2960768, 911968,
                903784])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0001 : CutBatch := (.leaf [
                905832, 911976, 568578, 6106696, 4018760, 4018764, 2970226, 3943586, 365893,
                1617282, 1852802, 869762, 2895237, 877154, 367938, 793922, 808298, 793986,
                368194, 3055170])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0002 : CutBatch := (.branch cutsR0X4T0Batch_part_0000
    cutsR0X4T0Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0003 : CutBatch := (.leaf [
                368202, 695882, 794210, 2793066, 808554, 808555, 695922, 798021, 368010,
                3009122, 4124258, 3808875, 4124267, 3808876, 5811522, 1617290, 1688970,
                1754698, 1617484, 2993474])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0004 : CutBatch := (.leaf [
                1886824, 1888872, 2993314, 3808872, 2928010, 910954, 3943682, 2904456,
                2974088, 4003402, 6106698, 2904680, 2974312, 2769516, 2900588, 1912396,
                4728355, 3685667, 1580585, 6133315])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0005 : CutBatch := (.branch cutsR0X4T0Batch_part_0003
    cutsR0X4T0Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0006 : CutBatch := (.branch cutsR0X4T0Batch_part_0002
    cutsR0X4T0Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0007 : CutBatch := (.leaf [
                2330818, 302277, 498885, 500933, 730467, 501093, 501094, 1580422, 2331170,
                302629, 1351206, 2631206, 2331202, 3379782, 3379793, 2294121, 901670, 2628137,
                2294345])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0008 : CutBatch := (.leaf [
                4428005, 3280165, 133703, 3312199, 4726051, 2825571, 573634, 572806, 528930,
                561698, 573986, 573990, 561730, 559692, 3476875, 4423941, 872908, 2596457,
                2995819, 2465093])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0009 : CutBatch := (.branch cutsR0X4T0Batch_part_0007
    cutsR0X4T0Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0010 : CutBatch := (.leaf [
                793928, 1842568, 233064, 462440, 466536, 1786083, 6144387, 2767303, 2767367,
                6143587, 5742186, 2989676, 3915363, 2635047, 2831655, 433479, 433481, 2635143,
                433546, 529827])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0011 : CutBatch := (.leaf [
                2528679, 529831, 2758055, 2635175, 4866471, 3378697, 433674, 1515018, 472586,
                2694668, 3804685, 4020579, 4013475, 5106083, 3768549, 1284417, 1546563,
                1284423, 4820389, 4822439])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0012 : CutBatch := (.branch cutsR0X4T0Batch_part_0010
    cutsR0X4T0Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0013 : CutBatch := (.branch cutsR0X4T0Batch_part_0009
    cutsR0X4T0Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0014 : CutBatch := (.branch cutsR0X4T0Batch_part_0006
    cutsR0X4T0Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0015 : CutBatch := (.leaf [
                2890177, 1284554, 2890241, 1513994, 6035982, 2898446, 6050318, 1710407,
                4920743, 1710602, 630119, 740711, 636295, 630087, 793962, 793995, 3882275,
                2592361, 1279333])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0016 : CutBatch := (.leaf [
                1279335, 1705319, 1770855, 5905767, 1790311, 1279338, 799107, 400773, 230853,
                3376583, 624071, 630215, 675271, 2596297, 230858, 230859, 656843, 1711563,
                630220, 400545])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0017 : CutBatch := (.branch cutsR0X4T0Batch_part_0015
    cutsR0X4T0Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0018 : CutBatch := (.leaf [
                630055, 740647, 400769, 3682691, 630153, 2736521, 3812978, 2663978, 2666029,
                2633293, 2666061, 5816909, 3845738, 2466385, 4113730, 3065418, 700018, 528578,
                3052066, 967202])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0019 : CutBatch := (.leaf [
                3057194, 3052098, 957505, 695617, 957761, 972097, 2399554, 3054914, 369986,
                3056962, 697673, 697705, 2794858, 695681, 704905, 707977, 695690, 957985,
                302626, 368162])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0020 : CutBatch := (.branch cutsR0X4T0Batch_part_0018
    cutsR0X4T0Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0021 : CutBatch := (.branch cutsR0X4T0Batch_part_0017
    cutsR0X4T0Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0022 : CutBatch := (.leaf [
                957986, 370210, 3057186, 962082, 534057, 302634, 368170, 957994, 370218,
                962090, 958017, 235074, 366146, 955970, 4103754, 368209, 958033, 962129,
                568746])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0023 : CutBatch := (.leaf [
                3065386, 2662986, 5804621, 1348209, 2598410, 3718570, 1744001, 4903393,
                1988068, 5904870, 1718817, 5945889, 1757729, 1888806, 2931246, 6082094,
                1757743, 2931142, 3843556, 697892])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0024 : CutBatch := (.branch cutsR0X4T0Batch_part_0022
    cutsR0X4T0Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0025 : CutBatch := (.leaf [
                834086, 697903, 806448, 844336, 2398831, 3645636, 1883332, 6066628, 2932164,
                4690378, 3414502, 1883652, 3980806, 3980814, 701569, 505153, 832964, 898506,
                833124, 2930286])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0026 : CutBatch := (.leaf [
                1756420, 1887492, 1889540, 2724292, 1887684, 2562502, 2603462, 2603526,
                3652110, 3783182, 266564, 500036, 500038, 3776996, 2805220, 3774958, 839172,
                2931206, 2931214, 2737679])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0027 : CutBatch := (.branch cutsR0X4T0Batch_part_0025
    cutsR0X4T0Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0028 : CutBatch := (.branch cutsR0X4T0Batch_part_0024
    cutsR0X4T0Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0029 : CutBatch := (.branch cutsR0X4T0Batch_part_0021
    cutsR0X4T0Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0030 : CutBatch := (.branch cutsR0X4T0Batch_part_0014
    cutsR0X4T0Batch_part_0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0031 : CutBatch := (.leaf [
                2669168, 3449316, 234084, 3445348, 302692, 2560622, 2664047, 2975208, 4023788,
                2665856, 2928108, 4009452, 2737408, 2737504, 905578, 656842, 3768581, 5872901,
                2766347])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0032 : CutBatch := (.leaf [
                2818144, 5046368, 2971744, 3768576, 2818304, 3899648, 2837760, 2873600,
                3866883, 4011360, 2972064, 4020643, 2838952, 2758059, 2954667, 2970027,
                2557376, 2758091, 5739981, 3806669])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0033 : CutBatch := (.branch cutsR0X4T0Batch_part_0031
    cutsR0X4T0Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0034 : CutBatch := (.leaf [
                503245, 4865485, 4011456, 2459082, 2954699, 2962891, 2459114, 5604846,
                2534894, 503278, 2602478, 890475, 4050539, 3642990, 2602606, 1723819, 3886507,
                5066155, 2838955, 2972075])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0035 : CutBatch := (.leaf [
                5969952, 2293856, 4948064, 1775712, 2857056, 1906784, 2873440, 1513792,
                3873184, 3873185, 3873187, 2988451, 3001772, 2726272, 1939843, 2726304,
                2837920, 2984355, 3606954, 1939884])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0036 : CutBatch := (.branch cutsR0X4T0Batch_part_0034
    cutsR0X4T0Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0037 : CutBatch := (.branch cutsR0X4T0Batch_part_0033
    cutsR0X4T0Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0038 : CutBatch := (.leaf [
                5701792, 4831392, 3880288, 3803498, 1715722, 428651, 2726048, 5439651, 229669,
                4659525, 2333061, 2726277, 1771937, 4659621, 4790693, 2726309, 3750309,
                2460074, 3616170])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0039 : CutBatch := (.leaf [
                2819104, 694592, 702789, 1744453, 3848773, 2800202, 4019360, 2721056, 1738016,
                1756448, 1081639, 2298275, 463269, 2298307, 5935557, 1738185, 2298339,
                1738217, 3510765, 3278318])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0040 : CutBatch := (.branch cutsR0X4T0Batch_part_0038
    cutsR0X4T0Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0041 : CutBatch := (.leaf [
                4395502, 4887022, 3838533, 689737, 689742, 692814, 2229839, 5932623, 692815,
                1756777, 628800, 694336, 707648, 727105, 2725984, 196706, 4816994, 628834,
                689280, 1743008])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0042 : CutBatch := (.leaf [
                858272, 196770, 688290, 694434, 458915, 465059, 706724, 622882, 459043,
                622883, 917795, 637219, 932131, 937251, 459045, 366914, 694594, 699714,
                694597, 694656])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0043 : CutBatch := (.branch cutsR0X4T0Batch_part_0041
    cutsR0X4T0Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0044 : CutBatch := (.branch cutsR0X4T0Batch_part_0040
    cutsR0X4T0Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0045 : CutBatch := (.branch cutsR0X4T0Batch_part_0037
    cutsR0X4T0Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0046 : CutBatch := (.leaf [
                707968, 629122, 694658, 3021187, 694661, 937353, 5937546, 634274, 732578,
                740770, 637347, 637353, 694722, 689604, 694725, 694730, 694732, 367074, 694754])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0047 : CutBatch := (.leaf [
                699874, 3021283, 2786788, 236005, 1743333, 695781, 919017, 5937642, 699882,
                6175299, 2786884, 2557513, 919113, 932425, 4085324, 5938767, 4085327, 630016,
                761088, 1214891])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0048 : CutBatch := (.branch cutsR0X4T0Batch_part_0046
    cutsR0X4T0Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0049 : CutBatch := (.leaf [
                854443, 1906125, 1916365, 433632, 761344, 761352, 3642989, 622656, 753728,
                458848, 3768578, 3899650, 2524640, 624096, 1684960, 1682914, 1678824, 368143,
                925199, 929295])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0050 : CutBatch := (.leaf [
                1901600, 636000, 720993, 917601, 940129, 754816, 1115265, 66881, 66884, 65889,
                426339, 459107, 472419, 166244, 1509738, 595364, 2524608, 1902016, 853441,
                165316])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0051 : CutBatch := (.branch cutsR0X4T0Batch_part_0049
    cutsR0X4T0Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0052 : CutBatch := (.branch cutsR0X4T0Batch_part_0048
    cutsR0X4T0Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0053 : CutBatch := (.leaf [
                33249, 917985, 919009, 426467, 1966563, 931299, 426475, 427584, 624192,
                755264, 636480, 767552, 773696, 33345, 721473, 918081, 2819649, 919105, 940609])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0054 : CutBatch := (.leaf [
                623170, 754242, 773698, 426563, 623171, 3015235, 472643, 636483, 734787,
                931395, 637507, 2832963, 740931, 937539, 3037763, 755268, 1777224, 761416,
                776776, 460362])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0055 : CutBatch := (.branch cutsR0X4T0Batch_part_0053
    cutsR0X4T0Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0056 : CutBatch := (.leaf [
                426571, 459339, 472651, 427598, 1081935, 1278543, 426575, 1966671, 427599,
                433743, 931407, 636515, 636530, 196705, 230624, 65761, 592199, 4888964,
                230880, 236000])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0057 : CutBatch := (.leaf [
                230887, 695855, 230976, 859712, 852546, 33351, 229959, 1986147, 707178,
                4085356, 4085359, 463011, 604485, 695776, 695840, 463395, 463397, 692773,
                703013, 234031])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0058 : CutBatch := (.branch cutsR0X4T0Batch_part_0056
    cutsR0X4T0Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0059 : CutBatch := (.branch cutsR0X4T0Batch_part_0055
    cutsR0X4T0Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0060 : CutBatch := (.branch cutsR0X4T0Batch_part_0052
    cutsR0X4T0Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0061 : CutBatch := (.branch cutsR0X4T0Batch_part_0045
    cutsR0X4T0Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0062 : CutBatch := (.branch cutsR0X4T0Batch_part_0030
    cutsR0X4T0Batch_part_0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0063 : CutBatch := (.leaf [
                692783, 463427, 866885, 234063, 922191, 463441, 466513, 3852901, 2657834,
                4729189, 200037, 563749, 572965, 2660907, 4037201, 2665728, 365888, 4004458,
                3676778])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0064 : CutBatch := (.leaf [
                1917546, 2907756, 3676774, 2857574, 5773638, 3313856, 360706, 5410118,
                5410150, 5410154, 4066915, 527974, 757350, 3509866, 2264387, 366920, 2264419,
                363882, 365930, 2790819])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0065 : CutBatch := (.branch cutsR0X4T0Batch_part_0063
    cutsR0X4T0Batch_part_0064)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0066 : CutBatch := (.leaf [
                2464168, 4560299, 2464360, 200298, 527978, 364139, 2633325, 1720946, 1316426,
                4560461, 529997, 1314116, 1576292, 3676781, 2791848, 2796968, 3513771, 368235,
                3381869, 2465389])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0067 : CutBatch := (.leaf [
                3677805, 1214726, 1149286, 1737090, 65926, 1147270, 1212806, 100742, 166278,
                1215878, 166280, 100747, 831083, 688258, 688516, 2802088, 707075, 535976,
                2738697, 3643811])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0068 : CutBatch := (.branch cutsR0X4T0Batch_part_0066
    cutsR0X4T0Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0069 : CutBatch := (.branch cutsR0X4T0Batch_part_0065
    cutsR0X4T0Batch_part_0068)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0070 : CutBatch := (.leaf [
                3873191, 3639907, 3276963, 2889953, 2906337, 1842465, 1842471, 3639619,
                3377479, 3808583, 2890183, 2904519, 4428233, 1839561, 1842633, 2760138,
                3939841, 1836551, 2890247])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0071 : CutBatch := (.leaf [
                3939847, 2904583, 1842697, 1848841, 1711626, 3939854, 1249377, 1282209,
                2130144, 721120, 753888, 2819296, 754912, 776416, 1282337, 2230595, 1249665,
                1282433, 2298243, 3379589])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0072 : CutBatch := (.branch cutsR0X4T0Batch_part_0070
    cutsR0X4T0Batch_part_0071)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0073 : CutBatch := (.leaf [
                3379593, 1249697, 1773985, 2230691, 657831, 3869095, 1249729, 3609034,
                4854218, 3609037, 2527625, 2331084, 2298371, 2527753, 2331148, 3510797,
                6033934, 2752741, 2759909, 5971233])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0074 : CutBatch := (.leaf [
                2528647, 2757029, 1783207, 4932007, 1183145, 724393, 2527657, 3871145,
                3880361, 737705, 2757061, 2760133, 5773767, 5774791, 4866503, 4723145,
                5774793, 2757125, 2760197, 2635271])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0075 : CutBatch := (.branch cutsR0X4T0Batch_part_0073
    cutsR0X4T0Batch_part_0074)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0076 : CutBatch := (.branch cutsR0X4T0Batch_part_0072
    cutsR0X4T0Batch_part_0075)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0077 : CutBatch := (.branch cutsR0X4T0Batch_part_0069
    cutsR0X4T0Batch_part_0076)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0078 : CutBatch := (.leaf [
                1183241, 1183245, 5771790, 5773838, 5774862, 4866574, 3381345, 5476643,
                3380519, 1578377, 3277251, 3342787, 3375555, 3670467, 3899843, 3903939,
                2333123, 3905987, 3907011])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0079 : CutBatch := (.leaf [
                3916227, 3375559, 3670471, 3801543, 1215049, 1217097, 2263267, 1447139,
                3911907, 5980449, 1447299, 1447303, 5643655, 3682695, 1645961, 4788681,
                4800969, 2694604, 1182211, 166403])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0080 : CutBatch := (.branch cutsR0X4T0Batch_part_0078
    cutsR0X4T0Batch_part_0079)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0081 : CutBatch := (.leaf [
                1247747, 1575427, 168451, 202243, 529923, 3212807, 165383, 166407, 3344903,
                3377671, 4721159, 3803655, 4396551, 4429319, 4724231, 2758151, 235020,
                3577356, 4724236, 4789772])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0082 : CutBatch := (.leaf [
                4801038, 2771470, 1783401, 1783405, 2332899, 1611145, 1643913, 2670985,
                3753353, 5773735, 197063, 131587, 229891, 2333187, 3707397, 5807621, 164359,
                3375623, 655879, 1217033])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0083 : CutBatch := (.branch cutsR0X4T0Batch_part_0081
    cutsR0X4T0Batch_part_0082)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0084 : CutBatch := (.branch cutsR0X4T0Batch_part_0080
    cutsR0X4T0Batch_part_0083)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0085 : CutBatch := (.leaf [
                3707401, 2332169, 2659849, 5807625, 2671113, 4802057, 4757004, 2671116,
                2704908, 131598, 197134, 229902, 524814, 590350, 655886, 3311184, 2265680,
                524899, 3900003])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0086 : CutBatch := (.leaf [
                770659, 4719207, 524910, 754286, 770670, 3572336, 3838245, 1642917, 2789961,
                393312, 2496608, 2293984, 2496896, 3545475, 1284487, 5937664, 3838469,
                5938693, 2789897, 1750537])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0087 : CutBatch := (.branch cutsR0X4T0Batch_part_0085
    cutsR0X4T0Batch_part_0086)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0088 : CutBatch := (.leaf [
                1481228, 2491968, 700992, 5059136, 874048, 3543619, 3543628, 1741392, 1750633,
                1482352, 4890224, 4017312, 2984259, 4034883, 6130090, 2986410, 2996650,
                4035011, 2988483, 2986442])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0089 : CutBatch := (.leaf [
                4035021, 4037069, 6132195, 2988515, 2986474, 4395500, 6132205, 6134253,
                4042221, 2983406, 2986478, 2988526, 906734, 235552, 2491616, 400608, 661920,
                675232, 235968, 695744])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0090 : CutBatch := (.branch cutsR0X4T0Batch_part_0088
    cutsR0X4T0Batch_part_0089)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0091 : CutBatch := (.branch cutsR0X4T0Batch_part_0087
    cutsR0X4T0Batch_part_0090)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0092 : CutBatch := (.branch cutsR0X4T0Batch_part_0084
    cutsR0X4T0Batch_part_0091)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0093 : CutBatch := (.branch cutsR0X4T0Batch_part_0077
    cutsR0X4T0Batch_part_0092)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0094 : CutBatch := (.leaf [
                2491872, 656864, 2496992, 661984, 668128, 3846624, 709088, 3543523, 5637607,
                3543532, 2497004, 659949, 661997, 667117, 905709, 2495055, 630368, 597607,
                1741091])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0095 : CutBatch := (.leaf [
                1753379, 168325, 2691532, 3834371, 3838467, 2802179, 168453, 235013, 33287,
                1753609, 3314188, 2691596, 3650115, 3685955, 5771849, 2634316, 1544781,
                5771854, 525904, 853584])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0096 : CutBatch := (.branch cutsR0X4T0Batch_part_0094
    cutsR0X4T0Batch_part_0095)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0097 : CutBatch := (.leaf [
                2802275, 1753705, 661729, 2769121, 688355, 694499, 400611, 695523, 700643,
                704739, 2759073, 1954215, 662017, 663041, 672257, 695811, 688647, 689671,
                886279, 694791])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0098 : CutBatch := (.leaf [
                695815, 705031, 709127, 905735, 906759, 530000, 852592, 865904, 868976,
                526433, 198881, 526561, 3676545, 3676547, 3545479, 3676551, 887207, 692675,
                694723, 704963])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0099 : CutBatch := (.branch cutsR0X4T0Batch_part_0097
    cutsR0X4T0Batch_part_0098)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0100 : CutBatch := (.branch cutsR0X4T0Batch_part_0096
    cutsR0X4T0Batch_part_0099)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0101 : CutBatch := (.leaf [
                891335, 892359, 901575, 2628044, 530913, 528867, 692707, 530915, 694755,
                537059, 700899, 704995, 198119, 525799, 399847, 530919, 537063, 528876, 530924])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0102 : CutBatch := (.leaf [
                537068, 528878, 594414, 530926, 596462, 606702, 705006, 707054, 2628108,
                692750, 889358, 694798, 891406, 695822, 892430, 705038, 901646, 707086,
                903694, 906766])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0103 : CutBatch := (.branch cutsR0X4T0Batch_part_0101
    cutsR0X4T0Batch_part_0102)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0104 : CutBatch := (.leaf [
                201231, 528911, 594447, 659983, 692751, 530959, 596495, 662031, 694799,
                606735, 672271, 705039, 674319, 707087, 709135, 525903, 528975, 537167,
                606830, 606831])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0105 : CutBatch := (.leaf [
                606832, 530625, 198851, 395459, 493763, 690371, 399555, 497859, 694467,
                504003, 700611, 703683, 66790, 197862, 394470, 525542, 885990, 198886, 395494,
                526566])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0106 : CutBatch := (.branch cutsR0X4T0Batch_part_0104
    cutsR0X4T0Batch_part_0105)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0107 : CutBatch := (.branch cutsR0X4T0Batch_part_0103
    cutsR0X4T0Batch_part_0106)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0108 : CutBatch := (.branch cutsR0X4T0Batch_part_0100
    cutsR0X4T0Batch_part_0107)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0109 : CutBatch := (.leaf [
                887014, 399590, 530662, 891110, 536806, 897254, 901350, 602499, 438662,
                536966, 4732294, 432550, 891302, 956838, 898470, 964006, 978342, 661985,
                672225])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0110 : CutBatch := (.leaf [
                498147, 596451, 504291, 602595, 605667, 703971, 707043, 198118, 394726,
                493030, 525798, 689638, 399846, 498150, 530918, 694758, 504294, 537062,
                700902, 540134])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0111 : CutBatch := (.branch cutsR0X4T0Batch_part_0109
    cutsR0X4T0Batch_part_0110)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0112 : CutBatch := (.leaf [
                703974, 704998, 569836, 602604, 573932, 606700, 607724, 393731, 590339,
                399875, 596483, 602627, 700931, 165382, 198150, 394758, 427526, 525830,
                689670, 886278])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0113 : CutBatch := (.leaf [
                951814, 202246, 398854, 431622, 529926, 693766, 890374, 955910, 399878,
                432646, 530950, 694790, 891398, 956934, 438790, 537094, 700934, 897542,
                963078, 538118])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0114 : CutBatch := (.branch cutsR0X4T0Batch_part_0112
    cutsR0X4T0Batch_part_0113)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0115 : CutBatch := (.branch cutsR0X4T0Batch_part_0111
    cutsR0X4T0Batch_part_0114)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0116 : CutBatch := (.leaf [
                701958, 898566, 964102, 705030, 901638, 967174, 906758, 972294, 978438,
                360967, 393735, 361991, 394759, 367111, 399879, 368135, 400903, 404999,
                536071, 896519])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0117 : CutBatch := (.leaf [
                537095, 897543, 438796, 537100, 569868, 602636, 864780, 865804, 868876,
                869900, 870924, 956941, 964109, 971277, 978445, 198159, 394767, 525839,
                558607, 591375])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0118 : CutBatch := (.branch cutsR0X4T0Batch_part_0116
    cutsR0X4T0Batch_part_0117)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0119 : CutBatch := (.leaf [
                656911, 689679, 399887, 563727, 537103, 569871, 602639, 668175, 700943,
                573967, 607759, 673295, 706063, 165446, 394822, 493126, 525894, 398918,
                497222, 529990])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0120 : CutBatch := (.leaf [
                504390, 537158, 540230, 362055, 405063, 536135, 493135, 504399, 540239,
                362064, 394832, 366160, 398928, 405072, 536144, 537168, 538214, 4955427,
                4800806, 1818920])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0121 : CutBatch := (.branch cutsR0X4T0Batch_part_0119
    cutsR0X4T0Batch_part_0120)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0122 : CutBatch := (.branch cutsR0X4T0Batch_part_0118
    cutsR0X4T0Batch_part_0121)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0123 : CutBatch := (.branch cutsR0X4T0Batch_part_0115
    cutsR0X4T0Batch_part_0122)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0124 : CutBatch := (.branch cutsR0X4T0Batch_part_0108
    cutsR0X4T0Batch_part_0123)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0125 : CutBatch := (.branch cutsR0X4T0Batch_part_0093
    cutsR0X4T0Batch_part_0124)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T0Batch_part_0126 : CutBatch := (.branch cutsR0X4T0Batch_part_0062
    cutsR0X4T0Batch_part_0125)

noncomputable def cutsR0X4T0Batch : CutBatch := cutsR0X4T0Batch_part_0126
/-- Ordered certificate data `cutsR0X4T0` for the quad cut6r0x4a case. -/
noncomputable def cutsR0X4T0 : List Nat := cutsR0X4T0Batch.toList
/-- Balanced list of cuts `cutsR0X4T1Batch` for the quad cut6r0x4a case. -/
noncomputable def cutsR0X4T1Batch_part_0000 : CutBatch := (.leaf [
                3072352, 3075691, 1846592, 3006592, 3072128, 3075200, 3006784, 2904388,
                3002692, 3006816, 2904420, 3002724, 3068452, 3005024, 3075680, 2900292,
                2974090, 3075627, 874090, 972395])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0001 : CutBatch := (.leaf [
                3074673, 3069286, 793924, 2891108, 2891114, 4123177, 5064300, 3003588,
                2998596, 2805092, 3001700, 3003748, 3003750, 3075430, 2737540, 1918340,
                2968964, 2974084, 911908, 978470])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0002 : CutBatch := (.branch cutsR0X4T1Batch_part_0000
    cutsR0X4T1Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0003 : CutBatch := (.leaf [
                2737732, 902724, 904772, 3583557, 896581, 898629, 978502, 904779, 4116043,
                978507, 3786316, 896593, 978513, 968306, 3513738, 2891146, 4005258, 4051499,
                1921649, 3068457])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0004 : CutBatch := (.leaf [
                971369, 3068265, 3070569, 2020548, 2026692, 1956037, 3067460, 2015844,
                2021990, 3067236, 4124004, 896586, 6215777, 5638337, 6195393, 3548353,
                4105409, 5157057, 3004801, 5802378])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0005 : CutBatch := (.branch cutsR0X4T1Batch_part_0003
    cutsR0X4T1Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0006 : CutBatch := (.branch cutsR0X4T1Batch_part_0002
    cutsR0X4T1Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0007 : CutBatch := (.leaf [
                5966218, 4000138, 4933002, 869770, 874890, 869930, 1918508, 2264484, 134692,
                560676, 3541569, 3541574, 959585, 6217825, 1610883, 791683, 803971, 1450273,
                4427044, 2657572])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0008 : CutBatch := (.leaf [
                730435, 3955073, 1774979, 3937667, 2987395, 3955075, 907651, 909699, 1840516,
                2987427, 2991523, 2987436, 3547713, 2659907, 2987587, 1951299, 2231876,
                2264644, 2657860, 5411396])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0009 : CutBatch := (.branch cutsR0X4T1Batch_part_0007
    cutsR0X4T1Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0010 : CutBatch := (.leaf [
                4757060, 5508681, 1445449, 1450569, 4760137, 1618505, 3312204, 1939020,
                3313229, 826560, 2926784, 6074560, 5642433, 831744, 831750, 829792, 3479910,
                825702, 829798, 836970])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0011 : CutBatch := (.leaf [
                2264480, 3411360, 3476896, 2364832, 3478944, 5579168, 3479974, 2431403,
                3544512, 167456, 822816, 824864, 955939, 976422, 837162, 837163, 167469,
                5803565, 562733, 3545665, 3545670])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0012 : CutBatch := (.branch cutsR0X4T1Batch_part_0010
    cutsR0X4T1Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0013 : CutBatch := (.branch cutsR0X4T1Batch_part_0009
    cutsR0X4T1Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0014 : CutBatch := (.branch cutsR0X4T1Batch_part_0006
    cutsR0X4T1Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0015 : CutBatch := (.leaf [
                832072, 3709515, 825931, 837195, 3709517, 3545678, 837201, 2925152, 3971686,
                5170790, 825963, 2366061, 2529902, 976497, 3971698, 825606, 3975494, 3981641,
                825704, 829802])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0016 : CutBatch := (.leaf [
                910889, 825928, 902737, 910929, 825960, 831520, 3481760, 3547296, 3549344,
                5808291, 5025985, 2500805, 2924832, 4459813, 2664805, 3709507, 3715653,
                729185, 2007137, 2966883])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0017 : CutBatch := (.branch cutsR0X4T1Batch_part_0015
    cutsR0X4T1Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0018 : CutBatch := (.leaf [
                431523, 2496078, 2531939, 4006499, 3061347, 1925731, 2026083, 6108781,
                6199393, 2629923, 2299331, 2299459, 4396622, 2889825, 4004259, 3345997,
                3347021, 2890337, 3879169, 5980419])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0019 : CutBatch := (.leaf [
                4463904, 2627875, 3709219, 527656, 1383776, 2333033, 2660713, 2299299,
                2428325, 2297257, 3549632, 1382859, 2430413, 1382861, 2495048, 2660937,
                3710475, 564848, 2392389, 2399557])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0020 : CutBatch := (.branch cutsR0X4T1Batch_part_0018
    cutsR0X4T1Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0021 : CutBatch := (.branch cutsR0X4T1Batch_part_0017
    cutsR0X4T1Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0022 : CutBatch := (.leaf [
                230761, 804353, 6037004, 2397605, 3055209, 4718819, 3932387, 2654499, 3377477,
                2328938, 6154659, 1183145, 269825, 795137, 5981699, 5003779, 4983303, 3706377,
                3710473, 231946])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0023 : CutBatch := (.leaf [
                559627, 5545569, 303713, 2889953, 2627811, 2853221, 3906917, 3906921, 3905953,
                2398627, 3905955, 2854313, 2890241, 2299395, 3344903, 4426247, 428554, 723467,
                3414593, 199239])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0024 : CutBatch := (.branch cutsR0X4T1Batch_part_0022
    cutsR0X4T1Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0025 : CutBatch := (.leaf [
                100944, 133712, 166480, 199248, 395856, 134736, 3313232, 200272, 3542608,
                168528, 201296, 397904, 202320, 399952, 2859617, 3956321, 3956323, 3913325,
                6003873, 663777])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0026 : CutBatch := (.leaf [
                753987, 428357, 756037, 767301, 759203, 767397, 763306, 767402, 1611203,
                1613257, 1611267, 5969411, 168461, 431629, 1611278, 1612302, 1613326, 1482341,
                1843815, 435818, 435821])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0027 : CutBatch := (.branch cutsR0X4T1Batch_part_0025
    cutsR0X4T1Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0028 : CutBatch := (.branch cutsR0X4T1Batch_part_0024
    cutsR0X4T1Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0029 : CutBatch := (.branch cutsR0X4T1Batch_part_0021
    cutsR0X4T1Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0030 : CutBatch := (.branch cutsR0X4T1Batch_part_0014
    cutsR0X4T1Batch_part_0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0031 : CutBatch := (.leaf [
                3579504, 950499, 4005226, 4260003, 4260067, 301377, 196935, 198983, 301473,
                301482, 723459, 4983299, 3312133, 232037, 264807, 232043, 232048, 3447969,
                3940871, 302693])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0032 : CutBatch := (.leaf [
                2499184, 229700, 262468, 269636, 6102345, 564612, 4005257, 1183012, 265508,
                1282340, 266532, 1610020, 269604, 565540, 861507, 2659715, 857475, 869763,
                5096835, 911747])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0033 : CutBatch := (.branch cutsR0X4T1Batch_part_0031
    cutsR0X4T1Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0034 : CutBatch := (.leaf [
                1183140, 230762, 5807499, 733281, 864547, 962851, 977187, 909665, 864867,
                963171, 864873, 963177, 690433, 690497, 2787656, 3967432, 854625, 297582,
                3921153, 2562534])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0035 : CutBatch := (.leaf [
                3909217, 2793537, 2931906, 2931970, 2595142, 2793953, 3842530, 6070722,
                5038534, 3709057, 268417, 565377, 3449057, 3711201, 565476, 3414497, 268772,
                3843329, 2603270, 2859329])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0036 : CutBatch := (.branch cutsR0X4T1Batch_part_0034
    cutsR0X4T1Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0037 : CutBatch := (.branch cutsR0X4T1Batch_part_0033
    cutsR0X4T1Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0038 : CutBatch := (.leaf [
                2735430, 2728263, 2866504, 3709121, 2793697, 4834534, 3917057, 571654, 836870,
                3449313, 2400743, 2793959, 3614184, 468584, 3909224, 768616, 468591, 1885412,
                3819882, 3950954])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0039 : CutBatch := (.leaf [
                3073642, 2465312, 3055136, 3055200, 2924138, 3055217, 834949, 2465216,
                2465326, 2465376, 835173, 835180, 2465390, 826990, 831086, 2465393, 2596465,
                2600561, 4121920, 2024800])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0040 : CutBatch := (.branch cutsR0X4T1Batch_part_0038
    cutsR0X4T1Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0041 : CutBatch := (.leaf [
                2024810, 1885803, 2025067, 633920, 961600, 4115520, 2600546, 2731618, 3059298,
                4832866, 3063394, 3067490, 3751394, 3911200, 2600482, 3911202, 1818146,
                1818159, 4110400, 4114528])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0042 : CutBatch := (.leaf [
                4115552, 3066978, 5168450, 4831840, 965216, 970339, 2729571, 562693, 564741,
                874912, 605602, 2831872, 767488, 6004233, 3899685, 4791717, 234924, 235021,
                2824256, 3345568, 2693282])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0043 : CutBatch := (.branch cutsR0X4T1Batch_part_0041
    cutsR0X4T1Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0044 : CutBatch := (.branch cutsR0X4T1Batch_part_0040
    cutsR0X4T1Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0045 : CutBatch := (.branch cutsR0X4T1Batch_part_0037
    cutsR0X4T1Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0046 : CutBatch := (.leaf [
                2297221, 920965, 1972613, 593317, 1638885, 1966565, 1984997, 1343977, 1351149,
                1646061, 497068, 3907104, 3907106, 1809922, 1645986, 300460, 1816032, 3743202,
                426475, 533996])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0047 : CutBatch := (.leaf [
                927212, 1982956, 629824, 433504, 630112, 630114, 630240, 4955616, 773600,
                630242, 641506, 773602, 302571, 630251, 632299, 630304, 773664, 597538,
                630306, 641570])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0048 : CutBatch := (.branch cutsR0X4T1Batch_part_0046
    cutsR0X4T1Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0049 : CutBatch := (.leaf [
                772642, 773666, 229931, 623147, 630315, 597551, 630319, 3907119, 641583,
                772655, 773679, 295273, 623145, 524844, 1644608, 2955328, 1787968, 1919040,
                432256, 1644672])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0050 : CutBatch := (.leaf [
                603264, 1644674, 1677442, 1689730, 603616, 603620, 1484267, 3774754, 1647970,
                4823426, 1677705, 1674668, 593285, 641419, 1540706, 3647079, 603360, 641312,
                936329, 3805546, 1839466])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0051 : CutBatch := (.branch cutsR0X4T1Batch_part_0049
    cutsR0X4T1Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0052 : CutBatch := (.branch cutsR0X4T1Batch_part_0048
    cutsR0X4T1Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0053 : CutBatch := (.leaf [
                1857888, 1956192, 2988650, 1956459, 2693738, 3072320, 4114752, 3066179,
                5167200, 131562, 197098, 2687466, 201194, 594410, 596458, 3066474, 596591,
                3742019, 3987875, 3381571])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0054 : CutBatch := (.leaf [
                3743043, 3054915, 973187, 721324, 739939, 5964396, 721517, 2425258, 328170,
                332266, 600554, 3867116, 328173, 731727, 764495, 2873935, 950890, 2818671,
                1147370, 1641962])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0055 : CutBatch := (.branch cutsR0X4T1Batch_part_0053
    cutsR0X4T1Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0056 : CutBatch := (.leaf [
                3047818, 1379586, 1772897, 2831716, 4623851, 950660, 826755, 3054979, 976259,
                695690, 957834, 972170, 698794, 841132, 597603, 597610, 1868164, 2934915,
                3065987, 4121731])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0057 : CutBatch := (.leaf [
                976260, 2922627, 2670821, 573861, 573863, 5840033, 4784291, 5478625, 5839073,
                4463841, 4791521, 4988129, 1646817, 4999393, 4784355, 3375333, 3939617,
                3939623, 3677543, 4429253, 5840385])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0058 : CutBatch := (.branch cutsR0X4T1Batch_part_0056
    cutsR0X4T1Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0059 : CutBatch := (.branch cutsR0X4T1Batch_part_0055
    cutsR0X4T1Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0060 : CutBatch := (.branch cutsR0X4T1Batch_part_0052
    cutsR0X4T1Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0061 : CutBatch := (.branch cutsR0X4T1Batch_part_0045
    cutsR0X4T1Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0062 : CutBatch := (.branch cutsR0X4T1Batch_part_0030
    cutsR0X4T1Batch_part_0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0063 : CutBatch := (.leaf [
                4999681, 3738115, 4999683, 3738117, 3738119, 2891273, 1847817, 3738123,
                2396586, 1816069, 1821189, 1644043, 810016, 4966561, 810208, 4725985, 3906785,
                5849313, 2900193, 4966625])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0064 : CutBatch := (.leaf [
                3906789, 2858279, 134561, 200097, 232865, 593313, 757153, 201121, 233889,
                594337, 758177, 3381665, 4791713, 761249, 761253, 3381671, 3905959, 761255,
                761257, 2333133])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0065 : CutBatch := (.branch cutsR0X4T1Batch_part_0063
    cutsR0X4T1Batch_part_0064)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0066 : CutBatch := (.leaf [
                800256, 1858048, 232961, 593409, 790017, 2837003, 2263203, 3901603, 2856099,
                2296035, 2853093, 3956001, 3956003, 3956007, 908711, 2836907, 5839361, 734733,
                3808481, 3920097])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0067 : CutBatch := (.leaf [
                4119779, 3906913, 2858343, 3900843, 2760135, 3807745, 1716737, 3807751,
                2760199, 5001735, 2758158, 3807758, 5849249, 770209, 595107, 438496, 734432,
                767200, 3922144, 428261])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0068 : CutBatch := (.branch cutsR0X4T1Batch_part_0066
    cutsR0X4T1Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0069 : CutBatch := (.branch cutsR0X4T1Batch_part_0065
    cutsR0X4T1Batch_part_0068)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0070 : CutBatch := (.leaf [
                1673445, 433381, 537829, 603365, 636133, 767205, 770277, 2738405, 3919077,
                2870567, 1673573, 3785061, 2738533, 2820455, 3785063, 5980519, 2738535,
                3885415, 5983591, 730528])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0071 : CutBatch := (.leaf [
                776608, 727463, 739751, 776615, 4789701, 438784, 733696, 5838339, 5839363,
                2529799, 5970439, 2530823, 5971463, 2535943, 733703, 2700807, 734727, 2897415,
                5982727, 5003783])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0072 : CutBatch := (.branch cutsR0X4T1Batch_part_0070
    cutsR0X4T1Batch_part_0071)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0073 : CutBatch := (.leaf [
                4966432, 772256, 2699488, 4933856, 772320, 599360, 2918727, 1770848, 2852192,
                739680, 1825120, 3677537, 3916129, 728423, 3916135, 2873703, 2393504, 2852256,
                599456, 3983783])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0074 : CutBatch := (.leaf [
                2940327, 599466, 828842, 3983786, 2699776, 5476773, 592291, 100778, 133546,
                2231722, 592299, 5971173, 5980389, 5982437, 5983461, 1642821, 3246407,
                2330023, 4787626, 792003, 3938755])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0075 : CutBatch := (.branch cutsR0X4T1Batch_part_0073
    cutsR0X4T1Batch_part_0074)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0076 : CutBatch := (.branch cutsR0X4T1Batch_part_0072
    cutsR0X4T1Batch_part_0075)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0077 : CutBatch := (.branch cutsR0X4T1Batch_part_0069
    cutsR0X4T1Batch_part_0076)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0078 : CutBatch := (.leaf [
                1853891, 3938759, 2330119, 4787722, 2328077, 2333197, 792078, 793102, 897248,
                5097696, 907488, 903488, 887111, 888135, 903495, 2919847, 5833920, 689344,
                2699456, 700608])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0079 : CutBatch := (.leaf [
                706752, 694467, 808131, 394464, 591072, 722144, 951520, 3059936, 968928,
                6215904, 362723, 366819, 797923, 863459, 197862, 394470, 525542, 591078,
                623846, 787686])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0080 : CutBatch := (.branch cutsR0X4T1Batch_part_0078
    cutsR0X4T1Batch_part_0079)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0081 : CutBatch := (.leaf [
                820454, 399590, 4724966, 4790502, 628966, 4987110, 5019878, 536806, 602342,
                635110, 798950, 831718, 4800742, 639206, 2900198, 2932966, 641254, 6047974,
                806118, 838886])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0082 : CutBatch := (.leaf [
                5038310, 602432, 602438, 395591, 396615, 602439, 394592, 602464, 362851,
                394598, 5768550, 5834086, 623974, 536934, 602470, 635238, 4800870, 639334,
                641382, 66919, 361831])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0083 : CutBatch := (.branch cutsR0X4T1Batch_part_0081
    cutsR0X4T1Batch_part_0082)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0084 : CutBatch := (.branch cutsR0X4T1Batch_part_0080
    cutsR0X4T1Batch_part_0083)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0085 : CutBatch := (.leaf [
                394599, 525671, 591207, 623975, 886119, 362855, 395623, 887143, 404839,
                535911, 601447, 634215, 896359, 536935, 602471, 635239, 897383, 901479,
                903527, 904551])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0086 : CutBatch := (.leaf [
                395626, 602474, 525734, 530854, 836006, 99751, 198055, 230823, 525735, 820647,
                527783, 530855, 531879, 3972519, 836007, 525739, 707008, 694723, 808387,
                694726])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0087 : CutBatch := (.branch cutsR0X4T1Batch_part_0085
    cutsR0X4T1Batch_part_0086)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0088 : CutBatch := (.leaf [
                793030, 707014, 805318, 808390, 296416, 394720, 591328, 689632, 722400,
                402912, 599520, 697824, 730592, 602592, 700896, 733664, 707040, 739808,
                742880, 199139])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0089 : CutBatch := (.leaf [
                362979, 690659, 854499, 367075, 694755, 858595, 699875, 863715, 873955,
                198118, 394726, 525798, 591334, 689638, 820710, 399846, 530918, 596454,
                694758, 825830, 537062])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0090 : CutBatch := (.branch cutsR0X4T1Batch_part_0088
    cutsR0X4T1Batch_part_0089)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0091 : CutBatch := (.branch cutsR0X4T1Batch_part_0087
    cutsR0X4T1Batch_part_0090)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0092 : CutBatch := (.branch cutsR0X4T1Batch_part_0084
    cutsR0X4T1Batch_part_0091)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0093 : CutBatch := (.branch cutsR0X4T1Batch_part_0077
    cutsR0X4T1Batch_part_0092)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0094 : CutBatch := (.leaf [
                602598, 700902, 831974, 606694, 704998, 836070, 707046, 838118, 841190, 67047,
                198119, 361959, 394727, 525799, 591335, 722407, 820711, 853479, 199143, 362983])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0095 : CutBatch := (.leaf [
                395751, 526823, 592359, 723431, 821735, 854503, 367079, 399847, 530919,
                596455, 727527, 825831, 858599, 404967, 536039, 601575, 732647, 830951,
                863719, 537063])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0096 : CutBatch := (.branch cutsR0X4T1Batch_part_0094
    cutsR0X4T1Batch_part_0095)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0097 : CutBatch := (.leaf [
                602599, 733671, 831975, 864743, 606695, 737767, 836071, 868839, 739815,
                838119, 870887, 842215, 874983, 878055, 395754, 592362, 602602, 67051, 361963,
                394731])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0098 : CutBatch := (.leaf [
                525803, 591339, 362987, 395755, 526827, 592363, 404971, 536043, 601579,
                537067, 602603, 606699, 198125, 525805, 820717, 530925, 825837, 836077,
                596462, 694766])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0099 : CutBatch := (.branch cutsR0X4T1Batch_part_0097
    cutsR0X4T1Batch_part_0098)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0100 : CutBatch := (.branch cutsR0X4T1Batch_part_0096
    cutsR0X4T1Batch_part_0099)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0101 : CutBatch := (.leaf [
                707054, 296448, 689664, 951808, 402944, 599552, 697856, 960000, 700928,
                963072, 707072, 969216, 972288, 694787, 873987, 5441030, 689670, 4594182,
                4790790, 694790])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0102 : CutBatch := (.leaf [
                700934, 707078, 99847, 198151, 230919, 394759, 591367, 853511, 951815, 953863,
                956935, 957959, 963079, 969223, 977415, 396810, 602634, 394763, 602635, 694798])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0103 : CutBatch := (.branch cutsR0X4T1Batch_part_0101
    cutsR0X4T1Batch_part_0102)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0104 : CutBatch := (.leaf [
                695822, 707086, 198159, 296463, 394767, 427535, 591375, 689679, 853519,
                301583, 399887, 432655, 596495, 694799, 858639, 402959, 435727, 599567,
                697871, 861711])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0105 : CutBatch := (.leaf [
                438799, 602639, 700943, 864783, 603663, 701967, 865807, 707087, 870927,
                873999, 1450016, 1810464, 2859105, 6216801, 2940064, 2940192, 2940197,
                3905963, 2528771, 1873482, 2955361])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0106 : CutBatch := (.branch cutsR0X4T1Batch_part_0104
    cutsR0X4T1Batch_part_0105)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0107 : CutBatch := (.branch cutsR0X4T1Batch_part_0103
    cutsR0X4T1Batch_part_0106)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0108 : CutBatch := (.branch cutsR0X4T1Batch_part_0100
    cutsR0X4T1Batch_part_0107)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0109 : CutBatch := (.leaf [
                2972769, 6009024, 842944, 6002881, 858305, 4960449, 864449, 875713, 858307,
                875715, 4119747, 977091, 842949, 1809760, 6003046, 2955681, 2973089, 4021667,
                3905958, 858534])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0110 : CutBatch := (.leaf [
                875942, 3578307, 3578317, 2973281, 3913315, 4021859, 876134, 2973293, 908512,
                2940133, 6069543, 2940199, 3972421, 3972423, 564553, 3972425, 2295211,
                3540544, 5080640, 825927])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0111 : CutBatch := (.branch cutsR0X4T1Batch_part_0109
    cutsR0X4T1Batch_part_0110)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0112 : CutBatch := (.leaf [
                891463, 910919, 2295371, 3343949, 3540560, 1284161, 1873985, 1875009, 1611874,
                2852032, 5037249, 1874114, 4120771, 3005728, 1885474, 1613122, 3343718,
                2852198, 2852262, 235970])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0113 : CutBatch := (.leaf [
                1710530, 662978, 2629130, 1449537, 1284674, 1612354, 1874498, 1613378,
                2924098, 1885762, 3938883, 3950147, 3343942, 3540550, 3933766, 3938886,
                3945030, 2661962, 5478990, 263776, 755296])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0114 : CutBatch := (.branch cutsR0X4T1Batch_part_0112
    cutsR0X4T1Batch_part_0113)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0115 : CutBatch := (.branch cutsR0X4T1Batch_part_0111
    cutsR0X4T1Batch_part_0114)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0116 : CutBatch := (.leaf [
                755302, 788070, 1859174, 755307, 427629, 755309, 853613, 788082, 2990368,
                2989632, 956678, 976134, 533097, 538224, 1809440, 3415104, 596033, 837697,
                1480802, 1619042])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0117 : CutBatch := (.leaf [
                4966592, 5773505, 5839041, 4800705, 770241, 835777, 4966593, 5032129, 596162,
                837826, 825569, 858337, 826593, 859361, 837857, 870625, 842977, 875745,
                877793, 596194])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0118 : CutBatch := (.branch cutsR0X4T1Batch_part_0116
    cutsR0X4T1Batch_part_0117)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0119 : CutBatch := (.leaf [
                825570, 837858, 760038, 772326, 810214, 842982, 606529, 607554, 3752262,
                3742049, 596322, 3742054, 4966758, 596327, 825761, 838049, 843169, 1481122,
                596386, 825762])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0120 : CutBatch := (.leaf [
                603554, 832930, 838050, 3983782, 843174, 757159, 2693547, 1481154, 596418,
                603586, 2693579, 858625, 859649, 870913, 432642, 596482, 603650, 865795,
                2295307, 596491, 432654])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0121 : CutBatch := (.branch cutsR0X4T1Batch_part_0119
    cutsR0X4T1Batch_part_0120)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0122 : CutBatch := (.branch cutsR0X4T1Batch_part_0118
    cutsR0X4T1Batch_part_0121)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0123 : CutBatch := (.branch cutsR0X4T1Batch_part_0115
    cutsR0X4T1Batch_part_0122)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0124 : CutBatch := (.branch cutsR0X4T1Batch_part_0108
    cutsR0X4T1Batch_part_0123)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0125 : CutBatch := (.branch cutsR0X4T1Batch_part_0093
    cutsR0X4T1Batch_part_0124)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T1Batch_part_0126 : CutBatch := (.branch cutsR0X4T1Batch_part_0062
    cutsR0X4T1Batch_part_0125)

noncomputable def cutsR0X4T1Batch : CutBatch := cutsR0X4T1Batch_part_0126
/-- Ordered certificate data `cutsR0X4T1` for the quad cut6r0x4a case. -/
noncomputable def cutsR0X4T1 : List Nat := cutsR0X4T1Batch.toList
/-- Balanced list of cuts `cutsR0X4T2Batch` for the quad cut6r0x4a case. -/
noncomputable def cutsR0X4T2Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              1960258, 2967880, 3072329, 807273, 971113, 975209, 2970216, 3953035, 5106250,
              6154848, 4017408, 2738504, 2968904, 2629956, 2892100, 2957636, 2900292, 2965828,
              2974020, 2904420, 565828, 2990666, 2671204, 2769508, 735588, 801124])
            (.leaf [
              3955044, 742759, 808298, 906602, 972138, 2564516, 1614244, 2668964, 5100970,
              4117930, 637355, 702891, 899499, 965035, 708011, 3001771, 906667, 972203,
              2669156, 899691, 664132, 573764, 901444, 1852740, 869700, 902468]))
          (.branch
            (.leaf [
              3006788, 3008836, 1745316, 1843620, 1941924, 705956, 1852836, 902564, 2905508,
              3003812, 3006884, 2889125, 4121002, 2966052, 2998820, 3009060, 5063210, 5095978,
              1942084, 2999876, 1614413, 2998884, 2999908, 574058, 2015850, 3612931])
            (.leaf [
              2728264, 4015491, 1917322, 801024, 3953032, 5811811, 3776771, 3806600, 2902344,
              4012640, 2701928, 899688, 903784, 3002984, 4016746, 2900356, 2764165, 2904453,
              2802276, 3004004, 2764389, 1781349, 1790565, 2026624, 2023748, 2026820, 2019684])))
        (.branch
          (.branch
            (.leaf [
              2023780, 1789290, 1857898, 2021738, 1720708, 1855876, 1954404, 735556, 801092,
              5003588, 628132, 297504, 592423, 975456, 2898532, 801386, 4110954, 975466,
              2690592, 2887200, 3951136, 5834976, 592416, 789024, 791075, 231978])
            (.leaf [
              789034, 1842730, 3740205, 4999584, 790948, 893509, 4010544, 2490960, 2974254,
              2366560, 2891872, 3054819, 2891072, 854336, 592288, 788896, 854432, 870816,
              876960, 854442, 977322, 2952736, 2974240, 791085, 856621, 877101]))
          (.branch
            (.leaf [
              2888269, 954957, 975437, 3007008, 100800, 789952, 888261, 134702, 790062,
              2888238, 2888270, 887968, 100672, 2952512, 2985504, 6154784, 888357, 4786784,
              663880, 670120, 667052, 667212, 2600355, 500323, 2600547, 4653376])
            (.leaf [
              640419, 5880232, 664136, 2895968, 3059808, 954787, 4096227, 1849568, 6029539,
              1712711, 402528, 795744, 959584, 3932483, 265840, 3804781, 3946624, 269540,
              466148, 793828, 467172, 794852, 800996, 958787, 794951, 5169504, 640355]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              968035, 970083, 564580, 728420, 793956, 738660, 804196, 793959, 968099, 970147,
              640427, 968107, 801383, 299427, 1844547, 795235, 265842, 659058, 468394, 632365,
              959813, 464453, 1620557, 4110949, 906858, 2558573])
            (.leaf [
              887405, 1620594, 3774029, 975269, 4754026, 5147242, 560682, 2905412, 2970948,
              906564, 464293, 2898341, 3613261, 4045389, 902737, 5713509, 707175, 4110957,
              2996850, 571818, 801194, 899498, 572010, 703082, 899690, 730437]))
          (.branch
            (.leaf [
              795973, 1857861, 723271, 2889124, 5948842, 2905514, 566826, 894506, 607789,
              903725, 592455, 598605, 641613, 903757, 903761, 607857, 903793, 903794, 899493,
              2991265, 3056801, 5172385, 5172545, 3000737, 3066273, 5172641])
            (.leaf [
              5376609, 6195809, 5149281, 902465, 968001, 559521, 2689441, 625057, 6130081,
              607649, 640417, 902561, 641441, 904609, 561697, 902689, 561729, 627265, 640577,
              363105, 559713, 365153, 561761, 568929, 962145, 968289, 3979526])))
        (.branch
          (.branch
            (.leaf [
              2566470, 3025222, 4077894, 132616, 624176, 3901032, 3966568, 3989096, 840966,
              1678855, 2926854, 1807816, 708136, 3479878, 3610950, 4069702, 3611110, 825830,
              2566630, 829926, 3025382, 834022, 4078054, 943590, 2431466, 2562538])
            (.leaf [
              3021290, 2796010, 4073962, 2800106, 3029482, 3036650, 825958, 763495, 301679,
              825967, 829039, 497990, 2365926, 2433510, 926182, 2593290, 268902, 334438,
              924262, 336486, 2925158, 830054, 928358, 4089446, 268911, 3480175]))
          (.branch
            (.leaf [
              4069999, 336495, 926319, 3025519, 3838276, 4085220, 3986916, 1876580, 830063,
              943727, 5640516, 3846468, 2935112, 2975048, 871520, 4016386, 4049154, 4057346,
              3985667, 4018435, 4023555, 2838819, 1887555, 1926467, 3009128, 2835552])
            (.leaf [
              1912130, 1912418, 1945186, 565344, 3514691, 4016738, 903778, 6073955, 5072483,
              868450, 2838787, 2965826, 2629955, 865888, 2764387, 6082147, 3986019, 431728,
              3809571, 1876291, 1879363, 3055945, 871488, 874592, 4006179, 4018467, 2937448])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              3008104, 3817065, 867945, 873065, 841987, 835907, 631395, 664163, 828003,
              860771, 2466410, 631402, 828010, 860778, 2975338, 867618, 470307, 3782243,
              636522, 833130, 1417507, 666915, 2531651, 2466121, 369257, 860777])
            (.leaf [
              4011331, 4968866, 2635266, 2635330, 2766402, 2769474, 5781072, 2766434, 3815026,
              4632144, 664170, 2866595, 3638861, 2768461, 4857458, 4293856, 3802176, 1711682,
              5060896, 536131, 1715779, 672323, 536138, 536144, 366192, 1822978]))
          (.branch
            (.leaf [
              524866, 4855400, 774176, 655425, 753729, 774209, 753921, 753922, 852257, 774720,
              426561, 655937, 754241, 767553, 774721, 754242, 1823298, 754248, 667232, 669281,
              666720, 765024, 774240, 774242, 905314, 908386])
            (.leaf [
              1804610, 1813984, 66018, 754146, 885218, 756194, 887266, 908770, 765411, 863715,
              896483, 876003, 908771, 911843, 362986, 756202, 854506, 765418, 863722, 876010,
              4031042, 3002946, 538179, 669251, 898627, 901699, 905795])))
        (.branch
          (.branch
            (.leaf [
              885327, 898659, 896623, 872546, 852258, 3998274, 4018754, 5106242, 865859,
              868931, 873027, 911939, 852553, 538186, 3572338, 2982514, 4852768, 3002433,
              472641, 670273, 866889, 868938, 806977, 2886881, 1836258, 5080290])
            (.leaf [
              1958114, 1933570, 3899746, 4021602, 1802690, 1900994, 4632003, 3681731, 5057987,
              3683779, 6108611, 4014531, 3648969, 3845577, 5057993, 703945, 4013513, 4019657,
              4632010, 4959690, 3913162, 1802699, 1901003, 2973131, 623202, 885352]))
          (.branch
            (.leaf [
              295531, 852587, 861803, 361070, 852590, 863854, 904290, 675104, 871714, 634147,
              871715, 634185, 625888, 622818, 884962, 904418, 904419, 622882, 622887, 625984,
              625991, 4951488, 767427, 875971, 1478090, 1805770])
            (.leaf [
              885351, 3007649, 3073185, 4034945, 133537, 6195617, 889249, 954785, 889260,
              2231852, 6131244, 2986540, 888133, 560645, 869901, 560677, 869933, 560688,
              855600, 869936, 131649, 2753038, 1901070, 1921550, 3509773, 1507552, 1835232]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              2757031, 1806759, 2764199, 1813927, 1823143, 5512711, 4858375, 3940871, 3953159,
              5901837, 1417799, 670119, 3510797, 3684935, 1846496, 3674535, 3677607, 3681703,
              2769319, 1846784, 3510791, 2757127, 3936775, 2764295, 3943943, 2769415])
            (.leaf [
              3949063, 527885, 2626061, 5902861, 2629133, 5905933, 2633229, 5910029, 2769421,
              753891, 6053091, 590051, 2694371, 6036707, 2869475, 2902243, 3066083, 4119779,
              4120803, 2694659, 3055107, 2869763, 2902531, 3066371, 4121091, 2771463]))
          (.branch
            (.leaf [
              3068423, 3071495, 3072519, 1809831, 2759175, 3938823, 1317456, 596192, 531683,
              6102243, 606435, 770275, 803043, 868579, 966883, 870627, 875747, 876771, 977123,
              5839360, 531971, 606723, 770563, 803331, 868867, 967171])
            (.leaf [
              870915, 877059, 4123139, 465415, 858631, 956935, 5709319, 6102535, 539143,
              604679, 2767367, 768519, 4995591, 866823, 965127, 606727, 770567, 868871,
              967175, 870919, 872967, 876039, 877063, 977415, 1281447, 1510823, 1281543])))
        (.branch
          (.branch
            (.leaf [
              2993575, 4428231, 3609031, 5709255, 2993671, 4055559, 2993677, 4051469, 1282574,
              5709390, 5375431, 886215, 889287, 892359, 235744, 235936, 201127, 235943,
              891303, 201159, 594375, 235975, 596423, 891335, 597447, 903623])
            (.leaf [
              201165, 235981, 891341, 236103, 465479, 531015, 236109, 366816, 594343, 597415,
              601511, 606631, 674215, 367104, 5509639, 594439, 5511687, 4563463, 4727303,
              598535, 601607, 594445, 597517, 601613, 606733, 674317]))
          (.branch
            (.leaf [
              1580621, 236112, 531024, 532048, 368032, 5839296, 5840320, 596352, 596428,
              367168, 368192, 531020, 2366976, 5840384, 2695680, 762371, 268320, 269344,
              235745, 530657, 531681, 2365952, 268801, 5773825, 6003201, 269825])
            (.leaf [
              5774849, 6004225, 532993, 762369, 4964865, 1585665, 6009345, 5063169, 5070337,
              1449537, 1449552, 235584, 596032, 597056, 235585, 268353, 759873, 269377,
              760897, 761921, 6102113, 6118497, 564322, 760930, 771170, 3676737, 236098]))))))

/-- Ordered certificate data `cutsR0X4T2` for the quad cut6r0x4a case. -/
noncomputable def cutsR0X4T2 : List Nat := cutsR0X4T2Batch.toList
/-- Balanced list of cuts `cutsR0X4T3Batch` for the quad cut6r0x4a case. -/
noncomputable def cutsR0X4T3Batch_part_0000 : CutBatch := (.leaf [
                1921578, 2764394, 4121194, 3074666, 1921649, 1617506, 876864, 3072320, 977216,
                871748, 2772330, 4117034, 3074602, 4117035])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0001 : CutBatch := (.leaf [
                860736, 366154, 661066, 857674, 2764362, 863818, 873034, 873041, 2974304,
                3072608, 3950188, 3068529, 2764402, 1912434, 873074])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0002 : CutBatch := (.branch cutsR0X4T3Batch_part_0000
    cutsR0X4T3Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0003 : CutBatch := (.leaf [
                1312896, 526532, 538820, 639268, 737572, 868644, 269636, 2628932, 3710276,
                532804, 565572, 631108, 2736452, 3064134])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0004 : CutBatch := (.leaf [
                639305, 4104608, 1515940, 532900, 565668, 1679780, 2636196, 2668964, 2734500,
                3719588, 2736548, 3684774, 3064230, 2634153, 2732457])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0005 : CutBatch := (.branch cutsR0X4T3Batch_part_0003
    cutsR0X4T3Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0006 : CutBatch := (.branch cutsR0X4T3Batch_part_0002
    cutsR0X4T3Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0007 : CutBatch := (.leaf [
                2466218, 2630058, 565674, 4825514, 4104618, 3719594, 2736554, 2629156,
                2966052, 3064358, 5781033, 2962985, 2966057, 1903168])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0008 : CutBatch := (.leaf [
                952896, 977472, 859714, 958018, 977474, 232004, 1903172, 859716, 952902,
                865865, 368202, 958026, 962122, 366157, 962125])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0009 : CutBatch := (.branch cutsR0X4T3Batch_part_0007
    cutsR0X4T3Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0010 : CutBatch := (.leaf [
                433745, 859729, 958033, 865873, 977489, 864873, 405101, 569965, 532608,
                966976, 367938, 1578404, 1676708, 5164459])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0011 : CutBatch := (.leaf [
                5161504, 437837, 2973760, 3072064, 794944, 788864, 4121186, 4049154, 3753219,
                2738435, 4050248, 1417795, 4051530, 3753571, 2738787])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0012 : CutBatch := (.branch cutsR0X4T3Batch_part_0010
    cutsR0X4T3Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0013 : CutBatch := (.branch cutsR0X4T3Batch_part_0009
    cutsR0X4T3Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0014 : CutBatch := (.branch cutsR0X4T3Batch_part_0006
    cutsR0X4T3Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0015 : CutBatch := (.leaf [
                3066467, 2705000, 1724010, 1724011, 6195296, 3070048, 4556898, 4786274,
                601666, 601667, 601714, 3711235, 2695427, 3776771])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0016 : CutBatch := (.leaf [
                3740933, 5086760, 3776104, 472640, 809568, 973408, 972134, 4118118, 4118123,
                962753, 4118753, 466244, 728388, 4098374, 3070279])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0017 : CutBatch := (.branch cutsR0X4T3Batch_part_0015
    cutsR0X4T3Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0018 : CutBatch := (.leaf [
                3541382, 2328970, 2820490, 728458, 3052967, 5157409, 970305, 955975, 952906,
                1588320, 5061728, 1917024, 2011233, 4101347])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0019 : CutBatch := (.leaf [
                1581344, 4006176, 1588512, 4013344, 4014368, 4013347, 2965795, 526720,
                4000128, 868736, 1487235, 536963, 864643, 537987, 865667])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0020 : CutBatch := (.branch cutsR0X4T3Batch_part_0018
    cutsR0X4T3Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0021 : CutBatch := (.branch cutsR0X4T3Batch_part_0017
    cutsR0X4T3Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0022 : CutBatch := (.leaf [
                2965891, 874884, 2965897, 540192, 4013600, 5063200, 438819, 504355, 537123,
                864803, 963107, 505379, 538147, 865827])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0023 : CutBatch := (.leaf [
                964131, 540195, 867875, 966179, 868899, 967203, 977443, 540201, 867881,
                537132, 1913388, 538156, 6108716, 868908, 2957929])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0024 : CutBatch := (.branch cutsR0X4T3Batch_part_0022
    cutsR0X4T3Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0025 : CutBatch := (.leaf [
                4011633, 5742688, 396449, 4933857, 3066081, 4006179, 4922721, 3541376,
                2961792, 3675523, 5148065, 2626988, 6103651, 201955])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0026 : CutBatch := (.leaf [
                956643, 856359, 874791, 2824551, 2299267, 2627971, 3344775, 723335, 854407,
                857479, 727431, 858503, 874887, 6197671, 3746978])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0027 : CutBatch := (.branch cutsR0X4T3Batch_part_0025
    cutsR0X4T3Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0028 : CutBatch := (.branch cutsR0X4T3Batch_part_0024
    cutsR0X4T3Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0029 : CutBatch := (.branch cutsR0X4T3Batch_part_0021
    cutsR0X4T3Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0030 : CutBatch := (.branch cutsR0X4T3Batch_part_0014
    cutsR0X4T3Batch_part_0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0031 : CutBatch := (.leaf [
                4556963, 4786339, 3746979, 368002, 4923907, 5510664, 2818144, 368899, 732419,
                2635040, 3506499, 470344, 728424, 365960])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0032 : CutBatch := (.leaf [
                368008, 365992, 4658600, 470440, 5713322, 4923912, 4656717, 369256, 2362992,
                5308704, 2458058, 740611, 4622624, 952611, 3047753])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0033 : CutBatch := (.branch cutsR0X4T3Batch_part_0031
    cutsR0X4T3Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0034 : CutBatch := (.leaf [
                630120, 5811619, 5877155, 4834723, 5162403, 5164451, 363941, 365989, 637352,
                3061161, 4623949, 364133, 560749, 3541152])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0035 : CutBatch := (.leaf [
                4620512, 2818272, 5977312, 1786083, 2818336, 2834723, 2556231, 3637577,
                4632960, 3410432, 3541504, 4622848, 4917760, 1450496, 1483264])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0036 : CutBatch := (.branch cutsR0X4T3Batch_part_0034
    cutsR0X4T3Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0037 : CutBatch := (.branch cutsR0X4T3Batch_part_0033
    cutsR0X4T3Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0038 : CutBatch := (.leaf [
                2826752, 3879424, 2198021, 2492933, 4622853, 4786693, 1445381, 1478149,
                2699781, 3544588, 3541568, 1487424, 2198085, 1444421])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0039 : CutBatch := (.leaf [
                4622917, 2494021, 5672517, 1487429, 5674567, 3544652, 1487436, 3313229,
                2263632, 1444432, 1477200, 3313232, 1445456, 1478224, 1447504])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0040 : CutBatch := (.branch cutsR0X4T3Batch_part_0038
    cutsR0X4T3Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0041 : CutBatch := (.leaf [
                1480272, 1487440, 3911840, 2864288, 2261219, 2873632, 3899683, 3277095,
                3637571, 2873696, 760163, 2853221, 6019433, 2492805])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0042 : CutBatch := (.leaf [
                3344779, 3912192, 2864640, 2873856, 2230789, 2853381, 2494981, 2863621,
                6001161, 6019593, 2492940, 4622860, 2859616, 3903088, 2873440])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0043 : CutBatch := (.branch cutsR0X4T3Batch_part_0041
    cutsR0X4T3Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0044 : CutBatch := (.branch cutsR0X4T3Batch_part_0040
    cutsR0X4T3Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0045 : CutBatch := (.branch cutsR0X4T3Batch_part_0037
    cutsR0X4T3Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0046 : CutBatch := (.leaf [
                5999113, 1214988, 1352288, 1999075, 3178784, 1475936, 2819424, 2164073,
                2524736, 2524747, 3576101, 3912997, 3212583, 3278119])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0047 : CutBatch := (.leaf [
                2524455, 2622759, 3576103, 2819431, 2820455, 2231717, 3741093, 2854405,
                3312135, 2820615, 1183301, 3313221, 3314245, 3212871, 3278407])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0048 : CutBatch := (.branch cutsR0X4T3Batch_part_0046
    cutsR0X4T3Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0049 : CutBatch := (.leaf [
                2262599, 3279431, 3314247, 2164297, 2229833, 3279433, 3212875, 1183309,
                3314253, 3444325, 2524519, 5671271, 2524521, 5671273])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0050 : CutBatch := (.leaf [
                2529675, 2821645, 1513029, 2524743, 5671495, 2524745, 1477195, 3444333,
                3878115, 360775, 470343, 2463111, 2463143, 1214981, 1215045])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0051 : CutBatch := (.branch cutsR0X4T3Batch_part_0049
    cutsR0X4T3Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0052 : CutBatch := (.branch cutsR0X4T3Batch_part_0048
    cutsR0X4T3Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0053 : CutBatch := (.leaf [
                3610183, 2569799, 4759683, 4923523, 738435, 4718816, 5706980, 4929764,
                4096291, 6215971, 2720067, 437669, 5707175, 539047])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0054 : CutBatch := (.leaf [
                4732329, 3064233, 524832, 950819, 524839, 426537, 524841, 950825, 3061289,
                3064361, 950826, 957995, 401504, 503904, 536672])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0055 : CutBatch := (.branch cutsR0X4T3Batch_part_0053
    cutsR0X4T3Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0056 : CutBatch := (.leaf [
                864352, 860291, 1578211, 729380, 860452, 4122947, 602497, 398723, 859524,
                865674, 953921, 2004547, 953953, 2002546])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0057 : CutBatch := (.leaf [
                972897, 1641633, 973153, 1642049, 3738181, 740481, 3780897, 3879201, 962849,
                970017, 973089, 2535817, 970153, 965034, 2535977])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0058 : CutBatch := (.branch cutsR0X4T3Batch_part_0056
    cutsR0X4T3Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0059 : CutBatch := (.branch cutsR0X4T3Batch_part_0055
    cutsR0X4T3Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0060 : CutBatch := (.branch cutsR0X4T3Batch_part_0052
    cutsR0X4T3Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0061 : CutBatch := (.branch cutsR0X4T3Batch_part_0045
    cutsR0X4T3Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0062 : CutBatch := (.branch cutsR0X4T3Batch_part_0030
    cutsR0X4T3Batch_part_0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0063 : CutBatch := (.leaf [
                2634281, 2961961, 2011689, 2026025, 2012745, 2026089, 634278, 699814, 961958,
                708006, 970150, 4117926, 873058, 3002978])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0064 : CutBatch := (.leaf [
                2797165, 3004013, 3069549, 404902, 700838, 962982, 798124, 798317, 808557,
                975469, 538146, 1586754, 538193, 5933252, 5945540])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0065 : CutBatch := (.branch cutsR0X4T3Batch_part_0063
    cutsR0X4T3Batch_part_0064)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0066 : CutBatch := (.leaf [
                3836292, 3836294, 975266, 696740, 702884, 708004, 470438, 535974, 471462,
                536998, 702886, 704934, 699820, 2962978])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0067 : CutBatch := (.leaf [
                3061282, 5068388, 2963584, 5159104, 2634278, 2725441, 2974308, 6031488,
                1843328, 2973824, 707713, 742529, 1925250, 700705, 707873])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0068 : CutBatch := (.branch cutsR0X4T3Batch_part_0066
    cutsR0X4T3Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0069 : CutBatch := (.branch cutsR0X4T3Batch_part_0065
    cutsR0X4T3Batch_part_0068)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0070 : CutBatch := (.leaf [
                865570, 707876, 873764, 536870, 264512, 788800, 952640, 793922, 264516,
                723268, 788804, 729412, 794948, 809284])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0071 : CutBatch := (.leaf [
                3672390, 742753, 742756, 808292, 809316, 809322, 700801, 700809, 433698,
                431682, 955970, 3061314, 2733641, 2905700, 874089])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0072 : CutBatch := (.branch cutsR0X4T3Batch_part_0070
    cutsR0X4T3Batch_part_0071)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0073 : CutBatch := (.leaf [
                808555, 864816, 867952, 2014832, 977520, 863841, 1988074, 1757409, 3835201,
                2871425, 2872449, 689476, 67172, 1823969])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0074 : CutBatch := (.leaf [
                791054, 3977838, 2928010, 2928106, 2764330, 2927939, 3073347, 2459107, 820707,
                951779, 2928099, 3073507, 4109803, 6079971, 3747298])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0075 : CutBatch := (.branch cutsR0X4T3Batch_part_0073
    cutsR0X4T3Batch_part_0074)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0076 : CutBatch := (.branch cutsR0X4T3Batch_part_0072
    cutsR0X4T3Batch_part_0075)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0077 : CutBatch := (.branch cutsR0X4T3Batch_part_0069
    cutsR0X4T3Batch_part_0076)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0078 : CutBatch := (.leaf [
                2695651, 3747299, 598504, 603624, 1516099, 2567747, 4039240, 669259, 1483343,
                3812945, 4051537, 2567779, 4766307, 4799075])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0079 : CutBatch := (.leaf [
                4110947, 2698863, 2767474, 4032674, 4049058, 3703971, 3736739, 5680608,
                437824, 3753573, 3212450, 3736738, 5080226, 836869, 910597])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0080 : CutBatch := (.branch cutsR0X4T3Batch_part_0078
    cutsR0X4T3Batch_part_0079)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0081 : CutBatch := (.leaf [
                910661, 3007816, 2655685, 820677, 837061, 5805512, 824776, 837064, 3737058,
                591333, 3508768, 231970, 3508770, 4033058])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0082 : CutBatch := (.leaf [
                887333, 431720, 3583599, 2700911, 3583602, 6075752, 2925032, 6075880, 840008,
                905544, 5981632, 1869291, 664136, 669256, 905800])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0083 : CutBatch := (.branch cutsR0X4T3Batch_part_0081
    cutsR0X4T3Batch_part_0082)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0084 : CutBatch := (.branch cutsR0X4T3Batch_part_0080
    cutsR0X4T3Batch_part_0083)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0085 : CutBatch := (.leaf [
                592418, 2164069, 4049474, 3000901, 2367080, 2458048, 1283467, 3878403,
                2696770, 2991682, 3878400, 3583584, 235115, 431723])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0086 : CutBatch := (.leaf [
                3579499, 366190, 5677679, 366192, 2130377, 5477836, 6133093, 3000677, 2991525,
                3000741, 1939883, 4049323, 4959747, 6133253, 3005957])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0087 : CutBatch := (.branch cutsR0X4T3Batch_part_0085
    cutsR0X4T3Batch_part_0086)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0088 : CutBatch := (.leaf [
                6133259, 2995723, 6150667, 3878413, 1945101, 1956365, 2996805, 1942689,
                2996549, 1956193, 1779105, 1942945, 1956257, 2996645])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0089 : CutBatch := (.leaf [
                899498, 4555203, 2627086, 2633230, 1943105, 2991685, 2995787, 4032834,
                2524651, 1979979, 927308, 3508642, 5081506, 1968555, 1994155])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0090 : CutBatch := (.branch cutsR0X4T3Batch_part_0088
    cutsR0X4T3Batch_part_0089)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0091 : CutBatch := (.branch cutsR0X4T3Batch_part_0087
    cutsR0X4T3Batch_part_0090)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0092 : CutBatch := (.branch cutsR0X4T3Batch_part_0084
    cutsR0X4T3Batch_part_0091)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0093 : CutBatch := (.branch cutsR0X4T3Batch_part_0077
    cutsR0X4T3Batch_part_0092)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0094 : CutBatch := (.leaf [
                1279426, 1416642, 361966, 896514, 945675, 1977869, 1989133, 945677, 1994315,
                1994317, 945744, 5048779, 4000299, 4000302])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0095 : CutBatch := (.leaf [
                426344, 1081730, 4043841, 5092737, 2995586, 2888136, 3969480, 5038536,
                1617519, 2016879, 1912433, 2464362, 4102762, 2464070, 3053894])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0096 : CutBatch := (.branch cutsR0X4T3Batch_part_0094
    cutsR0X4T3Batch_part_0095)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0097 : CutBatch := (.leaf [
                896422, 978342, 2464358, 891494, 3054182, 896614, 978534, 976993, 876865,
                975169, 977217, 2975043, 877089, 2928234])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0098 : CutBatch := (.leaf [
                1903939, 4121994, 470562, 4558371, 1904163, 1412650, 1904170, 365100, 5156035,
                2462086, 3506594, 2464234, 4120043, 5156333, 3051055])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0099 : CutBatch := (.branch cutsR0X4T3Batch_part_0097
    cutsR0X4T3Batch_part_0098)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0100 : CutBatch := (.branch cutsR0X4T3Batch_part_0096
    cutsR0X4T3Batch_part_0099)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0101 : CutBatch := (.leaf [
                3512943, 4102767, 1969250, 928866, 360642, 360838, 929379, 5173859, 6205036,
                3073644, 957763, 5152099, 367978, 695658])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0102 : CutBatch := (.leaf [
                957802, 3845482, 5152131, 368010, 957834, 925091, 368042, 4562347, 5148195,
                925283, 958051, 368234, 958058, 368235, 958059])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0103 : CutBatch := (.branch cutsR0X4T3Batch_part_0101
    cutsR0X4T3Batch_part_0102)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0104 : CutBatch := (.leaf [
                368236, 826988, 958060, 368237, 925293, 929389, 971362, 700010, 972394,
                2797163, 961964, 950897, 5144994, 3051051])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0105 : CutBatch := (.leaf [
                361069, 950893, 371010, 960834, 328098, 1419682, 335274, 4565418, 961058,
                961066, 1484929, 333122, 960835, 365922, 955754])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0106 : CutBatch := (.branch cutsR0X4T3Batch_part_0104
    cutsR0X4T3Batch_part_0105)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0107 : CutBatch := (.branch cutsR0X4T3Batch_part_0103
    cutsR0X4T3Batch_part_0106)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0108 : CutBatch := (.branch cutsR0X4T3Batch_part_0100
    cutsR0X4T3Batch_part_0107)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0109 : CutBatch := (.leaf [
                365954, 955786, 365963, 955787, 366114, 955946, 366123, 955947, 366124,
                955948, 830859, 863691, 852428, 4106338])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0110 : CutBatch := (.leaf [
                3026477, 3070498, 2795778, 1385601, 2009378, 3900711, 2864423, 5771493,
                5772517, 5780709, 2462119, 3912933, 3277127, 3749221, 1213799])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0111 : CutBatch := (.branch cutsR0X4T3Batch_part_0109
    cutsR0X4T3Batch_part_0110)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0112 : CutBatch := (.leaf [
                5674343, 4362629, 4624773, 1480197, 1578503, 5780999, 2864647, 4964871,
                3347979, 2529803, 3347980, 1248781, 3609162, 1214027])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0113 : CutBatch := (.leaf [
                1215051, 3314252, 4964581, 4732197, 3578215, 2527625, 538117, 770565, 3672583,
                530951, 2857479, 5671433, 3672585, 4732425, 2864649])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0114 : CutBatch := (.branch cutsR0X4T3Batch_part_0112
    cutsR0X4T3Batch_part_0113)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0115 : CutBatch := (.branch cutsR0X4T3Batch_part_0111
    cutsR0X4T3Batch_part_0114)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0116 : CutBatch := (.leaf [
                4964873, 527885, 3752227, 2703785, 5835273, 4934153, 4966921, 593421, 590051,
                2230501, 592101, 594149, 603365, 2230565])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0117 : CutBatch := (.leaf [
                2853157, 1214759, 592167, 1216807, 594215, 595239, 5998953, 1214857, 726409,
                3066371, 3279367, 592391, 594439, 596487, 603655])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0118 : CutBatch := (.branch cutsR0X4T3Batch_part_0116
    cutsR0X4T3Batch_part_0117)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0119 : CutBatch := (.leaf [
                3279369, 5837321, 2296332, 723468, 727564, 734732, 3752229, 5967472, 5833027,
                5407047, 231783, 235879, 3672457, 969123, 1722794])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0120 : CutBatch := (.leaf [
                674314, 1707533, 674317, 969229, 971277, 1573475, 1802851, 1819235, 1819241,
                1704554, 3673709, 1707629, 1720941, 1707632, 1823344])
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0121 : CutBatch := (.branch cutsR0X4T3Batch_part_0119
    cutsR0X4T3Batch_part_0120)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0122 : CutBatch := (.branch cutsR0X4T3Batch_part_0118
    cutsR0X4T3Batch_part_0121)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0123 : CutBatch := (.branch cutsR0X4T3Batch_part_0115
    cutsR0X4T3Batch_part_0122)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0124 : CutBatch := (.branch cutsR0X4T3Batch_part_0108
    cutsR0X4T3Batch_part_0123)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0125 : CutBatch := (.branch cutsR0X4T3Batch_part_0093
    cutsR0X4T3Batch_part_0124)
/-- Generated certificate helper. -/
noncomputable def cutsR0X4T3Batch_part_0126 : CutBatch := (.branch cutsR0X4T3Batch_part_0062
    cutsR0X4T3Batch_part_0125)

noncomputable def cutsR0X4T3Batch : CutBatch := cutsR0X4T3Batch_part_0126
/-- Ordered certificate data `cutsR0X4T3` for the quad cut6r0x4a case. -/
noncomputable def cutsR0X4T3 : List Nat := cutsR0X4T3Batch.toList
/-- Balanced list of cuts `cutsR0X4T4Batch` for the quad cut6r0x4a case. -/
noncomputable def cutsR0X4T4Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            3944577, 806049, 1958050, 1845412, 2903329, 806181, 3006850, 2894212, 2896260,
            1845637, 1958277, 2887049, 3549604, 3680676, 2634148, 3778981, 4041125, 3001765,
            3549612, 4041132, 2501133, 797761, 961601, 2500993])
          (.leaf [
            371105, 403873, 1453473, 1682858, 1748394, 5950890, 633260, 1683884, 1683882,
            6218017, 2395529, 2893193, 691625, 708009, 363948, 3516844, 1453484, 626185,
            626189, 888333, 633357, 895501, 635405, 897549, 904717]))
        (.branch
          (.leaf [
            1781891, 975138, 3001669, 400771, 3001733, 635274, 1945994, 1946026, 904620,
            1651201, 202249, 3938921, 3006529, 628001, 2893092, 2434436, 2499972, 2893188,
            2994593, 3001761, 806497, 904801, 909921, 909922, 6040065])
          (.leaf [
            5169665, 633356, 806412, 5169671, 794183, 958023, 3065410, 791109, 3937872,
            4101712, 957765, 957767, 3067041, 6139333, 1682981, 3670566, 3780138, 536110,
            728643, 368197, 597573, 1781329, 5768646, 962117, 5942597])))
      (.branch
        (.branch
          (.leaf [
            5950789, 4052293, 4115685, 3381573, 2295237, 3376581, 525767, 2333130, 4700423,
            637191, 638215, 3617095, 1541575, 4981955, 6135171, 3004803, 3376579, 6129091,
            4038083, 4038092, 6041830, 5975623, 536870, 799014])
          (.leaf [
            733479, 630085, 2501959, 634183, 635207, 400713, 368074, 4038090, 328204, 1284556,
            891340, 630053, 630153, 4106817, 794185, 3481164, 794188, 797260, 797264, 961104,
            628137, 601601, 909929, 3001769, 4035181]))
        (.branch
          (.leaf [
            955681, 3053057, 2017793, 955913, 3937857, 3053121, 693313, 955457, 971841,
            693537, 808225, 693538, 365889, 693569, 699713, 693570, 693577, 698753, 808321,
            3774857, 694665, 4987273, 707977, 808329, 708012])
          (.leaf [
            955906, 4800013, 565445, 3884325, 3710245, 5971237, 1787077, 5840165, 3752229,
            2989449, 3004809, 2837065, 4037923, 3004707, 2993475, 1923660, 2919587, 593060,
            2526403, 822467, 3017923, 832707, 3028163, 943299, 822469]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            3040675, 838053, 824742, 3020198, 943526, 865731, 3618371, 3028547, 3029571,
            3028550, 2821251, 2196643, 2559171, 3617987, 3029187, 724355, 724356, 1705409,
            2831939, 2832963, 3037763, 2569798, 3029574, 99459])
          (.leaf [
            132227, 558211, 2231427, 1608835, 1609859, 2917539, 2231459, 1872035, 99492,
            132260, 2231460, 3312836, 1872291, 1970595, 1216932, 1872293, 3573187, 1607107,
            1619395, 558532, 941645, 2918884, 2297419, 2599425, 502337]))
        (.branch
          (.leaf [
            1543755, 502352, 2602497, 2997835, 498251, 506448, 2621637, 776487, 810279,
            367943, 3611975, 2567495, 1519175, 4930119, 1923657, 695589, 761127, 2465319,
            2621989, 2589926, 2637030, 5767430, 2637062, 2621701, 5865733])
          (.leaf [
            3775749, 2736389, 5779718, 2736677, 5734950, 5747238, 5780006, 2637350, 3685927,
            5979687, 5980711, 5636648, 3670568, 5866024, 4698664, 4731432, 4829736, 3685928,
            5881384, 5882408, 5980713, 3546375, 6062600, 3684935, 401990])))
      (.branch
        (.branch
          (.leaf [
            524806, 470535, 536071, 667143, 539143, 670215, 672263, 3670536, 524848, 4698663,
            4731431, 361959, 493031, 503271, 504296, 537064, 540136, 503303, 540168, 503311,
            536079, 540175, 504392, 537160])
          (.leaf [
            540232, 504399, 537167, 540239, 500304, 533072, 540240, 230695, 230761, 361991,
            493063, 393736, 504328, 263691, 401968, 3646000, 504368, 532073, 269931, 262768,
            393840, 402032, 5644913, 3818023, 3965480]))
        (.branch
          (.leaf [
            5026344, 6077992, 3981864, 525865, 2622065, 3413253, 1581352, 4629029, 1548840,
            4629033, 598569, 603689, 1311336, 2630248, 4727401, 3573097, 1483307, 1545477,
            1573160, 434533, 1312105, 1483113, 1540488, 1573256, 3685768])
          (.leaf [
            33161, 3670409, 525705, 2359913, 4719209, 2622060, 3645989, 3651109, 2662953,
            5813801, 2670124, 2534693, 557449, 573833, 557673, 574057, 557676, 574060,
            1540359, 819463, 834823, 1614443, 627973, 525707, 573835])))))

/-- Ordered certificate data `cutsR0X4T4` for the quad cut6r0x4a case. -/
noncomputable def cutsR0X4T4 : List Nat := cutsR0X4T4Batch.toList
/-- Balanced list of cuts `cutsR0X4T5Batch` for the quad cut6r0x4a case. -/
noncomputable def cutsR0X4T5Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            370849, 796833, 1452545, 3546633, 3779745, 2903201, 5878049, 2903329, 1946113,
            1953281, 5876229, 2903617, 904769, 909889, 3779141, 3952197, 3952201, 3779152,
            895568, 904784, 698981, 3550369, 5877921, 627273])
          (.leaf [
            791113, 2903425, 3783244, 4995660, 3952204, 2903649, 2560626, 2724466, 2888306,
            2734706, 2903666, 887297, 893452, 978497, 3414405, 2886147, 3939849, 2497825,
            952549, 2296325, 5507301, 264487, 3342789, 3481093]))
        (.branch
          (.leaf [
            2333196, 2628108, 2629132, 395361, 1935457, 897121, 909699, 395777, 395779,
            799235, 2427397, 269833, 795145, 2890177, 869771, 4005226, 1917323, 3874153,
            3379561, 2822505, 5069195, 954918, 431301, 3738917])
          (.leaf [
            3575141, 3706213, 3738981, 4765029, 603493, 3753317, 832870, 2690409, 430277,
            134437, 430437, 561509, 430438, 921958, 931174, 573829, 935307, 944523, 168133,
            134501, 167269, 888165, 168293, 594277, 889189])))
      (.branch
        (.branch
          (.leaf [
            431461, 562533, 595301, 890213, 898405, 902501, 903525, 168294, 431462, 922982,
            838123, 5877792, 2535712, 3813665, 2569600, 2733440, 2734464, 3953217, 2734688,
            2996832, 3001952, 3615340, 2730604, 797292])
          (.leaf [
            797298, 2890145, 2821540, 5443021, 2890189, 1838501, 789957, 5474533, 3539237,
            2492709, 1311045, 401733, 393545, 400741, 400745, 733545, 864618, 531045, 402026,
            1580261, 268485, 268902, 1581253, 4824293]))
        (.branch
          (.leaf [
            630053, 624935, 630055, 740647, 3415653, 3546725, 3677797, 630373, 631397, 635493,
            639589, 630375, 630377, 4594917, 5020901, 2928869, 3972389, 2918695, 3972391,
            3987751, 2928965, 2928967, 828745, 3546727])
          (.leaf [
            4596328, 3415657, 302697, 303721, 403050, 4731504, 827589, 838853, 5964069,
            819493, 5971237, 4970789, 2939173, 2940197, 3899717, 819525, 766277, 843077,
            3899721, 819529, 843081, 393765, 524837, 819749, 537125]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            832037, 1884709, 819753, 393770, 819754, 832042, 3984544, 3988640, 773344, 838880,
            4922597, 4955365, 4934885, 773349, 838885, 4970725, 2939109, 2940133, 4967680,
            2863365, 773383, 2830853, 2636295, 2832903])
          (.leaf [
            2636327, 2931239, 471600, 537136, 3684912, 631046, 1683718, 2863367, 2863463,
            5779974, 3678758, 754912, 820448, 2852128, 3966240, 1687846, 230695, 623911,
            722215, 754983, 820519, 773415, 838951, 766280]))
        (.branch
          (.leaf [
            2852192, 755047, 2852320, 3966432, 3988960, 635366, 624103, 722407, 755175,
            820711, 740839, 773607, 839143, 776679, 842215, 3988967, 635368, 766440, 773608,
            624105, 722409, 755177, 820713, 740841])
          (.leaf [
            773609, 839145, 776681, 842217, 843241, 766442, 1803755, 722439, 525833, 722441,
            394767, 722447, 733711, 4858472, 4261157, 4457765, 3802560, 4359621, 2263589,
            3410469, 3413541, 3410473, 3672617, 3678761, 267877])))
      (.branch
        (.branch
          (.leaf [
            661102, 267889, 530033, 2630257, 762053, 656608, 3985632, 770278, 766214, 4968711,
            1810725, 762150, 770342, 66855, 525607, 1818919, 656928, 3966496, 840224, 3973669,
            525863, 656935, 820775, 672295])
          (.leaf [
            840231, 5906984, 3409449, 3671593, 2917929, 3973673, 672359, 668264, 2769521,
            3916960, 1820000, 1820005, 1607104, 1721792, 366021, 562629, 568773, 1607115,
            1417765, 2662949, 1617445, 362030, 558638, 568878, 4969056]))
        (.branch
          (.leaf [
            759397, 3908197, 3908200, 1811049, 1819241, 597479, 761319, 826855, 2869735,
            2935271, 230889, 761321, 826857, 1721888, 837152, 3985664, 3988736, 656864,
            1823200, 1888736, 1823208, 840168, 2940392, 1721952])
          (.leaf [
            1820256, 3908198, 766566, 3916390, 766568, 569962, 2766447, 2864751, 2871919,
            632038, 1888519, 3988743, 402758, 566599, 640359, 599527, 763367, 828903, 1450310,
            532806, 536902, 1450312, 1679718, 1614186, 1548714])))))

/-- Ordered certificate data `cutsR0X4T5` for the quad cut6r0x4a case. -/
noncomputable def cutsR0X4T5 : List Nat := cutsR0X4T5Batch.toList
/-- Balanced list of cuts `cutsR0X4T6Batch` for the quad cut6r0x4a case. -/
noncomputable def cutsR0X4T6Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.leaf [
          2495040, 1847876, 2265673, 4821577, 2888265, 3774025, 3937865, 2903625, 2994784,
          1847908, 3774057, 3937897, 2903657, 2496114, 2725490, 2791026, 2889330, 2732658,
          2798194, 2805362, 2903666, 5002866, 975429, 2892366, 2894977, 167073, 2460833,
          365729])
        (.branch
          (.leaf [
            134433, 167201, 593185, 789793, 168225, 594209, 790817, 595233, 791841, 805153,
            6119716, 167205, 300353, 791873])
          (.leaf [
            2893121, 562505, 791881, 804169, 2460069, 902569, 168513, 4493889, 2724417,
            2888257, 300609, 628289, 792129, 3778113, 2893377])))
      (.branch
        (.branch
          (.leaf [
            2903617, 300618, 2790986, 792138, 2795082, 2893386, 2905674, 168545, 365153,
            954977, 366177, 956001, 962145, 2463333])
          (.leaf [
            2265705, 561769, 889449, 562793, 890473, 902761, 562794, 693866, 706154, 5713517,
            2666093, 2993773, 2669165, 5093997, 4048493]))
        (.branch
          (.leaf [
            2265714, 5706354, 5935730, 1513074, 2800242, 4494665, 3714469, 299593, 300617,
            632393, 796233, 4992612, 2659941, 3714661])
          (.leaf [
            2888297, 1849970, 1935781, 297541, 1149089, 1345697, 1673377, 1674401, 1680545,
            1640865, 133537, 4755876, 856484, 869796, 921729]))))
    (.branch
      (.branch
        (.leaf [
          5376385, 561709, 2897454, 67105, 655689, 657737, 655817, 657865, 655818, 657866,
          854474, 66849, 853281, 854337, 852297, 854345, 853409, 853417, 33225, 558541,
          3279297, 330177, 332225, 703913, 688585, 690633, 692685, 889025])
        (.branch
          (.leaf [
            3018946, 1987814, 131526, 3408326, 821697, 823745, 887073, 911649, 688457, 690505,
            262602, 2785606, 3014982, 3036486])
          (.leaf [
            3645894, 496070, 4865287, 531685, 826597, 835813, 2163942, 2589926, 525542,
            526566, 539878, 539911, 802055, 672007, 803079])))
      (.branch
        (.branch
          (.leaf [
            1247462, 4721190, 1753478, 3646022, 2630214, 3685958, 704904, 737836, 540232,
            1711648, 667168, 3683877, 2933285, 754216])
          (.leaf [
            770600, 755136, 771520, 774592, 4850120, 754120, 774600, 755232, 754222, 755246,
            771630, 564768, 673312, 437807, 656640]))
        (.branch
          (.leaf [
            754944, 787712, 262405, 524549, 656864, 787936, 1823200, 807392, 810464, 1573349,
            33256, 1704424, 786920, 525800])
          (.leaf [
            656872, 755176, 787944, 1720808, 803304, 1823208, 807400, 810472, 525768, 4752843,
            1704430, 1720814, 3678565, 3671400, 3678568])))))

/-- Ordered certificate data `cutsR0X4T6` for the quad cut6r0x4a case. -/
noncomputable def cutsR0X4T6 : List Nat := cutsR0X4T6Batch.toList
/-- Balanced list of cuts `cutsR0X4T7Batch` for the quad cut6r0x4a case. -/
noncomputable def cutsR0X4T7Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.leaf [
          3072290, 2732457, 2805161, 3945033, 4992610, 962146, 3072610, 2887268, 3846761,
          3060329, 3954281, 3069545, 3608173, 5934701, 3846765, 5945965, 2896498, 4825417,
          2297258, 2361866])
        (.leaf [
          963137, 399949, 2459970, 2197828, 527780, 1575428, 539149, 4108577, 4995684,
          3939906, 809540, 5714509, 4596329, 4891241, 4989545, 2007657, 2898546, 2734144,
          4593953, 2734496]))
      (.branch
        (.leaf [
          2734688, 2964064, 5066336, 4594281, 4987497, 629161, 2898530, 4597025, 2963520,
          4017216, 3606852, 2558474, 264706, 4098562, 958978, 2818441, 3514986, 688421,
          229765, 6029705])
        (.leaf [
          728652, 2895468, 1682757, 262537, 795017, 1417610, 963152, 2726209, 2461281,
          2297249, 2297441, 2297453, 1673345, 6031876, 970017, 626081, 637348, 952385, 952833,
          3313153, 4099585])))
    (.branch
      (.branch
        (.leaf [
          2725377, 6044164, 2020929, 955457, 1215809, 166210, 166402, 955906, 2734596,
          1854980, 631305, 795145, 806409, 1216010, 3780106, 4022788, 3038467, 5083331,
          1747560, 743024])
        (.leaf [
          2867459, 3031299, 4951297, 6000737, 3442817, 2918529, 2925697, 2926113, 2926116,
          2434177, 6072449, 935202, 2797794, 2855174, 2786883, 3016259, 3003984, 875814,
          709090, 938466]))
      (.branch
        (.leaf [
          1988066, 1990121, 2855106, 661730, 694498, 708834, 2938446, 2983491, 2855170,
          2229510, 2852102, 5935682, 6066760, 2229830, 2983494, 939299, 951875, 972355,
          1994307, 978499])
        (.leaf [
          979523, 698953, 928329, 939593, 961102, 689736, 698960, 701008, 1738339, 1738354,
          2734336, 4831490, 4659816, 4823656, 4037224, 4831848, 5093992, 462241, 2231777,
          910891, 3038659]))))

/-- Ordered certificate data `cutsR0X4T7` for the quad cut6r0x4a case. -/
noncomputable def cutsR0X4T7 : List Nat := cutsR0X4T7Batch.toList

theorem ok_r0_x4_t0 :
    validCell 20 30 moves L0 L1 4 0 cutsR0X4T0 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 4 0
    cutsR0X4T0Batch (by decide +kernel)
theorem ok_r0_x4_t1 :
    validCell 20 30 moves L0 L1 4 1 cutsR0X4T1 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 4 1
    cutsR0X4T1Batch (by decide +kernel)
theorem ok_r0_x4_t2 :
    validCell 20 30 moves L0 L1 4 2 cutsR0X4T2 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 4 2
    cutsR0X4T2Batch (by decide +kernel)
theorem ok_r0_x4_t3 :
    validCell 20 30 moves L0 L1 4 3 cutsR0X4T3 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 4 3
    cutsR0X4T3Batch (by decide +kernel)
theorem ok_r0_x4_t4 :
    validCell 20 30 moves L0 L1 4 4 cutsR0X4T4 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 4 4
    cutsR0X4T4Batch (by decide +kernel)
theorem ok_r0_x4_t5 :
    validCell 20 30 moves L0 L1 4 5 cutsR0X4T5 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 4 5
    cutsR0X4T5Batch (by decide +kernel)
theorem ok_r0_x4_t6 :
    validCell 20 30 moves L0 L1 4 6 cutsR0X4T6 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 4 6
    cutsR0X4T6Batch (by decide +kernel)
theorem ok_r0_x4_t7 :
    validCell 20 30 moves L0 L1 4 7 cutsR0X4T7 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 4 7
    cutsR0X4T7Batch (by decide +kernel)

end Sun273568.Quad.Prune6
