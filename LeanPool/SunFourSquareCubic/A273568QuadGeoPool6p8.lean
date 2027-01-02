/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p8 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool8` for the quad geo pool6p8 case. -/
noncomputable abbrev gPool6p8_pool8Part0000 : BasePool := (.leaf ⟨((6985, -2960, 3280), (400,
    -5687, -5984), (4400, 5216, -4663)), 1, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0001 : BasePool := (.leaf ⟨((2465, 4640, 6380), (7760,
    -223,
    -2836), (-1420, 6836, -4423)), 1, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0002 : BasePool := (.node gPool6p8_pool8Part0000
    gPool6p8_pool8Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0003 : BasePool := (.leaf ⟨((-2975, 6256, -4508), (-7360,
    -3745, -340), (-2300, 3892, 6919)), 1, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0004 : BasePool := (.leaf ⟨((-2345, 7816, 1312), (-1160,
    1015,
    -8120), (-7840, -2488, 809)), 1, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0005 : BasePool := (.node gPool6p8_pool8Part0003
    gPool6p8_pool8Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0006 : BasePool := (.node gPool6p8_pool8Part0002
    gPool6p8_pool8Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0007 : BasePool := (.leaf ⟨((6985, -1616, -4112),
    (-3760, 1865, -7120), (2320, 7888, 841)), 1, 6, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0008 : BasePool := (.leaf ⟨((-6913, -4084, 1960), (1484,
    1337, 8020), (-4280, 7060, -385)), 2, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0009 : BasePool := (.node gPool6p8_pool8Part0007
    gPool6p8_pool8Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0010 : BasePool := (.leaf ⟨((-7615, 680, -3140), (-328,
    7871, 2500), (3196, 2428, -7225)), 2, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0011 : BasePool := (.leaf ⟨((-7895, 2440, -160), (1928,
    5879,
    -5480), (-1504, -5272, -6185)), 2, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0012 : BasePool := (.node gPool6p8_pool8Part0010
    gPool6p8_pool8Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0013 : BasePool := (.node gPool6p8_pool8Part0009
    gPool6p8_pool8Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0014 : BasePool := (.node gPool6p8_pool8Part0006
    gPool6p8_pool8Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0015 : BasePool := (.leaf ⟨((-5855, 3760,
    4460), (3968, 7199, -860), (-4276, 1532, -6905)), 2, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0016 : BasePool := (.leaf ⟨((-2135, -1880,
    7760), (2728, -7721, -1120), (7504, 2272, 2615)), 2, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0017 : BasePool := (.node gPool6p8_pool8Part0015
    gPool6p8_pool8Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0018 : BasePool := (.leaf ⟨((-2873,
    2236, -7420), (-5764, 4673, 3640), (5180, 6440, -65)), 2, 1, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0019 : BasePool := (.leaf ⟨((-6215, -3356,
    4292), (-860, -5825, -5800), (5380, -4808, 4031)), 2, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0020 : BasePool := (.node gPool6p8_pool8Part0018
    gPool6p8_pool8Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0021 : BasePool := (.node gPool6p8_pool8Part0017
    gPool6p8_pool8Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0022 : BasePool := (.leaf ⟨((4735, -5960, -3220), (5800,
    1537,
    5684), (-3500, -5516, 5063)), 2, 6, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0023 : BasePool := (.leaf ⟨((3593, -6776, 3080), (6776,
    4393,
    1760), (-3080, 1760, 7465)), 3, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0024 : BasePool := (.node gPool6p8_pool8Part0022
    gPool6p8_pool8Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0025 : BasePool := (.leaf ⟨((7585, -1420, -2960), (2708,
    6919,
    3620), (1856, -4292, 6815)), 3, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0026 : BasePool := (.leaf ⟨((55,
    8240, 640), (3632, -599, 7400), (7424, 232, -3625)), 3, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0027 : BasePool := (.node gPool6p8_pool8Part0025
    gPool6p8_pool8Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0028 : BasePool := (.node gPool6p8_pool8Part0024
    gPool6p8_pool8Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0029 : BasePool := (.node gPool6p8_pool8Part0021
    gPool6p8_pool8Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0030 : BasePool := (.node gPool6p8_pool8Part0014
    gPool6p8_pool8Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0031 : BasePool := (.leaf ⟨((4345, -1540, -6860), (5348,
    -4511, 4400), (-4564, -6752, -1375)), 3, 1, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0032 : BasePool := (.leaf ⟨((-55, 7360, -3760), (-6976,
    1975,
    3968), (4432, 3200, 6199)), 3, 3, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0033 : BasePool := (.node gPool6p8_pool8Part0031
    gPool6p8_pool8Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0034 : BasePool := (.leaf ⟨((7295, -3860, 440), (3884,
    7225,
    -1012), (88, 1100, 8191)), 3, 3, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0035 : BasePool := (.leaf ⟨((-6017, 3500, 4456), (340,
    -6265,
    5380), (5656, 4100, 4417)), 3, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0036 : BasePool := (.node gPool6p8_pool8Part0034
    gPool6p8_pool8Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0037 : BasePool := (.node gPool6p8_pool8Part0033
    gPool6p8_pool8Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0038 : BasePool := (.leaf ⟨((-2111, 4280, 6748), (-4648,
    -6335, 2564), (6500, -3140, 4025)), 3, 3, 13,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0039 : BasePool := (.leaf ⟨((6817, -556, -4640), (-4556,
    -2617, -6380), (-1040, 7820, -2465)), 3, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0040 : BasePool := (.node gPool6p8_pool8Part0038
    gPool6p8_pool8Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0041 : BasePool := (.leaf ⟨((-2345, -7840, -1160), (1312,
    809,
    -8120), (7816, -2488, 1015)), 3, 4, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0042 : BasePool := (.leaf ⟨((1025, 5032, 6476), (1000,
    6401,
    -5132), (-8140, 1420, 185)), 3, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0043 : BasePool := (.node gPool6p8_pool8Part0041
    gPool6p8_pool8Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0044 : BasePool := (.node gPool6p8_pool8Part0040
    gPool6p8_pool8Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0045 : BasePool := (.node gPool6p8_pool8Part0037
    gPool6p8_pool8Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0046 : BasePool := (.leaf ⟨((-4705, -764, 6752), (5660,
    -4985,
    3380), (3760, 6548, 3361)), 3, 6, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0047 : BasePool := (.leaf ⟨((3385, 6020, 4540), (1340,
    4417,
    -6856), (-7420, 3544, 833)), 3, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0048 : BasePool := (.node gPool6p8_pool8Part0046
    gPool6p8_pool8Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0049 : BasePool := (.leaf ⟨((-6185, 5480, 160), (2920,
    3497,
    -6896), (-4640, -5104, -4553)), 3, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0050 : BasePool := (.leaf ⟨((7735, -2464, 1552), (1760,
    7465,
    3080), (-2320, -2552, 7511)), 3, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0051 : BasePool := (.node gPool6p8_pool8Part0049
    gPool6p8_pool8Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0052 : BasePool := (.node gPool6p8_pool8Part0048
    gPool6p8_pool8Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0053 : BasePool := (.leaf ⟨((6265, 4100, -3500), (-5380,
    4417,
    -4456), (-340, 5656, 6017)), 3, 6,
    12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0054 : BasePool := (.leaf ⟨((7615, 1532, 2824), (-580,
    7801,
    -2668), (-3160, 2260, 7295)), 3, 6, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0055 : BasePool := (.node gPool6p8_pool8Part0053
    gPool6p8_pool8Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0056 : BasePool := (.leaf ⟨((-4985, -2500, 6100), (5860,
    1823,
    5536), (-3020, 7664, 673)), 3, 6, 13,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0057 : BasePool := (.leaf ⟨((4255, 7076, -368), (5060,
    -3335,
    -5620), (-4960, 2668, -6049)), 3, 6, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0058 : BasePool := (.node gPool6p8_pool8Part0056
    gPool6p8_pool8Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0059 : BasePool := (.node gPool6p8_pool8Part0055
    gPool6p8_pool8Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0060 : BasePool := (.node gPool6p8_pool8Part0052
    gPool6p8_pool8Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0061 : BasePool := (.node gPool6p8_pool8Part0045
    gPool6p8_pool8Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0062 : BasePool := (.node gPool6p8_pool8Part0030
    gPool6p8_pool8Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0063 : BasePool := (.leaf ⟨((-4871, 6572, -1180), (6220,
    3935,
    -3760), (-2428, -3104, -7265)), 4, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0064 : BasePool := (.leaf ⟨((-2785, -6980, -3440), (3812,
    -4409,
    5860), (-6784, 388, 4705)), 4, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0065 : BasePool := (.node gPool6p8_pool8Part0063
    gPool6p8_pool8Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0066 : BasePool := (.leaf ⟨((-7841, 2612, 80), (-2260,
    -6905,
    3940), (1312, 3716, 7265)), 4, 1, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0067 : BasePool := (.leaf ⟨((-6401, -1000, 5132), (-5032,
    -1025,
    -6476), (1420, -8140, 185)), 4, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0068 : BasePool := (.node gPool6p8_pool8Part0066
    gPool6p8_pool8Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0069 : BasePool := (.node gPool6p8_pool8Part0065
    gPool6p8_pool8Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0070 : BasePool := (.leaf ⟨((2807, 5800, 5176),
    (-6680, -1015, 4760), (3976, -5800, 4343)), 4, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0071 : BasePool := (.leaf ⟨((-4577, -6880, 164), (-3760,
    2335, -6980), (5764, -3940, -4423)), 4, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0072 : BasePool := (.node gPool6p8_pool8Part0070
    gPool6p8_pool8Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0073 : BasePool := (.leaf ⟨((-1535, 140, 8120),
    (-7756, 2425, -1508), (-2408, -7900, -319)), 4, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0074 : BasePool := (.leaf ⟨((8105, -1040, 1240),
    (1616, 5545, -5912), (-88, 6040, 5641)), 4, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0075 : BasePool := (.node gPool6p8_pool8Part0073
    gPool6p8_pool8Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0076 : BasePool := (.node gPool6p8_pool8Part0072
    gPool6p8_pool8Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0077 : BasePool := (.node gPool6p8_pool8Part0069
    gPool6p8_pool8Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0078 : BasePool := (.leaf ⟨((-1505, 8060, 1040), (-4004,
    185,
    -7228), (-7072, -1820, 3871)), 4, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0079 : BasePool := (.leaf ⟨((8135, 724, -1268), (-1460,
    3935,
    -7120), (-20, 7232, 4001)), 4, 5, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0080 : BasePool := (.node gPool6p8_pool8Part0078
    gPool6p8_pool8Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0081 : BasePool := (.leaf ⟨((4735, -5800, 3500), (-5960,
    -1537, 5516), (-3220, -5684, -5063)), 4, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0082 : BasePool := (.leaf ⟨((-3335, -7540, -580), (5620,
    -2047, -5704), (5060, -2696, 5953)), 4, 6, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0083 : BasePool := (.node gPool6p8_pool8Part0081
    gPool6p8_pool8Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0084 : BasePool := (.node gPool6p8_pool8Part0080
    gPool6p8_pool8Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0085 : BasePool := (.leaf ⟨((6905, 556, -4508), (-140,
    8225,
    800), (4540, -592, 6881)), 4, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0086 : BasePool := (.leaf ⟨((3415, 6152, -4336), (-6920,
    4439,
    848), (2960, 3280, 6985)), 4, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0087 : BasePool := (.node gPool6p8_pool8Part0085
    gPool6p8_pool8Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0088 : BasePool := (.leaf ⟨((-4225, -2696, -6572), (2360,
    -7745, 1660), (-6700, -1028, 4729)), 4, 6, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0089 : BasePool := (.leaf ⟨((1015, -8120, 1160), (-1160,
    1015,
    8120), (-8120, -1160, -1015)), 2, 0, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0090 : BasePool := (.node gPool6p8_pool8Part0088
    gPool6p8_pool8Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0091 : BasePool := (.node gPool6p8_pool8Part0087
    gPool6p8_pool8Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0092 : BasePool := (.node gPool6p8_pool8Part0084
    gPool6p8_pool8Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0093 : BasePool := (.node gPool6p8_pool8Part0077
    gPool6p8_pool8Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0094 : BasePool := (.leaf ⟨((-1805, 5890, 5510), (-2090,
    -5795, 5510), (7790, -190,
    2755)), 2, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0095 : BasePool := (.leaf ⟨((-6525, 2610, 4350), (522,
    7395,
    -3654), (-5046, -2610, -6003)),
    0, 2, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0096 : BasePool := (.node gPool6p8_pool8Part0094
    gPool6p8_pool8Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0097 : BasePool := (.leaf ⟨((-6525, -2610, -4350), (-4698,
    435, 6786), (-1914, 7830,
    -1827)), 0, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0098 : BasePool := (.leaf ⟨((-3135, 6840, -3420), (-1368,
    3135, 7524), (7524, 3420, -57)),
    0, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0099 : BasePool := (.node gPool6p8_pool8Part0097
    gPool6p8_pool8Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0100 : BasePool := (.node gPool6p8_pool8Part0096
    gPool6p8_pool8Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0101 : BasePool := (.leaf ⟨((-377, 3364, -7540), (8236,
    -377,
    -580), (-580, -7540,
    -3335)), 2, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0102 : BasePool := (.leaf ⟨((1235, 4750, 6650), (6650,
    3325,
    -3610), (-4750, 5890, -3325)),
    3, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0103 : BasePool := (.node gPool6p8_pool8Part0101
    gPool6p8_pool8Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0104 : BasePool := (.leaf ⟨((-969, 8208, 0), (-8208, -969,
    0),
    (0, 0, 8265)), 0, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0105 : BasePool := (.leaf ⟨((-3625, 7424, 232), (4640,
    2465,
    -6380), (-5800, -2668, -5249)), 2, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0106 : BasePool := (.node gPool6p8_pool8Part0104
    gPool6p8_pool8Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0107 : BasePool := (.node gPool6p8_pool8Part0103
    gPool6p8_pool8Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0108 : BasePool := (.node gPool6p8_pool8Part0100
    gPool6p8_pool8Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0109 : BasePool := (.leaf ⟨((3059, -1330, 7562), (-3838,
    -7315, 266), (6650, -3610, -3325)),
    1, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0110 : BasePool := (.leaf ⟨((3325, 4750, -5890), (6878,
    -4579,
    190), (-3154, -4978, -5795)), 2, 4,
    0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0111 : BasePool := (.node gPool6p8_pool8Part0109
    gPool6p8_pool8Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0112 : BasePool := (.leaf ⟨((-1805, -6346, 4978), (-5510,
    -2755, -5510), (5890, -4522, -3629)),
    3, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0113 : BasePool := (.leaf ⟨((2825, -2360, 7400), (-7640,
    575,
    3100), (-1400, -7900, -1985)), 3, 0,
    13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0114 : BasePool := (.node gPool6p8_pool8Part0112
    gPool6p8_pool8Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0115 : BasePool := (.node gPool6p8_pool8Part0111
    gPool6p8_pool8Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0116 : BasePool := (.leaf ⟨((3591, 3420, 6612), (-5700,
    5985,
    0), (-4788, -4560, 4959)),
    0, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0117 : BasePool := (.leaf ⟨((-8225, 140, 800), (-140, 7775,
    -2800), (-800, -2800, -7735)), 4, 0, 3,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0118 : BasePool := (.node gPool6p8_pool8Part0116
    gPool6p8_pool8Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0119 : BasePool := (.leaf ⟨((-3357, -6390, 4026), (-1974,
    4995, 6282), (-7290, 1590, -3555)), 0, 3,
    8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0120 : BasePool := (.leaf ⟨((3885, 270, 7290), (7074,
    -2157,
    -3690), (1782, 7974, -1245)), 0, 4, 19,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0121 : BasePool := (.node gPool6p8_pool8Part0119
    gPool6p8_pool8Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0122 : BasePool := (.node gPool6p8_pool8Part0118
    gPool6p8_pool8Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0123 : BasePool := (.node gPool6p8_pool8Part0115
    gPool6p8_pool8Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0124 : BasePool := (.node gPool6p8_pool8Part0108
    gPool6p8_pool8Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0125 : BasePool := (.node gPool6p8_pool8Part0093
    gPool6p8_pool8Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0126 : BasePool := (.node gPool6p8_pool8Part0062
    gPool6p8_pool8Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0127 : BasePool := (.leaf ⟨((-4365, -1110, -6930), (-3690,
    -6579, 3378), (-5970, 4878, 2979)), 0, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0128 : BasePool := (.leaf ⟨((-1485, 4050, 7050), (2190,
    7101,
    -3618), (-7830, 1218, -2349)), 0, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0129 : BasePool := (.node gPool6p8_pool8Part0127
    gPool6p8_pool8Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0130 : BasePool := (.leaf ⟨((855, 6840, -4560), (-7752,
    -855, -2736), (-2736, 4560, 6327)), 0, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0131 : BasePool := (.leaf ⟨((3135, -1368, 7524), (6840,
    -3135,
    -3420), (3420, 7524, -57)), 0, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0132 : BasePool := (.node gPool6p8_pool8Part0130
    gPool6p8_pool8Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0133 : BasePool := (.node gPool6p8_pool8Part0129
    gPool6p8_pool8Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0134 : BasePool := (.leaf ⟨((-8189, 1102, 190), (-190,
    -2755, 7790), (1102, 7714, 2755)), 1, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0135 : BasePool := (.leaf ⟨((1501, 8018, -1330), (-7790,
    1805,
    2090), (2318, 874, 7885)), 4, 1, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0136 : BasePool := (.node gPool6p8_pool8Part0134
    gPool6p8_pool8Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0137 : BasePool := (.leaf ⟨((2015, -6100, -5200), (6700,
    4225,
    -2360), (4400, -3640, 5975)), 1, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0138 : BasePool := (.leaf ⟨((5575, -140, 6100), (5860,
    2425,
    -5300),
    (-1700, 7900, 1735)), 1, 0, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0139 : BasePool := (.node gPool6p8_pool8Part0137
    gPool6p8_pool8Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0140 : BasePool := (.node gPool6p8_pool8Part0136
    gPool6p8_pool8Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0141 : BasePool := (.node gPool6p8_pool8Part0133
    gPool6p8_pool8Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0142 : BasePool := (.leaf ⟨((1505, -8060, -1040),
    (-8060, -1345, -1240), (1040, 1240, -8105)), 4, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0143 : BasePool := (.leaf ⟨((4985, -1100, -6500),
    (-2500, 7225, -3140), (6100, 3860, 4025)), 4, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0144 : BasePool := (.node gPool6p8_pool8Part0142
    gPool6p8_pool8Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0145 : BasePool := (.leaf ⟨((-2115, 1590,
    7830), (-1098, 7965, -1914), (-7914, -1530, -1827)), 0, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0146 : BasePool := (.leaf ⟨((-3123, -4890,
    5886), (-3114, -4995, -5802), (6990, -4410, 45)), 0, 2, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0147 : BasePool := (.node gPool6p8_pool8Part0145
    gPool6p8_pool8Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0148 : BasePool := (.node gPool6p8_pool8Part0144
    gPool6p8_pool8Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0149 : BasePool := (.leaf ⟨((-6435, -4410, -2730), (4998,
    -6435, -1386), (-1386, -2730, 7677)), 0, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0150 : BasePool := (.leaf ⟨((-915, -6930, 4410), (-6174,
    3507,
    4230), (-5418, -2826, -5565)), 0, 4, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0151 : BasePool := (.node gPool6p8_pool8Part0149
    gPool6p8_pool8Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0152 : BasePool := (.leaf ⟨((1485, -3210, 7470), (-4950,
    -6381, -1758), (6450, -4158, -3069)), 0, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0153 : BasePool := (.leaf ⟨((-6525, -4698, 1914), (1110,
    -4365, -6930), (4950, -5214, 4077)), 0, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0154 : BasePool := (.node gPool6p8_pool8Part0152
    gPool6p8_pool8Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0155 : BasePool := (.node gPool6p8_pool8Part0151
    gPool6p8_pool8Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0156 : BasePool := (.node gPool6p8_pool8Part0148
    gPool6p8_pool8Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0157 : BasePool := (.node gPool6p8_pool8Part0141
    gPool6p8_pool8Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0158 : BasePool := (.leaf ⟨((-3385, -7540, 20), (-5524,
    2465,
    -5632), (5132, -2320,
    -6049)), 1, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0159 : BasePool := (.leaf ⟨((-3871, 1040, 7228), (7072,
    -1505,
    4004), (1820, 8060, -185)),
    2, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0160 : BasePool := (.node gPool6p8_pool8Part0158
    gPool6p8_pool8Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0161 : BasePool := (.leaf ⟨((-2345, 3776, -6968), (-7040,
    2345, 3640), (3640, 6968, 2551)),
    3, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0162 : BasePool := (.leaf ⟨((2233, 6380, -4756), (7660,
    -385,
    3080), (2156, -5240, -6017)), 4, 2,
    15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0163 : BasePool := (.node gPool6p8_pool8Part0161
    gPool6p8_pool8Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0164 : BasePool := (.node gPool6p8_pool8Part0160
    gPool6p8_pool8Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0165 : BasePool := (.leaf ⟨((2335, -7840, -1180), (976,
    1505,
    -8068), (7868, 2140,
    1351)), 4, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0166 : BasePool := (.leaf ⟨((-5215, 640, -6380), (6160,
    2783,
    -4756), (1780, -7756,
    -2233)), 4, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0167 : BasePool := (.node gPool6p8_pool8Part0165
    gPool6p8_pool8Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0168 : BasePool := (.leaf ⟨((-6061, -5510, -1102), (1102,
    -2755, 7714), (-5510,
    5510, 2755)), 3, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0169 : BasePool := (.leaf ⟨((855, -6840, -4560), (-6840,
    -3135, 3420), (-4560, 3420,
    -5985)), 0, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0170 : BasePool := (.node gPool6p8_pool8Part0168
    gPool6p8_pool8Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0171 : BasePool := (.node gPool6p8_pool8Part0167
    gPool6p8_pool8Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0172 : BasePool := (.node gPool6p8_pool8Part0164
    gPool6p8_pool8Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0173 : BasePool := (.leaf ⟨((-5985, -3420, -4560), (-3420,
    -3135,
    6840), (-4560, 6840, 855)), 0, 0, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0174 : BasePool := (.leaf ⟨((6003, 3654, 4350), (-2610,
    7395,
    -2610),
    (-5046, 522, 6525)), 0, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0175 : BasePool := (.node gPool6p8_pool8Part0173
    gPool6p8_pool8Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0176 : BasePool := (.leaf ⟨((435, -6786, -4698), (7830,
    1827,
    -1914),
    (2610, -4350, 6525)), 0, 5, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0177 : BasePool := (.leaf ⟨((-6327, 4560, 2736), (2736,
    -855,
    7752), (4560,
    6840, -855)), 0, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0178 : BasePool := (.node gPool6p8_pool8Part0176
    gPool6p8_pool8Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0179 : BasePool := (.node gPool6p8_pool8Part0175
    gPool6p8_pool8Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0180 : BasePool := (.leaf ⟨((3335, 2668, 7076), (580,
    -7801,
    2668),
    (7540, -580, -3335)), 3, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0181 : BasePool := (.leaf ⟨((-6525, 1110, 4950), (4350,
    -2925,
    6390), (2610,
    7650, 1725)), 0, 0, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0182 : BasePool := (.node gPool6p8_pool8Part0180
    gPool6p8_pool8Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0183 : BasePool := (.leaf ⟨((-4617, 6840, -456), (-456,
    -855,
    -8208), (-6840,
    -4560, 855)), 0, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0184 : BasePool := (.leaf ⟨((-1485, -990, 8070), (-90,
    8205,
    990), (-8130, 90,
    -1485)), 0, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0185 : BasePool := (.node gPool6p8_pool8Part0183
    gPool6p8_pool8Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0186 : BasePool := (.node gPool6p8_pool8Part0182
    gPool6p8_pool8Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0187 : BasePool := (.node gPool6p8_pool8Part0179
    gPool6p8_pool8Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0188 : BasePool := (.node gPool6p8_pool8Part0172
    gPool6p8_pool8Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0189 : BasePool := (.node gPool6p8_pool8Part0157
    gPool6p8_pool8Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0190 : BasePool := (.leaf ⟨((-4883, 6194, 2470),
    (494, -2717, 7790), (6650, 4750, 1235)), 3, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0191 : BasePool := (.leaf ⟨((2717, 7106, -3230), (-7106,
    3667, 2090), (3230, 2090, 7315)), 2, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0192 : BasePool := (.node gPool6p8_pool8Part0190
    gPool6p8_pool8Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0193 : BasePool := (.leaf ⟨((4985, -1660, 6380), (3020,
    -6535, -4060), (5860, 4780, -3335)), 1, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0194 : BasePool := (.leaf ⟨((1535, 8120, 140), (-4760,
    1015,
    -6680), (-6580, 1160, 4865)), 1, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0195 : BasePool := (.node gPool6p8_pool8Part0193
    gPool6p8_pool8Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0196 : BasePool := (.node gPool6p8_pool8Part0192
    gPool6p8_pool8Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0197 : BasePool := (.leaf ⟨((-2465, -7760, -1420),
    (-2320, 2135, -7640), (7540, -1880, -2815)), 2, 0, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0198 : BasePool := (.leaf ⟨((-3415, 6920, -2960),
    (7160, 1985, -3620), (-2320, -4060, -6815)), 2, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0199 : BasePool := (.node gPool6p8_pool8Part0197
    gPool6p8_pool8Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0200 : BasePool := (.leaf ⟨((-435, -3870,
    7290), (2610, 6861, 3798), (-7830, 2502, 861)), 0, 5, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0201 : BasePool := (.leaf ⟨((5715, 2610, 5370),
    (4830, 2349, -6282), (-3510, 7482, 99)), 0, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0202 : BasePool := (.node gPool6p8_pool8Part0200
    gPool6p8_pool8Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0203 : BasePool := (.node gPool6p8_pool8Part0199
    gPool6p8_pool8Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0204 : BasePool := (.node gPool6p8_pool8Part0196
    gPool6p8_pool8Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0205 : BasePool := (.leaf ⟨((319,
    -4060, 7192), (-1508, -7105, -3944), (8120, -1160, -1015)), 3, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0206 : BasePool := (.leaf ⟨((2115,
    -1590, -7830), (-6990, 3555, -2610), (3870, 7290, -435)), 0, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0207 : BasePool := (.node gPool6p8_pool8Part0205
    gPool6p8_pool8Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0208 : BasePool := (.leaf ⟨((4883,
    494, 6650), (6194, 2717, -4750), (-2470, 7790, 1235)), 1, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0209 : BasePool := (.leaf ⟨((-5795, 5890,
    -190), (5662, 5491, -2470), (-1634, -1862, -7885)), 2, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0210 : BasePool := (.node gPool6p8_pool8Part0208
    gPool6p8_pool8Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0211 : BasePool := (.node gPool6p8_pool8Part0207
    gPool6p8_pool8Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0212 : BasePool := (.leaf ⟨((1235, -2470, -7790), (6422,
    -4579, 2470), (-5054, -6422, 1235)), 2, 1, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0213 : BasePool := (.leaf ⟨((1235, -190, 8170), (-7714,
    -2755,
    1102), (2698, -7790, -589)), 2, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0214 : BasePool := (.node gPool6p8_pool8Part0212
    gPool6p8_pool8Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0215 : BasePool := (.leaf ⟨((2815, 7540, -1880), (-1420,
    2465,
    7760), (7640, -2320, 2135)), 1, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0216 : BasePool := (.leaf ⟨((-4865, 4340, 5080), (-1780,
    5215,
    -6160), (-6440, -4720, -2135)), 3, 0, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0217 : BasePool := (.node gPool6p8_pool8Part0215
    gPool6p8_pool8Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0218 : BasePool := (.node gPool6p8_pool8Part0214
    gPool6p8_pool8Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0219 : BasePool := (.node gPool6p8_pool8Part0211
    gPool6p8_pool8Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0220 : BasePool := (.node gPool6p8_pool8Part0204
    gPool6p8_pool8Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0221 : BasePool := (.leaf ⟨((-6045, -3510, -4410), (-4698,
    -435, 6786), (-3114, 7470,
    -1677)), 0, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0222 : BasePool := (.leaf ⟨((-5139, -5970, -2502), (5310,
    -5715, 2730), (-3702, 90,
    7389)), 0, 2, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0223 : BasePool := (.node gPool6p8_pool8Part0221
    gPool6p8_pool8Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0224 : BasePool := (.leaf ⟨((-2825, -1400, -7640), (-2552,
    -7511, 2320), (-7336,
    3152, 2135)), 1, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0225 : BasePool := (.leaf ⟨((-2233, 956, 7900), (6844,
    4417,
    1400), (-4060, 6920,
    -1985)), 2, 1, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0226 : BasePool := (.node gPool6p8_pool8Part0224
    gPool6p8_pool8Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0227 : BasePool := (.node gPool6p8_pool8Part0223
    gPool6p8_pool8Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0228 : BasePool := (.leaf ⟨((-1033, -8200, -56), (8120,
    -1015,
    -1160),
    (1144, -200, 8183)), 2, 3, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0229 : BasePool := (.leaf ⟨((-1849, -6268, -5060), (-5660,
    4705, -3760),
    (5732, 2624, -5345)), 2, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0230 : BasePool := (.node gPool6p8_pool8Part0228
    gPool6p8_pool8Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0231 : BasePool := (.leaf ⟨((-2143, -4876, -6320), (-6124,
    -3193,
    4540), (-5120, 5860, -2785)), 2, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0232 : BasePool := (.leaf ⟨((673, 4736, -6740), (-1264,
    -6623,
    -4780), (-8140, 1420, 185)), 3, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0233 : BasePool := (.node gPool6p8_pool8Part0231
    gPool6p8_pool8Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0234 : BasePool := (.node gPool6p8_pool8Part0230
    gPool6p8_pool8Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0235 : BasePool := (.node gPool6p8_pool8Part0227
    gPool6p8_pool8Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0236 : BasePool := (.leaf ⟨((5345, 4768,
    4124), (-3760, 6751, -2932), (-5060, 20, 6535)), 3, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0237 : BasePool := (.leaf ⟨((-2785, -3440, 6980),
    (1760, 6943, 4124), (-7580, 2876, -1607)), 3, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0238 : BasePool := (.node gPool6p8_pool8Part0236
    gPool6p8_pool8Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0239 : BasePool := (.leaf ⟨((-2695, -7052,
    -3364), (6860, -3839, 2552), (-3740, -1960, 7105)), 3, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0240 : BasePool := (.leaf ⟨((5985, -1596,
    -5472), (-3420, -7353, -1596), (-4560, 3420, -5985)), 0, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0241 : BasePool := (.node gPool6p8_pool8Part0239
    gPool6p8_pool8Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0242 : BasePool := (.node gPool6p8_pool8Part0238
    gPool6p8_pool8Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0243 : BasePool := (.leaf ⟨((1235, 190, 8170), (2470,
    -7885,
    -190), (7790, 2470, -1235)), 4, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0244 : BasePool := (.leaf ⟨((3135,
    3420, 6840), (3420, -7239, 2052), (6840, 2052, -4161)), 0, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0245 : BasePool := (.node gPool6p8_pool8Part0243
    gPool6p8_pool8Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0246 : BasePool := (.leaf ⟨((-855,
    456, -8208), (-6840, -4617, 456), (-4560, 6840, 855)), 0, 6, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0247 : BasePool := (.leaf ⟨((-2465, -2320,
    7540), (-7888, 841, -2320), (-116, -7888, -2465)), 3, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0248 : BasePool := (.node gPool6p8_pool8Part0246
    gPool6p8_pool8Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0249 : BasePool := (.node gPool6p8_pool8Part0245
    gPool6p8_pool8Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0250 : BasePool := (.node gPool6p8_pool8Part0242
    gPool6p8_pool8Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0251 : BasePool := (.node gPool6p8_pool8Part0235
    gPool6p8_pool8Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0252 : BasePool := (.node gPool6p8_pool8Part0220
    gPool6p8_pool8Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0253 : BasePool := (.node gPool6p8_pool8Part0189
    gPool6p8_pool8Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0254 : BasePool := (.node gPool6p8_pool8Part0126
    gPool6p8_pool8Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0255 : BasePool := (.leaf ⟨((6061, -3002, -4750), (5510,
    1805,
    5890), (-1102, -7486,
    3325)), 2, 1, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0256 : BasePool := (.leaf ⟨((57, -7524, -3420), (3420,
    3135,
    -6840), (7524, -1368, 3135)),
    0, 1, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0257 : BasePool := (.node gPool6p8_pool8Part0255
    gPool6p8_pool8Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0258 : BasePool := (.leaf ⟨((4995, 4410, -4890), (990,
    5565,
    6030), (6510, -4230, 2835)),
    0, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0259 : BasePool := (.leaf ⟨((-1827, -1914, 7830), (-1530,
    7965, 1590), (-7914, -1098, -2115)), 0,
    4, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0260 : BasePool := (.node gPool6p8_pool8Part0258
    gPool6p8_pool8Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0261 : BasePool := (.node gPool6p8_pool8Part0257
    gPool6p8_pool8Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0262 : BasePool := (.leaf ⟨((-4617, -456, 6840), (-6840,
    855,
    -4560), (-456, -8208,
    -855)), 0, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0263 : BasePool := (.leaf ⟨((1235, -2470, 7790), (6422,
    -4579,
    -2470), (5054, 6422, 1235)),
    1, 1, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0264 : BasePool := (.node gPool6p8_pool8Part0262
    gPool6p8_pool8Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0265 : BasePool := (.leaf ⟨((621, 6678, -4830), (8022, 621,
    1890), (1890, -4830, -6435)),
    0, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0266 : BasePool := (.leaf ⟨((185, 6740, -4780), (6020,
    -3385,
    -4540), (-5660, -3380, -4985)), 1,
    0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0267 : BasePool := (.node gPool6p8_pool8Part0265
    gPool6p8_pool8Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0268 : BasePool := (.node gPool6p8_pool8Part0264
    gPool6p8_pool8Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0269 : BasePool := (.node gPool6p8_pool8Part0261
    gPool6p8_pool8Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0270 : BasePool := (.leaf ⟨((-6905, 3940, 2260), (-140,
    -4295,
    7060), (4540,
    5860, 3655)), 1, 0, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0271 : BasePool := (.leaf ⟨((2345, -1160, -7840), (3640,
    -7105, 2140), (-7040,
    -4060, -1505)), 3, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0272 : BasePool := (.node gPool6p8_pool8Part0270
    gPool6p8_pool8Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0273 : BasePool := (.leaf ⟨((2349, 7482, -2610), (6282,
    -99,
    5370), (4830,
    -3510, -5715)), 0, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0274 : BasePool := (.leaf ⟨((-1053, -354, 8190), (-7650,
    -2925, -1110), (2946,
    -7722, 45)), 0, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0275 : BasePool := (.node gPool6p8_pool8Part0273
    gPool6p8_pool8Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0276 : BasePool := (.node gPool6p8_pool8Part0272
    gPool6p8_pool8Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0277 : BasePool := (.leaf ⟨((-4995, -6066, 2562), (2190,
    -4563,
    -6534), (6210, -3270, 4365)), 0, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0278 : BasePool := (.leaf ⟨((915, 6930, -4410), (-6930,
    -1731,
    -4158), (-4410, 4158, 5619)), 0, 5, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0279 : BasePool := (.node gPool6p8_pool8Part0277
    gPool6p8_pool8Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0280 : BasePool := (.leaf ⟨((-2925, 5454, 5478), (4350,
    6003, -3654), (-6390, 1590, -4995)), 0, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0281 : BasePool := (.leaf ⟨((5887, -1160, -5684), (4280,
    6335,
    3140), (3916, -5180, 5113)), 1, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0282 : BasePool := (.node gPool6p8_pool8Part0280
    gPool6p8_pool8Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0283 : BasePool := (.node gPool6p8_pool8Part0279
    gPool6p8_pool8Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0284 : BasePool := (.node gPool6p8_pool8Part0276
    gPool6p8_pool8Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0285 : BasePool := (.node gPool6p8_pool8Part0269
    gPool6p8_pool8Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0286 : BasePool := (.leaf ⟨((-1535,
    -8120, -140), (2408, -319, -7900), (7756, -1508, 2425)), 1, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0287 : BasePool := (.leaf ⟨((-2311, -1348,
    -7820), (-7580, 2785, 1760), (2348, 7664, -2015)), 2, 1, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0288 : BasePool := (.node gPool6p8_pool8Part0286
    gPool6p8_pool8Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0289 : BasePool := (.leaf ⟨((3137, 316,
    7640), (2684, 7687, -1420), (-7160, 3020, 2815)), 3, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0290 : BasePool := (.leaf ⟨((-3625, 5800, 4640),
    (-6488, 41, -5120), (-3616, -5888, 4535)), 3, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0291 : BasePool := (.node gPool6p8_pool8Part0289
    gPool6p8_pool8Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0292 : BasePool := (.node gPool6p8_pool8Part0288
    gPool6p8_pool8Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0293 : BasePool := (.leaf ⟨((-3625,
    1000, -7360), (232, 8201, 1000), (7424, 232, -3625)), 3, 1, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0294 : BasePool := (.leaf ⟨((6017, 4456,
    3500), (5656, -4417, -4100), (-340, 5380, -6265)), 3, 1, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0295 : BasePool := (.node gPool6p8_pool8Part0293
    gPool6p8_pool8Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0296 : BasePool := (.leaf ⟨((-1375,
    -6860, 4400), (-4564, 4345, 5348), (-6752, -1540, -4511)), 3, 2, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0297 : BasePool := (.leaf ⟨((3713, -20,
    -7384), (6740, 3385, 3380), (3016, -7540, 1537)), 3, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0298 : BasePool := (.node gPool6p8_pool8Part0296
    gPool6p8_pool8Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0299 : BasePool := (.node gPool6p8_pool8Part0295
    gPool6p8_pool8Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0300 : BasePool := (.node gPool6p8_pool8Part0292
    gPool6p8_pool8Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0301 : BasePool := (.leaf ⟨((-8135, 860, 1180), (-580,
    -8033,
    1856), (1340, 1744, 7967)), 3, 5, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0302 : BasePool := (.leaf ⟨((6217, 5120, 1856), (5120,
    -4535,
    -4640), (-1856, 4640, -6583)), 4, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0303 : BasePool := (.node gPool6p8_pool8Part0301
    gPool6p8_pool8Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0304 : BasePool := (.leaf ⟨((1721, -1340, 7972), (-7228,
    -3905, 904), (3620, -7160, -1985)), 4, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0305 : BasePool := (.leaf ⟨((2815, 5720, -5260), (1880,
    4927,
    6364), (7540, -3364, 377)), 4, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0306 : BasePool := (.node gPool6p8_pool8Part0304
    gPool6p8_pool8Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0307 : BasePool := (.node gPool6p8_pool8Part0303
    gPool6p8_pool8Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0308 : BasePool := (.leaf ⟨((-435, 2610, 7830), (2610,
    -7395,
    2610), (7830, 2610, -435)), 0, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0309 : BasePool := (.leaf ⟨((-2465, -6380, 4640), (2668,
    -5249, -5800), (7424, -232, 3625)), 2, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0310 : BasePool := (.node gPool6p8_pool8Part0308
    gPool6p8_pool8Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0311 : BasePool := (.leaf ⟨((-3325, 5890, -4750), (-3610,
    3325, 6650), (6650, 4750, 1235)), 3, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0312 : BasePool := (.leaf ⟨((-7885, -2318, -874), (1330,
    -1501, -8018), (2090, -7790, 1805)), 3, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0313 : BasePool := (.node gPool6p8_pool8Part0311
    gPool6p8_pool8Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0314 : BasePool := (.node gPool6p8_pool8Part0310
    gPool6p8_pool8Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0315 : BasePool := (.node gPool6p8_pool8Part0307
    gPool6p8_pool8Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0316 : BasePool := (.node gPool6p8_pool8Part0300
    gPool6p8_pool8Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0317 : BasePool := (.node gPool6p8_pool8Part0285
    gPool6p8_pool8Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0318 : BasePool := (.leaf ⟨((-7315, 3610, -1330), (3610,
    5453,
    -5054), (-1330, -5054,
    -6403)), 3, 6, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0319 : BasePool := (.leaf ⟨((-3135, -6840, 3420), (1368,
    3135,
    7524), (-7524, 3420, -57)),
    0, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0320 : BasePool := (.node gPool6p8_pool8Part0318
    gPool6p8_pool8Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0321 : BasePool := (.leaf ⟨((-3325, -5890, -4750), (-7486,
    1805, 3002), (-1102, 5510,
    -6061)), 1, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0322 : BasePool := (.leaf ⟨((3325, -7562, 266), (-6650,
    -3059,
    -3838), (3610, 1330,
    -7315)), 2, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0323 : BasePool := (.node gPool6p8_pool8Part0321
    gPool6p8_pool8Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0324 : BasePool := (.node gPool6p8_pool8Part0320
    gPool6p8_pool8Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0325 : BasePool := (.leaf ⟨((-3027, -7686, -270), (4950,
    -1725, -6390),
    (5886, -2502, 5235)), 0, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0326 : BasePool := (.leaf ⟨((6045, -3510, 4410), (-1674,
    -7293, -3510),
    (5382, 1674, -6045)), 0, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0327 : BasePool := (.node gPool6p8_pool8Part0325
    gPool6p8_pool8Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0328 : BasePool := (.leaf ⟨((5057, -6520, 476), (-6440,
    -4865,
    1780), (-1124, -1460, -8057)), 1, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0329 : BasePool := (.leaf ⟨((2233, -6844, 4060), (-7844,
    -1183,
    2320), (-1340, -4480, -6815)), 3, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0330 : BasePool := (.node gPool6p8_pool8Part0328
    gPool6p8_pool8Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0331 : BasePool := (.node gPool6p8_pool8Part0327
    gPool6p8_pool8Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0332 : BasePool := (.node gPool6p8_pool8Part0324
    gPool6p8_pool8Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0333 : BasePool := (.leaf ⟨((1537, 5684,
    5800), (5684, 3463, -4900), (-5800, 4900, -3265)), 3, 4, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0334 : BasePool := (.leaf ⟨((2135, -1880,
    7760), (6440, -4343, -2824), (4720, 6776, 343)), 3, 5, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0335 : BasePool := (.node gPool6p8_pool8Part0333
    gPool6p8_pool8Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0336 : BasePool := (.leaf ⟨((3325, 6650,
    -3610), (4750, 1235, 6650), (5890, -4750, -3325)), 4, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0337 : BasePool := (.leaf ⟨((-7239, 2052, 3420),
    (2052, -4161, 6840), (3420, 6840, 3135)), 0, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0338 : BasePool := (.node gPool6p8_pool8Part0336
    gPool6p8_pool8Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0339 : BasePool := (.node gPool6p8_pool8Part0335
    gPool6p8_pool8Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0340 : BasePool := (.leaf ⟨((3335, 6380,
    -4060), (-4988, 5191, 4060), (5684, 812, 5945)), 1, 1, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0341 : BasePool := (.leaf ⟨((-3335, 4988, 5684),
    (6380, 5191, -812), (-4060, 4060, -5945)), 4, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0342 : BasePool := (.node gPool6p8_pool8Part0340
    gPool6p8_pool8Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0343 : BasePool := (.leaf ⟨((319, 1508, -8120),
    (-4060, 7105, 1160), (7192, 3944, 1015)), 3, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0344 : BasePool := (.leaf ⟨((435, -7470, -3510), (7830,
    1485, -2190), (2610, -3210, 7155)), 0, 0, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0345 : BasePool := (.node gPool6p8_pool8Part0343
    gPool6p8_pool8Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0346 : BasePool := (.node gPool6p8_pool8Part0342
    gPool6p8_pool8Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0347 : BasePool := (.node gPool6p8_pool8Part0339
    gPool6p8_pool8Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0348 : BasePool := (.node gPool6p8_pool8Part0332
    gPool6p8_pool8Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0349 : BasePool := (.leaf ⟨((7315, -3610, -1330), (-266,
    -3325, 7562), (-3838, -6650, -3059)), 4, 2, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0350 : BasePool := (.leaf ⟨((-1485, -6450, -4950), (-7050,
    -1485, 4050), (-4050, 4950, -5235)), 0, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0351 : BasePool := (.node gPool6p8_pool8Part0349
    gPool6p8_pool8Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0352 : BasePool := (.leaf ⟨((-2755, 7790, -190), (1102,
    589,
    8170), (7714, 2698, -1235)), 1, 4, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0353 : BasePool := (.leaf ⟨((3325, -3610, -6650), (266,
    7315,
    -3838), (7562, 1330, 3059)), 3, 3, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0354 : BasePool := (.node gPool6p8_pool8Part0352
    gPool6p8_pool8Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0355 : BasePool := (.node gPool6p8_pool8Part0351
    gPool6p8_pool8Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0356 : BasePool := (.leaf ⟨((7315, -1330, -3610), (-3838,
    -3059, -6650), (-266, 7562, -3325)), 4, 1, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0357 : BasePool := (.leaf ⟨((589, 1102, -8170), (7790,
    -2755,
    190), (-2698, -7714, -1235)), 2, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0358 : BasePool := (.node gPool6p8_pool8Part0356
    gPool6p8_pool8Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0359 : BasePool := (.leaf ⟨((6403, 5054, -1330), (-5054,
    5453,
    -3610), (-1330, 3610, 7315)), 4, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0360 : BasePool := (.leaf ⟨((-2755, -5510, 5510), (-4826,
    5795, 3382), (-6118, -2090, -5149)), 3, 2, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0361 : BasePool := (.node gPool6p8_pool8Part0359
    gPool6p8_pool8Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0362 : BasePool := (.node gPool6p8_pool8Part0358
    gPool6p8_pool8Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0363 : BasePool := (.node gPool6p8_pool8Part0355
    gPool6p8_pool8Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0364 : BasePool := (.leaf ⟨((-2785, -160, -7780), (-5120,
    -6185, 1960), (-5860, 5480, 1985)), 1, 0,
    8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0365 : BasePool := (.leaf ⟨((-5215, 5120, 3860), (640,
    -4535,
    6880), (6380, 4640, 2465)), 1, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0366 : BasePool := (.node gPool6p8_pool8Part0364
    gPool6p8_pool8Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0367 : BasePool := (.leaf ⟨((1015, 4760, -6680), (-8120,
    1535,
    -140), (1160, 6580, 4865)), 3, 0, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0368 : BasePool := (.leaf ⟨((2785, -3520, 6940), (-1760,
    -7465, -3080), (7580, -440, -3265)), 3, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0369 : BasePool := (.node gPool6p8_pool8Part0367
    gPool6p8_pool8Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0370 : BasePool := (.node gPool6p8_pool8Part0366
    gPool6p8_pool8Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0371 : BasePool := (.leaf ⟨((-3415, 7120, 2440), (3760,
    3935,
    -6220), (-6520, -1460, -4865)), 4, 0,
    7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0372 : BasePool := (.leaf ⟨((-7105, 3640, 2140), (-1160,
    2345,
    -7840), (-4060, -7040, -1505)), 4, 0, 19,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0373 : BasePool := (.node gPool6p8_pool8Part0371
    gPool6p8_pool8Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0374 : BasePool := (.leaf ⟨((6525, -1110, 4950), (522,
    -7875,
    -2454), (5046, 2250, -6147)), 0, 2, 8,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0375 : BasePool := (.leaf ⟨((-8205, 990, -90), (-90, -1485,
    -8130), (-990, -8070, 1485)), 0, 0, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0376 : BasePool := (.node gPool6p8_pool8Part0374
    gPool6p8_pool8Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0377 : BasePool := (.node gPool6p8_pool8Part0373
    gPool6p8_pool8Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0378 : BasePool := (.node gPool6p8_pool8Part0370
    gPool6p8_pool8Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0379 : BasePool := (.node gPool6p8_pool8Part0363
    gPool6p8_pool8Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0380 : BasePool := (.node gPool6p8_pool8Part0348
    gPool6p8_pool8Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0381 : BasePool := (.node gPool6p8_pool8Part0317
    gPool6p8_pool8Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0382 : BasePool := (.leaf ⟨((-7315, 3686, -1102), (2090,
    5795, 5510), (3230, 4598, -6061)), 1, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0383 : BasePool := (.leaf ⟨((4735, -680, -6740), (-4760,
    -6185,
    -2720), (-4820, 5440, -3935)), 1, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0384 : BasePool := (.node gPool6p8_pool8Part0382
    gPool6p8_pool8Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0385 : BasePool := (.leaf ⟨((2335, 1180, 7840), (3940,
    -7265, -80), (6880, 3760, -2615)), 1, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0386 : BasePool := (.leaf ⟨((2135, -5080, -6160), (-6440,
    -4865,
    1780), (-4720, 4340, -5215)), 1, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0387 : BasePool := (.node gPool6p8_pool8Part0385
    gPool6p8_pool8Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0388 : BasePool := (.node gPool6p8_pool8Part0384
    gPool6p8_pool8Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0389 : BasePool := (.leaf ⟨((6215, -5260, -1420),
    (5380, 6265, 340), (860, -1180, 8135)), 1, 0, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0390 : BasePool := (.leaf ⟨((3455, 6440, -3860), (7160,
    -4105, -440), (-2260, -3160, -7295)), 2, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0391 : BasePool := (.node gPool6p8_pool8Part0389
    gPool6p8_pool8Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0392 : BasePool := (.leaf ⟨((5575, 6100, 140), (-1700,
    1735, -7900), (-5860, 5300, 2425)), 2, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0393 : BasePool := (.leaf ⟨((-2465, -3520, -7060), (-4640,
    -5335, 4280), (-6380, 5240, -385)), 4, 0, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0394 : BasePool := (.node gPool6p8_pool8Part0392
    gPool6p8_pool8Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0395 : BasePool := (.node gPool6p8_pool8Part0391
    gPool6p8_pool8Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0396 : BasePool := (.node gPool6p8_pool8Part0388
    gPool6p8_pool8Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0397 : BasePool := (.leaf ⟨((6815,
    -2960, -3620), (-2320, 3415, -7160), (4060, 6920, 1985)), 4, 0, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0398 : BasePool := (.leaf ⟨((7265,
    -2300, -3200), (-2300, 2975, -7360), (3200, 7360, 1975)), 4, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0399 : BasePool := (.node gPool6p8_pool8Part0397
    gPool6p8_pool8Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0400 : BasePool := (.leaf ⟨((-6265, 1180, 5260), (-340,
    -8135,
    1420), (5380, 860, 6215)), 4, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0401 : BasePool := (.leaf ⟨((5613,
    -6030, -666), (-6066, -5565, -738), (90, 990, -8205)), 0, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0402 : BasePool := (.node gPool6p8_pool8Part0400
    gPool6p8_pool8Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0403 : BasePool := (.node gPool6p8_pool8Part0399
    gPool6p8_pool8Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0404 : BasePool := (.leaf ⟨((-5619, 4410, 4158), (-4410,
    915,
    -6930), (-4158, -6930, 1731)), 0, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0405 : BasePool := (.leaf ⟨((2157, 3690, -7074), (7974,
    -1245,
    1782), (-270, -7290, -3885)), 0, 2, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0406 : BasePool := (.node gPool6p8_pool8Part0404
    gPool6p8_pool8Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0407 : BasePool := (.leaf ⟨((6003, -5670, 354), (5046,
    5085,
    -4122), (2610, 3210, 7155)), 0, 2, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0408 : BasePool := (.leaf ⟨((-1053, -8190, 354), (-2946,
    45,
    -7722), (7650, -1110, -2925)), 0, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0409 : BasePool := (.node gPool6p8_pool8Part0407
    gPool6p8_pool8Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0410 : BasePool := (.node gPool6p8_pool8Part0406
    gPool6p8_pool8Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0411 : BasePool := (.node gPool6p8_pool8Part0403
    gPool6p8_pool8Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0412 : BasePool := (.node gPool6p8_pool8Part0396
    gPool6p8_pool8Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0413 : BasePool := (.leaf ⟨((-5715, -2730, 5310), (90,
    -7389,
    -3702), (5970, -2502, 5139)),
    0, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0414 : BasePool := (.leaf ⟨((7875, -1650, 1890), (1110,
    7875,
    2250), (-2250, -1890, 7725)), 0, 0,
    3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0415 : BasePool := (.node gPool6p8_pool8Part0413
    gPool6p8_pool8Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0416 : BasePool := (.leaf ⟨((3335, -5860, -4780), (-6380,
    -4985, 1660), (-4060, 3020, -6535)), 1,
    0, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0417 : BasePool := (.leaf ⟨((-2465, 6880, -3860), (4640,
    4535,
    5120), (6380, -640, -5215)), 1, 0, 18,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0418 : BasePool := (.node gPool6p8_pool8Part0416
    gPool6p8_pool8Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0419 : BasePool := (.node gPool6p8_pool8Part0415
    gPool6p8_pool8Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0420 : BasePool := (.leaf ⟨((-385, -7660, -3080), (-8020,
    -385, 1960), (-1960, 3080,
    -7415)), 2, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0421 : BasePool := (.leaf ⟨((6815, -4480, -1340), (4640,
    6185,
    2920), (-580, -3160,
    7615)), 2, 0, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0422 : BasePool := (.node gPool6p8_pool8Part0420
    gPool6p8_pool8Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0423 : BasePool := (.leaf ⟨((575, 3100, 7640), (-7900,
    -1985,
    1400), (2360, -7400,
    2825)), 3, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0424 : BasePool := (.leaf ⟨((3655, -4540, -5860), (-2260,
    -6905, 3940), (-7060, -140,
    -4295)), 4, 0, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0425 : BasePool := (.node gPool6p8_pool8Part0423
    gPool6p8_pool8Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0426 : BasePool := (.node gPool6p8_pool8Part0422
    gPool6p8_pool8Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0427 : BasePool := (.node gPool6p8_pool8Part0419
    gPool6p8_pool8Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0428 : BasePool := (.leaf ⟨((-6861, 2502, 3870), (3798,
    -861,
    7290), (2610, 7830, -435)), 0, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0429 : BasePool := (.leaf ⟨((1677, 6786, 4410), (7470, 435,
    -3510),
    (-3114, 4698, -6045)), 0, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0430 : BasePool := (.node gPool6p8_pool8Part0428
    gPool6p8_pool8Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0431 : BasePool := (.leaf ⟨((-7155, 2610, 3210), (354,
    -6003,
    5670),
    (4122, 5046, 5085)), 0, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0432 : BasePool := (.leaf ⟨((5715, -2730, -5310), (-5706,
    -333, -5970), (1758,
    7794, -2115)), 0, 1, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0433 : BasePool := (.node gPool6p8_pool8Part0431
    gPool6p8_pool8Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0434 : BasePool := (.node gPool6p8_pool8Part0430
    gPool6p8_pool8Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0435 : BasePool := (.leaf ⟨((-2973, -630, 7686), (7686,
    -915,
    2898), (630, 8190, 915)), 0, 2, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0436 : BasePool := (.leaf ⟨((-3, -6210, -5454), (-8046,
    -1245,
    1422),
    (-1890, 5310, -6045)), 0, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0437 : BasePool := (.node gPool6p8_pool8Part0435
    gPool6p8_pool8Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0438 : BasePool := (.leaf ⟨((-7395, 3690, 90), (-522,
    -1245,
    8154),
    (3654, 7290, 1347)), 0, 2, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0439 : BasePool := (.leaf ⟨((-3507, -6930, -2826), (-6174,
    915, 5418), (-4230,
    4410, -5565)), 0, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0440 : BasePool := (.node gPool6p8_pool8Part0438
    gPool6p8_pool8Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0441 : BasePool := (.node gPool6p8_pool8Part0437
    gPool6p8_pool8Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0442 : BasePool := (.node gPool6p8_pool8Part0434
    gPool6p8_pool8Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0443 : BasePool := (.node gPool6p8_pool8Part0427
    gPool6p8_pool8Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0444 : BasePool := (.node gPool6p8_pool8Part0412
    gPool6p8_pool8Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0445 : BasePool := (.leaf ⟨((-7155, -3210,
    2610), (-4122, 5085, -5046), (354, -5670, -6003)), 0, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0446 : BasePool := (.leaf ⟨((-819, -4410, 6942),
    (-2730, -6435, -4410), (7758, -2730, -819)), 0, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0447 : BasePool := (.node gPool6p8_pool8Part0445
    gPool6p8_pool8Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0448 : BasePool := (.leaf ⟨((-531, 4890,
    -6642), (7290, -2835, -2670), (-3858, -6030, -4131)), 0, 3, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0449 : BasePool := (.leaf ⟨((2835, -1890,
    -7530), (-2238, -7875, 1134), (-7434, 1650, -3213)), 0, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0450 : BasePool := (.node gPool6p8_pool8Part0448
    gPool6p8_pool8Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0451 : BasePool := (.node gPool6p8_pool8Part0447
    gPool6p8_pool8Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0452 : BasePool := (.leaf ⟨((-1827, -1914, 7830), (7830,
    1485,
    2190), (-1914, 7902, 1485)), 0, 4, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0453 : BasePool := (.leaf ⟨((915, 5418, 6174), (-4410,
    5565,
    -4230), (-6930, -2826, 3507)), 0, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0454 : BasePool := (.node gPool6p8_pool8Part0452
    gPool6p8_pool8Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0455 : BasePool := (.leaf ⟨((2205, -1806, -7758), (4590,
    6867,
    -294), (6510, -4230, 2835)), 0, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0456 : BasePool := (.leaf ⟨((-2115, 3426, 7218), (3870,
    -6093,
    4026), (6990, 4410, -45)), 0, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0457 : BasePool := (.node gPool6p8_pool8Part0455
    gPool6p8_pool8Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0458 : BasePool := (.node gPool6p8_pool8Part0454
    gPool6p8_pool8Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0459 : BasePool := (.node gPool6p8_pool8Part0451
    gPool6p8_pool8Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0460 : BasePool := (.leaf ⟨((6435, -2730, -4410), (-4410,
    819,
    -6942), (2730, 7758, -819)), 0, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0461 : BasePool := (.leaf ⟨((4537, -6740, 1516), (-6700,
    -4735, -1000), (1684, -680, -8063)), 1, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0462 : BasePool := (.node gPool6p8_pool8Part0460
    gPool6p8_pool8Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0463 : BasePool := (.leaf ⟨((2057, 680, 7976), (-4840,
    6665,
    680), (-6376, -4840, 2057)), 1, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0464 : BasePool := (.leaf ⟨((-41, -5120, -6488), (5888,
    4535,
    -3616), (5800, -4640, 3625)), 1, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0465 : BasePool := (.node gPool6p8_pool8Part0463
    gPool6p8_pool8Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0466 : BasePool := (.node gPool6p8_pool8Part0462
    gPool6p8_pool8Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0467 : BasePool := (.leaf ⟨((-1495, -4960, 6440), (8096,
    -1495, 728), (728, 6440, 5129)), 1, 2, 9,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0468 : BasePool := (.leaf ⟨((4705, 3760, -5660), (2624,
    5345,
    5732), (6268, -5060, 1849)), 1, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0469 : BasePool := (.node gPool6p8_pool8Part0467
    gPool6p8_pool8Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0470 : BasePool := (.leaf ⟨((7615, -680, -3140), (-3160,
    -127,
    -7636), (580, 8236, -377)), 1, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0471 : BasePool := (.leaf ⟨((-3415, -4336, 6152), (-2960,
    6985, 3280), (-6920, -848, -4439)), 1, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0472 : BasePool := (.node gPool6p8_pool8Part0470
    gPool6p8_pool8Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0473 : BasePool := (.node gPool6p8_pool8Part0469
    gPool6p8_pool8Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0474 : BasePool := (.node gPool6p8_pool8Part0466
    gPool6p8_pool8Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0475 : BasePool := (.node gPool6p8_pool8Part0459
    gPool6p8_pool8Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0476 : BasePool := (.leaf ⟨((4025, -6412, -3316), (6100,
    991,
    5488), (-3860, -5120,
    5215)), 1, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0477 : BasePool := (.leaf ⟨((8105, 368, -1576), (-1040,
    7351,
    -3632), (1240, 3760, 7255)),
    1, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0478 : BasePool := (.node gPool6p8_pool8Part0476
    gPool6p8_pool8Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0479 : BasePool := (.leaf ⟨((185, 5132, 6476), (-1420,
    6401,
    -5032), (-8140, -1000,
    1025)), 1, 5, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0480 : BasePool := (.leaf ⟨((-2825, -2552, 7336), (1400,
    7511,
    3152), (-7640, 2320,
    -2135)), 1, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0481 : BasePool := (.node gPool6p8_pool8Part0479
    gPool6p8_pool8Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0482 : BasePool := (.node gPool6p8_pool8Part0478
    gPool6p8_pool8Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0483 : BasePool := (.leaf ⟨((7585, 3280, -140), (-640,
    1823,
    8036), (3220,
    -7364, 1927)), 1, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0484 : BasePool := (.leaf ⟨((7465, -440, 3520), (-440,
    8023,
    1936), (-3520, -1936,
    7223)), 1, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0485 : BasePool := (.node gPool6p8_pool8Part0483
    gPool6p8_pool8Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0486 : BasePool := (.leaf ⟨((-1081, -7708, -2780), (-6980,
    2335, -3760), (4292,
    1856, -6815)), 2, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0487 : BasePool := (.leaf ⟨((6313, -4280, -3184), (2360,
    6665,
    -4280), (4784, 2360,
    6313)), 2, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0488 : BasePool := (.node gPool6p8_pool8Part0486
    gPool6p8_pool8Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0489 : BasePool := (.node gPool6p8_pool8Part0485
    gPool6p8_pool8Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0490 : BasePool := (.node gPool6p8_pool8Part0482
    gPool6p8_pool8Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0491 : BasePool := (.leaf ⟨((-185, 8260, -220), (5660, 287,
    6016),
    (6020, -16, -5663)), 2, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0492 : BasePool := (.leaf ⟨((5215, 1780, -6160), (-6380,
    2233,
    -4756), (640,
    7756, 2783)), 2, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0493 : BasePool := (.node gPool6p8_pool8Part0491
    gPool6p8_pool8Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0494 : BasePool := (.leaf ⟨((2785, 4540, 6320), (5860,
    3193,
    -4876), (-5120,
    6124, -2143)), 2, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0495 : BasePool := (.leaf ⟨((7255, -3752, -1264), (1960,
    1111,
    7952), (-3440,
    -7280, 1865)), 2, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0496 : BasePool := (.node gPool6p8_pool8Part0494
    gPool6p8_pool8Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0497 : BasePool := (.node gPool6p8_pool8Part0493
    gPool6p8_pool8Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0498 : BasePool := (.leaf ⟨((8225, -16, -812), (640, 5215,
    6380),
    (500, -6412, 5191)), 2, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0499 : BasePool := (.leaf ⟨((-71, 2180, 7972), (-2428,
    7615,
    -2104), (-7900,
    -2360, 575)), 3, 2, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0500 : BasePool := (.node gPool6p8_pool8Part0498
    gPool6p8_pool8Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0501 : BasePool := (.leaf ⟨((2887, -6700, -3884), (2540,
    4735,
    -6280), (7316,
    1000, 3713)), 3, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0502 : BasePool := (.leaf ⟨((-2465, -7540, 2320), (5356,
    185,
    6292), (-5792, 3380,
    4831)), 3, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0503 : BasePool := (.node gPool6p8_pool8Part0501
    gPool6p8_pool8Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0504 : BasePool := (.node gPool6p8_pool8Part0500
    gPool6p8_pool8Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0505 : BasePool := (.node gPool6p8_pool8Part0497
    gPool6p8_pool8Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0506 : BasePool := (.node gPool6p8_pool8Part0490
    gPool6p8_pool8Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0507 : BasePool := (.node gPool6p8_pool8Part0475
    gPool6p8_pool8Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0508 : BasePool := (.node gPool6p8_pool8Part0444
    gPool6p8_pool8Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0509 : BasePool := (.node gPool6p8_pool8Part0381
    gPool6p8_pool8Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p8_pool8Part0510 : BasePool := (.node gPool6p8_pool8Part0254
    gPool6p8_pool8Part0509)

/-- Generated certificate root. -/
noncomputable def pool8 : BasePool := gPool6p8_pool8Part0510

theorem pool8_ok : poolValid 19 29 dirs19 dirs29 pool8 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
