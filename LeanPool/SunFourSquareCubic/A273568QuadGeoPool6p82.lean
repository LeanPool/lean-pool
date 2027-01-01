/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p82 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool82` for the quad geo pool6p82 case. -/
noncomputable abbrev gPool6p82_pool82_part_0000 : BasePool := (.leaf ⟨((2825, -3464, -6952), (-2360,
    6665, -4280), (7400, 3448, 1289)), 3, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0001 : BasePool := (.leaf ⟨((-2425, 7756, 1508), (-140,
    1535,
    -8120), (-7900, -2408, -319)), 3, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0002 : BasePool := (.node gPool6p82_pool82_part_0000
    gPool6p82_pool82_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0003 : BasePool := (.leaf ⟨((3935, -7244, -592), (-6740,
    -3385, -3380), (2720, 2092, -7519)), 3, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0004 : BasePool := (.leaf ⟨((-6335, -1540, 5080), (2180,
    6457, 4676), (-4840, 4924, -4543)), 3, 5, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0005 : BasePool := (.node gPool6p82_pool82_part_0003
    gPool6p82_pool82_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0006 : BasePool := (.node gPool6p82_pool82_part_0002
    gPool6p82_pool82_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0007 : BasePool := (.leaf ⟨((-7615, -1340,
    -2920), (-2180, 7673, 2164), (2360, 2764, -7423)), 3, 5, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0008 : BasePool := (.leaf ⟨((-3335, -580, 7540),
    (-5860, 5407, -2176), (-4780, -6224, -2593)), 3, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0009 : BasePool := (.node gPool6p82_pool82_part_0007
    gPool6p82_pool82_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0010 : BasePool := (.leaf ⟨((1601, -5432,
    -6020), (1960, -5695, 5660), (-7868, -2524, 185)), 4, 1, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0011 : BasePool := (.leaf ⟨((4343, -6776,
    -1880), (2824, -343, 7760), (-6440, -4720, 2135)), 4, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0012 : BasePool := (.node gPool6p82_pool82_part_0010
    gPool6p82_pool82_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0013 : BasePool := (.node gPool6p82_pool82_part_0009
    gPool6p82_pool82_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0014 : BasePool := (.node gPool6p82_pool82_part_0006
    gPool6p82_pool82_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0015 : BasePool := (.leaf ⟨((-3641, -340, 7412), (-7412,
    545, -3616), (-340, -8240, -545)), 4, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0016 : BasePool := (.leaf ⟨((6335, -1160, -5180), (-1816,
    7105, -3812), (4988, 4060, 5191)), 4, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0017 : BasePool := (.node gPool6p82_pool82_part_0015
    gPool6p82_pool82_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0018 : BasePool := (.leaf ⟨((7585, -784, 3188), (640,
    8225,
    500), (-3220, -212, 7609)), 4, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0019 : BasePool := (.leaf ⟨((5945, -5684, -812), (140,
    -1025, 8200), (-5740, -5912, -641)), 4, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0020 : BasePool := (.node gPool6p82_pool82_part_0018
    gPool6p82_pool82_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0021 : BasePool := (.node gPool6p82_pool82_part_0017
    gPool6p82_pool82_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0022 : BasePool := (.leaf ⟨((-1985, 6236, 5048), (5860,
    -2425, 5300), (5480, 4852, -3839)), 4, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0023 : BasePool := (.leaf ⟨((2135, -7760, -1880), (-4720,
    343, -6776), (6440, 2824, -4343)), 4, 5, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0024 : BasePool := (.node gPool6p82_pool82_part_0022
    gPool6p82_pool82_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0025 : BasePool := (.leaf ⟨((-2495, 7868, -424), (-4540,
    -1799, -6668), (-6440, -1780, 4865)), 4, 6, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0026 : BasePool := (.leaf ⟨((-7735, 2800, -800), (-1040,
    -4777, -6664), (-2720, -6136, 4823)), 4, 6, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0027 : BasePool := (.node gPool6p82_pool82_part_0025
    gPool6p82_pool82_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0028 : BasePool := (.node gPool6p82_pool82_part_0024
    gPool6p82_pool82_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0029 : BasePool := (.node gPool6p82_pool82_part_0021
    gPool6p82_pool82_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0030 : BasePool := (.node gPool6p82_pool82_part_0014
    gPool6p82_pool82_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0031 : BasePool := (.leaf ⟨((-5695, -4964, 3352), (-5860,
    5575, -1700),
    (-1240, -3548, -7361)), 4, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0032 : BasePool := (.leaf ⟨((7265, -1180, -3760), (3940,
    2335, 6880), (80,
    -7840, 2615)), 1, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0033 : BasePool := (.node gPool6p82_pool82_part_0031
    gPool6p82_pool82_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0034 : BasePool := (.leaf ⟨((7155, 354, 4122), (-2610,
    -6003, 5046), (3210,
    -5670, -5085)), 0, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0035 : BasePool := (.leaf ⟨((-4417, -6856, 1340), (3544,
    -833, 7420), (-6020,
    4540, 3385)), 1, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0036 : BasePool := (.node gPool6p82_pool82_part_0034
    gPool6p82_pool82_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0037 : BasePool := (.node gPool6p82_pool82_part_0033
    gPool6p82_pool82_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0038 : BasePool := (.leaf ⟨((-3641, 340, -7412), (7412,
    545,
    -3616),
    (340, -8240, -545)), 1, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0039 : BasePool := (.leaf ⟨((-8095, 1424, -868), (640,
    6625,
    4900), (1540,
    4732, -6599)), 1, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0040 : BasePool := (.node gPool6p82_pool82_part_0038
    gPool6p82_pool82_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0041 : BasePool := (.leaf ⟨((4735, -5960, 3220), (5800,
    1537, -5684), (3500,
    5516, 5063)), 1, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0042 : BasePool := (.leaf ⟨((-4535, 3616, -5888), (-4640,
    3625, 5800), (5120, 6488,
    41)), 1, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0043 : BasePool := (.node gPool6p82_pool82_part_0041
    gPool6p82_pool82_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0044 : BasePool := (.node gPool6p82_pool82_part_0040
    gPool6p82_pool82_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0045 : BasePool := (.node gPool6p82_pool82_part_0037
    gPool6p82_pool82_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0046 : BasePool := (.leaf ⟨((6143, -1576, -5300), (-4376,
    3457,
    -6100), (3380, 7340, 1735)), 2, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0047 : BasePool := (.leaf ⟨((5569, 1180, -5992), (4508,
    -6265, 2956),
    (-4120, -5260, -4865)), 2, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0048 : BasePool := (.node gPool6p82_pool82_part_0046
    gPool6p82_pool82_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0049 : BasePool := (.leaf ⟨((5345, -3760, -5060), (-2624,
    4705,
    -6268), (5732, 5660, 1849)), 2, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0050 : BasePool := (.leaf ⟨((-6983, 3860, -2156), (-4340,
    -5215,
    4720), (844, 5120, 6433)), 3, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0051 : BasePool := (.node gPool6p82_pool82_part_0049
    gPool6p82_pool82_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0052 : BasePool := (.node gPool6p82_pool82_part_0048
    gPool6p82_pool82_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0053 : BasePool := (.leaf ⟨((-7465, -3080, 1760), (-3080,
    3593, -6776), (1760, -6776, -4393)), 3, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0054 : BasePool := (.leaf ⟨((4705, 6752, -764), (-3760,
    3361,
    6548), (5660, -3380, 4985)), 3, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0055 : BasePool := (.node gPool6p82_pool82_part_0053
    gPool6p82_pool82_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0056 : BasePool := (.leaf ⟨((-7105, -3812, -1816),
    (-4060,
    5191, 4988), (-1160, 5180, -6335)), 3, 5, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0057 : BasePool := (.leaf ⟨((-3745, -7360, -340), (-5488,
    3041, -5380), (4916, -2212, -6265)), 1, 1, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0058 : BasePool := (.node gPool6p82_pool82_part_0056
    gPool6p82_pool82_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0059 : BasePool := (.node gPool6p82_pool82_part_0055
    gPool6p82_pool82_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0060 : BasePool := (.node gPool6p82_pool82_part_0052
    gPool6p82_pool82_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0061 : BasePool := (.node gPool6p82_pool82_part_0045
    gPool6p82_pool82_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0062 : BasePool := (.node gPool6p82_pool82_part_0030
    gPool6p82_pool82_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0063 : BasePool := (.leaf ⟨((8105, -1040, -1240), (1616,
    5545, 5912), (88, -6040, 5641)), 3, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0064 : BasePool := (.leaf ⟨((-1375, 400, 8140), (-2848,
    7711, -860), (-7636, -2948, -1145)), 4, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0065 : BasePool := (.node gPool6p82_pool82_part_0063
    gPool6p82_pool82_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0066 : BasePool := (.leaf ⟨((-6905, 3052, -3364), (-4340,
    -6239, 3248), (-1340, 4480, 6815)), 2, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0067 : BasePool := (.leaf ⟨((545, 3760, 7340), (4672,
    5921,
    -3380), (-6796, 4372, -1735)), 3, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0068 : BasePool := (.node gPool6p82_pool82_part_0066
    gPool6p82_pool82_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0069 : BasePool := (.node gPool6p82_pool82_part_0065
    gPool6p82_pool82_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0070 : BasePool := (.leaf ⟨((-6265, -4100, 3500), (-3500,
    7175, 2140), (-4100, 140, -7175)), 3, 0, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0071 : BasePool := (.leaf ⟨((3123, -186, -7650), (-2250,
    7875, -1110), (7314, 2502, 2925)), 0, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0072 : BasePool := (.node gPool6p82_pool82_part_0070
    gPool6p82_pool82_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0073 : BasePool := (.leaf ⟨((4865, 6680, 140), (-5960,
    4417,
    -3644), (-3020, 2044, 7417)), 1, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0074 : BasePool := (.leaf ⟨((-6713, 3316, -3500), (116,
    -5887, -5800), (-4820, -4760, 4735)), 1, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0075 : BasePool := (.node gPool6p82_pool82_part_0073
    gPool6p82_pool82_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0076 : BasePool := (.node gPool6p82_pool82_part_0072
    gPool6p82_pool82_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0077 : BasePool := (.node gPool6p82_pool82_part_0069
    gPool6p82_pool82_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0078 : BasePool := (.leaf ⟨((7199, 32, 4060), (2320,
    -6815,
    -4060), (3332, 4676, -5945)), 2,
    1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0079 : BasePool := (.leaf ⟨((-55, -640, -8240), (-1408,
    -8119, 640), (-8144, 1408, -55)), 2, 1, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0080 : BasePool := (.node gPool6p82_pool82_part_0078
    gPool6p82_pool82_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0081 : BasePool := (.leaf ⟨((7223, -1936, 3520), (-1936,
    -8023, -440), (3520, -440, -7465)), 2, 1,
    13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0082 : BasePool := (.leaf ⟨((-3335, -7076, -2668), (5860,
    -575, -5800), (4780, -4232, 5249)), 2, 5, 12,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0083 : BasePool := (.node gPool6p82_pool82_part_0081
    gPool6p82_pool82_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0084 : BasePool := (.node gPool6p82_pool82_part_0080
    gPool6p82_pool82_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0085 : BasePool := (.leaf ⟨((-55, -4432, 6976), (-3760,
    -6199, -3968), (7360, -3200, -1975)),
    2, 6, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0086 : BasePool := (.leaf ⟨((1985, 5860, 5480), (-3100,
    5767, -5044), (-7400, -844, 3583)), 3, 5,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0087 : BasePool := (.node gPool6p82_pool82_part_0085
    gPool6p82_pool82_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0088 : BasePool := (.leaf ⟨((-1607, 6980, 4124), (7580,
    2785, -1760), (-2876, 3440, -6943)), 4,
    2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0089 : BasePool := (.leaf ⟨((-1799, -8020, -868), (2132,
    385, -7976), (7780, -1960, 1985)), 4, 3, 5,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0090 : BasePool := (.node gPool6p82_pool82_part_0088
    gPool6p82_pool82_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0091 : BasePool := (.node gPool6p82_pool82_part_0087
    gPool6p82_pool82_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0092 : BasePool := (.node gPool6p82_pool82_part_0084
    gPool6p82_pool82_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0093 : BasePool := (.node gPool6p82_pool82_part_0077
    gPool6p82_pool82_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0094 : BasePool := (.leaf ⟨((-2785, -3440, -6980), (1760,
    6943, -4124),
    (7580, -2876, -1607)), 4, 6, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0095 : BasePool := (.leaf ⟨((7265, 3940, -80), (1180,
    -2335,
    -7840),
    (-3760, 6880, -2615)), 4, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0096 : BasePool := (.node gPool6p82_pool82_part_0094
    gPool6p82_pool82_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0097 : BasePool := (.leaf ⟨((5281, -6320, 692), (4192,
    2785,
    -6556),
    (4780, 4540, 4985)), 2, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0098 : BasePool := (.leaf ⟨((-3335, 580, -7540), (5860,
    5407, -2176), (4780,
    -6224, -2593)), 2, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0099 : BasePool := (.node gPool6p82_pool82_part_0097
    gPool6p82_pool82_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0100 : BasePool := (.node gPool6p82_pool82_part_0096
    gPool6p82_pool82_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0101 : BasePool := (.leaf ⟨((287, 16, -8260), (-6016,
    -5663,
    -220),
    (-5660, 6020, -185)), 3, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0102 : BasePool := (.leaf ⟨((7105, -3364, -2552), (-3740,
    -2695, -6860),
    (1960, 7052, -3839)), 3, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0103 : BasePool := (.node gPool6p82_pool82_part_0101
    gPool6p82_pool82_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0104 : BasePool := (.leaf ⟨((-1247, 704, -8140), (5104,
    6497, -220),
    (6380, -5060, -1415)), 4, 1, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0105 : BasePool := (.leaf ⟨((-3335, 4988, -5684), (-1820,
    -6559, -4688),
    (-7340, -640, 3745)), 3, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0106 : BasePool := (.node gPool6p82_pool82_part_0104
    gPool6p82_pool82_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0107 : BasePool := (.node gPool6p82_pool82_part_0103
    gPool6p82_pool82_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0108 : BasePool := (.node gPool6p82_pool82_part_0100
    gPool6p82_pool82_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0109 : BasePool := (.leaf ⟨((4439, 6152, 3280),
    (6920, -3415, -2960), (-848, 4336, -6985)), 2, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0110 : BasePool := (.leaf ⟨((-7265, 80, -3940), (3760,
    2615, -6880), (1180, -7840, -2335)), 4, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0111 : BasePool := (.node gPool6p82_pool82_part_0109
    gPool6p82_pool82_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0112 : BasePool := (.leaf ⟨((6815, -4480, 1340),
    (4640, 6185, -2920), (580, 3160, 7615)), 1, 0, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0113 : BasePool := (.leaf ⟨((-1567, -2080, 7844), (-2960,
    7585, 1420), (-7556, -2540, -2183)), 1, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0114 : BasePool := (.node gPool6p82_pool82_part_0112
    gPool6p82_pool82_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0115 : BasePool := (.node gPool6p82_pool82_part_0111
    gPool6p82_pool82_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0116 : BasePool := (.leaf ⟨((-6623, 4780,
    1264), (-1420, 185, -8140), (-4736, -6740, 673)), 1, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0117 : BasePool := (.leaf ⟨((-5215, 5120, 3860),
    (-4720, -6433, 2156), (4340, -844, 6983)), 1, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0118 : BasePool := (.node gPool6p82_pool82_part_0116
    gPool6p82_pool82_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0119 : BasePool := (.leaf ⟨((5215, 4720, -4340),
    (-5120, 6433, 844), (3860, 2156, 6983)), 1, 5, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0120 : BasePool := (.leaf ⟨((-4345, -196, 7028), (-4060,
    6815, -2320), (-5740, -4672, -3679)), 1, 6, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0121 : BasePool := (.node gPool6p82_pool82_part_0119
    gPool6p82_pool82_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0122 : BasePool := (.node gPool6p82_pool82_part_0118
    gPool6p82_pool82_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0123 : BasePool := (.node gPool6p82_pool82_part_0115
    gPool6p82_pool82_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0124 : BasePool := (.node gPool6p82_pool82_part_0108
    gPool6p82_pool82_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0125 : BasePool := (.node gPool6p82_pool82_part_0093
    gPool6p82_pool82_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0126 : BasePool := (.node gPool6p82_pool82_part_0062
    gPool6p82_pool82_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0127 : BasePool := (.leaf ⟨((4255, -368, -7076), (-4960,
    -6049, -2668), (-5060, 5620, -3335)), 1, 6, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0128 : BasePool := (.leaf ⟨((4609, 6412, -2440), (6860,
    -4345, 1540), (-88, -2884, -7745)), 2, 1, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0129 : BasePool := (.node gPool6p82_pool82_part_0127
    gPool6p82_pool82_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0130 : BasePool := (.leaf ⟨((3937, 7216, 860), (-5216,
    3487,
    -5380), (-5060, 2020, 6215)), 2, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0131 : BasePool := (.leaf ⟨((-41, -6488, 5120), (-5800,
    -3625, -4640), (5888, -3616, -4535)), 2, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0132 : BasePool := (.node gPool6p82_pool82_part_0130
    gPool6p82_pool82_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0133 : BasePool := (.node gPool6p82_pool82_part_0129
    gPool6p82_pool82_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0134 : BasePool := (.leaf ⟨((-2881, -7108, -3080),
    (-1540,
    -2695, 7660), (-7592, 3244, -385)), 2,
    1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0135 : BasePool := (.leaf ⟨((-6559, 4988, 640), (-1820,
    -3335, 7340), (4688, 5684, 3745)), 2, 1, 20,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0136 : BasePool := (.node gPool6p82_pool82_part_0134
    gPool6p82_pool82_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0137 : BasePool := (.leaf ⟨((4777, 6136, -2800), (6664,
    -4823, 800), (-1040, -2720, -7735)), 2, 1,
    20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0138 : BasePool := (.leaf ⟨((-7585, 2960, 1420), (-1856,
    -6815, 4292), (2708, 3620, 6919)), 2, 2, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0139 : BasePool := (.node gPool6p82_pool82_part_0137
    gPool6p82_pool82_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0140 : BasePool := (.node gPool6p82_pool82_part_0136
    gPool6p82_pool82_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0141 : BasePool := (.node gPool6p82_pool82_part_0133
    gPool6p82_pool82_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0142 : BasePool := (.leaf ⟨((-7511, 2320, 2552), (-3152,
    -2135, -7336), (-1400,
    -7640, 2825)), 2, 2, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0143 : BasePool := (.leaf ⟨((8105, 1040, 1240), (-1616,
    5545, 5912), (-88, -6040,
    5641)), 2, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0144 : BasePool := (.node gPool6p82_pool82_part_0142
    gPool6p82_pool82_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0145 : BasePool := (.leaf ⟨((3193, 7540, 1124), (-7060,
    2465, 3520), (2876, -2320,
    7393)), 2, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0146 : BasePool := (.leaf ⟨((-6185, 3160, -4480), (5464,
    4105, -4648), (448, -6440,
    -5161)), 2, 2, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0147 : BasePool := (.node gPool6p82_pool82_part_0145
    gPool6p82_pool82_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0148 : BasePool := (.node gPool6p82_pool82_part_0144
    gPool6p82_pool82_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0149 : BasePool := (.leaf ⟨((-7745, 1660, 2360), (2876,
    4985, 5932),
    (-232, 6380, -5249)), 2, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0150 : BasePool := (.leaf ⟨((127, 3160, -7636), (680,
    -7615,
    -3140), (-8236,
    -580, -377)), 2, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0151 : BasePool := (.node gPool6p82_pool82_part_0149
    gPool6p82_pool82_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0152 : BasePool := (.leaf ⟨((-6815, -4640, -580), (-1616,
    1375, 7988),
    (-4388, 6700, -2041)), 2, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0153 : BasePool := (.leaf ⟨((-2425, -7756, -1508), (140,
    1535, -8120),
    (7900, -2408, -319)), 2, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0154 : BasePool := (.node gPool6p82_pool82_part_0152
    gPool6p82_pool82_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0155 : BasePool := (.node gPool6p82_pool82_part_0151
    gPool6p82_pool82_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0156 : BasePool := (.node gPool6p82_pool82_part_0148
    gPool6p82_pool82_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0157 : BasePool := (.node gPool6p82_pool82_part_0141
    gPool6p82_pool82_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0158 : BasePool := (.leaf ⟨((-7585, 2708,
    -1856), (1420, 6919, 4292), (2960, 3620, -6815)), 2, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0159 : BasePool := (.leaf ⟨((8135, 1268, 724),
    (20, 4001, -7232), (-1460, 7120, 3935)), 2, 5, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0160 : BasePool := (.node gPool6p82_pool82_part_0158
    gPool6p82_pool82_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0161 : BasePool := (.leaf ⟨((-4865, 4876, 4568),
    (-140, 5575, -6100), (-6680, -3668, -3199)), 2, 5, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0162 : BasePool := (.leaf ⟨((-8233, -344, -640),
    (-344, -4567, 6880), (-640, 6880, 4535)), 3, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0163 : BasePool := (.node gPool6p82_pool82_part_0161
    gPool6p82_pool82_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0164 : BasePool := (.node gPool6p82_pool82_part_0160
    gPool6p82_pool82_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0165 : BasePool := (.leaf ⟨((-5945,
    -4060, 4060), (3332, -7199, -2320), (4676, -32, 6815)), 3, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0166 : BasePool := (.leaf ⟨((-1015, -8120,
    1160), (-7928, 1271, 1960), (-2104, -872, -7945)), 3, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0167 : BasePool := (.node gPool6p82_pool82_part_0165
    gPool6p82_pool82_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0168 : BasePool := (.leaf ⟨((-4031,
    -7108, 1240), (-580, 1735, 8060), (-7192, 3844, -1345)), 3, 1, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0169 : BasePool := (.leaf ⟨((-4927,
    -6500, -1336), (5660, -4985, 3380), (-3464, 1100, 7423)), 3, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0170 : BasePool := (.node gPool6p82_pool82_part_0168
    gPool6p82_pool82_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0171 : BasePool := (.node gPool6p82_pool82_part_0167
    gPool6p82_pool82_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0172 : BasePool := (.node gPool6p82_pool82_part_0164
    gPool6p82_pool82_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0173 : BasePool := (.leaf ⟨((5345, 3760, 5060), (2624,
    4705,
    -6268), (-5732, 5660, 1849)), 3, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0174 : BasePool := (.leaf ⟨((-1799, -8020, 868), (2132,
    385,
    7976), (-7780, 1960, 1985)), 3, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0175 : BasePool := (.node gPool6p82_pool82_part_0173
    gPool6p82_pool82_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0176 : BasePool := (.leaf ⟨((-4127, -7120, -764), (3520,
    -2785, 6940), (-6236, 3140, 4423)), 3, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0177 : BasePool := (.leaf ⟨((-6815, 3248, 3364), (1120,
    -4639, 6748), (4540, 6020, 3385)), 3, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0178 : BasePool := (.node gPool6p82_pool82_part_0176
    gPool6p82_pool82_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0179 : BasePool := (.node gPool6p82_pool82_part_0175
    gPool6p82_pool82_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0180 : BasePool := (.leaf ⟨((6335, 4648, 2564), (4280,
    -2111, -6748), (-3140, 6500, -4025)), 3, 5, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0181 : BasePool := (.leaf ⟨((7265, -2300, 3200), (-1180,
    -7673, -2836), (3760, 2036, -7073)), 3, 6, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0182 : BasePool := (.node gPool6p82_pool82_part_0180
    gPool6p82_pool82_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0183 : BasePool := (.leaf ⟨((7865, 2020, 1540), (1508,
    319,
    -8120), (-2044, 8008, -65)), 4, 1, 4,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0184 : BasePool := (.leaf ⟨((7199, 4060, -32), (-3332,
    5945,
    4676), (2320, -4060, 6815)), 4, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0185 : BasePool := (.node gPool6p82_pool82_part_0183
    gPool6p82_pool82_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0186 : BasePool := (.node gPool6p82_pool82_part_0182
    gPool6p82_pool82_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0187 : BasePool := (.node gPool6p82_pool82_part_0179
    gPool6p82_pool82_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0188 : BasePool := (.node gPool6p82_pool82_part_0172
    gPool6p82_pool82_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0189 : BasePool := (.node gPool6p82_pool82_part_0157
    gPool6p82_pool82_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0190 : BasePool := (.leaf ⟨((2881, 7592, -1540), (-3080,
    -385, -7660), (-7108,
    3244, 2695)), 4, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0191 : BasePool := (.leaf ⟨((-7945, -248, -2264), (1160,
    -7511, -3248), (-1960,
    -3440, 7255)), 4, 5, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0192 : BasePool := (.node gPool6p82_pool82_part_0190
    gPool6p82_pool82_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0193 : BasePool := (.leaf ⟨((-4865, -5992, -2956),
    (-4120,
    5569, -4508),
    (5260, -1180, -6265)), 4, 5, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0194 : BasePool := (.leaf ⟨((-4705, -6752, -764), (-3760,
    3361, -6548),
    (5660, -3380, -4985)), 4, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0195 : BasePool := (.node gPool6p82_pool82_part_0193
    gPool6p82_pool82_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0196 : BasePool := (.node gPool6p82_pool82_part_0192
    gPool6p82_pool82_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0197 : BasePool := (.leaf ⟨((5975, 5008, -2744), (-4400,
    6569, 2408), (3640, -280, 7415)), 4, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0198 : BasePool := (.leaf ⟨((3745, 4916, -5488), (340,
    -6265,
    -5380), (-7360, 2212, -3041)), 4, 6, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0199 : BasePool := (.node gPool6p82_pool82_part_0197
    gPool6p82_pool82_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0200 : BasePool := (.leaf ⟨((6045, 5310, -1890), (5634,
    -5613, 2250), (162, -2934, -7725)), 0, 1, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0201 : BasePool := (.leaf ⟨((6185, -1960, -5120), (-3416,
    -7415, -1288), (-4288, 3080, -6359)), 2, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0202 : BasePool := (.node gPool6p82_pool82_part_0200
    gPool6p82_pool82_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0203 : BasePool := (.node gPool6p82_pool82_part_0199
    gPool6p82_pool82_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0204 : BasePool := (.node gPool6p82_pool82_part_0196
    gPool6p82_pool82_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0205 : BasePool := (.leaf ⟨((-6983,
    -2156, 3860), (844, 6433, 5120), (-4340, 4720, -5215)), 2, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0206 : BasePool := (.leaf ⟨((7937, 1784,
    -1460), (-1816, 8063, -20), (1420, 340, 8135)), 2, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0207 : BasePool := (.node gPool6p82_pool82_part_0205
    gPool6p82_pool82_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0208 : BasePool := (.leaf ⟨((-7415, -2744,
    2408), (3640, -5975, 4400), (280, 5008, 6569)), 2, 5, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0209 : BasePool := (.leaf ⟨((3335, 5684, -4988),
    (7340, -3745, 640), (-1820, -4688, -6559)), 2, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0210 : BasePool := (.node gPool6p82_pool82_part_0208
    gPool6p82_pool82_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0211 : BasePool := (.node gPool6p82_pool82_part_0207
    gPool6p82_pool82_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0212 : BasePool := (.leaf ⟨((-5335,
    -3256, -5408), (-5960, 265, 5720), (-2080, 7592, -2519)), 2, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0213 : BasePool := (.leaf ⟨((-6713,
    -3316, 3500), (-116, -5887, -5800), (4820, -4760, 4735)), 4, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0214 : BasePool := (.node gPool6p82_pool82_part_0212
    gPool6p82_pool82_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0215 : BasePool := (.leaf ⟨((-3935, -7120, 1460), (7232,
    -4001, -20), (724, 1268, 8135)), 4, 4, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0216 : BasePool := (.leaf ⟨((2785,
    -7648, 1436), (7120, 1889, -3748), (3140, 2500, 7225)), 4, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0217 : BasePool := (.node gPool6p82_pool82_part_0215
    gPool6p82_pool82_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0218 : BasePool := (.node gPool6p82_pool82_part_0214
    gPool6p82_pool82_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0219 : BasePool := (.node gPool6p82_pool82_part_0211
    gPool6p82_pool82_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0220 : BasePool := (.node gPool6p82_pool82_part_0204
    gPool6p82_pool82_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0221 : BasePool := (.leaf ⟨((3265, -7400, 1700), (440,
    -1663, -8084), (7580, 3284, -263)), 2, 5, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0222 : BasePool := (.leaf ⟨((4705, 5860, 3440), (5660,
    -5695, 1960), (3760, 1240, -7255)), 2, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0223 : BasePool := (.node gPool6p82_pool82_part_0221
    gPool6p82_pool82_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0224 : BasePool := (.leaf ⟨((-7225, 3860, 1100), (116,
    2465,
    -7888), (-4012, -6880, -2209)), 1, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0225 : BasePool := (.leaf ⟨((-1207, 2576, 7760), (-8176,
    -457, -1120), (80, -7840, 2615)), 1, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0226 : BasePool := (.node gPool6p82_pool82_part_0224
    gPool6p82_pool82_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0227 : BasePool := (.node gPool6p82_pool82_part_0223
    gPool6p82_pool82_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0228 : BasePool := (.leaf ⟨((-4609, -6712, 1420), (5720,
    -2815, 5260), (-3788, 3916, 6215)), 2, 1,
    12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0229 : BasePool := (.leaf ⟨((-6017, 4756, 3080), (-2156,
    2233, -7660), (-5240, -6380, -385)), 2, 4, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0230 : BasePool := (.node gPool6p82_pool82_part_0228
    gPool6p82_pool82_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0231 : BasePool := (.leaf ⟨((-2057, -2440, 7624), (-6920,
    -3415, -2960), (4024, -7120, -1193)), 3, 2,
    4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0232 : BasePool := (.leaf ⟨((-3871, -1040, 7228), (-7072,
    -1505, -4004), (1820, -8060, -185)), 4, 3, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0233 : BasePool := (.node gPool6p82_pool82_part_0231
    gPool6p82_pool82_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0234 : BasePool := (.node gPool6p82_pool82_part_0230
    gPool6p82_pool82_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0235 : BasePool := (.node gPool6p82_pool82_part_0227
    gPool6p82_pool82_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0236 : BasePool := (.leaf ⟨((2695, -7052, 3364), (6860,
    3839, 2552), (-3740, 1960,
    7105)), 1, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0237 : BasePool := (.leaf ⟨((-1145, -4340, 6940), (-7028,
    -3071, -3080), (4196, -6328,
    -3265)), 1, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0238 : BasePool := (.node gPool6p82_pool82_part_0236
    gPool6p82_pool82_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0239 : BasePool := (.leaf ⟨((-3385, 6020, -4540), (1340,
    -4417, -6856), (-7420,
    -3544, 833)), 1, 5, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0240 : BasePool := (.leaf ⟨((-641, 812, -8200), (5740,
    5945,
    140), (5912, -5684,
    -1025)), 4, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0241 : BasePool := (.node gPool6p82_pool82_part_0239
    gPool6p82_pool82_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0242 : BasePool := (.node gPool6p82_pool82_part_0238
    gPool6p82_pool82_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0243 : BasePool := (.leaf ⟨((-6559, -3812, 3280), (-4100,
    7175, 140),
    (-2912, -1516, -7585)), 4, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0244 : BasePool := (.leaf ⟨((1985, 7400, -3100), (5480,
    -3583, -5044),
    (-5860, -844, -5767)), 1, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0245 : BasePool := (.node gPool6p82_pool82_part_0243
    gPool6p82_pool82_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0246 : BasePool := (.leaf ⟨((-4663, 4400, -5216), (3280,
    6985,
    2960), (5984, -400, -5687)), 2, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0247 : BasePool := (.leaf ⟨((-8135, 1396, 428), (-340,
    545,
    -8240),
    (-1420, -8128, -479)), 2, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0248 : BasePool := (.node gPool6p82_pool82_part_0246
    gPool6p82_pool82_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0249 : BasePool := (.node gPool6p82_pool82_part_0245
    gPool6p82_pool82_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0250 : BasePool := (.node gPool6p82_pool82_part_0242
    gPool6p82_pool82_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0251 : BasePool := (.node gPool6p82_pool82_part_0235
    gPool6p82_pool82_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0252 : BasePool := (.node gPool6p82_pool82_part_0220
    gPool6p82_pool82_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0253 : BasePool := (.node gPool6p82_pool82_part_0189
    gPool6p82_pool82_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0254 : BasePool := (.node gPool6p82_pool82_part_0126
    gPool6p82_pool82_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0255 : BasePool := (.leaf ⟨((5975, -4400, 3640), (5008,
    6569, -280), (-2744, 2408, 7415)), 4, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0256 : BasePool := (.leaf ⟨((2825, 5272, -5704), (-7400,
    3671, -272), (2360, 5200, 5975)), 3, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0257 : BasePool := (.node gPool6p82_pool82_part_0255
    gPool6p82_pool82_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0258 : BasePool := (.leaf ⟨((-5887, 4916, 3080), (116,
    4487,
    -6940), (-5800, -4900, -3265)), 1, 4, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0259 : BasePool := (.leaf ⟨((6335, 5180, -1160), (4988,
    -5191, 4060), (1816, -3812, -7105)), 2, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0260 : BasePool := (.node gPool6p82_pool82_part_0258
    gPool6p82_pool82_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0261 : BasePool := (.node gPool6p82_pool82_part_0257
    gPool6p82_pool82_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0262 : BasePool := (.leaf ⟨((-6185, 5216, -1688), (4640,
    3625, -5800), (-2920, -5288, -5641)), 3, 6, 7,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0263 : BasePool := (.leaf ⟨((-6313, 3784, 3760), (-3016,
    -7337, 2320), (4400, 400, 6985)), 4, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0264 : BasePool := (.node gPool6p82_pool82_part_0262
    gPool6p82_pool82_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0265 : BasePool := (.leaf ⟨((-3655, -7004, 2428), (-4540,
    4255, 5440), (-5860, 1072, -5729)), 4, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0266 : BasePool := (.leaf ⟨((-1015, 6680, 4760), (5800,
    -2807, 5176), (5800, 3976, -4343)), 1, 6, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0267 : BasePool := (.node gPool6p82_pool82_part_0265
    gPool6p82_pool82_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0268 : BasePool := (.node gPool6p82_pool82_part_0264
    gPool6p82_pool82_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0269 : BasePool := (.node gPool6p82_pool82_part_0261
    gPool6p82_pool82_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0270 : BasePool := (.leaf ⟨((-7745, -1660, -2360),
    (-1028,
    -4729, 6700), (-2696, 6572,
    4225)), 3, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0271 : BasePool := (.leaf ⟨((-7389, 90, -3702), (-2730,
    -5715, 5310), (-2502, 5970, 5139)),
    0, 2, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0272 : BasePool := (.node gPool6p82_pool82_part_0270
    gPool6p82_pool82_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0273 : BasePool := (.leaf ⟨((-1245, 8154, 522), (-7290,
    -1347, 3654), (3690, 90, 7395)), 0,
    5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0274 : BasePool := (.leaf ⟨((-6815, 580, -4640), (1828,
    7879, -1700), (4304, -2428, -6625)), 1, 1, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0275 : BasePool := (.node gPool6p82_pool82_part_0273
    gPool6p82_pool82_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0276 : BasePool := (.node gPool6p82_pool82_part_0272
    gPool6p82_pool82_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0277 : BasePool := (.leaf ⟨((-6313, -3784, -3760), (3016,
    -7337, 2320), (-4400, 400, 6985)),
    1, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0278 : BasePool := (.leaf ⟨((-7687, -1420, 2684), (-3020,
    2815, -7160), (316, -7640, -3137)), 1,
    2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0279 : BasePool := (.node gPool6p82_pool82_part_0277
    gPool6p82_pool82_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0280 : BasePool := (.leaf ⟨((-4609, -1420, -6712),
    (-3788,
    -6215, 3916), (-5720, 5260, 2815)),
    1, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0281 : BasePool := (.leaf ⟨((5855, -5740, 1040), (5684,
    5945, 812), (-1312, 140, 8159)), 1, 2, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0282 : BasePool := (.node gPool6p82_pool82_part_0280
    gPool6p82_pool82_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0283 : BasePool := (.node gPool6p82_pool82_part_0279
    gPool6p82_pool82_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0284 : BasePool := (.node gPool6p82_pool82_part_0276
    gPool6p82_pool82_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0285 : BasePool := (.node gPool6p82_pool82_part_0269
    gPool6p82_pool82_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0286 : BasePool := (.leaf ⟨((1823, -2500, 7664), (-5860,
    4985, 3020),
    (-5536, -6100, -673)), 1, 2, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0287 : BasePool := (.leaf ⟨((5879, -2440, -5272), (1928,
    7895, -1504),
    (5480, -160, 6185)), 1, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0288 : BasePool := (.node gPool6p82_pool82_part_0286
    gPool6p82_pool82_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0289 : BasePool := (.leaf ⟨((-7295, 2260, 3160), (-1964,
    3655, -7148),
    (-3352, -7060, -2689)), 1, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0290 : BasePool := (.leaf ⟨((7465, 3520, -440), (-3520,
    7223, -1936),
    (-440, 1936, 8023)), 1, 5, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0291 : BasePool := (.node gPool6p82_pool82_part_0289
    gPool6p82_pool82_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0292 : BasePool := (.node gPool6p82_pool82_part_0288
    gPool6p82_pool82_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0293 : BasePool := (.leaf ⟨((-5695, 4964, -3352), (5860,
    5575, -1700), (1240, -3548, -7361)), 1, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0294 : BasePool := (.leaf ⟨((-2465, -1420, -7760),
    (-2668,
    7801, -580), (7424, 2332, -2785)), 3, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0295 : BasePool := (.node gPool6p82_pool82_part_0293
    gPool6p82_pool82_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0296 : BasePool := (.leaf ⟨((5345, 3760, 5060), (-4768,
    6751, 20), (-4124, -2932, 6535)), 3, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0297 : BasePool := (.leaf ⟨((71, 1828, 8060), (5860,
    -5695,
    1240),
    (5828, 5704, -1345)), 3, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0298 : BasePool := (.node gPool6p82_pool82_part_0296
    gPool6p82_pool82_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0299 : BasePool := (.node gPool6p82_pool82_part_0295
    gPool6p82_pool82_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0300 : BasePool := (.node gPool6p82_pool82_part_0292
    gPool6p82_pool82_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0301 : BasePool := (.leaf ⟨((-6913, -1484, 4280),
    (4084, 1337, 7060), (-1960, 8020, -385)), 3, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0302 : BasePool := (.leaf ⟨((6239, -3248, 4340), (4480,
    6815, -1340), (-3052, 3364, 6905)), 3, 1, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0303 : BasePool := (.node gPool6p82_pool82_part_0301
    gPool6p82_pool82_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0304 : BasePool := (.leaf ⟨((6919, 2300, 3892), (4508,
    -2975, -6256), (-340, 7360, -3745)), 3, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0305 : BasePool := (.leaf ⟨((4105, -7048, 1336), (-440,
    1289,
    8152), (-7160, -4120, 265)), 3, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0306 : BasePool := (.node gPool6p82_pool82_part_0304
    gPool6p82_pool82_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0307 : BasePool := (.node gPool6p82_pool82_part_0303
    gPool6p82_pool82_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0308 : BasePool := (.leaf ⟨((-6625, -1424, -4732),
    (640, -8095, 1540), (-4900, 868, 6599)), 3, 5, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0309 : BasePool := (.leaf ⟨((-4255, -932, -7024), (4540,
    -6649, -1868), (-5440, -4820, 3935)), 3, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0310 : BasePool := (.node gPool6p82_pool82_part_0308
    gPool6p82_pool82_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0311 : BasePool := (.leaf ⟨((1015, -5800, 5800),
    (4760, -4343, -5176), (6680, 3976, 2807)), 3, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0312 : BasePool := (.leaf ⟨((-3335, -2668, -7076),
    (5620, -6049, -368), (-5060, -4960, 4255)), 3, 6, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0313 : BasePool := (.node gPool6p82_pool82_part_0311
    gPool6p82_pool82_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0314 : BasePool := (.node gPool6p82_pool82_part_0310
    gPool6p82_pool82_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0315 : BasePool := (.node gPool6p82_pool82_part_0307
    gPool6p82_pool82_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0316 : BasePool := (.node gPool6p82_pool82_part_0300
    gPool6p82_pool82_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0317 : BasePool := (.node gPool6p82_pool82_part_0285
    gPool6p82_pool82_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0318 : BasePool := (.leaf ⟨((-2233, 4756, -6380), (2156,
    -6017, -5240), (-7660, -3080, 385)), 4, 1, 20,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0319 : BasePool := (.leaf ⟨((-6983, 3860, 2156), (-4340,
    -5215, -4720), (-844, -5120, 6433)), 4, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0320 : BasePool := (.node gPool6p82_pool82_part_0318
    gPool6p82_pool82_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0321 : BasePool := (.leaf ⟨((5345, -5060, 3760), (4124,
    6535, 2932), (-4768, -20, 6751)), 4, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0322 : BasePool := (.leaf ⟨((-4031, -1240, -7108), (7192,
    -1345, -3844), (-580, -8060, 1735)), 4, 2, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0323 : BasePool := (.node gPool6p82_pool82_part_0321
    gPool6p82_pool82_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0324 : BasePool := (.node gPool6p82_pool82_part_0320
    gPool6p82_pool82_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0325 : BasePool := (.leaf ⟨((6239, -4340, -3248), (3052,
    6905, -3364), (4480, 1340, 6815)), 4, 2,
    20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0326 : BasePool := (.leaf ⟨((2233, -7660, 2156), (6380,
    385,
    -5240), (4756, 3080, 6017)), 4, 3, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0327 : BasePool := (.node gPool6p82_pool82_part_0325
    gPool6p82_pool82_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0328 : BasePool := (.leaf ⟨((505, -6940, 4460), (-5956,
    2785, 5008), (-5708, -3520, -4831)), 4, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0329 : BasePool := (.leaf ⟨((4985, -6500, -1100), (5660,
    4927, -3464), (3380, 1336, 7423)), 4, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0330 : BasePool := (.node gPool6p82_pool82_part_0328
    gPool6p82_pool82_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0331 : BasePool := (.node gPool6p82_pool82_part_0327
    gPool6p82_pool82_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0332 : BasePool := (.node gPool6p82_pool82_part_0324
    gPool6p82_pool82_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0333 : BasePool := (.leaf ⟨((-7105, 676, 4168), (-4060,
    -3335, -6380), (1160, -7532, 3199)),
    4, 5, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0334 : BasePool := (.leaf ⟨((-8135, -1180, 860), (-1340,
    7967, -1744), (-580, -1856, -8033)), 4,
    5, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0335 : BasePool := (.node gPool6p82_pool82_part_0333
    gPool6p82_pool82_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0336 : BasePool := (.leaf ⟨((3905, 4924, 5368), (5060,
    -6215, 2020), (5240, 2332, -5951)), 4,
    6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0337 : BasePool := (.leaf ⟨((6815, -1856, -4292), (-3760,
    2335, -6980), (2780, 7708, 1081)), 4, 6, 8,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0338 : BasePool := (.node gPool6p82_pool82_part_0336
    gPool6p82_pool82_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0339 : BasePool := (.node gPool6p82_pool82_part_0335
    gPool6p82_pool82_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0340 : BasePool := (.leaf ⟨((8225, 556, 592), (140,
    -6905,
    4540), (800, -4508, -6881)), 4,
    6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0341 : BasePool := (.leaf ⟨((3103, 4060, -6496), (4060,
    -6815, -2320), (-6496, -2320, -4553)), 2, 2,
    7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0342 : BasePool := (.node gPool6p82_pool82_part_0340
    gPool6p82_pool82_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0343 : BasePool := (.leaf ⟨((-3325, 6650, 3610), (1862,
    4541, -6650), (-7334, -1862, -3325)), 2,
    1, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0344 : BasePool := (.leaf ⟨((-8159, -812, 1040), (-140,
    -5945, -5740), (1312, -5684, 5855)), 2, 1, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0345 : BasePool := (.node gPool6p82_pool82_part_0343
    gPool6p82_pool82_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0346 : BasePool := (.node gPool6p82_pool82_part_0342
    gPool6p82_pool82_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0347 : BasePool := (.node gPool6p82_pool82_part_0339
    gPool6p82_pool82_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0348 : BasePool := (.node gPool6p82_pool82_part_0332
    gPool6p82_pool82_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0349 : BasePool := (.leaf ⟨((4985, 3380, -5660), (6548,
    -3361, 3760), (-764,
    -6752, -4705)), 2, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0350 : BasePool := (.leaf ⟨((-3335, 7540, -580), (-6964,
    -2815, 3448), (2948,
    1880, 7489)), 2, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0351 : BasePool := (.node gPool6p82_pool82_part_0349
    gPool6p82_pool82_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0352 : BasePool := (.leaf ⟨((5345, -3760, -5060), (4768,
    6751, 20), (4124,
    -2932, 6535)), 2, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0353 : BasePool := (.leaf ⟨((-7295, 3160, -2260), (-3352,
    -2689, 7060), (1964, 7148,
    3655)), 2, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0354 : BasePool := (.node gPool6p82_pool82_part_0352
    gPool6p82_pool82_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0355 : BasePool := (.node gPool6p82_pool82_part_0351
    gPool6p82_pool82_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0356 : BasePool := (.leaf ⟨((-6817, 4556, -1040), (556,
    2617, 7820), (4640,
    6380, -2465)), 2, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0357 : BasePool := (.leaf ⟨((449, 8168, 1180), (8200,
    -575,
    860), (932, 1124,
    -8135)), 2, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0358 : BasePool := (.node gPool6p82_pool82_part_0356
    gPool6p82_pool82_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0359 : BasePool := (.leaf ⟨((6335, 3140, -4280), (-5180,
    5113, -3916), (1160,
    5684, 5887)), 2, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0360 : BasePool := (.leaf ⟨((5879, 5272, -2440), (-5480,
    6185, 160), (1928, 1504,
    7895)), 3, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0361 : BasePool := (.node gPool6p82_pool82_part_0359
    gPool6p82_pool82_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0362 : BasePool := (.node gPool6p82_pool82_part_0358
    gPool6p82_pool82_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0363 : BasePool := (.node gPool6p82_pool82_part_0355
    gPool6p82_pool82_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0364 : BasePool := (.leaf ⟨((-7295, -3160, 2260), (3352,
    -2689,
    7060), (-1964, 7148, 3655)), 3, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0365 : BasePool := (.leaf ⟨((2233, -4756, -6380), (-7756,
    -2783,
    -640), (-1780, 6160, -5215)), 3, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0366 : BasePool := (.node gPool6p82_pool82_part_0364
    gPool6p82_pool82_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0367 : BasePool := (.leaf ⟨((-6905, 1340, -4340), (-3364,
    -6815, 3248), (-3052, 4480, 6239)), 3, 2, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0368 : BasePool := (.leaf ⟨((4031, 580, -7192), (7108,
    -1735,
    3844), (-1240, -8060, -1345)), 3, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0369 : BasePool := (.node gPool6p82_pool82_part_0367
    gPool6p82_pool82_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0370 : BasePool := (.node gPool6p82_pool82_part_0366
    gPool6p82_pool82_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0371 : BasePool := (.leaf ⟨((-6815, 4640, 580),
    (1616, 1375, 7988), (4388, 6700, -2041)), 3, 2, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0372 : BasePool := (.leaf ⟨((7745, 1540, -2440), (-2884,
    4345, -6412), (88, 6860, 4609)), 3, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0373 : BasePool := (.node gPool6p82_pool82_part_0371
    gPool6p82_pool82_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0374 : BasePool := (.leaf ⟨((769, 1208, 8140), (8200,
    575, -860), (-692, 8156, -1145)), 3, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0375 : BasePool := (.leaf ⟨((-505, 5956, 5708), (6940,
    -2785,
    3520), (4460, 5008, -4831)), 3, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0376 : BasePool := (.node gPool6p82_pool82_part_0374
    gPool6p82_pool82_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0377 : BasePool := (.node gPool6p82_pool82_part_0373
    gPool6p82_pool82_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0378 : BasePool := (.node gPool6p82_pool82_part_0370
    gPool6p82_pool82_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0379 : BasePool := (.node gPool6p82_pool82_part_0363
    gPool6p82_pool82_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0380 : BasePool := (.node gPool6p82_pool82_part_0348
    gPool6p82_pool82_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0381 : BasePool := (.node gPool6p82_pool82_part_0317
    gPool6p82_pool82_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0382 : BasePool := (.leaf ⟨((-2615, 6224, 4768), (-3760,
    3415, -6520), (-6880, -4232, 1751)), 3, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0383 : BasePool := (.leaf ⟨((-7105, 4060, -1160), (1628,
    4729, 6580), (3896, 5428, -4865)), 4, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0384 : BasePool := (.node gPool6p82_pool82_part_0382
    gPool6p82_pool82_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0385 : BasePool := (.leaf ⟨((6457, -1540, -4924), (-2180,
    6335, -4840), (4676, 5080, 4543)), 4, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0386 : BasePool := (.leaf ⟨((6239, 4480, 3052), (-3248,
    6815, -3364), (-4340, 1340, 6905)), 4, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0387 : BasePool := (.node gPool6p82_pool82_part_0385
    gPool6p82_pool82_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0388 : BasePool := (.node gPool6p82_pool82_part_0384
    gPool6p82_pool82_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0389 : BasePool := (.leaf ⟨((-4729, 1420, 6628), (6028,
    -2815, 4904), (3100, 7640, 575)), 4, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0390 : BasePool := (.leaf ⟨((-3809, 6812, 2720), (-580,
    -3335, 7540), (7312, 3284, 2015)), 4, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0391 : BasePool := (.node gPool6p82_pool82_part_0389
    gPool6p82_pool82_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0392 : BasePool := (.leaf ⟨((6559, 4688, 1820), (640,
    -3745,
    7340), (4988, -5684, -3335)), 4, 4, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0393 : BasePool := (.leaf ⟨((7753, 896, 2720), (896,
    6697,
    -4760), (-2720, 4760, 6185)), 4, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0394 : BasePool := (.node gPool6p82_pool82_part_0392
    gPool6p82_pool82_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0395 : BasePool := (.node gPool6p82_pool82_part_0391
    gPool6p82_pool82_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0396 : BasePool := (.node gPool6p82_pool82_part_0388
    gPool6p82_pool82_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0397 : BasePool := (.leaf ⟨((-7361, 3548, -1240), (1700,
    5575, 5860), (3352, 4964, -5695)), 4, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0398 : BasePool := (.leaf ⟨((6003, 5370, 1854), (3654,
    -5715, 4722), (4350, -2610, -6525)), 0, 2, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0399 : BasePool := (.node gPool6p82_pool82_part_0397
    gPool6p82_pool82_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0400 : BasePool := (.leaf ⟨((2695, 7660, 1540), (-7732,
    2849, -640), (-1124, -1232, 8095)), 1, 1, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0401 : BasePool := (.leaf ⟨((7199, 32, -4060), (2320,
    -6815,
    4060), (-3332, -4676, -5945)), 1, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0402 : BasePool := (.node gPool6p82_pool82_part_0400
    gPool6p82_pool82_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0403 : BasePool := (.node gPool6p82_pool82_part_0399
    gPool6p82_pool82_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0404 : BasePool := (.leaf ⟨((185, -8260, -220), (-7364,
    -65,
    -3752), (3748, 280, -7361)), 1, 2, 8,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0405 : BasePool := (.leaf ⟨((7423, -2360, 2764), (2920,
    7615, -1340), (-2164, 2180, 7673)), 1, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0406 : BasePool := (.node gPool6p82_pool82_part_0404
    gPool6p82_pool82_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0407 : BasePool := (.leaf ⟨((-6185, -4640, 2920), (5216,
    -3625, 5288), (-1688, 5800, 5641)), 1, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0408 : BasePool := (.leaf ⟨((5345, 5060, -3760), (-4124,
    6535, 2932), (4768, -20, 6751)), 1, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0409 : BasePool := (.node gPool6p82_pool82_part_0407
    gPool6p82_pool82_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0410 : BasePool := (.node gPool6p82_pool82_part_0406
    gPool6p82_pool82_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0411 : BasePool := (.node gPool6p82_pool82_part_0403
    gPool6p82_pool82_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0412 : BasePool := (.node gPool6p82_pool82_part_0396
    gPool6p82_pool82_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0413 : BasePool := (.leaf ⟨((-265, 5960, 5720), (-3256,
    -5335, 5408), (7592, -2080, 2519)),
    1, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0414 : BasePool := (.leaf ⟨((-7711, -400, 2948), (2848,
    1375, 7636), (-860, 8140, -1145)), 1, 3, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0415 : BasePool := (.node gPool6p82_pool82_part_0413
    gPool6p82_pool82_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0416 : BasePool := (.leaf ⟨((6239, 4340, 3248), (-3052,
    6905, -3364), (-4480, 1340, 6815)), 1, 3,
    17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0417 : BasePool := (.leaf ⟨((-2615, -4640, -6320),
    (-6880,
    4553, -496), (3760, 5104, -5303)), 1, 5, 3,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0418 : BasePool := (.node gPool6p82_pool82_part_0416
    gPool6p82_pool82_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0419 : BasePool := (.node gPool6p82_pool82_part_0415
    gPool6p82_pool82_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0420 : BasePool := (.leaf ⟨((-2135, -7976, -368), (6440,
    -1495, -4960), (4720, -1568, 6601)),
    1, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0421 : BasePool := (.leaf ⟨((-5575, 4796, -3772), (-5860,
    -2785, 5120), (1700, 6128, 5279)), 1, 5,
    8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0422 : BasePool := (.node gPool6p82_pool82_part_0420
    gPool6p82_pool82_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0423 : BasePool := (.leaf ⟨((4985, 6548, 764), (-3380,
    3361,
    -6752), (-5660, 3760, 4705)), 1, 5,
    8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0424 : BasePool := (.leaf ⟨((-3935, -4820, 5440), (6220,
    967, 5356), (-3760, 6644, 3167)), 1, 5, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0425 : BasePool := (.node gPool6p82_pool82_part_0423
    gPool6p82_pool82_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0426 : BasePool := (.node gPool6p82_pool82_part_0422
    gPool6p82_pool82_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0427 : BasePool := (.node gPool6p82_pool82_part_0419
    gPool6p82_pool82_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0428 : BasePool := (.leaf ⟨((-6215, 4924, 2332), (-5060,
    -3905, -5240), (-2020,
    -5368, 5951)), 1, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0429 : BasePool := (.leaf ⟨((-3935, -2720, -6740), (7120,
    97, -4196), (1460, -7804,
    2297)), 1, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0430 : BasePool := (.node gPool6p82_pool82_part_0428
    gPool6p82_pool82_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0431 : BasePool := (.leaf ⟨((5887, -5684, 1160), (-4084,
    -2887, 6580), (-4120,
    -5260, -4865)), 2, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0432 : BasePool := (.leaf ⟨((-3641, -3188, -6700), (6380,
    2465, -4640), (3788,
    -7216, 1375)), 2, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0433 : BasePool := (.node gPool6p82_pool82_part_0431
    gPool6p82_pool82_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0434 : BasePool := (.node gPool6p82_pool82_part_0430
    gPool6p82_pool82_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0435 : BasePool := (.leaf ⟨((7801, -1532, -2260), (-580,
    -7615,
    3160), (-2668, -2824, -7295)), 2, 1, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0436 : BasePool := (.leaf ⟨((1537, 5800, 5684), (-5800,
    -3265,
    4900), (5684, -4900, 3463)), 2, 3, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0437 : BasePool := (.node gPool6p82_pool82_part_0435
    gPool6p82_pool82_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0438 : BasePool := (.leaf ⟨((-5687, -2960, 5216), (400,
    6985,
    4400), (-5984, 3280, -4663)), 2, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0439 : BasePool := (.leaf ⟨((8225, -784, -212), (640,
    7585,
    -3220),
    (500, 3188, 7609)), 2, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0440 : BasePool := (.node gPool6p82_pool82_part_0438
    gPool6p82_pool82_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0441 : BasePool := (.node gPool6p82_pool82_part_0437
    gPool6p82_pool82_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0442 : BasePool := (.node gPool6p82_pool82_part_0434
    gPool6p82_pool82_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0443 : BasePool := (.node gPool6p82_pool82_part_0427
    gPool6p82_pool82_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0444 : BasePool := (.node gPool6p82_pool82_part_0412
    gPool6p82_pool82_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0445 : BasePool := (.leaf ⟨((-6983,
    2156, -3860), (-844, 6433, 5120), (4340, 4720, -5215)), 3, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0446 : BasePool := (.leaf ⟨((-8063, 20,
    1816), (-340, -8135, -1420), (1784, -1460, 7937)), 3, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0447 : BasePool := (.node gPool6p82_pool82_part_0445
    gPool6p82_pool82_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0448 : BasePool := (.leaf ⟨((4777,
    1040, 6664), (-2800, 7735, 800), (-6136, -2720, 4823)), 3, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0449 : BasePool := (.leaf ⟨((-1889, -7648,
    2500), (-7120, 2785, 3140), (-3748, -1436, -7225)), 3, 4, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0450 : BasePool := (.node gPool6p82_pool82_part_0448
    gPool6p82_pool82_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0451 : BasePool := (.node gPool6p82_pool82_part_0447
    gPool6p82_pool82_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0452 : BasePool := (.leaf ⟨((6143, 1576, 5300), (4376,
    3457,
    -6100), (-3380, 7340, 1735)), 3, 4, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0453 : BasePool := (.leaf ⟨((6815,
    -4292, 1856), (-2780, -1081, 7708), (-3760, -6980, -2335)), 3, 6, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0454 : BasePool := (.node gPool6p82_pool82_part_0452
    gPool6p82_pool82_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0455 : BasePool := (.leaf ⟨((-6815, -3760, 2780), (-1856,
    -2335, -7708), (4292, -6980, 1081)), 4, 2, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0456 : BasePool := (.leaf ⟨((-2887, -2540, -7316), (6700,
    -4735, -1000), (-3884, -6280, 3713)), 4, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0457 : BasePool := (.node gPool6p82_pool82_part_0455
    gPool6p82_pool82_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0458 : BasePool := (.node gPool6p82_pool82_part_0454
    gPool6p82_pool82_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0459 : BasePool := (.node gPool6p82_pool82_part_0451
    gPool6p82_pool82_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0460 : BasePool := (.leaf ⟨((7801, -2668, -580), (-1420,
    -2465, -7760), (2332, 7424, -2785)), 4, 4,
    2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0461 : BasePool := (.leaf ⟨((-4927, 1336, -6500), (-3464,
    -7423, 1100), (-5660, 3380, 4985)), 4, 4, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0462 : BasePool := (.node gPool6p82_pool82_part_0460
    gPool6p82_pool82_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0463 : BasePool := (.leaf ⟨((-3031, 3808, -6680), (-2720,
    6185, 4760), (7192, 3944, -1015)), 4, 4,
    9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0464 : BasePool := (.leaf ⟨((673, 4736, 6740), (-1264,
    -6623, 4780), (8140, -1420, 185)), 4, 4, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0465 : BasePool := (.node gPool6p82_pool82_part_0463
    gPool6p82_pool82_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0466 : BasePool := (.node gPool6p82_pool82_part_0462
    gPool6p82_pool82_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0467 : BasePool := (.leaf ⟨((7105, 2552, -3364), (1960,
    3839, 7052), (3740, -6860, 2695)),
    4, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0468 : BasePool := (.leaf ⟨((-3625, -6488, 3616), (5800,
    41,
    5888), (-4640, 5120, 4535)), 4, 5, 16,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0469 : BasePool := (.node gPool6p82_pool82_part_0467
    gPool6p82_pool82_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0470 : BasePool := (.leaf ⟨((505, 3812, 7316), (6940,
    -4159,
    1688), (4460, 6040, -3455)), 4, 5, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0471 : BasePool := (.leaf ⟨((2785, 6128, 4796), (-5120,
    5279, -3772), (-5860, -1700, 5575)), 4, 6, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0472 : BasePool := (.node gPool6p82_pool82_part_0470
    gPool6p82_pool82_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0473 : BasePool := (.node gPool6p82_pool82_part_0469
    gPool6p82_pool82_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0474 : BasePool := (.node gPool6p82_pool82_part_0466
    gPool6p82_pool82_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0475 : BasePool := (.node gPool6p82_pool82_part_0459
    gPool6p82_pool82_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0476 : BasePool := (.leaf ⟨((-1015, -6680, -4760),
    (-5800,
    -2807, 5176),
    (-5800, 3976, -4343)), 4, 6, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0477 : BasePool := (.leaf ⟨((4105, 6392, -3256), (7160,
    -3881, 1408), (-440,
    -3520, -7465)), 4, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0478 : BasePool := (.node gPool6p82_pool82_part_0476
    gPool6p82_pool82_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0479 : BasePool := (.leaf ⟨((6905, -1532, 4276), (860,
    -7199, -3968),
    (4460, 3760, -5855)), 4, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0480 : BasePool := (.leaf ⟨((-1505, -5824, -5668),
    (-1040,
    5855, -5740),
    (8060, -332, -1799)), 4, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0481 : BasePool := (.node gPool6p82_pool82_part_0479
    gPool6p82_pool82_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0482 : BasePool := (.node gPool6p82_pool82_part_0478
    gPool6p82_pool82_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0483 : BasePool := (.leaf ⟨((-7415, -1960, 3080), (280,
    6647, 4904), (-3640, 4504, -5897)), 4, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0484 : BasePool := (.leaf ⟨((4995, -5478, -3654), (-6390,
    -2925, -4350), (1590, 5454, -6003)), 0, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0485 : BasePool := (.node gPool6p82_pool82_part_0483
    gPool6p82_pool82_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0486 : BasePool := (.leaf ⟨((-435, -7830, 2610),
    (-7290, -861, -3798), (3870, -2502, -6861)), 0, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0487 : BasePool := (.leaf ⟨((-377, 7780, 2764), (-580,
    -2785, 7760), (8236, 160, 673)), 1, 2, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0488 : BasePool := (.node gPool6p82_pool82_part_0486
    gPool6p82_pool82_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0489 : BasePool := (.node gPool6p82_pool82_part_0485
    gPool6p82_pool82_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0490 : BasePool := (.node gPool6p82_pool82_part_0482
    gPool6p82_pool82_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0491 : BasePool := (.leaf ⟨((-2015, -1760,
    -7820), (7664, -2785, -1348), (-2348, -7580, 2311)), 1, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0492 : BasePool := (.leaf ⟨((-4705, -5860,
    -3440), (6404, -2425, -4628), (2272, -5300, 5921)), 2, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0493 : BasePool := (.node gPool6p82_pool82_part_0491
    gPool6p82_pool82_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0494 : BasePool := (.leaf ⟨((-1505,
    -8060, 1040), (4004, 185, 7228), (-7072, 1820, 3871)), 2, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0495 : BasePool := (.leaf ⟨((-4609, -1420,
    6712), (-3788, -6215, -3916), (5720, -5260, 2815)), 2, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0496 : BasePool := (.node gPool6p82_pool82_part_0494
    gPool6p82_pool82_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0497 : BasePool := (.node gPool6p82_pool82_part_0493
    gPool6p82_pool82_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0498 : BasePool := (.leaf ⟨((6815, -1828, -4304), (580,
    7879, -2428), (4640, 1700, 6625)), 2, 5, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0499 : BasePool := (.leaf ⟨((2825, -5272, 5704), (7400,
    3671, -272), (-2360, 5200, 5975)), 2, 5, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0500 : BasePool := (.node gPool6p82_pool82_part_0498
    gPool6p82_pool82_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0501 : BasePool := (.leaf ⟨((-6215, -3916, -3788),
    (-5260,
    2815, 5720), (-1420, 6712, -4609)), 3, 5, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0502 : BasePool := (.leaf ⟨((-3935, 4820, -5440), (-6220,
    967, 5356), (3760, 6644, 3167)), 4, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0503 : BasePool := (.node gPool6p82_pool82_part_0501
    gPool6p82_pool82_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0504 : BasePool := (.node gPool6p82_pool82_part_0500
    gPool6p82_pool82_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0505 : BasePool := (.node gPool6p82_pool82_part_0497
    gPool6p82_pool82_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0506 : BasePool := (.node gPool6p82_pool82_part_0490
    gPool6p82_pool82_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0507 : BasePool := (.node gPool6p82_pool82_part_0475
    gPool6p82_pool82_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0508 : BasePool := (.node gPool6p82_pool82_part_0444
    gPool6p82_pool82_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0509 : BasePool := (.node gPool6p82_pool82_part_0381
    gPool6p82_pool82_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p82_pool82_part_0510 : BasePool := (.node gPool6p82_pool82_part_0254
    gPool6p82_pool82_part_0509)

/-- Generated certificate root. -/
noncomputable def pool82 : BasePool := gPool6p82_pool82_part_0510

theorem pool82_ok : poolValid 19 29 dirs19 dirs29 pool82 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
