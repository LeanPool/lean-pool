/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p75 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool75` for the quad geo pool6p75 case. -/
noncomputable abbrev gPool6p75_pool75_part_0000 : BasePool := (.leaf ⟨((4873, 4136, 5240), (2264,
    -7127, 3520), (6280, -640, -5335)), 4, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0001 : BasePool := (.leaf ⟨((-1343, 2024, -7900), (-7976,
    1343, 1700), (1700, 7900, 1735)), 4, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0002 : BasePool := (.node gPool6p75_pool75_part_0000
    gPool6p75_pool75_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0003 : BasePool := (.leaf ⟨((6583, 4544, 2080), (1856,
    -5417, 5960), (4640, -4280, -5335)), 3, 1, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0004 : BasePool := (.leaf ⟨((-377, -5564, -6100), (3364,
    5473,
    -5200), (7540, -2720, 2015)), 2, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0005 : BasePool := (.node gPool6p75_pool75_part_0003
    gPool6p75_pool75_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0006 : BasePool := (.node gPool6p75_pool75_part_0002
    gPool6p75_pool75_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0007 : BasePool := (.leaf ⟨((-2695, -7108, 3244),
    (1540, 2881, 7592), (-7660, 3080, 385)), 2, 6, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0008 : BasePool := (.leaf ⟨((6313, 3184, -4280), (4784,
    -6313, 2360), (-2360, -4280, -6665)), 1, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0009 : BasePool := (.node gPool6p75_pool75_part_0007
    gPool6p75_pool75_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0010 : BasePool := (.leaf ⟨((3583, -5044, -5480),
    (844, -5767, 5860), (-7400, -3100, -1985)), 3, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0011 : BasePool := (.leaf ⟨((1975, 8000, 640), (-4288,
    1609, -6880), (-6784, 1312, 4535)), 3, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0012 : BasePool := (.node gPool6p75_pool75_part_0010
    gPool6p75_pool75_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0013 : BasePool := (.node gPool6p75_pool75_part_0009
    gPool6p75_pool75_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0014 : BasePool := (.node gPool6p75_pool75_part_0006
    gPool6p75_pool75_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0015 : BasePool := (.leaf ⟨((-1985,
    1400, 7900), (-1960, 7807, -1876), (-7780, -2324, -1543)), 3, 6, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0016 : BasePool := (.leaf ⟨((-1799, 332,
    8060), (-5740, -5855, -1040), (5668, -5824, 1505)), 4, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0017 : BasePool := (.node gPool6p75_pool75_part_0015
    gPool6p75_pool75_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0018 : BasePool := (.leaf ⟨((-5369,
    -6092, 1540), (-6220, 4865, -2440), (892, -2744, -7745)), 1, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0019 : BasePool := (.leaf ⟨((-505, -6940,
    -4460), (-8140, 1145, -860), (1340, 4340, -6905)), 2, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0020 : BasePool := (.node gPool6p75_pool75_part_0018
    gPool6p75_pool75_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0021 : BasePool := (.node gPool6p75_pool75_part_0017
    gPool6p75_pool75_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0022 : BasePool := (.leaf ⟨((2495, 4540, 6440), (7868,
    -1799, -1780), (424, 6668, -4865)), 3, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0023 : BasePool := (.leaf ⟨((-841,
    -7888, -2320), (-2320, 2465, -7540), (7888, -116, -2465)), 1, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0024 : BasePool := (.node gPool6p75_pool75_part_0022
    gPool6p75_pool75_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0025 : BasePool := (.leaf ⟨((-6625, -4640, -1700), (640,
    -3625, 7400), (-4900, 5800, 3265)), 4, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0026 : BasePool := (.leaf ⟨((-4985, -3380, -5660),
    (-4540,
    -3385, 6020), (-4780, 6740, 185)), 1, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0027 : BasePool := (.node gPool6p75_pool75_part_0025
    gPool6p75_pool75_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0028 : BasePool := (.node gPool6p75_pool75_part_0024
    gPool6p75_pool75_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0029 : BasePool := (.node gPool6p75_pool75_part_0021
    gPool6p75_pool75_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0030 : BasePool := (.node gPool6p75_pool75_part_0014
    gPool6p75_pool75_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0031 : BasePool := (.leaf ⟨((1015, -200, 8200), (-5800,
    5825, 860), (-5800, -5860, 575)), 1,
    0, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0032 : BasePool := (.leaf ⟨((6185, 2920, -4640), (-3160,
    7615, 580), (4480, 1340, 6815)), 4, 0, 20,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0033 : BasePool := (.node gPool6p75_pool75_part_0031
    gPool6p75_pool75_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0034 : BasePool := (.leaf ⟨((-7827, -1350, 2286), (-486,
    7725, 2898), (-2610, 2610, -7395)), 0, 3, 8,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0035 : BasePool := (.leaf ⟨((6525, 4722, -1854), (2610,
    -5715, -5370), (-4350, 3654, -6003)), 0, 5, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0036 : BasePool := (.node gPool6p75_pool75_part_0034
    gPool6p75_pool75_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0037 : BasePool := (.node gPool6p75_pool75_part_0033
    gPool6p75_pool75_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0038 : BasePool := (.leaf ⟨((-7533, 2106, 2670), (1590,
    -3555, 7290), (3006, 7158, 2835)), 0, 1, 3,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0039 : BasePool := (.leaf ⟨((-3027, -5886, -4950), (270,
    5235, -6390), (7686, -2502, -1725)), 0, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0040 : BasePool := (.node gPool6p75_pool75_part_0038
    gPool6p75_pool75_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0041 : BasePool := (.leaf ⟨((-6727, 2564, -4060), (-1564,
    -7777, -2320), (-4540, -1120, 6815)), 1, 1, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0042 : BasePool := (.leaf ⟨((-2311, -748, -7900), (-6700,
    -4225, 2360), (-4252, 7064, 575)), 1, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0043 : BasePool := (.node gPool6p75_pool75_part_0041
    gPool6p75_pool75_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0044 : BasePool := (.node gPool6p75_pool75_part_0040
    gPool6p75_pool75_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0045 : BasePool := (.node gPool6p75_pool75_part_0037
    gPool6p75_pool75_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0046 : BasePool := (.leaf ⟨((6583, -1856, -4640), (4544,
    5417, 4280), (2080, -5960, 5335)),
    1, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0047 : BasePool := (.leaf ⟨((-959, -7112, -4100), (8200,
    -1025, -140), (-388, -4084, 7175)), 1, 1,
    13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0048 : BasePool := (.node gPool6p75_pool75_part_0046
    gPool6p75_pool75_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0049 : BasePool := (.leaf ⟨((-1247, -1100, -8096),
    (-6380,
    -4985, 1660), (-5104, 6500, -97)), 1,
    2, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0050 : BasePool := (.leaf ⟨((-2569, -5080, -5992), (7192,
    1015, -3944), (3160, -6440, 4105)), 1, 2,
    12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0051 : BasePool := (.node gPool6p75_pool75_part_0049
    gPool6p75_pool75_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0052 : BasePool := (.node gPool6p75_pool75_part_0048
    gPool6p75_pool75_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0053 : BasePool := (.leaf ⟨((-7721, -1880, 2272), (2728,
    -2135, 7504), (-1120, 7760,
    2615)), 1, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0054 : BasePool := (.leaf ⟨((-6089, 640, -5552), (-2048,
    -7895, 1336), (-5200, 2360,
    5975)), 1, 2, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0055 : BasePool := (.node gPool6p75_pool75_part_0053
    gPool6p75_pool75_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0056 : BasePool := (.leaf ⟨((8225, -640, 500), (16, 5215,
    6412), (-812, -6380,
    5191)), 1, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0057 : BasePool := (.leaf ⟨((2209, -1100, 7888), (4012,
    7225, -116), (-6880, 3860, 2465)),
    1, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0058 : BasePool := (.node gPool6p75_pool75_part_0056
    gPool6p75_pool75_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0059 : BasePool := (.node gPool6p75_pool75_part_0055
    gPool6p75_pool75_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0060 : BasePool := (.node gPool6p75_pool75_part_0052
    gPool6p75_pool75_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0061 : BasePool := (.node gPool6p75_pool75_part_0045
    gPool6p75_pool75_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0062 : BasePool := (.node gPool6p75_pool75_part_0030
    gPool6p75_pool75_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0063 : BasePool := (.leaf ⟨((-8135, -860, 1180), (-1124,
    -575, -8168), (932, -8200, 449)), 1, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0064 : BasePool := (.leaf ⟨((7879, -1700, 1828), (-2428,
    -6625,
    4304), (580, -4640, -6815)), 1, 3, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0065 : BasePool := (.node gPool6p75_pool75_part_0063
    gPool6p75_pool75_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0066 : BasePool := (.leaf ⟨((-4225, -3640, -6100), (3944,
    -7105, 1508), (-5908, -2140, 5369)), 1, 3, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0067 : BasePool := (.leaf ⟨((6265, 5380, 340), (2212,
    -3041,
    7360), (4916, -5488, -3745)), 1, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0068 : BasePool := (.node gPool6p75_pool75_part_0066
    gPool6p75_pool75_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0069 : BasePool := (.node gPool6p75_pool75_part_0065
    gPool6p75_pool75_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0070 : BasePool := (.leaf ⟨((5975, 1232, 5576),
    (4400, 4151, -5632), (-3640, 7040, 2345)), 1, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0071 : BasePool := (.leaf ⟨((4985, 6500, 1100), (-5660,
    4927, -3464), (-3380, 1336, 7423)), 1, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0072 : BasePool := (.node gPool6p75_pool75_part_0070
    gPool6p75_pool75_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0073 : BasePool := (.leaf ⟨((-4087, 584, -7160),
    (3016, -7337, -2320), (-6520, -3760, 3415)), 2, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0074 : BasePool := (.leaf ⟨((2401, 7900, 368),
    (-7868, 2425, -724), (-800, -140, 8225)), 2, 2, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0075 : BasePool := (.node gPool6p75_pool75_part_0073
    gPool6p75_pool75_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0076 : BasePool := (.node gPool6p75_pool75_part_0072
    gPool6p75_pool75_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0077 : BasePool := (.node gPool6p75_pool75_part_0069
    gPool6p75_pool75_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0078 : BasePool := (.leaf ⟨((-8135, -1460, 20), (-724,
    3935,
    -7232), (1268, -7120, -4001)), 2, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0079 : BasePool := (.leaf ⟨((-457, -7840, -2576), (1120,
    -2615, 7760), (-8176, 80, 1207)), 2, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0080 : BasePool := (.node gPool6p75_pool75_part_0078
    gPool6p75_pool75_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0081 : BasePool := (.leaf ⟨((5641, 5800, 1688), (5288,
    -3625, -5216), (-2920, 4640, -6185)), 2, 2, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0082 : BasePool := (.leaf ⟨((511, -140, -8248), (-7052,
    -4295, -364), (-4280, 7060, -385)), 2, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0083 : BasePool := (.node gPool6p75_pool75_part_0081
    gPool6p75_pool75_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0084 : BasePool := (.node gPool6p75_pool75_part_0080
    gPool6p75_pool75_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0085 : BasePool := (.leaf ⟨((2135, 6440, 4720), (-7976,
    1495, 1568), (368, -4960, 6601)), 2, 3, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0086 : BasePool := (.leaf ⟨((-5897, 3640, -4504), (-3080,
    -7415, -1960), (-4904, 280, 6647)), 2, 3, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0087 : BasePool := (.node gPool6p75_pool75_part_0085
    gPool6p75_pool75_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0088 : BasePool := (.leaf ⟨((2689, 3160, 7148), (-3352,
    7295, -1964), (-7060, -2260, 3655)), 2, 3, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0089 : BasePool := (.leaf ⟨((-7295, -440, 3860), (88,
    8191,
    1100), (-3884, 1012, -7225)), 2, 4, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0090 : BasePool := (.node gPool6p75_pool75_part_0088
    gPool6p75_pool75_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0091 : BasePool := (.node gPool6p75_pool75_part_0087
    gPool6p75_pool75_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0092 : BasePool := (.node gPool6p75_pool75_part_0084
    gPool6p75_pool75_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0093 : BasePool := (.node gPool6p75_pool75_part_0077
    gPool6p75_pool75_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0094 : BasePool := (.leaf ⟨((6185, -4480, 3160), (-448,
    -5161, -6440), (5464, 4648,
    -4105)), 2, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0095 : BasePool := (.leaf ⟨((-7585, -3280, -140), (640,
    -1823, 8036), (-3220, 7364,
    1927)), 2, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0096 : BasePool := (.node gPool6p75_pool75_part_0094
    gPool6p75_pool75_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0097 : BasePool := (.leaf ⟨((4985, 692, 6556), (4780,
    5281,
    -4192), (-4540, 6320,
    2785)), 2, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0098 : BasePool := (.leaf ⟨((-7105, 3812, 1816), (4060,
    5191, 4988), (1160, 5180, -6335)),
    2, 5, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0099 : BasePool := (.node gPool6p75_pool75_part_0097
    gPool6p75_pool75_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0100 : BasePool := (.node gPool6p75_pool75_part_0096
    gPool6p75_pool75_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0101 : BasePool := (.leaf ⟨((7105, -3944, 1508), (3640,
    4225, -6100), (2140, 5908,
    5369)), 2, 5, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0102 : BasePool := (.leaf ⟨((7865, 692, -2444), (-20,
    7969,
    2192), (2540, -2080, 7585)),
    2, 5, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0103 : BasePool := (.node gPool6p75_pool75_part_0101
    gPool6p75_pool75_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0104 : BasePool := (.leaf ⟨((8033, 1744, 860), (1856,
    -7967,
    -1180), (580, 1340, -8135)),
    3, 1, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0105 : BasePool := (.leaf ⟨((6535, 5060, -20), (-4124,
    5345,
    4768), (2932, -3760, 6751)), 3, 2, 3,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0106 : BasePool := (.node gPool6p75_pool75_part_0104
    gPool6p75_pool75_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0107 : BasePool := (.node gPool6p75_pool75_part_0103
    gPool6p75_pool75_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0108 : BasePool := (.node gPool6p75_pool75_part_0100
    gPool6p75_pool75_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0109 : BasePool := (.leaf ⟨((8263, 140, -116), (-140,
    1535,
    -8120), (-116, 8120,
    1537)), 3, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0110 : BasePool := (.leaf ⟨((2519, 2080, 7592), (5408,
    5335,
    -3256), (-5720, 5960, 265)), 3,
    2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0111 : BasePool := (.node gPool6p75_pool75_part_0109
    gPool6p75_pool75_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0112 : BasePool := (.leaf ⟨((7481, -3500, 308), (308,
    1375,
    8144), (-3500, -7360, 1375)), 3,
    2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0113 : BasePool := (.leaf ⟨((-65, -1540, -8120), (2044,
    7865, -1508), (8008, -2020, 319)), 3, 2, 17,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0114 : BasePool := (.node gPool6p75_pool75_part_0112
    gPool6p75_pool75_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0115 : BasePool := (.node gPool6p75_pool75_part_0111
    gPool6p75_pool75_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0116 : BasePool := (.leaf ⟨((-3335, -4060, -6380), (676,
    -7105, 4168), (-7532, 1160, 3199)),
    3, 2, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0117 : BasePool := (.leaf ⟨((223, 7760, 2836), (4640,
    -2465,
    6380), (6836, 1420, -4423)), 3, 3, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0118 : BasePool := (.node gPool6p75_pool75_part_0116
    gPool6p75_pool75_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0119 : BasePool := (.leaf ⟨((6599, 1540, -4732), (-868,
    8095, 1424), (4900, -640, 6625)), 3, 3, 11,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0120 : BasePool := (.leaf ⟨((-5215, 6160, -1780), (6304,
    5345, 28), (1172, -1340, -8071)), 3, 3, 14,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0121 : BasePool := (.node gPool6p75_pool75_part_0119
    gPool6p75_pool75_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0122 : BasePool := (.node gPool6p75_pool75_part_0118
    gPool6p75_pool75_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0123 : BasePool := (.node gPool6p75_pool75_part_0115
    gPool6p75_pool75_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0124 : BasePool := (.node gPool6p75_pool75_part_0108
    gPool6p75_pool75_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0125 : BasePool := (.node gPool6p75_pool75_part_0093
    gPool6p75_pool75_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0126 : BasePool := (.node gPool6p75_pool75_part_0062
    gPool6p75_pool75_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0127 : BasePool := (.leaf ⟨((8183, -200, -1144), (1160,
    1015, 8120), (-56, -8200, 1033)), 3, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0128 : BasePool := (.leaf ⟨((2951, 7420, 2132), (-4732,
    -65,
    6776), (6100, -3640, 4225)), 3, 3, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0129 : BasePool := (.node gPool6p75_pool75_part_0127
    gPool6p75_pool75_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0130 : BasePool := (.leaf ⟨((6905, 2260, -3940), (-2836,
    -3455, -6952), (-3548, 7160, -2111)), 3, 3, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0131 : BasePool := (.leaf ⟨((5503, 3896, 4780), (904,
    -6847,
    4540), (6100, -2500, -4985)), 3, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0132 : BasePool := (.node gPool6p75_pool75_part_0130
    gPool6p75_pool75_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0133 : BasePool := (.node gPool6p75_pool75_part_0129
    gPool6p75_pool75_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0134 : BasePool := (.leaf ⟨((4777, -6136, 2800),
    (-6664, -4823, 800), (1040, -2720, -7735)), 3, 4, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0135 : BasePool := (.leaf ⟨((-7415, 2744, -2408),
    (-3640, -5975, 4400), (-280, 5008, 6569)), 3, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0136 : BasePool := (.node gPool6p75_pool75_part_0134
    gPool6p75_pool75_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0137 : BasePool := (.leaf ⟨((7865, -692, 2444),
    (20, 7969, 2192), (-2540, -2080, 7585)), 3, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0138 : BasePool := (.leaf ⟨((4865, 4120, 5260), (-5992,
    5569, 1180), (-2956, -4508, 6265)), 4, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0139 : BasePool := (.node gPool6p75_pool75_part_0137
    gPool6p75_pool75_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0140 : BasePool := (.node gPool6p75_pool75_part_0136
    gPool6p75_pool75_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0141 : BasePool := (.node gPool6p75_pool75_part_0133
    gPool6p75_pool75_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0142 : BasePool := (.leaf ⟨((4865,
    6220, 2440), (6092, -5369, 1540), (2744, 892, -7745)), 4, 1, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0143 : BasePool := (.leaf ⟨((-7415, 3080,
    -1960), (1288, 6359, 5120), (3416, 4288, -6185)), 4, 1, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0144 : BasePool := (.node gPool6p75_pool75_part_0142
    gPool6p75_pool75_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0145 : BasePool := (.leaf ⟨((2041, -580,
    7988), (-4388, 6815, 1616), (-6700, -4640, 1375)), 4, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0146 : BasePool := (.leaf ⟨((-5945, -4060,
    -4060), (3556, 1985, -7192), (4508, -6920, 319)), 4, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0147 : BasePool := (.node gPool6p75_pool75_part_0145
    gPool6p75_pool75_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0148 : BasePool := (.node gPool6p75_pool75_part_0144
    gPool6p75_pool75_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0149 : BasePool := (.leaf ⟨((-7871, 680, -2428), (328,
    -7615, -3196), (-2500, -3140, 7225)), 4, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0150 : BasePool := (.leaf ⟨((6017, -3500, 4456), (340,
    -6265, -5380), (5656, 4100, -4417)), 4, 2, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0151 : BasePool := (.node gPool6p75_pool75_part_0149
    gPool6p75_pool75_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0152 : BasePool := (.leaf ⟨((-6359, 3080, -4288), (1288,
    7415, 3416), (5120, 1960, -6185)), 4, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0153 : BasePool := (.leaf ⟨((6985, 2960, -3280), (4336,
    -3415, 6152), (848, -6920, -4439)), 4, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0154 : BasePool := (.node gPool6p75_pool75_part_0152
    gPool6p75_pool75_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0155 : BasePool := (.node gPool6p75_pool75_part_0151
    gPool6p75_pool75_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0156 : BasePool := (.node gPool6p75_pool75_part_0148
    gPool6p75_pool75_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0157 : BasePool := (.node gPool6p75_pool75_part_0141
    gPool6p75_pool75_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0158 : BasePool := (.leaf ⟨((-3871, -3740, -6272), (5828,
    2695, -5204), (4400, -6860,
    1375)), 4, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0159 : BasePool := (.leaf ⟨((-8201, -232, -1000), (-1000,
    3625, 7360), (232, 7424,
    -3625)), 4, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0160 : BasePool := (.node gPool6p75_pool75_part_0158
    gPool6p75_pool75_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0161 : BasePool := (.leaf ⟨((-3935, -6220, -3760),
    (-6572,
    4871, -1180), (3104,
    2428, -7265)), 4, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0162 : BasePool := (.leaf ⟨((223, 6836, 4640), (2836,
    -4423,
    6380), (7760, 1420,
    -2465)), 4, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0163 : BasePool := (.node gPool6p75_pool75_part_0161
    gPool6p75_pool75_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0164 : BasePool := (.node gPool6p75_pool75_part_0160
    gPool6p75_pool75_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0165 : BasePool := (.leaf ⟨((1705, -3472, 7304), (6160,
    -4279, -3472),
    (5240, 6160, 1705)), 4, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0166 : BasePool := (.leaf ⟨((3625, -5536, 4952), (4640,
    -2615, -6320), (5800,
    5552, 1961)), 4, 5, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0167 : BasePool := (.node gPool6p75_pool75_part_0165
    gPool6p75_pool75_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0168 : BasePool := (.leaf ⟨((-1495, -7976, -1568),
    (-6440,
    2135, -4720),
    (4960, 368, -6601)), 4, 5, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0169 : BasePool := (.leaf ⟨((6815, -4640, 580), (-3760,
    -6047, -4196), (2780,
    3196, -7097)), 4, 5, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0170 : BasePool := (.node gPool6p75_pool75_part_0168
    gPool6p75_pool75_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0171 : BasePool := (.node gPool6p75_pool75_part_0167
    gPool6p75_pool75_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0172 : BasePool := (.node gPool6p75_pool75_part_0164
    gPool6p75_pool75_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0173 : BasePool := (.leaf ⟨((-2755, 5510, -5510), (6346,
    -1805, -4978), (-4522, -5890, -3629)), 2, 3, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0174 : BasePool := (.leaf ⟨((-385, -1960, 8020), (-3080,
    -7415, -1960), (7660, -3080, -385)), 2, 0, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0175 : BasePool := (.node gPool6p75_pool75_part_0173
    gPool6p75_pool75_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0176 : BasePool := (.leaf ⟨((-65, 8260, -280),
    (-7420, 65, 3640), (3640, 280, 7415)), 2, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0177 : BasePool := (.leaf ⟨((641, -4780, -6712), (8212,
    -185, 916), (-680, -6740, 4735)), 1, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0178 : BasePool := (.node gPool6p75_pool75_part_0176
    gPool6p75_pool75_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0179 : BasePool := (.node gPool6p75_pool75_part_0175
    gPool6p75_pool75_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0180 : BasePool := (.leaf ⟨((2233, 7660, -2156),
    (-6380, 385, -5240), (-4756, 3080, 6017)), 1, 2, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0181 : BasePool := (.leaf ⟨((4865, -4120, -5260), (5992,
    5569, 1180), (2956, -4508, 6265)), 1, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0182 : BasePool := (.node gPool6p75_pool75_part_0180
    gPool6p75_pool75_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0183 : BasePool := (.leaf ⟨((-1033, 56, 8200), (1144,
    -8183, 200), (8120, 1160, 1015)), 2, 1, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0184 : BasePool := (.leaf ⟨((-4423, 6380, 2836), (1420,
    -2465,
    7760), (6836, 4640, 223)), 2, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0185 : BasePool := (.node gPool6p75_pool75_part_0183
    gPool6p75_pool75_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0186 : BasePool := (.node gPool6p75_pool75_part_0182
    gPool6p75_pool75_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0187 : BasePool := (.node gPool6p75_pool75_part_0179
    gPool6p75_pool75_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0188 : BasePool := (.node gPool6p75_pool75_part_0172
    gPool6p75_pool75_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0189 : BasePool := (.node gPool6p75_pool75_part_0157
    gPool6p75_pool75_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0190 : BasePool := (.leaf ⟨((-2815, 7640, 1420), (4904,
    575,
    6628), (6028, 3100, -4729)), 2, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0191 : BasePool := (.leaf ⟨((1991,
    4820, 6412), (-4588, -4735, 4984), (6580, -4760, 1535)), 2, 3, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0192 : BasePool := (.node gPool6p75_pool75_part_0190
    gPool6p75_pool75_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0193 : BasePool := (.leaf ⟨((7871, 328, -2500), (-680,
    -7615, -3140), (-2428, 3196, -7225)), 3, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0194 : BasePool := (.leaf ⟨((6185, 1960, 5120), (3416,
    -7415, -1288), (4288, 3080, -6359)), 3, 3, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0195 : BasePool := (.node gPool6p75_pool75_part_0193
    gPool6p75_pool75_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0196 : BasePool := (.node gPool6p75_pool75_part_0192
    gPool6p75_pool75_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0197 : BasePool := (.leaf ⟨((5695, 5860, -1240), (-4964,
    5575, 3548), (3352, -1700, 7361)), 2, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0198 : BasePool := (.leaf ⟨((-7673, 1180, -2836), (-2300,
    -7265, 3200), (-2036, 3760, 7073)), 2, 3, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0199 : BasePool := (.node gPool6p75_pool75_part_0197
    gPool6p75_pool75_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0200 : BasePool := (.leaf ⟨((-1495, 5440, -6040), (-8128,
    -1079, 1040), (-104, 6128, 5545)), 3, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0201 : BasePool := (.leaf ⟨((2973, -630, -7686), (7686,
    915,
    2898), (630, -8190, 915)), 0, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0202 : BasePool := (.node gPool6p75_pool75_part_0200
    gPool6p75_pool75_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0203 : BasePool := (.node gPool6p75_pool75_part_0199
    gPool6p75_pool75_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0204 : BasePool := (.node gPool6p75_pool75_part_0196
    gPool6p75_pool75_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0205 : BasePool := (.leaf ⟨((5715, 5886, -1002), (-4830,
    5373, 4014), (3510, -2190, 7155)), 0, 5,
    1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0206 : BasePool := (.leaf ⟨((-7155, -4134, -162), (3510,
    -6237, 4134), (-2190, 3510, 7155)), 0, 5, 1,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0207 : BasePool := (.node gPool6p75_pool75_part_0205
    gPool6p75_pool75_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0208 : BasePool := (.leaf ⟨((6335, 1160, 5180), (1816,
    7105,
    -3812), (-4988, 4060, 5191)), 1, 2, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0209 : BasePool := (.leaf ⟨((-6535, -1660, -4780),
    (-1436,
    8095, -848), (4852, 160, -6689)), 1, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0210 : BasePool := (.node gPool6p75_pool75_part_0208
    gPool6p75_pool75_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0211 : BasePool := (.node gPool6p75_pool75_part_0207
    gPool6p75_pool75_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0212 : BasePool := (.leaf ⟨((-7871, -680, 2428), (-328,
    -7615, -3196), (2500, -3140, 7225)), 1, 3,
    10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0213 : BasePool := (.leaf ⟨((-6905, 2260, 3940), (2836,
    -3455, 6952), (3548, 7160, 2111)), 1, 3, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0214 : BasePool := (.node gPool6p75_pool75_part_0212
    gPool6p75_pool75_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0215 : BasePool := (.leaf ⟨((-7615, -580, -3160), (-1532,
    7801, 2260), (2824, 2668, -7295)), 1, 4,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0216 : BasePool := (.leaf ⟨((-6847, -904, -4540), (-3896,
    5503, 4780), (2500, 6100, -4985)), 1, 4, 13,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0217 : BasePool := (.node gPool6p75_pool75_part_0215
    gPool6p75_pool75_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0218 : BasePool := (.node gPool6p75_pool75_part_0214
    gPool6p75_pool75_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0219 : BasePool := (.node gPool6p75_pool75_part_0211
    gPool6p75_pool75_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0220 : BasePool := (.node gPool6p75_pool75_part_0204
    gPool6p75_pool75_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0221 : BasePool := (.leaf ⟨((-1975, 3968, -6976), (-3200,
    6199, 4432),
    (7360, 3760, 55)), 1, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0222 : BasePool := (.leaf ⟨((2135, 7760, 1880), (4720,
    343,
    -6776), (-6440,
    2824, -4343)), 1, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0223 : BasePool := (.node gPool6p75_pool75_part_0221
    gPool6p75_pool75_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0224 : BasePool := (.leaf ⟨((-7511, 2320, 2552), (-1552,
    -7735, 2464),
    (3080, 1760, 7465)), 2, 2, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0225 : BasePool := (.leaf ⟨((-4609, 6860, 88), (-6412,
    -4345, 2884), (2440,
    1540, 7745)), 2, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0226 : BasePool := (.node gPool6p75_pool75_part_0224
    gPool6p75_pool75_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0227 : BasePool := (.node gPool6p75_pool75_part_0223
    gPool6p75_pool75_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0228 : BasePool := (.leaf ⟨((6391, -5240, -88), (1288,
    1705,
    -7984),
    (5080, 6160, 2135)), 2, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0229 : BasePool := (.leaf ⟨((7039, 3640, 2348), (-2552,
    7105, -3364), (-3500,
    2140, 7175)), 2, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0230 : BasePool := (.node gPool6p75_pool75_part_0228
    gPool6p75_pool75_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0231 : BasePool := (.leaf ⟨((5641, 1240, 5912), (-88,
    8105,
    -1616), (-6040,
    1040, 5545)), 2, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0232 : BasePool := (.leaf ⟨((5663, -220, 6016), (-6020,
    -185, 5660), (-16, -8260,
    -287)), 2, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0233 : BasePool := (.node gPool6p75_pool75_part_0231
    gPool6p75_pool75_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0234 : BasePool := (.node gPool6p75_pool75_part_0230
    gPool6p75_pool75_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0235 : BasePool := (.node gPool6p75_pool75_part_0227
    gPool6p75_pool75_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0236 : BasePool := (.leaf ⟨((-5369, 2140, -5908), (-1508,
    7105,
    3944), (6100, 3640, -4225)), 2, 3, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0237 : BasePool := (.leaf ⟨((-2335, -976, -7868), (-7840,
    1505,
    2140), (1180, 8068, -1351)), 2, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0238 : BasePool := (.node gPool6p75_pool75_part_0236
    gPool6p75_pool75_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0239 : BasePool := (.leaf ⟨((-7615, 1340, 2920), (2180,
    7673,
    2164), (-2360, 2764, -7423)), 2, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0240 : BasePool := (.leaf ⟨((-2057, -7624, 2440), (4024,
    1193, 7120),
    (-6920, 2960, 3415)), 3, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0241 : BasePool := (.node gPool6p75_pool75_part_0239
    gPool6p75_pool75_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0242 : BasePool := (.node gPool6p75_pool75_part_0238
    gPool6p75_pool75_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0243 : BasePool := (.leaf ⟨((-4409, -3812, 5860), (6980,
    -2785, 3440), (388, 6784, 4705)), 1, 1, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0244 : BasePool := (.leaf ⟨((-1505, 7840, 2140), (-976,
    -2335,
    7868), (8068, 1180, 1351)), 1, 3, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0245 : BasePool := (.node gPool6p75_pool75_part_0243
    gPool6p75_pool75_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0246 : BasePool := (.leaf ⟨((-2233, -4756, 6380), (-2156,
    -6017, -5240), (7660, -3080, 385)), 1, 4, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0247 : BasePool := (.leaf ⟨((4927, -1880, -6364), (-5720,
    2815, -5260), (3364, 7540, 377)), 2, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0248 : BasePool := (.node gPool6p75_pool75_part_0246
    gPool6p75_pool75_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0249 : BasePool := (.node gPool6p75_pool75_part_0245
    gPool6p75_pool75_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0250 : BasePool := (.node gPool6p75_pool75_part_0242
    gPool6p75_pool75_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0251 : BasePool := (.node gPool6p75_pool75_part_0235
    gPool6p75_pool75_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0252 : BasePool := (.node gPool6p75_pool75_part_0220
    gPool6p75_pool75_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0253 : BasePool := (.node gPool6p75_pool75_part_0189
    gPool6p75_pool75_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0254 : BasePool := (.node gPool6p75_pool75_part_0126
    gPool6p75_pool75_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0255 : BasePool := (.leaf ⟨((3457, -7340, -1576), (6100,
    1735, 5300), (-4376, -3380, 6143)), 2, 3,
    6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0256 : BasePool := (.leaf ⟨((7615, 2824, 1532), (-3160,
    7295, 2260), (-580, -2668, 7801)), 2, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0257 : BasePool := (.node gPool6p75_pool75_part_0255
    gPool6p75_pool75_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0258 : BasePool := (.leaf ⟨((-1961, 6320, -4952), (-5552,
    2615, 5536), (5800, 4640, 3625)), 3, 3, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0259 : BasePool := (.leaf ⟨((-2755, -6118, 4826), (5510,
    -5149, -3382), (5510, 2090, 5795)), 1, 5, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0260 : BasePool := (.node gPool6p75_pool75_part_0258
    gPool6p75_pool75_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0261 : BasePool := (.node gPool6p75_pool75_part_0257
    gPool6p75_pool75_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0262 : BasePool := (.leaf ⟨((3103, -4060, 6496), (-4060,
    -6815, -2320), (6496, -2320, -4553)), 3,
    3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0263 : BasePool := (.leaf ⟨((4225, 2360, 6700), (2696,
    -7745, 1028), (6572, 1660, -4729)), 3, 2, 6,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0264 : BasePool := (.node gPool6p75_pool75_part_0262
    gPool6p75_pool75_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0265 : BasePool := (.leaf ⟨((-7673, -1180, 2836), (2300,
    -7265, 3200), (2036, 3760, 7073)), 3, 2,
    17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0266 : BasePool := (.leaf ⟨((991, -5488, 6100), (-5120,
    -5215, -3860), (6412, -3316, -4025)), 3, 4, 1,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0267 : BasePool := (.node gPool6p75_pool75_part_0265
    gPool6p75_pool75_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0268 : BasePool := (.node gPool6p75_pool75_part_0264
    gPool6p75_pool75_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0269 : BasePool := (.node gPool6p75_pool75_part_0261
    gPool6p75_pool75_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0270 : BasePool := (.leaf ⟨((1235, -8170, -190), (2698,
    589,
    -7790), (7714, 1102,
    2755)), 1, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0271 : BasePool := (.leaf ⟨((3885, 5670, -4590), (-5670,
    5619, 2142), (4590, 2142, 6531)),
    0, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0272 : BasePool := (.node gPool6p75_pool75_part_0270
    gPool6p75_pool75_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0273 : BasePool := (.leaf ⟨((-3455, -7160, 2260), (-776,
    2815, 7732), (-7468, 3020, -1849)),
    1, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0274 : BasePool := (.leaf ⟨((-4025, -3860, 6100), (-7084,
    3455, -2488), (-1388, -6440, -4991)), 1,
    3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0275 : BasePool := (.node gPool6p75_pool75_part_0273
    gPool6p75_pool75_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0276 : BasePool := (.node gPool6p75_pool75_part_0272
    gPool6p75_pool75_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0277 : BasePool := (.leaf ⟨((-4279, -3472, 6160), (-6160,
    -1705, -5240), (3472, -7304,
    -1705)), 2, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0278 : BasePool := (.leaf ⟨((6265, 2212, 4916), (5380,
    -3041, -5488), (340, 7360, -3745)),
    2, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0279 : BasePool := (.node gPool6p75_pool75_part_0277
    gPool6p75_pool75_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0280 : BasePool := (.leaf ⟨((5033, 4144, -5080), (-3056,
    -4183, -6440), (-5800, 5800,
    -1015)), 3, 1, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0281 : BasePool := (.leaf ⟨((2785, 7580, -1760), (1348,
    -2311, -7820), (-7664, 2348,
    -2015)), 3, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0282 : BasePool := (.node gPool6p75_pool75_part_0280
    gPool6p75_pool75_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0283 : BasePool := (.node gPool6p75_pool75_part_0279
    gPool6p75_pool75_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0284 : BasePool := (.node gPool6p75_pool75_part_0276
    gPool6p75_pool75_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0285 : BasePool := (.node gPool6p75_pool75_part_0269
    gPool6p75_pool75_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0286 : BasePool := (.leaf ⟨((-2335, 7840, -1180), (-7280,
    -1633, 3556), (3140, 2044, 7367)), 3, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0287 : BasePool := (.leaf ⟨((-1677, 7470, -3114), (6786,
    -435,
    -4698), (-4410, -3510, -6045)), 0, 3, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0288 : BasePool := (.node gPool6p75_pool75_part_0286
    gPool6p75_pool75_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0289 : BasePool := (.leaf ⟨((-2785, -6940, 3520), (5956,
    505, 5708), (-5008, 4460, 4831)), 2, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0290 : BasePool := (.leaf ⟨((3335, -4060, 6380), (-4780,
    -6535,
    -1660), (5860, -3020, -4985)), 1, 0, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0291 : BasePool := (.node gPool6p75_pool75_part_0289
    gPool6p75_pool75_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0292 : BasePool := (.node gPool6p75_pool75_part_0288
    gPool6p75_pool75_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0293 : BasePool := (.leaf ⟨((-7199, 2320, -3332),
    (32, 6815, 4676), (4060, 4060, -5945)), 1, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0294 : BasePool := (.leaf ⟨((4225, -2360, 6700), (-2696,
    -7745, -1028), (6572, -1660, -4729)), 1, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0295 : BasePool := (.node gPool6p75_pool75_part_0293
    gPool6p75_pool75_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0296 : BasePool := (.leaf ⟨((-4553, 6880, 496),
    (4640, 2615, 6320), (5104, 3760, -5303)), 1, 2, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0297 : BasePool := (.leaf ⟨((3629, -5510, -4978), (4522,
    -2755, 6346), (-5890, -5510, 1805)), 3, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0298 : BasePool := (.node gPool6p75_pool75_part_0296
    gPool6p75_pool75_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0299 : BasePool := (.node gPool6p75_pool75_part_0295
    gPool6p75_pool75_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0300 : BasePool := (.node gPool6p75_pool75_part_0292
    gPool6p75_pool75_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0301 : BasePool := (.leaf ⟨((-2015,
    7540, -2720), (3284, 3335, 6812), (7312, 580, -3809)), 1, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0302 : BasePool := (.leaf ⟨((1823, -8036,
    -640), (-7364, -1927, 3220), (-3280, -140, -7585)), 3, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0303 : BasePool := (.node gPool6p75_pool75_part_0301
    gPool6p75_pool75_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0304 : BasePool := (.leaf ⟨((6215, 860,
    -5380), (1420, -8135, 340), (-5260, -1180, -6265)), 1, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0305 : BasePool := (.leaf ⟨((-3415, 7160,
    -2320), (-6920, -1985, 4060), (2960, 3620, 6815)), 1, 0, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0306 : BasePool := (.node gPool6p75_pool75_part_0304
    gPool6p75_pool75_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0307 : BasePool := (.node gPool6p75_pool75_part_0303
    gPool6p75_pool75_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0308 : BasePool := (.leaf ⟨((6215, -860, 5380), (-1420,
    -8135, 340), (5260, -1180, -6265)), 4, 0, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0309 : BasePool := (.leaf ⟨((7965, 1914, -1098), (-1530,
    1827, -7914), (-1590, 7830, 2115)), 0, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0310 : BasePool := (.node gPool6p75_pool75_part_0308
    gPool6p75_pool75_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0311 : BasePool := (.leaf ⟨((-7533, -2106, -2670),
    (-1590,
    -3555, 7290), (-3006, 7158, 2835)), 0, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0312 : BasePool := (.leaf ⟨((-2401, 800, 7868), (368,
    8225,
    -724), (-7900, 140, -2425)), 1, 3, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0313 : BasePool := (.node gPool6p75_pool75_part_0311
    gPool6p75_pool75_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0314 : BasePool := (.node gPool6p75_pool75_part_0310
    gPool6p75_pool75_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0315 : BasePool := (.node gPool6p75_pool75_part_0307
    gPool6p75_pool75_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0316 : BasePool := (.node gPool6p75_pool75_part_0300
    gPool6p75_pool75_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0317 : BasePool := (.node gPool6p75_pool75_part_0285
    gPool6p75_pool75_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0318 : BasePool := (.leaf ⟨((7673, 2180, -2164), (1340,
    -7615, -2920), (-2764, 2360,
    -7423)), 1, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0319 : BasePool := (.leaf ⟨((-5113, -3916, 5180), (-5684,
    5887, -1160), (-3140, -4280,
    -6335)), 1, 4, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0320 : BasePool := (.node gPool6p75_pool75_part_0318
    gPool6p75_pool75_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0321 : BasePool := (.leaf ⟨((2519, -7192, 3200), (1000,
    3625, 7360), (-7808,
    -1856, 1975)), 1, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0322 : BasePool := (.leaf ⟨((4823, -6664, 800), (-6136,
    -4777, -2800), (2720, 1040,
    -7735)), 1, 4, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0323 : BasePool := (.node gPool6p75_pool75_part_0321
    gPool6p75_pool75_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0324 : BasePool := (.node gPool6p75_pool75_part_0320
    gPool6p75_pool75_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0325 : BasePool := (.leaf ⟨((-2465, 7540, 2320), (7060,
    3193, -2876),
    (-3520, 1124, -7393)), 1, 5, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0326 : BasePool := (.leaf ⟨((5975, -5008, 2744), (4400,
    6569, 2408),
    (-3640, -280, 7415)), 1, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0327 : BasePool := (.node gPool6p75_pool75_part_0325
    gPool6p75_pool75_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0328 : BasePool := (.leaf ⟨((-5695, -2524, 5432), (-5660,
    -185,
    -6020), (1960, -7868, -1601)), 1, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0329 : BasePool := (.leaf ⟨((-7105, -4168, -676), (-1160,
    3199,
    -7532), (4060, -6380, -3335)), 1, 6, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0330 : BasePool := (.node gPool6p75_pool75_part_0328
    gPool6p75_pool75_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0331 : BasePool := (.node gPool6p75_pool75_part_0327
    gPool6p75_pool75_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0332 : BasePool := (.node gPool6p75_pool75_part_0324
    gPool6p75_pool75_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0333 : BasePool := (.leaf ⟨((5191, -812,
    6380), (-500, -8225, -640), (6412, 16, -5215)), 2, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0334 : BasePool := (.leaf ⟨((-6943, 2876, -3440),
    (-4124, -1607, 6980), (1760, 7580, 2785)), 2, 1, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0335 : BasePool := (.node gPool6p75_pool75_part_0333
    gPool6p75_pool75_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0336 : BasePool := (.leaf ⟨((2111, 3548,
    -7160), (3940, -6905, -2260), (-6952, -2836, -3455)), 2, 1, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0337 : BasePool := (.leaf ⟨((6727, 4540,
    -1564), (-4060, 6815, 2320), (2564, -1120, 7777)), 2, 2, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0338 : BasePool := (.node gPool6p75_pool75_part_0336
    gPool6p75_pool75_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0339 : BasePool := (.node gPool6p75_pool75_part_0335
    gPool6p75_pool75_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0340 : BasePool := (.leaf ⟨((-6313, 2360, -4784), (-4280,
    -6665, 2360), (-3184, 4280, 6313)), 2, 2, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0341 : BasePool := (.leaf ⟨((7417, -140, 3644), (-3020,
    -4865, 5960), (2044, -6680, -4417)), 2, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0342 : BasePool := (.node gPool6p75_pool75_part_0340
    gPool6p75_pool75_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0343 : BasePool := (.leaf ⟨((4225, 3640, -6100), (6776,
    65,
    4732), (2132, -7420, -2951)), 2, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0344 : BasePool := (.leaf ⟨((3625, -7424, -232), (-640,
    -55,
    -8240), (7400, 3632, -599)), 2, 5, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0345 : BasePool := (.node gPool6p75_pool75_part_0343
    gPool6p75_pool75_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0346 : BasePool := (.node gPool6p75_pool75_part_0342
    gPool6p75_pool75_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0347 : BasePool := (.node gPool6p75_pool75_part_0339
    gPool6p75_pool75_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0348 : BasePool := (.node gPool6p75_pool75_part_0332
    gPool6p75_pool75_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0349 : BasePool := (.leaf ⟨((6265, 340, -5380), (-3500,
    -6017, -4456), (-4100, 5656,
    -4417)), 2, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0350 : BasePool := (.leaf ⟨((-4345, 7028, 196), (-5740,
    -3679, 4672), (4060, 2320,
    6815)), 2, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0351 : BasePool := (.node gPool6p75_pool75_part_0349
    gPool6p75_pool75_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0352 : BasePool := (.leaf ⟨((-3335, 2668, 7076), (-5620,
    -6049, -368), (5060,
    -4960, 4255)), 2, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0353 : BasePool := (.leaf ⟨((2135, -2320, -7640), (-6160,
    4553, -3104), (5080, 6496,
    -553)), 2, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0354 : BasePool := (.node gPool6p75_pool75_part_0352
    gPool6p75_pool75_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0355 : BasePool := (.node gPool6p75_pool75_part_0351
    gPool6p75_pool75_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0356 : BasePool := (.leaf ⟨((-7175, 388, -4084), (-4100,
    -959, 7112),
    (-140, 8200, 1025)), 2, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0357 : BasePool := (.leaf ⟨((7679, 472, 3020), (1160,
    7105,
    -4060), (-2828,
    4196, 6535)), 3, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0358 : BasePool := (.node gPool6p75_pool75_part_0356
    gPool6p75_pool75_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0359 : BasePool := (.leaf ⟨((4991, 2488, -6100), (6440,
    -3455, 3860), (-1388,
    -7084, -4025)), 3, 1, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0360 : BasePool := (.leaf ⟨((-7241, 2912, -2720), (-2720,
    -7735, -1040), (-2912,
    -16, 7735)), 3, 1, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0361 : BasePool := (.node gPool6p75_pool75_part_0359
    gPool6p75_pool75_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0362 : BasePool := (.node gPool6p75_pool75_part_0358
    gPool6p75_pool75_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0363 : BasePool := (.node gPool6p75_pool75_part_0355
    gPool6p75_pool75_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0364 : BasePool := (.leaf ⟨((7199, 3760, 1532), (3968,
    -5855,
    -4276), (-860, 4460, -6905)), 3, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0365 : BasePool := (.leaf ⟨((7105, -4060, -1160), (4196,
    6535, 2828),
    (-472, -3020, 7679)), 3, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0366 : BasePool := (.node gPool6p75_pool75_part_0364
    gPool6p75_pool75_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0367 : BasePool := (.leaf ⟨((-4159, 6940, 1688), (3812,
    505,
    7316),
    (6040, 4460, -3455)), 3, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0368 : BasePool := (.leaf ⟨((-7519, -2720, -2092), (592,
    3935, -7244),
    (3380, -6740, -3385)), 3, 2, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0369 : BasePool := (.node gPool6p75_pool75_part_0367
    gPool6p75_pool75_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0370 : BasePool := (.node gPool6p75_pool75_part_0366
    gPool6p75_pool75_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0371 : BasePool := (.leaf ⟨((2887, 2540, -7316), (6700,
    -4735, 1000), (-3884, -6280, -3713)), 3, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0372 : BasePool := (.leaf ⟨((4193, 1180, -7024), (4100,
    6265,
    3500), (5824, -5260, 2593)), 3, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0373 : BasePool := (.node gPool6p75_pool75_part_0371
    gPool6p75_pool75_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0374 : BasePool := (.leaf ⟨((-3193, 5860, -4876), (-4540,
    2785,
    6320), (6124, 5120, 2143)), 3, 3, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0375 : BasePool := (.leaf ⟨((-2975, 2300, 7360), (7268,
    -1799, 3500),
    (2576, 7732, -1375)), 3, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0376 : BasePool := (.node gPool6p75_pool75_part_0374
    gPool6p75_pool75_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0377 : BasePool := (.node gPool6p75_pool75_part_0373
    gPool6p75_pool75_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0378 : BasePool := (.node gPool6p75_pool75_part_0370
    gPool6p75_pool75_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0379 : BasePool := (.node gPool6p75_pool75_part_0363
    gPool6p75_pool75_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0380 : BasePool := (.node gPool6p75_pool75_part_0348
    gPool6p75_pool75_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0381 : BasePool := (.node gPool6p75_pool75_part_0317
    gPool6p75_pool75_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0382 : BasePool := (.leaf ⟨((-3655, 2428, 7004), (-5860,
    -5729, -1072), (4540, -5440, 4255)), 3, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0383 : BasePool := (.leaf ⟨((-2975, 7268, -2576), (2300,
    -1799, -7732), (-7360, -3500, -1375)), 3, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0384 : BasePool := (.node gPool6p75_pool75_part_0382
    gPool6p75_pool75_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0385 : BasePool := (.leaf ⟨((-2335, 3760, 6980), (6880,
    4577, -164), (-3940, 5764, -4423)), 3, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0386 : BasePool := (.leaf ⟨((-7265, -3760, 1180), (-3200,
    7073, 2836), (-2300, 2036, -7673)), 3, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0387 : BasePool := (.node gPool6p75_pool75_part_0385
    gPool6p75_pool75_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0388 : BasePool := (.node gPool6p75_pool75_part_0384
    gPool6p75_pool75_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0389 : BasePool := (.leaf ⟨((-7711, 400, -2948), (-2848,
    1375, 7636), (860, 8140, -1145)), 4, 2, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0390 : BasePool := (.leaf ⟨((2113, -1660, -7816), (5060,
    6535, -20), (6184, -4780, 2687)), 4, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0391 : BasePool := (.node gPool6p75_pool75_part_0389
    gPool6p75_pool75_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0392 : BasePool := (.leaf ⟨((-5761, 5080, 3052), (3448,
    6335, -4036), (-4820, -1540, -6535)), 4, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0393 : BasePool := (.leaf ⟨((-2519, 5720, 5408), (-7592,
    -265, -3256), (-2080, -5960, 5335)), 4, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0394 : BasePool := (.node gPool6p75_pool75_part_0392
    gPool6p75_pool75_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0395 : BasePool := (.node gPool6p75_pool75_part_0391
    gPool6p75_pool75_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0396 : BasePool := (.node gPool6p75_pool75_part_0388
    gPool6p75_pool75_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0397 : BasePool := (.leaf ⟨((-6913, -3380, 3016), (-3380,
    185, -7540), (3016, -7540,
    -1537)), 4, 2, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0398 : BasePool := (.leaf ⟨((2695, -7660, -1540), (7732,
    2849, -640), (1124, -1232,
    8095)), 4, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0399 : BasePool := (.node gPool6p75_pool75_part_0397
    gPool6p75_pool75_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0400 : BasePool := (.leaf ⟨((-4279, 3472, 6160), (6160,
    -1705, 5240), (3472, 7304,
    -1705)), 4, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0401 : BasePool := (.leaf ⟨((-2135, 7976, 368), (-6440,
    -1495, -4960), (-4720, -1568,
    6601)), 4, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0402 : BasePool := (.node gPool6p75_pool75_part_0400
    gPool6p75_pool75_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0403 : BasePool := (.node gPool6p75_pool75_part_0399
    gPool6p75_pool75_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0404 : BasePool := (.leaf ⟨((4865, 4084, -5288), (-4340,
    6905, 1340), (5080,
    1988, 6209)), 4, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0405 : BasePool := (.leaf ⟨((2695, -7108, -3244), (-1540,
    2881, -7592), (7660, 3080,
    -385)), 4, 5, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0406 : BasePool := (.node gPool6p75_pool75_part_0404
    gPool6p75_pool75_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0407 : BasePool := (.leaf ⟨((-5945, -3556, 4508), (-4060,
    -1985, -6920), (4060,
    -7192, -319)), 4, 6, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0408 : BasePool := (.leaf ⟨((-1735, 7900, -1700), (1700,
    -1343, -7976), (-7900,
    -2024, -1343)), 4, 6, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0409 : BasePool := (.node gPool6p75_pool75_part_0407
    gPool6p75_pool75_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0410 : BasePool := (.node gPool6p75_pool75_part_0406
    gPool6p75_pool75_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0411 : BasePool := (.node gPool6p75_pool75_part_0403
    gPool6p75_pool75_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0412 : BasePool := (.node gPool6p75_pool75_part_0396
    gPool6p75_pool75_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0413 : BasePool := (.leaf ⟨((5235, 4050, 4950),
    (270, -6531, 5058), (6390, -3042, -4269)), 0, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0414 : BasePool := (.leaf ⟨((-6559, 3812, -3280), (4100,
    7175, 140), (2912, -1516, -7585)), 1, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0415 : BasePool := (.node gPool6p75_pool75_part_0413
    gPool6p75_pool75_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0416 : BasePool := (.leaf ⟨((-2825, -2360, 7400),
    (-5704, 5975, -272), (-5272, -5200, -3671)), 2, 2, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0417 : BasePool := (.leaf ⟨((6535, -4196, 2828),
    (4060, 7105, 1160), (-3020, 472, 7679)), 2, 6, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0418 : BasePool := (.node gPool6p75_pool75_part_0416
    gPool6p75_pool75_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0419 : BasePool := (.node gPool6p75_pool75_part_0415
    gPool6p75_pool75_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0420 : BasePool := (.leaf ⟨((8095, -1436,
    848), (-1660, -6535, 4780), (-160, -4852, -6689)), 2, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0421 : BasePool := (.leaf ⟨((3457, 7340, 1576),
    (-6100, 1735, 5300), (4376, -3380, 6143)), 3, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0422 : BasePool := (.node gPool6p75_pool75_part_0420
    gPool6p75_pool75_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0423 : BasePool := (.leaf ⟨((6881, 4540, -592),
    (-4508, 6905, 556), (800, -140, 8225)), 3, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0424 : BasePool := (.leaf ⟨((-5335, -5240, -3520), (1144,
    -5335, 6208), (-6208, 3520, 4169)), 3, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0425 : BasePool := (.node gPool6p75_pool75_part_0423
    gPool6p75_pool75_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0426 : BasePool := (.node gPool6p75_pool75_part_0422
    gPool6p75_pool75_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0427 : BasePool := (.node gPool6p75_pool75_part_0419
    gPool6p75_pool75_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0428 : BasePool := (.leaf ⟨((7679,
    -3020, -472), (2828, 6535, 4196), (-1160, -4060, 7105)), 3, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0429 : BasePool := (.leaf ⟨((-6335, -4840,
    -2180), (-5080, 4543, 4676), (-1540, 4924, -6457)), 3, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0430 : BasePool := (.node gPool6p75_pool75_part_0428
    gPool6p75_pool75_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0431 : BasePool := (.leaf ⟨((5249,
    -6380, 232), (-2068, -1415, 7876), (-6040, -5060, -2495)), 4, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0432 : BasePool := (.leaf ⟨((7687,
    2684, -1420), (-316, -3137, -7640), (-3020, 7160, -2815)), 4, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0433 : BasePool := (.node gPool6p75_pool75_part_0431
    gPool6p75_pool75_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0434 : BasePool := (.node gPool6p75_pool75_part_0430
    gPool6p75_pool75_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0435 : BasePool := (.leaf ⟨((-4409, 3812, -5860), (-6980,
    -2785, 3440), (-388, 6784, 4705)), 4, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0436 : BasePool := (.leaf ⟨((6185, -680, 5440), (-680,
    -8233, -256), (5440, -256, -6217)), 4, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0437 : BasePool := (.node gPool6p75_pool75_part_0435
    gPool6p75_pool75_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0438 : BasePool := (.leaf ⟨((-6265, 340, 5380), (-3500,
    6017, -4456), (-4100, -5656, -4417)), 4, 6, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0439 : BasePool := (.leaf ⟨((2519, -4840, 6208), (2792,
    -5545, -5456), (7360, 3760, -55)), 2, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0440 : BasePool := (.node gPool6p75_pool75_part_0438
    gPool6p75_pool75_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0441 : BasePool := (.node gPool6p75_pool75_part_0437
    gPool6p75_pool75_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0442 : BasePool := (.node gPool6p75_pool75_part_0434
    gPool6p75_pool75_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0443 : BasePool := (.node gPool6p75_pool75_part_0427
    gPool6p75_pool75_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0444 : BasePool := (.node gPool6p75_pool75_part_0412
    gPool6p75_pool75_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0445 : BasePool := (.leaf ⟨((-8225, 640, 500), (784,
    7585,
    3188), (-212, 3220,
    -7609)), 2, 3, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0446 : BasePool := (.leaf ⟨((-4871, -1180, -6572),
    (-2428,
    -7265, 3104), (-6220, 3760,
    3935)), 3, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0447 : BasePool := (.node gPool6p75_pool75_part_0445
    gPool6p75_pool75_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0448 : BasePool := (.leaf ⟨((-2825, 2360, -7400), (5704,
    5975, -272), (5272,
    -5200, -3671)), 3, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0449 : BasePool := (.leaf ⟨((8225, 640, -500), (-16,
    5215,
    6412), (812, -6380,
    5191)), 4, 2, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0450 : BasePool := (.node gPool6p75_pool75_part_0448
    gPool6p75_pool75_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0451 : BasePool := (.node gPool6p75_pool75_part_0447
    gPool6p75_pool75_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0452 : BasePool := (.leaf ⟨((-5545, -104, -6128), (-6040,
    1495, 5440),
    (1040, 8128, -1079)), 4, 6, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0453 : BasePool := (.leaf ⟨((1985, -1400, 7900), (-6920,
    -4417, 956), (4060,
    -6844, -2233)), 4, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0454 : BasePool := (.node gPool6p75_pool75_part_0452
    gPool6p75_pool75_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0455 : BasePool := (.leaf ⟨((-479, 8128, 1420), (-8240,
    -545, 340), (428,
    -1396, 8135)), 1, 1, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0456 : BasePool := (.leaf ⟨((6727, 4540, 1564), (-4060,
    6815, -2320), (-2564, 1120,
    7777)), 1, 3, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0457 : BasePool := (.node gPool6p75_pool75_part_0455
    gPool6p75_pool75_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0458 : BasePool := (.node gPool6p75_pool75_part_0454
    gPool6p75_pool75_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0459 : BasePool := (.node gPool6p75_pool75_part_0451
    gPool6p75_pool75_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0460 : BasePool := (.leaf ⟨((-2569, -7192, 3160), (5080,
    1015,
    6440), (-5992, 3944, 4105)), 2, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0461 : BasePool := (.leaf ⟨((-3455, 2260, 7160), (-2836,
    6905, -3548),
    (-6952, -3940, -2111)), 2, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0462 : BasePool := (.node gPool6p75_pool75_part_0460
    gPool6p75_pool75_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0463 : BasePool := (.leaf ⟨((-2311, -7820, -1348),
    (-2348,
    2015,
    -7664), (7580, -1760, -2785)), 3, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0464 : BasePool := (.leaf ⟨((-2569, 5080, 5992), (-7192,
    1015,
    -3944), (-3160, -6440, 4105)), 4, 3, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0465 : BasePool := (.node gPool6p75_pool75_part_0463
    gPool6p75_pool75_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0466 : BasePool := (.node gPool6p75_pool75_part_0462
    gPool6p75_pool75_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0467 : BasePool := (.leaf ⟨((1663, 7340, 3416),
    (-6380, 3335, -4060), (-4984, -1820, 6337)), 4, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0468 : BasePool := (.leaf ⟨((-1735, 5300, 6100),
    (-6100, 3233, -4544), (-5300, -5456, 3233)), 2, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0469 : BasePool := (.node gPool6p75_pool75_part_0467
    gPool6p75_pool75_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0470 : BasePool := (.leaf ⟨((8135, 580,
    -1340), (860, -8033, 1744), (-1180, -1856, -7967)), 4, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0471 : BasePool := (.leaf ⟨((-3935, 5440,
    -4820), (-2720, -6185, -4760), (-6740, -680, 4735)), 1, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0472 : BasePool := (.node gPool6p75_pool75_part_0470
    gPool6p75_pool75_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0473 : BasePool := (.node gPool6p75_pool75_part_0469
    gPool6p75_pool75_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0474 : BasePool := (.node gPool6p75_pool75_part_0466
    gPool6p75_pool75_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0475 : BasePool := (.node gPool6p75_pool75_part_0459
    gPool6p75_pool75_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0476 : BasePool := (.leaf ⟨((3233, -6100, -4544), (5300,
    -1735, 6100), (-5456, -5300, 3233)), 2, 3, 6,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0477 : BasePool := (.leaf ⟨((1721, -3620, 7228), (7972,
    1985, -904), (-1340, 7160, 3905)), 4, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0478 : BasePool := (.node gPool6p75_pool75_part_0476
    gPool6p75_pool75_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0479 : BasePool := (.leaf ⟨((6525, 2610, 4350), (-4722,
    5715, 3654), (-1854, -5370, 6003)), 0, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0480 : BasePool := (.leaf ⟨((7965, -1914, 1098), (1530,
    1827, -7914), (1590, 7830, 2115)), 0, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0481 : BasePool := (.node gPool6p75_pool75_part_0479
    gPool6p75_pool75_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0482 : BasePool := (.node gPool6p75_pool75_part_0478
    gPool6p75_pool75_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0483 : BasePool := (.leaf ⟨((7265, -3940, 80), (-1180,
    -2335, -7840), (3760, 6880, -2615)), 1, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0484 : BasePool := (.leaf ⟨((-1567, 944, 8060), (-1856,
    -8033, 580), (7900, -1700, 1735)), 1, 1, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0485 : BasePool := (.node gPool6p75_pool75_part_0483
    gPool6p75_pool75_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0486 : BasePool := (.leaf ⟨((-6815, 2320, 4060), (-1120,
    -7777, 2564), (4540, 1564, 6727)), 1, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0487 : BasePool := (.leaf ⟨((2615, 3248, 7136), (80,
    7511,
    -3448), (-7840, 1160, 2345)), 1, 6, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0488 : BasePool := (.node gPool6p75_pool75_part_0486
    gPool6p75_pool75_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0489 : BasePool := (.node gPool6p75_pool75_part_0485
    gPool6p75_pool75_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0490 : BasePool := (.node gPool6p75_pool75_part_0482
    gPool6p75_pool75_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0491 : BasePool := (.leaf ⟨((503, 5960, 5704), (-8200,
    -265,
    1000), (904, -5720, 5897)), 2, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0492 : BasePool := (.leaf ⟨((1975, 7360, 3200), (-1856,
    3625, -7192), (-7808, 1000, 2519)), 2, 3, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0493 : BasePool := (.node gPool6p75_pool75_part_0491
    gPool6p75_pool75_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0494 : BasePool := (.leaf ⟨((841, 2320, -7888), (-7312,
    -3415, -1784), (-3760, 7160, 1705)), 2, 3, 18,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0495 : BasePool := (.leaf ⟨((3415, -6224, 4232), (3760,
    -2615, -6880), (6520, 4768, 1751)), 2, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0496 : BasePool := (.node gPool6p75_pool75_part_0494
    gPool6p75_pool75_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0497 : BasePool := (.node gPool6p75_pool75_part_0493
    gPool6p75_pool75_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0498 : BasePool := (.leaf ⟨((-8135, -428, -1396), (1420,
    -479, -8128), (340, -8240, 545)), 2, 6,
    11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0499 : BasePool := (.leaf ⟨((-575, 860, 8200), (-1124,
    8135,
    -932), (-8168, -1180, -449)), 3, 2, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0500 : BasePool := (.node gPool6p75_pool75_part_0498
    gPool6p75_pool75_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0501 : BasePool := (.leaf ⟨((1271, 1960, 7928), (872,
    7945,
    -2104), (-8120, 1160, 1015)), 3, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0502 : BasePool := (.leaf ⟨((-5335, 640, -6280), (-6016,
    1975, 5312), (1912, 8000, -809)), 3, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0503 : BasePool := (.node gPool6p75_pool75_part_0501
    gPool6p75_pool75_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0504 : BasePool := (.node gPool6p75_pool75_part_0500
    gPool6p75_pool75_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0505 : BasePool := (.node gPool6p75_pool75_part_0497
    gPool6p75_pool75_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0506 : BasePool := (.node gPool6p75_pool75_part_0490
    gPool6p75_pool75_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0507 : BasePool := (.node gPool6p75_pool75_part_0475
    gPool6p75_pool75_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0508 : BasePool := (.node gPool6p75_pool75_part_0444
    gPool6p75_pool75_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0509 : BasePool := (.node gPool6p75_pool75_part_0381
    gPool6p75_pool75_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p75_pool75_part_0510 : BasePool := (.node gPool6p75_pool75_part_0254
    gPool6p75_pool75_part_0509)

/-- Generated certificate root. -/
noncomputable def pool75 : BasePool := gPool6p75_pool75_part_0510

theorem pool75_ok : poolValid 19 29 dirs19 dirs29 pool75 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
