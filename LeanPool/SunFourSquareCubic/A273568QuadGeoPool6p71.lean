/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p71 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool71` for the quad geo pool6p71 case. -/
noncomputable abbrev gPool6p71_pool71_part_0000 : BasePool := (.leaf ⟨((5575, -140, -6100), (5860,
    2425, 5300), (1700, -7900, 1735)), 2, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0001 : BasePool := (.leaf ⟨((3335, -1460, -7420), (580,
    8135,
    -1340), (7540, 20, 3385)), 3, 0, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0002 : BasePool := (.node gPool6p71_pool71_part_0000
    gPool6p71_pool71_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0003 : BasePool := (.leaf ⟨((-4131, 1242, 7050), (-7158,
    -819,
    -4050), (90, -8130, 1485)), 0, 1, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0004 : BasePool := (.leaf ⟨((4221, 1278, -6990), (-4722,
    -5571,
    -3870), (-5310, 5970, -2115)), 0, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0005 : BasePool := (.node gPool6p71_pool71_part_0003
    gPool6p71_pool71_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0006 : BasePool := (.node gPool6p71_pool71_part_0002
    gPool6p71_pool71_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0007 : BasePool := (.leaf ⟨((-1683, 4806, 6510),
    (8070, 1485, 990), (-594, 6558, -4995)), 0, 1, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0008 : BasePool := (.leaf ⟨((3, -6210, 5454), (-8046,
    1245, 1422), (-1890, -5310, -6045)), 0, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0009 : BasePool := (.node gPool6p71_pool71_part_0007
    gPool6p71_pool71_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0010 : BasePool := (.leaf ⟨((4365, 4878, 5046), (6990,
    -3555, -2610), (630, 5646, -6003)), 0, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0011 : BasePool := (.leaf ⟨((-2785, 3440, 6980), (7120,
    -1865,
    3760), (3140, 7280, -2335)), 1, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0012 : BasePool := (.node gPool6p71_pool71_part_0010
    gPool6p71_pool71_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0013 : BasePool := (.node gPool6p71_pool71_part_0009
    gPool6p71_pool71_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0014 : BasePool := (.node gPool6p71_pool71_part_0006
    gPool6p71_pool71_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0015 : BasePool := (.leaf ⟨((-435, -3870,
    -7290), (-6786, 4323, -1890), (4698, 5886, -3405)), 0, 4, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0016 : BasePool := (.leaf ⟨((7101, 2682, 3270),
    (-4182, 3501, 6210), (630, -6990, 4365)), 0, 4, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0017 : BasePool := (.node gPool6p71_pool71_part_0015
    gPool6p71_pool71_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0018 : BasePool := (.leaf ⟨((435, 1674, 8082),
    (-7830, 2643, -126), (-2610, -7650, 1725)), 0, 5, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0019 : BasePool := (.leaf ⟨((4995, -1590, -6390),
    (3654, -6003, 4350), (-5478, -5454, -2925)), 0, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0020 : BasePool := (.node gPool6p71_pool71_part_0018
    gPool6p71_pool71_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0021 : BasePool := (.node gPool6p71_pool71_part_0017
    gPool6p71_pool71_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0022 : BasePool := (.leaf ⟨((6045,
    1890, 5310), (-162, -7725, 2934), (5634, -2250, -5613)), 0, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0023 : BasePool := (.leaf ⟨((-3405, 1890,
    7290), (-5886, 4323, -3870), (-4698, -6786, -435)), 0, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0024 : BasePool := (.node gPool6p71_pool71_part_0022
    gPool6p71_pool71_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0025 : BasePool := (.leaf ⟨((377,
    -3364, -7540), (5564, -5473, 2720), (-6100, -5200, 2015)), 1, 1, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0026 : BasePool := (.leaf ⟨((-7393,
    2876, -2320), (1124, -3193, -7540), (-3520, -7060, 2465)), 1, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0027 : BasePool := (.node gPool6p71_pool71_part_0025
    gPool6p71_pool71_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0028 : BasePool := (.node gPool6p71_pool71_part_0024
    gPool6p71_pool71_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0029 : BasePool := (.node gPool6p71_pool71_part_0021
    gPool6p71_pool71_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0030 : BasePool := (.node gPool6p71_pool71_part_0014
    gPool6p71_pool71_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0031 : BasePool := (.leaf ⟨((-1351, -8068, -1180), (2140,
    -1505, 7840), (-7868, 976, 2335)), 1, 1,
    5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0032 : BasePool := (.leaf ⟨((4609, 6412, 2440), (6860,
    -4345, -1540), (88, 2884, -7745)), 1, 1, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0033 : BasePool := (.node gPool6p71_pool71_part_0031
    gPool6p71_pool71_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0034 : BasePool := (.leaf ⟨((3583, 844, -7400), (-5044,
    -5767, -3100), (-5480, 5860, -1985)), 1, 1, 7,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0035 : BasePool := (.leaf ⟨((-1247, 5104, -6380), (8096,
    -97, -1660), (-1100, -6500, -4985)), 1, 1, 8,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0036 : BasePool := (.node gPool6p71_pool71_part_0034
    gPool6p71_pool71_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0037 : BasePool := (.node gPool6p71_pool71_part_0033
    gPool6p71_pool71_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0038 : BasePool := (.leaf ⟨((6751, 4768, -20), (3760,
    -5345,
    -5060), (-2932, 4124, -6535)),
    1, 1, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0039 : BasePool := (.leaf ⟨((-2681, -7508, -2180), (5740,
    -3455, 4840), (-5308, 56, 6335)), 1, 1,
    15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0040 : BasePool := (.node gPool6p71_pool71_part_0038
    gPool6p71_pool71_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0041 : BasePool := (.leaf ⟨((-41, -5888, 5800), (5120,
    4535,
    4640), (-6488, 3616, 3625)), 1, 1,
    16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0042 : BasePool := (.leaf ⟨((-3041, 2212, 7360), (5380,
    6265, 340), (-5488, 4916, -3745)), 1, 1, 19,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0043 : BasePool := (.node gPool6p71_pool71_part_0041
    gPool6p71_pool71_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0044 : BasePool := (.node gPool6p71_pool71_part_0040
    gPool6p71_pool71_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0045 : BasePool := (.node gPool6p71_pool71_part_0037
    gPool6p71_pool71_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0046 : BasePool := (.leaf ⟨((-5575, 1700, -5860), (-3548,
    -7361, 1240), (-4964,
    3352, 5695)), 1, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0047 : BasePool := (.leaf ⟨((-7511, -3152, -1400), (2320,
    -2135, -7640), (2552,
    -7336, 2825)), 1, 4, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0048 : BasePool := (.node gPool6p71_pool71_part_0046
    gPool6p71_pool71_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0049 : BasePool := (.leaf ⟨((4553, -5104, 4640), (-496,
    5303, 6320), (-6880,
    -3760, 2615)), 1, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0050 : BasePool := (.leaf ⟨((-2135, 5080, 6160), (88,
    6391,
    -5240), (-7984, -1288,
    -1705)), 1, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0051 : BasePool := (.node gPool6p71_pool71_part_0049
    gPool6p71_pool71_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0052 : BasePool := (.node gPool6p71_pool71_part_0048
    gPool6p71_pool71_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0053 : BasePool := (.leaf ⟨((-4609, -88, 6860), (-2440,
    7745, -1540),
    (-6412, -2884, -4345)), 1, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0054 : BasePool := (.leaf ⟨((3881, -1408, 7160), (-3520,
    -7465, 440),
    (6392, -3256, -4105)), 1, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0055 : BasePool := (.node gPool6p71_pool71_part_0053
    gPool6p71_pool71_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0056 : BasePool := (.leaf ⟨((4417, -956, -6920), (6844,
    2233,
    4060), (1400, -7900, 1985)), 1, 4, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0057 : BasePool := (.leaf ⟨((1415, -7876, -2068), (-5060,
    -2495,
    6040), (-6380, 232, -5249)), 1, 5, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0058 : BasePool := (.node gPool6p71_pool71_part_0056
    gPool6p71_pool71_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0059 : BasePool := (.node gPool6p71_pool71_part_0055
    gPool6p71_pool71_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0060 : BasePool := (.node gPool6p71_pool71_part_0052
    gPool6p71_pool71_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0061 : BasePool := (.node gPool6p71_pool71_part_0045
    gPool6p71_pool71_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0062 : BasePool := (.node gPool6p71_pool71_part_0030
    gPool6p71_pool71_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0063 : BasePool := (.leaf ⟨((5345, 2624, 5732), (3760,
    4705,
    -5660), (-5060, 6268, 1849)), 1, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0064 : BasePool := (.leaf ⟨((6985,
    -848, 4336), (-3280, 4439, 6152), (-2960, -6920, 3415)), 1, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0065 : BasePool := (.node gPool6p71_pool71_part_0063
    gPool6p71_pool71_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0066 : BasePool := (.leaf ⟨((3625,
    232, -7424), (7400, 599, 3632), (640, -8240, 55)), 1, 5, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0067 : BasePool := (.leaf ⟨((-3335, 5860, 4780),
    (580, 5407, -6224), (-7540, -2176, -2593)), 1, 5, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0068 : BasePool := (.node gPool6p71_pool71_part_0066
    gPool6p71_pool71_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0069 : BasePool := (.node gPool6p71_pool71_part_0065
    gPool6p71_pool71_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0070 : BasePool := (.leaf ⟨((575,
    4904, -6628), (7640, -2815, -1420), (-3100, -6028, -4729)), 1, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0071 : BasePool := (.leaf ⟨((7585,
    640, 3220), (3280, -1823, -7364), (140, 8036, -1927)), 1, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0072 : BasePool := (.node gPool6p71_pool71_part_0070
    gPool6p71_pool71_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0073 : BasePool := (.leaf ⟨((-1495,
    728, 8096), (6440, 5129, 728), (-4960, 6440, -1495)), 1, 6, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0074 : BasePool := (.leaf ⟨((3265, -440,
    -7580), (7400, -1663, 3284), (-1700, -8084, -263)), 1, 6, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0075 : BasePool := (.node gPool6p71_pool71_part_0073
    gPool6p71_pool71_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0076 : BasePool := (.node gPool6p71_pool71_part_0072
    gPool6p71_pool71_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0077 : BasePool := (.node gPool6p71_pool71_part_0069
    gPool6p71_pool71_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0078 : BasePool := (.leaf ⟨((-4535, 1312, 6784), (-6880,
    -1609, -4288), (640, -8000, 1975)), 1, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0079 : BasePool := (.leaf ⟨((-1015, 1160, 8120), (-8200,
    -343, -976), (200, -8176, 1193)), 1, 6, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0080 : BasePool := (.node gPool6p71_pool71_part_0078
    gPool6p71_pool71_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0081 : BasePool := (.leaf ⟨((7615, -2180, 2360), (2428,
    -71,
    -7900), (2104, 7972, 575)), 2, 1, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0082 : BasePool := (.leaf ⟨((4865, -1780, -6440), (6668,
    1799, 4540), (424, -7868, 2495)), 2, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0083 : BasePool := (.node gPool6p71_pool71_part_0081
    gPool6p71_pool71_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0084 : BasePool := (.node gPool6p71_pool71_part_0080
    gPool6p71_pool71_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0085 : BasePool := (.leaf ⟨((185, -220, 8260), (-3748,
    7361,
    280), (-7364, -3752, 65)), 2, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0086 : BasePool := (.leaf ⟨((-727, -736, 8200), (-4064,
    -7127, -1000), (7160, -4120, 265)), 2, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0087 : BasePool := (.node gPool6p71_pool71_part_0085
    gPool6p71_pool71_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0088 : BasePool := (.leaf ⟨((-2695, 3740, -6860), (5828,
    -3871, -4400), (-5204, -6272, -1375)), 2, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0089 : BasePool := (.leaf ⟨((7585, 2080, 2540), (2192,
    -7969, -20), (2444, 692, -7865)), 2, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0090 : BasePool := (.node gPool6p71_pool71_part_0088
    gPool6p71_pool71_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0091 : BasePool := (.node gPool6p71_pool71_part_0087
    gPool6p71_pool71_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0092 : BasePool := (.node gPool6p71_pool71_part_0084
    gPool6p71_pool71_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0093 : BasePool := (.node gPool6p71_pool71_part_0077
    gPool6p71_pool71_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0094 : BasePool := (.leaf ⟨((2143, 6124, 5120), (-4876,
    -3193, 5860), (6320, -4540, 2785)),
    2, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0095 : BasePool := (.leaf ⟨((3169, 1792, -7420), (-6160,
    5345, -1340), (4508, 6044, 3385)), 2, 1,
    14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0096 : BasePool := (.node gPool6p71_pool71_part_0094
    gPool6p71_pool71_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0097 : BasePool := (.leaf ⟨((7423, 2764, 2360), (2164,
    -7673, 2180), (2920, -1340, -7615)), 2,
    1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0098 : BasePool := (.leaf ⟨((41, 5888, 5800), (5120,
    4535,
    -4640), (-6488, 3616, -3625)), 2, 1, 17,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0099 : BasePool := (.node gPool6p71_pool71_part_0097
    gPool6p71_pool71_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0100 : BasePool := (.node gPool6p71_pool71_part_0096
    gPool6p71_pool71_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0101 : BasePool := (.leaf ⟨((3671, -5272, 5200), (-7400,
    -2825, 2360), (272, -5704, -5975)),
    2, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0102 : BasePool := (.leaf ⟨((4735, 6280, 2540), (6152,
    -2689, -4820), (-2836, 4652, -6215)), 2, 1,
    17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0103 : BasePool := (.node gPool6p71_pool71_part_0101
    gPool6p71_pool71_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0104 : BasePool := (.leaf ⟨((-3319, -7192, -2360), (7400,
    -3625, 640), (-1592, -1856, 7895)), 2,
    1, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0105 : BasePool := (.leaf ⟨((-2681, 4900, 6092), (2692,
    6625, -4144), (-7340, 640, -3745)), 2, 2, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0106 : BasePool := (.node gPool6p71_pool71_part_0104
    gPool6p71_pool71_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0107 : BasePool := (.node gPool6p71_pool71_part_0103
    gPool6p71_pool71_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0108 : BasePool := (.node gPool6p71_pool71_part_0100
    gPool6p71_pool71_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0109 : BasePool := (.leaf ⟨((-97, -1660, -8096), (-6500,
    -4985, 1100), (-5104, 6380,
    -1247)), 2, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0110 : BasePool := (.leaf ⟨((7687, -1700, 2516), (-1700,
    3265, 7400), (-2516, -7400,
    2687)), 2, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0111 : BasePool := (.node gPool6p71_pool71_part_0109
    gPool6p71_pool71_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0112 : BasePool := (.leaf ⟨((3457, 6100, 4376), (-7340,
    1735, 3380), (1576, -5300,
    6143)), 2, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0113 : BasePool := (.leaf ⟨((5047, -1760, -6304), (-800,
    7735, -2800), (6496, 2320, 4553)),
    2, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0114 : BasePool := (.node gPool6p71_pool71_part_0112
    gPool6p71_pool71_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0115 : BasePool := (.node gPool6p71_pool71_part_0111
    gPool6p71_pool71_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0116 : BasePool := (.leaf ⟨((2695, -3740, 6860), (-3364,
    -7105, -2552), (7052,
    -1960, -3839)), 2, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0117 : BasePool := (.leaf ⟨((-4535, 640, -6880), (-6784,
    -1975, 4288), (-1312,
    8000, 1609)), 2, 2, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0118 : BasePool := (.node gPool6p71_pool71_part_0116
    gPool6p71_pool71_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0119 : BasePool := (.leaf ⟨((-575, -7640, -3100), (-7736,
    -575, 2852),
    (-2852, 3100, -7111)), 2, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0120 : BasePool := (.leaf ⟨((673, 6100, -5536), (3020,
    4985,
    5860), (7664,
    -2500, -1823)), 2, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0121 : BasePool := (.node gPool6p71_pool71_part_0119
    gPool6p71_pool71_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0122 : BasePool := (.node gPool6p71_pool71_part_0118
    gPool6p71_pool71_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0123 : BasePool := (.node gPool6p71_pool71_part_0115
    gPool6p71_pool71_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0124 : BasePool := (.node gPool6p71_pool71_part_0108
    gPool6p71_pool71_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0125 : BasePool := (.node gPool6p71_pool71_part_0093
    gPool6p71_pool71_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0126 : BasePool := (.node gPool6p71_pool71_part_0062
    gPool6p71_pool71_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0127 : BasePool := (.leaf ⟨((1015,
    -6440, -5080), (3944, -4105, 5992), (-7192, -3160, 2569)), 2, 2, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0128 : BasePool := (.leaf ⟨((-7097,
    -2780, -3196), (580, -6815, 4640), (-4196, 3760, 6047)), 2, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0129 : BasePool := (.node gPool6p71_pool71_part_0127
    gPool6p71_pool71_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0130 : BasePool := (.leaf ⟨((4553,
    -160, -6896), (-4640, -6185, -2920), (-5104, 5480, -3497)), 2, 2, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0131 : BasePool := (.leaf ⟨((4705,
    -3440, -5860), (6784, 2785, 3812), (388, -6980, 4409)), 2, 2, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0132 : BasePool := (.node gPool6p71_pool71_part_0130
    gPool6p71_pool71_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0133 : BasePool := (.node gPool6p71_pool71_part_0129
    gPool6p71_pool71_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0134 : BasePool := (.leaf ⟨((-4103, 3940, 5996), (-2300,
    -7265, 3200), (6796, -80, 4703)), 2, 2, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0135 : BasePool := (.leaf ⟨((-7265, -3104, -2428),
    (-3760,
    3935, 6220), (-1180, 6572, -4871)), 2, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0136 : BasePool := (.node gPool6p71_pool71_part_0134
    gPool6p71_pool71_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0137 : BasePool := (.leaf ⟨((1735, 4372, -6796), (3380,
    5921, 4672), (7340, -3760, -545)), 2, 6, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0138 : BasePool := (.leaf ⟨((7255, 1576, 3632), (1240,
    -8105, 1040), (3760, -368, -7351)), 2, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0139 : BasePool := (.node gPool6p71_pool71_part_0137
    gPool6p71_pool71_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0140 : BasePool := (.node gPool6p71_pool71_part_0136
    gPool6p71_pool71_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0141 : BasePool := (.node gPool6p71_pool71_part_0133
    gPool6p71_pool71_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0142 : BasePool := (.leaf ⟨((3625, 3928, -6304), (-5800,
    5879, 328), (4640, 4280, 5335)), 2, 6, 6,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0143 : BasePool := (.leaf ⟨((-6625, 3452, -3536), (-1700,
    3961, 7052), (4640, 6380, -2465)), 2, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0144 : BasePool := (.node gPool6p71_pool71_part_0142
    gPool6p71_pool71_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0145 : BasePool := (.leaf ⟨((1735, 6100, 5300), (-7340,
    3457, -1576), (-3380, -4376, 6143)), 2, 6, 11,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0146 : BasePool := (.leaf ⟨((-7735, -16, -2912), (1040,
    -7735, -2720), (-2720, -2912, 7241)), 2, 6, 14,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0147 : BasePool := (.node gPool6p71_pool71_part_0145
    gPool6p71_pool71_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0148 : BasePool := (.node gPool6p71_pool71_part_0144
    gPool6p71_pool71_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0149 : BasePool := (.leaf ⟨((2465, -6880, -3860), (-2320,
    3233, -7244), (7540, 3244, -967)),
    2, 6, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0150 : BasePool := (.leaf ⟨((385, -3080, -7660), (-5240,
    -6017, 2156), (-6380, 4756, -2233)), 2,
    6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0151 : BasePool := (.node gPool6p71_pool71_part_0149
    gPool6p71_pool71_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0152 : BasePool := (.leaf ⟨((-2135, 2728, -7504), (1880,
    7721, 2272), (7760, -1120, -2615)),
    2, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0153 : BasePool := (.leaf ⟨((3455, -3860, 6440), (-4372,
    4729, 5180), (-6104, -5572, -65)), 3, 1,
    1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0154 : BasePool := (.node gPool6p71_pool71_part_0152
    gPool6p71_pool71_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0155 : BasePool := (.node gPool6p71_pool71_part_0151
    gPool6p71_pool71_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0156 : BasePool := (.node gPool6p71_pool71_part_0148
    gPool6p71_pool71_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0157 : BasePool := (.node gPool6p71_pool71_part_0141
    gPool6p71_pool71_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0158 : BasePool := (.leaf ⟨((-577, -1736, 8060), (1736,
    7873, 1820),
    (-8060, 1820, -185)), 3, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0159 : BasePool := (.leaf ⟨((4553, 5104, 4640), (6896,
    -3497, -2920), (160,
    5480, -6185)), 3, 1, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0160 : BasePool := (.node gPool6p71_pool71_part_0158
    gPool6p71_pool71_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0161 : BasePool := (.leaf ⟨((193, 4124, -7160), (-3676,
    6457, 3620), (7400,
    3100, 1985)), 3, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0162 : BasePool := (.leaf ⟨((-4025, -6100, -3860), (1388,
    -4991, 6440), (-7084, 2488,
    3455)), 3, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0163 : BasePool := (.node gPool6p71_pool71_part_0161
    gPool6p71_pool71_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0164 : BasePool := (.node gPool6p71_pool71_part_0160
    gPool6p71_pool71_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0165 : BasePool := (.leaf ⟨((-1271, 8072, 1240), (7160,
    1705, -3760),
    (-3928, 496, -7255)), 3, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0166 : BasePool := (.leaf ⟨((-7879, 2428, -580), (1700,
    6625, 4640), (1828,
    4304, -6815)), 3, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0167 : BasePool := (.node gPool6p71_pool71_part_0165
    gPool6p71_pool71_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0168 : BasePool := (.leaf ⟨((-1607, 4124, -6980), (-2876,
    -6943, -3440),
    (-7580, 1760, 2785)), 3, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0169 : BasePool := (.leaf ⟨((5695, 5660, 1960), (4508,
    -5831, 3740), (3944,
    -1508, -7105)), 3, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0170 : BasePool := (.node gPool6p71_pool71_part_0168
    gPool6p71_pool71_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0171 : BasePool := (.node gPool6p71_pool71_part_0167
    gPool6p71_pool71_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0172 : BasePool := (.node gPool6p71_pool71_part_0164
    gPool6p71_pool71_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0173 : BasePool := (.leaf ⟨((7367, 2044, 3140), (-3556,
    1633, 7280), (1180, -7840, 2335)), 3, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0174 : BasePool := (.leaf ⟨((-5951, -2332, -5240), (2020,
    6215,
    -5060), (5368, -4924, -3905)), 3, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0175 : BasePool := (.node gPool6p71_pool71_part_0173
    gPool6p71_pool71_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0176 : BasePool := (.leaf ⟨((-4865, -6580, -1160),
    (-5428,
    4729, -4060), (3896, -1628, -7105)), 3, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0177 : BasePool := (.leaf ⟨((4255, -5440, 4540), (1072,
    5729,
    5860), (-7004, -2428, 3655)), 3, 4, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0178 : BasePool := (.node gPool6p71_pool71_part_0176
    gPool6p71_pool71_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0179 : BasePool := (.node gPool6p71_pool71_part_0175
    gPool6p71_pool71_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0180 : BasePool := (.leaf ⟨((4345, -4060, 5740),
    (6692, 319, -4840), (2156, 7192, 3455)), 3, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0181 : BasePool := (.leaf ⟨((-1343, 2024, 7900), (-7976,
    1343, -1700), (-1700, -7900, 1735)), 3, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0182 : BasePool := (.node gPool6p71_pool71_part_0180
    gPool6p71_pool71_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0183 : BasePool := (.leaf ⟨((7609, 3188, -500),
    (3220, -7585, 640), (-212, -784, -8225)), 3, 4, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0184 : BasePool := (.leaf ⟨((-3335, 6380, 4060), (-308,
    4319, -7040), (-7556, -2992, -1505)), 3, 4, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0185 : BasePool := (.node gPool6p71_pool71_part_0183
    gPool6p71_pool71_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0186 : BasePool := (.node gPool6p71_pool71_part_0182
    gPool6p71_pool71_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0187 : BasePool := (.node gPool6p71_pool71_part_0179
    gPool6p71_pool71_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0188 : BasePool := (.node gPool6p71_pool71_part_0172
    gPool6p71_pool71_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0189 : BasePool := (.node gPool6p71_pool71_part_0157
    gPool6p71_pool71_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0190 : BasePool := (.leaf ⟨((2143, -6124, -5120), (4876,
    -3193, 5860), (-6320, -4540, 2785)), 3, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0191 : BasePool := (.leaf ⟨((-4087, 3016, -6520), (-584,
    7337, 3760), (7160, 2320, -3415)), 3, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0192 : BasePool := (.node gPool6p71_pool71_part_0190
    gPool6p71_pool71_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0193 : BasePool := (.leaf ⟨((-4985, -1660, -6380),
    (-6500,
    -97, 5104), (-1100, 8096, -1247)), 3, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0194 : BasePool := (.leaf ⟨((7465, -1408, 3256), (3520,
    3881, -6392), (-440, 7160, 4105)), 3, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0195 : BasePool := (.node gPool6p71_pool71_part_0193
    gPool6p71_pool71_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0196 : BasePool := (.node gPool6p71_pool71_part_0192
    gPool6p71_pool71_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0197 : BasePool := (.leaf ⟨((545, -7412, -3616), (340,
    3641,
    -7412), (8240, 340, 545)), 3, 5, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0198 : BasePool := (.leaf ⟨((-4025, -6748, -2564), (6500,
    -2111, -4648), (3140, -4280, 6335)), 3, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0199 : BasePool := (.node gPool6p71_pool71_part_0197
    gPool6p71_pool71_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0200 : BasePool := (.leaf ⟨((-2785, 1348, 7664), (7580,
    2311, 2348), (-1760, 7820, -2015)), 3, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0201 : BasePool := (.leaf ⟨((2465, -116, -7888), (-7060,
    3655, -2260), (3520, 7412, 991)), 3, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0202 : BasePool := (.node gPool6p71_pool71_part_0200
    gPool6p71_pool71_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0203 : BasePool := (.node gPool6p71_pool71_part_0199
    gPool6p71_pool71_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0204 : BasePool := (.node gPool6p71_pool71_part_0196
    gPool6p71_pool71_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0205 : BasePool := (.leaf ⟨((-7775, 2324, -1568), (-140,
    4295, 7060), (2800, 6668, -4001)), 3, 5,
    14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0206 : BasePool := (.leaf ⟨((4865, -140, 6680), (3020,
    7417,
    -2044), (-5960, 3644, 4417)), 3, 5, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0207 : BasePool := (.node gPool6p71_pool71_part_0205
    gPool6p71_pool71_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0208 : BasePool := (.leaf ⟨((6815, 580, 4640), (3620,
    4537,
    -5884), (-2960, 6884, 3487)), 3, 5, 19,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0209 : BasePool := (.leaf ⟨((3625, -3928, 6304), (5800,
    5879, 328), (-4640, 4280, 5335)), 3, 6, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0210 : BasePool := (.node gPool6p71_pool71_part_0208
    gPool6p71_pool71_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0211 : BasePool := (.node gPool6p71_pool71_part_0207
    gPool6p71_pool71_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0212 : BasePool := (.leaf ⟨((-4535, 5888, 3616), (-5120,
    41,
    -6488), (-4640, -5800, 3625)), 3, 6,
    5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0213 : BasePool := (.leaf ⟨((185, -1820, 8060), (1820,
    7873,
    1736), (-8060, 1736, 577)), 3, 6, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0214 : BasePool := (.node gPool6p71_pool71_part_0212
    gPool6p71_pool71_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0215 : BasePool := (.leaf ⟨((7105, 4196, 472), (4060,
    -6535,
    -3020), (-1160, 2828, -7679)), 3, 6, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0216 : BasePool := (.leaf ⟨((-6625, -4304, -2428), (4640,
    -6815, -580), (-1700, -1828, 7879)), 3, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0217 : BasePool := (.node gPool6p71_pool71_part_0215
    gPool6p71_pool71_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0218 : BasePool := (.node gPool6p71_pool71_part_0214
    gPool6p71_pool71_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0219 : BasePool := (.node gPool6p71_pool71_part_0211
    gPool6p71_pool71_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0220 : BasePool := (.node gPool6p71_pool71_part_0204
    gPool6p71_pool71_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0221 : BasePool := (.leaf ⟨((2465, 6880, 3860), (2320,
    3233,
    -7244), (-7540, 3244,
    -967)), 3, 6, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0222 : BasePool := (.leaf ⟨((-4345, 2884, -6412), (-1540,
    -7745, -2440), (-6860, -88,
    4609)), 3, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0223 : BasePool := (.node gPool6p71_pool71_part_0221
    gPool6p71_pool71_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0224 : BasePool := (.leaf ⟨((2135, 4720, 6440), (7760,
    343,
    -2824), (-1880, 6776,
    -4343)), 3, 6, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0225 : BasePool := (.leaf ⟨((7295, 2260, 3160), (-2668,
    7801, 580), (-2824, -1532,
    7615)), 4, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0226 : BasePool := (.node gPool6p71_pool71_part_0224
    gPool6p71_pool71_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0227 : BasePool := (.node gPool6p71_pool71_part_0223
    gPool6p71_pool71_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0228 : BasePool := (.leaf ⟨((4553, 6304, 2800), (6496,
    -5047, 800), (2320,
    1760, -7735)), 4, 1, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0229 : BasePool := (.leaf ⟨((-3233, 5456, 5300), (-4544,
    3233, -6100), (-6100,
    -5300, 1735)), 4, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0230 : BasePool := (.node gPool6p71_pool71_part_0228
    gPool6p71_pool71_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0231 : BasePool := (.leaf ⟨((-1015, -8120, -1160),
    (-2488,
    -809, 7840),
    (-7816, 1312, -2345)), 4, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0232 : BasePool := (.leaf ⟨((-6913, -1484, -4280), (4084,
    1337, -7060),
    (1960, -8020, -385)), 4, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0233 : BasePool := (.node gPool6p71_pool71_part_0231
    gPool6p71_pool71_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0234 : BasePool := (.node gPool6p71_pool71_part_0230
    gPool6p71_pool71_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0235 : BasePool := (.node gPool6p71_pool71_part_0227
    gPool6p71_pool71_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0236 : BasePool := (.leaf ⟨((-1345, 1240, -8060),
    (5704, -5695, -1828), (-5828, -5860, 71)), 4, 2, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0237 : BasePool := (.leaf ⟨((-1193, 2960, -7624), (7120,
    -3415, -2440), (-4024, -6920, -2057)), 4, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0238 : BasePool := (.node gPool6p71_pool71_part_0236
    gPool6p71_pool71_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0239 : BasePool := (.leaf ⟨((65, 3640, 7420),
    (-6776, -4225, 2132), (4732, -6100, 2951)), 4, 2, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0240 : BasePool := (.leaf ⟨((6905, -140, 4540), (-556,
    -8225, 592), (4508, -800, -6881)), 4, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0241 : BasePool := (.node gPool6p71_pool71_part_0239
    gPool6p71_pool71_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0242 : BasePool := (.node gPool6p71_pool71_part_0238
    gPool6p71_pool71_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0243 : BasePool := (.leaf ⟨((-4535, 4640,
    5120), (-3616, 3625, -6488), (-5888, -5800, 41)), 4, 2, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0244 : BasePool := (.leaf ⟨((7873, 1736, 1820),
    (-1736, -577, 8060), (1820, -8060, -185)), 4, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0245 : BasePool := (.node gPool6p71_pool71_part_0243
    gPool6p71_pool71_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0246 : BasePool := (.leaf ⟨((-727, 736, 8200),
    (4064, -7127, 1000), (7160, 4120, 265)), 4, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0247 : BasePool := (.leaf ⟨((5897, 5704, 1000), (-904,
    -503, 8200), (5720, -5960, 265)), 4, 4, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0248 : BasePool := (.node gPool6p71_pool71_part_0246
    gPool6p71_pool71_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0249 : BasePool := (.node gPool6p71_pool71_part_0245
    gPool6p71_pool71_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0250 : BasePool := (.node gPool6p71_pool71_part_0242
    gPool6p71_pool71_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0251 : BasePool := (.node gPool6p71_pool71_part_0235
    gPool6p71_pool71_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0252 : BasePool := (.node gPool6p71_pool71_part_0220
    gPool6p71_pool71_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0253 : BasePool := (.node gPool6p71_pool71_part_0189
    gPool6p71_pool71_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0254 : BasePool := (.node gPool6p71_pool71_part_0126
    gPool6p71_pool71_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0255 : BasePool := (.leaf ⟨((959, 388, 8200), (4100,
    -7175,
    -140), (7112, 4084, -1025)), 4, 4, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0256 : BasePool := (.leaf ⟨((6335, -2180, 4840), (5308,
    2681, -5740), (-56, 7508, 3455)), 4, 4, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0257 : BasePool := (.node gPool6p71_pool71_part_0255
    gPool6p71_pool71_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0258 : BasePool := (.leaf ⟨((4487, -4916, 4900), (-116,
    -5887, -5800), (6940, 3080, -3265)), 4, 4, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0259 : BasePool := (.leaf ⟨((-6185, 680, -5440), (5032,
    -2551, -6040), (-2176, -7832, 1495)), 4, 4, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0260 : BasePool := (.node gPool6p71_pool71_part_0258
    gPool6p71_pool71_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0261 : BasePool := (.node gPool6p71_pool71_part_0257
    gPool6p71_pool71_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0262 : BasePool := (.leaf ⟨((7687, -316, 3020), (-2684,
    3137, 7160), (-1420, -7640, 2815)),
    4, 4, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0263 : BasePool := (.leaf ⟨((5887, -3916, 4280), (-5684,
    -5113, 3140), (1160, -5180, -6335)), 4,
    4, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0264 : BasePool := (.node gPool6p71_pool71_part_0262
    gPool6p71_pool71_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0265 : BasePool := (.leaf ⟨((2335, -6880, -3940), (3760,
    4577, -5764), (6980, -164, 4423)),
    4, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0266 : BasePool := (.leaf ⟨((-4535, -6880, -640), (6880,
    -4567, 344), (-640, -344, 8233)), 4, 5, 5,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0267 : BasePool := (.node gPool6p71_pool71_part_0265
    gPool6p71_pool71_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0268 : BasePool := (.node gPool6p71_pool71_part_0264
    gPool6p71_pool71_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0269 : BasePool := (.node gPool6p71_pool71_part_0261
    gPool6p71_pool71_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0270 : BasePool := (.leaf ⟨((3335, -4988, -5684), (7420,
    959, 3512), (-1460, -6520,
    4865)), 4, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0271 : BasePool := (.leaf ⟨((545, 3616, -7412), (-8240,
    545,
    -340), (340, 7412, 3641)), 4,
    5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0272 : BasePool := (.node gPool6p71_pool71_part_0270
    gPool6p71_pool71_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0273 : BasePool := (.leaf ⟨((-1015, 5800, 5800), (-6440,
    -4183, 3056), (5080, -4144, 5033)),
    4, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0274 : BasePool := (.leaf ⟨((-2615, -7504, -2272), (7760,
    -2135, -1880), (1120, -2728, 7721)), 4,
    5, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0275 : BasePool := (.node gPool6p71_pool71_part_0273
    gPool6p71_pool71_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0276 : BasePool := (.node gPool6p71_pool71_part_0272
    gPool6p71_pool71_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0277 : BasePool := (.leaf ⟨((-65, 3752, 7364), (-280,
    -7361,
    3748), (8260, -220,
    185)), 4, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0278 : BasePool := (.leaf ⟨((2465, 2668, -7424), (-7820,
    -199, -2668), (-1040, 7820, 2465)),
    4, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0279 : BasePool := (.node gPool6p71_pool71_part_0277
    gPool6p71_pool71_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0280 : BasePool := (.leaf ⟨((-3415, 904, -7472), (-2440,
    -7895, 160), (-7120, 2272, 3529)),
    4, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0281 : BasePool := (.leaf ⟨((-6665, -2008, -4456), (680,
    7081, -4208), (4840, -3760, -5545)), 4, 6,
    15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0282 : BasePool := (.node gPool6p71_pool71_part_0280
    gPool6p71_pool71_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0283 : BasePool := (.node gPool6p71_pool71_part_0279
    gPool6p71_pool71_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0284 : BasePool := (.node gPool6p71_pool71_part_0276
    gPool6p71_pool71_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0285 : BasePool := (.node gPool6p71_pool71_part_0269
    gPool6p71_pool71_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0286 : BasePool := (.leaf ⟨((-5345, -6304, -28), (-6160,
    5215, 1780),
    (-1340, 1172, -8071)), 4, 6, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0287 : BasePool := (.leaf ⟨((385, -364, -8248), (7060,
    4295,
    140), (4280,
    -7052, 511)), 4, 6, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0288 : BasePool := (.node gPool6p71_pool71_part_0286
    gPool6p71_pool71_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0289 : BasePool := (.leaf ⟨((5855, 1312, 5684), (-1040,
    8159, -812), (-5740,
    -140, 5945)), 3, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0290 : BasePool := (.leaf ⟨((6919, -3892, 2300), (-340,
    3745, 7360), (-4508, -6256,
    2975)), 4, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0291 : BasePool := (.node gPool6p71_pool71_part_0289
    gPool6p71_pool71_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0292 : BasePool := (.node gPool6p71_pool71_part_0288
    gPool6p71_pool71_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0293 : BasePool := (.leaf ⟨((-1505, 1040, 8060), (7072,
    -3871, 1820), (4004,
    7228, -185)), 4, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0294 : BasePool := (.leaf ⟨((-671, 8228, -400), (-1340,
    -505, -8140), (-8128, -596,
    1375)), 4, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0295 : BasePool := (.node gPool6p71_pool71_part_0293
    gPool6p71_pool71_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0296 : BasePool := (.leaf ⟨((3555, -5646, 4878), (-2610,
    -6003, -5046), (6990,
    630, -4365)), 0, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0297 : BasePool := (.leaf ⟨((4169, 6208, -3520), (3520,
    -5335, -5240), (-6208, 1144,
    -5335)), 3, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0298 : BasePool := (.node gPool6p71_pool71_part_0296
    gPool6p71_pool71_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0299 : BasePool := (.node gPool6p71_pool71_part_0295
    gPool6p71_pool71_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0300 : BasePool := (.node gPool6p71_pool71_part_0292
    gPool6p71_pool71_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0301 : BasePool := (.leaf ⟨((3745, 5684, 4688), (-7340,
    3335,
    1820), (-640, -4988, 6559)), 4, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0302 : BasePool := (.leaf ⟨((2887, 5684, -5260), (-4084,
    5887, 4120),
    (6580, 1160, 4865)), 4, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0303 : BasePool := (.node gPool6p71_pool71_part_0301
    gPool6p71_pool71_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0304 : BasePool := (.leaf ⟨((-2925, 5478, -5454), (6390,
    4995, 1590),
    (4350, -3654, -6003)), 0, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0305 : BasePool := (.leaf ⟨((5235, 270, 6390), (4050,
    -6531,
    -3042), (4950,
    5058, -4269)), 0, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0306 : BasePool := (.node gPool6p71_pool71_part_0304
    gPool6p71_pool71_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0307 : BasePool := (.node gPool6p71_pool71_part_0303
    gPool6p71_pool71_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0308 : BasePool := (.leaf ⟨((-4423, -6964, -500), (1964,
    -673,
    -8000), (6700, -4400, 2015)), 2, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0309 : BasePool := (.leaf ⟨((-5447, -6196, -500), (1196,
    -1697,
    8000), (-6100, 5200, 2015)), 3, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0310 : BasePool := (.node gPool6p71_pool71_part_0308
    gPool6p71_pool71_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0311 : BasePool := (.leaf ⟨((-1207, -2576, 7760), (8176,
    -457,
    1120), (80, 7840, 2615)), 3, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0312 : BasePool := (.leaf ⟨((-8135, -580, -1340), (-892,
    -4031, 7160),
    (-1156, 7192, 3905)), 3, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0313 : BasePool := (.node gPool6p71_pool71_part_0311
    gPool6p71_pool71_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0314 : BasePool := (.node gPool6p71_pool71_part_0310
    gPool6p71_pool71_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0315 : BasePool := (.node gPool6p71_pool71_part_0307
    gPool6p71_pool71_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0316 : BasePool := (.node gPool6p71_pool71_part_0300
    gPool6p71_pool71_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0317 : BasePool := (.node gPool6p71_pool71_part_0285
    gPool6p71_pool71_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0318 : BasePool := (.leaf ⟨((-7367,
    -3556, 1180), (2044, -1633, 7840), (-3140, 7280, 2335)), 3, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0319 : BasePool := (.leaf ⟨((-1271,
    -3928, -7160), (-1240, 7255, -3760), (8072, 496, -1705)), 3, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0320 : BasePool := (.node gPool6p71_pool71_part_0318
    gPool6p71_pool71_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0321 : BasePool := (.leaf ⟨((-1535, -6580, -4760), (6412,
    1991, -4820), (4984, -4588, 4735)), 3, 1, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0322 : BasePool := (.leaf ⟨((1721, 7972, 1340), (-3620,
    1985, -7160), (-7228, 904, 3905)), 3, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0323 : BasePool := (.node gPool6p71_pool71_part_0321
    gPool6p71_pool71_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0324 : BasePool := (.node gPool6p71_pool71_part_0320
    gPool6p71_pool71_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0325 : BasePool := (.leaf ⟨((1375, -400, 8140), (-8128,
    -671, 1340), (596, -8228, -505)), 3, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0326 : BasePool := (.leaf ⟨((-7745, -1540, 2440), (892,
    5369, 6220), (-2744, 6092, -4865)), 3, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0327 : BasePool := (.node gPool6p71_pool71_part_0325
    gPool6p71_pool71_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0328 : BasePool := (.leaf ⟨((-3935, 2720, -6740), (-7120,
    97, 4196), (1460, 7804, 2297)), 3, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0329 : BasePool := (.leaf ⟨((-7465, -2552, -2464),
    (-3080,
    7511, 1552), (1760, 2320, -7735)), 3, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0330 : BasePool := (.node gPool6p71_pool71_part_0328
    gPool6p71_pool71_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0331 : BasePool := (.node gPool6p71_pool71_part_0327
    gPool6p71_pool71_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0332 : BasePool := (.node gPool6p71_pool71_part_0324
    gPool6p71_pool71_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0333 : BasePool := (.leaf ⟨((2975, -2300, 7360), (-4508,
    -6919, -340), (6256, -3892, -3745)), 4, 1,
    16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0334 : BasePool := (.leaf ⟨((1081, -7708, 2780), (-6980,
    -2335, -3760), (4292, -1856, -6815)), 4, 4, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0335 : BasePool := (.node gPool6p71_pool71_part_0333
    gPool6p71_pool71_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0336 : BasePool := (.leaf ⟨((1985, -5480, 5860), (7400,
    3583, 844), (-3100, 5044, 5767)), 4, 5, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0337 : BasePool := (.leaf ⟨((4735, 4820, 4760), (-3500,
    6713, -3316), (-5800, -116, 5887)), 4, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0338 : BasePool := (.node gPool6p71_pool71_part_0336
    gPool6p71_pool71_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0339 : BasePool := (.node gPool6p71_pool71_part_0335
    gPool6p71_pool71_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0340 : BasePool := (.leaf ⟨((-7175, 3364, -2348), (-2140,
    -7105, -3640), (-3500, -2552, 7039)), 1,
    5, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0341 : BasePool := (.leaf ⟨((-65, 8120, -1540), (-280,
    1537,
    8116), (8260, 116, 263)), 4, 5, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0342 : BasePool := (.node gPool6p71_pool71_part_0340
    gPool6p71_pool71_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0343 : BasePool := (.leaf ⟨((2057, -6376, -4840), (-7976,
    -2057, -680), (-680, 4840, -6665)), 1, 4, 3,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0344 : BasePool := (.leaf ⟨((3213, 1134, 7530), (-1650,
    -7875, 1890), (7434, -2238, -2835)), 0, 1, 11,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0345 : BasePool := (.node gPool6p71_pool71_part_0343
    gPool6p71_pool71_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0346 : BasePool := (.node gPool6p71_pool71_part_0342
    gPool6p71_pool71_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0347 : BasePool := (.node gPool6p71_pool71_part_0339
    gPool6p71_pool71_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0348 : BasePool := (.node gPool6p71_pool71_part_0332
    gPool6p71_pool71_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0349 : BasePool := (.leaf ⟨((-2111, 6952, -3940), (-7160,
    -3455, -2260),
    (-3548, 2836, 6905)), 2, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0350 : BasePool := (.leaf ⟨((-5951, 2332, 5240), (-2020,
    6215, -5060),
    (-5368, -4924, -3905)), 2, 1, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0351 : BasePool := (.node gPool6p71_pool71_part_0349
    gPool6p71_pool71_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0352 : BasePool := (.leaf ⟨((-6665, 680, 4840), (2008,
    -7081,
    3760), (4456, 4208, 5545)), 3, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0353 : BasePool := (.leaf ⟨((-7127, -736, 4120), (4064,
    727,
    7160),
    (-1000, 8200, -265)), 3, 1, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0354 : BasePool := (.node gPool6p71_pool71_part_0352
    gPool6p71_pool71_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0355 : BasePool := (.node gPool6p71_pool71_part_0351
    gPool6p71_pool71_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0356 : BasePool := (.leaf ⟨((-4319, -2992, 6380), (-7040,
    1505, -4060), (308, -7556, -3335)), 4, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0357 : BasePool := (.leaf ⟨((-6265, 3500, 4100), (5260,
    2593,
    5824), (1180, 7024, -4193)), 1, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0358 : BasePool := (.node gPool6p71_pool71_part_0356
    gPool6p71_pool71_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0359 : BasePool := (.leaf ⟨((6535, -2828, -4196), (3020,
    7679, -472), (4060, -1160, 7105)), 1, 6, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0360 : BasePool := (.leaf ⟨((-7735, -800, -2800), (-2720,
    4823,
    6136), (1040, 6664, -4777)), 3, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0361 : BasePool := (.node gPool6p71_pool71_part_0359
    gPool6p71_pool71_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0362 : BasePool := (.node gPool6p71_pool71_part_0358
    gPool6p71_pool71_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0363 : BasePool := (.node gPool6p71_pool71_part_0355
    gPool6p71_pool71_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0364 : BasePool := (.leaf ⟨((1735, -4372,
    6796), (-3380, 5921, 4672), (-7340, -3760, -545)), 3, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0365 : BasePool := (.leaf ⟨((5825, -4124,
    -4168), (5860, 4295, 3940), (200, -5732, 5951)), 3, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0366 : BasePool := (.node gPool6p71_pool71_part_0364
    gPool6p71_pool71_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0367 : BasePool := (.leaf ⟨((3335, -7340,
    1820), (6380, 1663, -4984), (4060, 3416, 6337)), 3, 6, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0368 : BasePool := (.leaf ⟨((4735, 1736, 6548),
    (-5960, 4865, 3020), (-3220, -6452, 4039)), 4, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0369 : BasePool := (.node gPool6p71_pool71_part_0367
    gPool6p71_pool71_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0370 : BasePool := (.node gPool6p71_pool71_part_0366
    gPool6p71_pool71_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0371 : BasePool := (.leaf ⟨((-4865,
    5960, -3020), (4120, -265, -7160), (-5260, -5720, -2815)), 3, 0, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0372 : BasePool := (.leaf ⟨((-7105,
    3640, -2140), (-1160, 2345, 7840), (4060, 7040, -1505)), 3, 0, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0373 : BasePool := (.node gPool6p71_pool71_part_0371
    gPool6p71_pool71_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0374 : BasePool := (.leaf ⟨((3213, -1134, -7530), (1650,
    -7875, 1890), (-7434, -2238, -2835)), 0, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0375 : BasePool := (.leaf ⟨((-3405, -1890, -7290), (5886,
    4323, -3870), (4698, -6786, -435)), 0, 1, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0376 : BasePool := (.node gPool6p71_pool71_part_0374
    gPool6p71_pool71_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0377 : BasePool := (.node gPool6p71_pool71_part_0373
    gPool6p71_pool71_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0378 : BasePool := (.node gPool6p71_pool71_part_0370
    gPool6p71_pool71_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0379 : BasePool := (.node gPool6p71_pool71_part_0363
    gPool6p71_pool71_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0380 : BasePool := (.node gPool6p71_pool71_part_0348
    gPool6p71_pool71_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0381 : BasePool := (.node gPool6p71_pool71_part_0317
    gPool6p71_pool71_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0382 : BasePool := (.leaf ⟨((7101, -2682, -3270), (4182,
    3501, 6210),
    (-630, -6990, 4365)), 0, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0383 : BasePool := (.leaf ⟨((-963, 5634, -5970), (8130,
    1485, 90), (1134,
    -5862, -5715)), 0, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0384 : BasePool := (.node gPool6p71_pool71_part_0382
    gPool6p71_pool71_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0385 : BasePool := (.leaf ⟨((3555, 5646, -4878), (2610,
    -6003, -5046),
    (-6990, 630, -4365)), 0, 6, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0386 : BasePool := (.leaf ⟨((3335, 1460, 7420), (-580,
    8135,
    -1340), (-7540,
    20, 3385)), 2, 0, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0387 : BasePool := (.node gPool6p71_pool71_part_0385
    gPool6p71_pool71_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0388 : BasePool := (.node gPool6p71_pool71_part_0384
    gPool6p71_pool71_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0389 : BasePool := (.leaf ⟨((3455, -4460, 6040), (5740,
    5855, 1040),
    (-4840, 3760, 5545)), 4, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0390 : BasePool := (.leaf ⟨((4995, 1590, 6390), (-3654,
    -6003, 4350), (5478,
    -5454, -2925)), 0, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0391 : BasePool := (.node gPool6p71_pool71_part_0389
    gPool6p71_pool71_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0392 : BasePool := (.leaf ⟨((-3507, -6174, -4230),
    (-6930,
    915, 4410),
    (-2826, 5418, -5565)), 0, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0393 : BasePool := (.leaf ⟨((3913, -6416, -3440), (-16,
    -3913, 7280),
    (-7280, -3440, -1865)), 1, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0394 : BasePool := (.node gPool6p71_pool71_part_0392
    gPool6p71_pool71_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0395 : BasePool := (.node gPool6p71_pool71_part_0391
    gPool6p71_pool71_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0396 : BasePool := (.node gPool6p71_pool71_part_0388
    gPool6p71_pool71_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0397 : BasePool := (.leaf ⟨((2951, -4732, -6100),
    (7420, -65, 3640), (-2132, -6776, 4225)), 1, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0398 : BasePool := (.leaf ⟨((6335, 2180, -4840), (-5308,
    2681, -5740), (56, 7508, 3455)), 1, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0399 : BasePool := (.node gPool6p71_pool71_part_0397
    gPool6p71_pool71_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0400 : BasePool := (.leaf ⟨((-4319, 2992, -6380), (7040,
    1505, -4060), (-308, -7556, -3335)), 1, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0401 : BasePool := (.leaf ⟨((7393, -1124, 3520), (-2876,
    3193,
    7060), (-2320, -7540, 2465)), 1, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0402 : BasePool := (.node gPool6p71_pool71_part_0400
    gPool6p71_pool71_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0403 : BasePool := (.node gPool6p71_pool71_part_0399
    gPool6p71_pool71_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0404 : BasePool := (.leaf ⟨((-1985, 3100, -7400),
    (3620, -6457, -3676), (-7160, -4124, 193)), 1, 5, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0405 : BasePool := (.leaf ⟨((-1015, -5800, -5800),
    (6440, -4183, 3056), (-5080, -4144, 5033)), 1, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0406 : BasePool := (.node gPool6p71_pool71_part_0404
    gPool6p71_pool71_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0407 : BasePool := (.leaf ⟨((-7615, 2876,
    -1432), (-1340, 505, 8140), (2920, 7732, 1)), 1, 5, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0408 : BasePool := (.leaf ⟨((3745, 3892, 6256),
    (-340, -6919, 4508), (7360, -2300, -2975)), 1, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0409 : BasePool := (.node gPool6p71_pool71_part_0407
    gPool6p71_pool71_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0410 : BasePool := (.node gPool6p71_pool71_part_0406
    gPool6p71_pool71_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0411 : BasePool := (.node gPool6p71_pool71_part_0403
    gPool6p71_pool71_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0412 : BasePool := (.node gPool6p71_pool71_part_0396
    gPool6p71_pool71_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0413 : BasePool := (.leaf ⟨((2465, -2668, 7424), (7820,
    -199, -2668), (1040, 7820, 2465)), 1, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0414 : BasePool := (.leaf ⟨((7367, -2044, -3140), (3556,
    1633, 7280), (-1180, -7840, 2335)), 2, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0415 : BasePool := (.node gPool6p71_pool71_part_0413
    gPool6p71_pool71_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0416 : BasePool := (.leaf ⟨((-4183, 6056, 3760), (-344,
    4183, -7120), (-7120, -3760, -1865)), 2, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0417 : BasePool := (.leaf ⟨((4417, -3644, 5960), (-2044,
    -7417, -3020), (6680, 140, -4865)), 2, 1, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0418 : BasePool := (.node gPool6p71_pool71_part_0416
    gPool6p71_pool71_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0419 : BasePool := (.node gPool6p71_pool71_part_0415
    gPool6p71_pool71_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0420 : BasePool := (.leaf ⟨((2335, 3760, 6980), (-1856,
    -6815, 4292), (7708, -2780, -1081)), 2, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0421 : BasePool := (.leaf ⟨((-4865, -1460, -6520),
    (-5684,
    -3335, 4988), (-3512, 7420, 959)), 2, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0422 : BasePool := (.node gPool6p71_pool71_part_0420
    gPool6p71_pool71_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0423 : BasePool := (.leaf ⟨((-5951, -200, 5732), (-4168,
    5825, -4124), (-3940, -5860, -4295)), 2, 2, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0424 : BasePool := (.leaf ⟨((5063, 3500, -5516), (3220,
    4735, 5960), (5684, -5800, 1537)), 2, 2, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0425 : BasePool := (.node gPool6p71_pool71_part_0423
    gPool6p71_pool71_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0426 : BasePool := (.node gPool6p71_pool71_part_0422
    gPool6p71_pool71_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0427 : BasePool := (.node gPool6p71_pool71_part_0419
    gPool6p71_pool71_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0428 : BasePool := (.leaf ⟨((-4345, -2884, 6412), (1540,
    -7745, -2440), (6860, -88, 4609)),
    2, 6, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0429 : BasePool := (.leaf ⟨((-6559, -2912, 4100), (3280,
    -7585, -140), (3812, 1516, 7175)), 3, 1,
    5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0430 : BasePool := (.node gPool6p71_pool71_part_0428
    gPool6p71_pool71_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0431 : BasePool := (.leaf ⟨((-1751, -4768, 6520), (-6880,
    -2615, -3760), (4232, -6224, -3415)),
    3, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0432 : BasePool := (.leaf ⟨((1537, 5516, -5960), (5684,
    -5063, -3220), (-5800, -3500, -4735)), 3,
    1, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0433 : BasePool := (.node gPool6p71_pool71_part_0431
    gPool6p71_pool71_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0434 : BasePool := (.node gPool6p71_pool71_part_0430
    gPool6p71_pool71_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0435 : BasePool := (.leaf ⟨((-4511, 6752, 1540), (4400,
    1375, 6860), (5348, 4564,
    -4345)), 3, 1, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0436 : BasePool := (.leaf ⟨((5897, 1000, -5704), (-5720,
    -265, -5960), (-904, 8200,
    503)), 3, 2, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0437 : BasePool := (.node gPool6p71_pool71_part_0435
    gPool6p71_pool71_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0438 : BasePool := (.leaf ⟨((5575, 140, 6100), (-2156,
    7775,
    1792), (-5708, -2800,
    5281)), 3, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0439 : BasePool := (.leaf ⟨((-6713, 3500, 3316), (-4820,
    -4735, -4760), (-116, -5800,
    5887)), 3, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0440 : BasePool := (.node gPool6p71_pool71_part_0438
    gPool6p71_pool71_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0441 : BasePool := (.node gPool6p71_pool71_part_0437
    gPool6p71_pool71_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0442 : BasePool := (.node gPool6p71_pool71_part_0434
    gPool6p71_pool71_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0443 : BasePool := (.node gPool6p71_pool71_part_0427
    gPool6p71_pool71_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0444 : BasePool := (.node gPool6p71_pool71_part_0412
    gPool6p71_pool71_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0445 : BasePool := (.leaf ⟨((511, 4280, -7052),
    (-8248, 385, -364), (140, 7060, 4295)), 3, 2, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0446 : BasePool := (.leaf ⟨((-2695, -3740, 6860), (-5828,
    -3871, -4400), (5204, -6272, -1375)), 3, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0447 : BasePool := (.node gPool6p71_pool71_part_0445
    gPool6p71_pool71_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0448 : BasePool := (.leaf ⟨((-2111, -6952, 3940),
    (7160, -3455, -2260), (3548, 2836, 6905)), 3, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0449 : BasePool := (.leaf ⟨((-1505, -4060, -7040),
    (-4988, -5191, 4060), (-6416, 4988, -1505)), 3, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0450 : BasePool := (.node gPool6p71_pool71_part_0448
    gPool6p71_pool71_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0451 : BasePool := (.node gPool6p71_pool71_part_0447
    gPool6p71_pool71_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0452 : BasePool := (.leaf ⟨((-6017,
    2156, -5240), (4756, -2233, -6380), (-3080, -7660, 385)), 3, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0453 : BasePool := (.leaf ⟨((7585,
    -2080, -2540), (-2192, -7969, -20), (-2444, 692, -7865)), 3, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0454 : BasePool := (.node gPool6p71_pool71_part_0452
    gPool6p71_pool71_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0455 : BasePool := (.leaf ⟨((-4183, 4144, -5800), (3056,
    -5033, -5800), (-6440, -5080, 1015)), 3, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0456 : BasePool := (.leaf ⟨((-7105, 2140, -3640), (1508,
    -5369, -6100), (-3944, -5908, 4225)), 3, 4, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0457 : BasePool := (.node gPool6p71_pool71_part_0455
    gPool6p71_pool71_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0458 : BasePool := (.node gPool6p71_pool71_part_0454
    gPool6p71_pool71_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0459 : BasePool := (.node gPool6p71_pool71_part_0451
    gPool6p71_pool71_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0460 : BasePool := (.leaf ⟨((-3319, 7192, 2360), (-7400,
    -3625, 640), (1592, -1856, 7895)), 3, 4,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0461 : BasePool := (.leaf ⟨((1799, -2132, -7780), (-8020,
    385, -1960), (868, 7976, -1985)), 3, 4, 20,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0462 : BasePool := (.node gPool6p71_pool71_part_0460
    gPool6p71_pool71_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0463 : BasePool := (.leaf ⟨((-4025, 6500, -3140), (-6748,
    -2111, 4280), (2564, 4648, 6335)), 3, 4,
    20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0464 : BasePool := (.leaf ⟨((-1735, 7108, -3844), (-580,
    -4031, -7192), (-8060, -1240, 1345)), 3, 6, 5,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0465 : BasePool := (.node gPool6p71_pool71_part_0463
    gPool6p71_pool71_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0466 : BasePool := (.node gPool6p71_pool71_part_0462
    gPool6p71_pool71_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0467 : BasePool := (.leaf ⟨((55, 7424, -3632), (-640,
    3625,
    7400), (8240, 232, 599)), 3, 6,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0468 : BasePool := (.leaf ⟨((-5281, 4192, 4780), (6320,
    2785, 4540), (692, 6556, -4985)), 4, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0469 : BasePool := (.node gPool6p71_pool71_part_0467
    gPool6p71_pool71_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0470 : BasePool := (.leaf ⟨((-319, 8008, 2020), (-8120,
    65,
    -1540), (-1508, -2044, 7865)), 4, 1, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0471 : BasePool := (.leaf ⟨((-6337, -1820, 4984), (-4060,
    -3335, -6380), (3416, -7340, 1663)), 4, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0472 : BasePool := (.node gPool6p71_pool71_part_0470
    gPool6p71_pool71_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0473 : BasePool := (.node gPool6p71_pool71_part_0469
    gPool6p71_pool71_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0474 : BasePool := (.node gPool6p71_pool71_part_0466
    gPool6p71_pool71_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0475 : BasePool := (.node gPool6p71_pool71_part_0459
    gPool6p71_pool71_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0476 : BasePool := (.leaf ⟨((-1247, -5104, 6380), (-8096,
    -97, -1660), (1100, -6500,
    -4985)), 4, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0477 : BasePool := (.leaf ⟨((4609, -6412, -2440), (-6860,
    -4345, -1540), (-88, 2884,
    -7745)), 4, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0478 : BasePool := (.node gPool6p71_pool71_part_0476
    gPool6p71_pool71_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0479 : BasePool := (.leaf ⟨((3625, -5800, 4640), (4952,
    -1961, -6320), (5536,
    5552, 2615)), 4, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0480 : BasePool := (.leaf ⟨((2951, 4732, 6100), (-7420,
    -65,
    3640), (2132, -6776,
    4225)), 4, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0481 : BasePool := (.node gPool6p71_pool71_part_0479
    gPool6p71_pool71_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0482 : BasePool := (.node gPool6p71_pool71_part_0478
    gPool6p71_pool71_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0483 : BasePool := (.leaf ⟨((3745, -3892, -6256), (340,
    -6919, 4508),
    (-7360, -2300, -2975)), 4, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0484 : BasePool := (.leaf ⟨((4365, -4878, -5046), (-6990,
    -3555, -2610),
    (-630, 5646, -6003)), 0, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0485 : BasePool := (.node gPool6p71_pool71_part_0483
    gPool6p71_pool71_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0486 : BasePool := (.leaf ⟨((7105, 1960, -3740), (-2552,
    -3839,
    -6860), (-3364, 7052, -2695)), 1, 4, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0487 : BasePool := (.leaf ⟨((6815, -3620, 2960), (-580,
    4537,
    6884), (-4640, -5884, 3487)), 3, 6, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0488 : BasePool := (.node gPool6p71_pool71_part_0486
    gPool6p71_pool71_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0489 : BasePool := (.node gPool6p71_pool71_part_0485
    gPool6p71_pool71_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0490 : BasePool := (.node gPool6p71_pool71_part_0482
    gPool6p71_pool71_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0491 : BasePool := (.leaf ⟨((7777, 1564,
    2320), (-2564, 6727, 4060), (-1120, -4540, 6815)), 1, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0492 : BasePool := (.leaf ⟨((-2551, 5032, -6040),
    (680, -6185, -5440), (-7832, -2176, 1495)), 3, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0493 : BasePool := (.node gPool6p71_pool71_part_0491
    gPool6p71_pool71_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0494 : BasePool := (.leaf ⟨((65, -5180, 6440),
    (5572, -4729, -3860), (6104, 4372, 3455)), 3, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0495 : BasePool := (.leaf ⟨((7277, 3914, -190), (3686,
    -6973, -2470), (-1330, 2090, -7885)), 1, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0496 : BasePool := (.node gPool6p71_pool71_part_0494
    gPool6p71_pool71_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0497 : BasePool := (.node gPool6p71_pool71_part_0493
    gPool6p71_pool71_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0498 : BasePool := (.leaf ⟨((3455, 4460,
    -6040), (-5740, 5855, 1040), (4840, 3760, 5545)), 1, 0, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0499 : BasePool := (.leaf ⟨((3837, -6966,
    -2250), (-7290, -3405, -1890), (666, 2862, -7725)), 0, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0500 : BasePool := (.node gPool6p71_pool71_part_0498
    gPool6p71_pool71_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0501 : BasePool := (.leaf ⟨((7965,
    -1590, 1530), (-1530, -8109, -462), (1590, 162, -8109)), 0, 5, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0502 : BasePool := (.leaf ⟨((5887, 3916,
    -4280), (5684, -5113, 3140), (-1160, -5180, -6335)), 1, 1, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0503 : BasePool := (.node gPool6p71_pool71_part_0501
    gPool6p71_pool71_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0504 : BasePool := (.node gPool6p71_pool71_part_0500
    gPool6p71_pool71_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0505 : BasePool := (.node gPool6p71_pool71_part_0497
    gPool6p71_pool71_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0506 : BasePool := (.node gPool6p71_pool71_part_0490
    gPool6p71_pool71_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0507 : BasePool := (.node gPool6p71_pool71_part_0475
    gPool6p71_pool71_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0508 : BasePool := (.node gPool6p71_pool71_part_0444
    gPool6p71_pool71_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0509 : BasePool := (.node gPool6p71_pool71_part_0381
    gPool6p71_pool71_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p71_pool71_part_0510 : BasePool := (.node gPool6p71_pool71_part_0254
    gPool6p71_pool71_part_0509)

/-- Generated certificate root. -/
noncomputable def pool71 : BasePool := gPool6p71_pool71_part_0510

theorem pool71_ok : poolValid 19 29 dirs19 dirs29 pool71 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
