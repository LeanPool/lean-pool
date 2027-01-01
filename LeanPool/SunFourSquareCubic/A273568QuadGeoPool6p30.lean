/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p30 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool30` for the quad geo pool6p30 case. -/
noncomputable abbrev gPool6p30_pool30_part_0000 : BasePool := (.leaf ⟨((-4221, 4722, 5310), (-1278,
    5571, -5970), (-6990, -3870, -2115)), 0, 1, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0001 : BasePool := (.leaf ⟨((-1971, 8022, -270), (7722,
    1971, 2190), (2190, 270, -7965)), 0, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0002 : BasePool := (.node gPool6p30_pool30_part_0000
    gPool6p30_pool30_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0003 : BasePool := (.leaf ⟨((-2205, 6510, 4590), (-3906,
    3267, -6510), (-6942, -3906, 2205)), 0, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0004 : BasePool := (.leaf ⟨((-6051, 4950, 2682), (1530,
    5235,
    -6210), (-5418, -4050, -4749)), 0, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0005 : BasePool := (.node gPool6p30_pool30_part_0003
    gPool6p30_pool30_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0006 : BasePool := (.node gPool6p30_pool30_part_0002
    gPool6p30_pool30_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0007 : BasePool := (.leaf ⟨((45, 6990, 4410),
    (-7218, -2115, 3426), (4026, -3870, 6093)), 0, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0008 : BasePool := (.leaf ⟨((-3, -7830, 2646), (-8154,
    435, 1278), (-1350, -2610, -7725)), 0, 2, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0009 : BasePool := (.node gPool6p30_pool30_part_0007
    gPool6p30_pool30_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0010 : BasePool := (.leaf ⟨((3357, -6390, -4026),
    (-1974, -4995, 6282), (-7290, -1590, -3555)), 0, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0011 : BasePool := (.leaf ⟨((2205, 3210, -7290),
    (7578, 1485, 2946), (2454, -7470, -2547)), 0, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0012 : BasePool := (.node gPool6p30_pool30_part_0010
    gPool6p30_pool30_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0013 : BasePool := (.node gPool6p30_pool30_part_0009
    gPool6p30_pool30_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0014 : BasePool := (.node gPool6p30_pool30_part_0006
    gPool6p30_pool30_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0015 : BasePool := (.leaf ⟨((-6723, 4614, 1350), (-4410,
    -4995, -4890), (-1914, -4698, 6525)), 0, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0016 : BasePool := (.leaf ⟨((3, -8154, -1350), (-7830,
    -435,
    2610), (-2646, 1278, -7725)), 0, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0017 : BasePool := (.node gPool6p30_pool30_part_0015
    gPool6p30_pool30_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0018 : BasePool := (.leaf ⟨((2205, 3210, -7290), (234,
    -7587, -3270), (-7962, 666, -2115)), 0, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0019 : BasePool := (.leaf ⟨((-2115, 6990, 3870), (-5310,
    -4221, 4722), (5970, -1278, 5571)), 0, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0020 : BasePool := (.node gPool6p30_pool30_part_0018
    gPool6p30_pool30_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0021 : BasePool := (.node gPool6p30_pool30_part_0017
    gPool6p30_pool30_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0022 : BasePool := (.leaf ⟨((2115, 3270, -7290), (-7830,
    2349, -1218), (1590, 7218, 3699)), 0, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0023 : BasePool := (.leaf ⟨((-4995, -6282, 1974), (1590,
    -3555, -7290), (6390, -4026, 3357)), 0, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0024 : BasePool := (.node gPool6p30_pool30_part_0022
    gPool6p30_pool30_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0025 : BasePool := (.leaf ⟨((-2115, -6990, -3870), (5310,
    -4221, 4722), (-5970, -1278, 5571)), 0, 5, 6,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0026 : BasePool := (.leaf ⟨((2115, -3270, 7290), (7830,
    2349, -1218), (-1590, 7218, 3699)), 0, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0027 : BasePool := (.node gPool6p30_pool30_part_0025
    gPool6p30_pool30_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0028 : BasePool := (.node gPool6p30_pool30_part_0024
    gPool6p30_pool30_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0029 : BasePool := (.node gPool6p30_pool30_part_0021
    gPool6p30_pool30_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0030 : BasePool := (.node gPool6p30_pool30_part_0014
    gPool6p30_pool30_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0031 : BasePool := (.leaf ⟨((-2115, -7218, 3426), (6990,
    45,
    4410), (-3870, 4026,
    6093)), 0, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0032 : BasePool := (.leaf ⟨((5085, -5370, 3690), (-5670,
    -1341, 5862), (-3210, -6138,
    -4509)), 0, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0033 : BasePool := (.node gPool6p30_pool30_part_0031
    gPool6p30_pool30_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0034 : BasePool := (.leaf ⟨((-1485, 4050, -7050), (2190,
    7101, 3618), (7830,
    -1218, -2349)), 0, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0035 : BasePool := (.leaf ⟨((2205, -7962, 234), (7290,
    2115,
    3270), (-3210, -666,
    7587)), 0, 5, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0036 : BasePool := (.node gPool6p30_pool30_part_0034
    gPool6p30_pool30_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0037 : BasePool := (.node gPool6p30_pool30_part_0033
    gPool6p30_pool30_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0038 : BasePool := (.leaf ⟨((4365, -3690, -5970), (1110,
    -6579, 4878),
    (-6930, -3378, -2979)), 0, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0039 : BasePool := (.leaf ⟨((-1725, 4554, -6678), (4950,
    -4803, -4554),
    (-6390, -4950, -1725)), 0, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0040 : BasePool := (.node gPool6p30_pool30_part_0038
    gPool6p30_pool30_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0041 : BasePool := (.leaf ⟨((-2835, 7758, 294), (6510,
    2205,
    4590), (4230, 1806, -6867)), 0, 5, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0042 : BasePool := (.leaf ⟨((-2835, -7758, -294), (-6510,
    2205,
    4590), (-4230, 1806, -6867)), 0, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0043 : BasePool := (.node gPool6p30_pool30_part_0041
    gPool6p30_pool30_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0044 : BasePool := (.node gPool6p30_pool30_part_0040
    gPool6p30_pool30_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0045 : BasePool := (.node gPool6p30_pool30_part_0037
    gPool6p30_pool30_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0046 : BasePool := (.leaf ⟨((2205, 3906,
    -6942), (-6510, -3267, -3906), (-4590, 6510, 2205)), 0, 5, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0047 : BasePool := (.leaf ⟨((-1245, -7974,
    -1782), (-3690, 2157, -7074), (7290, -270, -3885)), 0, 5, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0048 : BasePool := (.node gPool6p30_pool30_part_0046
    gPool6p30_pool30_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0049 : BasePool := (.leaf ⟨((-3885,
    -4590, 5670), (-4590, 6531, 2142), (-5670, -2142, -5619)), 0, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0050 : BasePool := (.leaf ⟨((3555,
    6786, 3102), (6990, -1827, -4014), (-2610, 4350, -6525)), 0, 6, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0051 : BasePool := (.node gPool6p30_pool30_part_0049
    gPool6p30_pool30_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0052 : BasePool := (.node gPool6p30_pool30_part_0048
    gPool6p30_pool30_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0053 : BasePool := (.leaf ⟨((-991, -7888, 2260), (3520,
    -2465, -7060), (7412, 116, 3655)), 2, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0054 : BasePool := (.leaf ⟨((4423,
    -6236, 3140), (-764, -4127, -7120), (6940, 3520, -2785)), 2, 1, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0055 : BasePool := (.node gPool6p30_pool30_part_0053
    gPool6p30_pool30_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0056 : BasePool := (.leaf ⟨((-5953, 2696, -5060), (-5704,
    -2047, 5620), (580, 7540, 3335)), 2, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0057 : BasePool := (.leaf ⟨((377,
    -3364, 7540), (5564, -5473, -2720), (6100, 5200, 2015)), 2, 1, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0058 : BasePool := (.node gPool6p30_pool30_part_0056
    gPool6p30_pool30_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0059 : BasePool := (.node gPool6p30_pool30_part_0055
    gPool6p30_pool30_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0060 : BasePool := (.node gPool6p30_pool30_part_0052
    gPool6p30_pool30_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0061 : BasePool := (.node gPool6p30_pool30_part_0045
    gPool6p30_pool30_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0062 : BasePool := (.node gPool6p30_pool30_part_0030
    gPool6p30_pool30_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0063 : BasePool := (.leaf ⟨((-2759, 6388, 4460), (-7340,
    -545, -3760), (-2612, -5216,
    5855)), 2, 1, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0064 : BasePool := (.leaf ⟨((-1697, 7504, 3020), (-6496,
    -3103, 4060), (4820, -1540,
    6535)), 2, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0065 : BasePool := (.node gPool6p30_pool30_part_0063
    gPool6p30_pool30_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0066 : BasePool := (.leaf ⟨((-4897, -6496, -1460),
    (-1904,
    3103, -7420), (6380,
    -4060, -3335)), 2, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0067 : BasePool := (.leaf ⟨((1823, 7664, 2500), (5536,
    673,
    -6100), (-5860, 3020,
    -4985)), 2, 1, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0068 : BasePool := (.node gPool6p30_pool30_part_0066
    gPool6p30_pool30_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0069 : BasePool := (.node gPool6p30_pool30_part_0065
    gPool6p30_pool30_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0070 : BasePool := (.leaf ⟨((4577, -6880, -164), (-3760,
    -2335, -6980),
    (5764, 3940, -4423)), 2, 2, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0071 : BasePool := (.leaf ⟨((3455, 6440, -3860), (-6104,
    -65, -5572), (-4372,
    5180, 4729)), 2, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0072 : BasePool := (.node gPool6p30_pool30_part_0070
    gPool6p30_pool30_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0073 : BasePool := (.leaf ⟨((2615, -7840, -80), (-7136,
    -2345, -3448), (3248,
    1160, -7511)), 2, 2, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0074 : BasePool := (.leaf ⟨((4417, -6680, -2044), (5960,
    4865, -3020), (3644, 140,
    7417)), 2, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0075 : BasePool := (.node gPool6p30_pool30_part_0073
    gPool6p30_pool30_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0076 : BasePool := (.node gPool6p30_pool30_part_0072
    gPool6p30_pool30_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0077 : BasePool := (.node gPool6p30_pool30_part_0069
    gPool6p30_pool30_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0078 : BasePool := (.leaf ⟨((2465, 4640, -6380), (-3536,
    6625,
    3452), (7052, 1700, 3961)), 2, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0079 : BasePool := (.leaf ⟨((-4105, 7160, -440), (-1336,
    -265, 8152),
    (7048, 4120, 1289)), 2, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0080 : BasePool := (.node gPool6p30_pool30_part_0078
    gPool6p30_pool30_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0081 : BasePool := (.leaf ⟨((185, 8060, -1820), (4004,
    1505,
    7072),
    (7228, -1040, -3871)), 2, 2, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0082 : BasePool := (.leaf ⟨((-193, 7400, 3676), (-7160,
    -1985, 3620), (4124,
    -3100, 6457)), 2, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0083 : BasePool := (.node gPool6p30_pool30_part_0081
    gPool6p30_pool30_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0084 : BasePool := (.node gPool6p30_pool30_part_0080
    gPool6p30_pool30_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0085 : BasePool := (.leaf ⟨((-7127, 3520, 2264), (-640,
    -5335,
    6280), (4136, 5240, 4873)), 2, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0086 : BasePool := (.leaf ⟨((1601, 6020, -5432), (7868,
    185,
    2524),
    (1960, -5660, -5695)), 2, 2, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0087 : BasePool := (.node gPool6p30_pool30_part_0085
    gPool6p30_pool30_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0088 : BasePool := (.leaf ⟨((-2335, 3140, -7280), (-7196,
    -4025,
    572), (-3328, 6500, 3871)), 2, 2, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0089 : BasePool := (.leaf ⟨((479, 8240, -428), (8128,
    -545,
    -1396),
    (-1420, -340, -8135)), 2, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0090 : BasePool := (.node gPool6p30_pool30_part_0088
    gPool6p30_pool30_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0091 : BasePool := (.node gPool6p30_pool30_part_0087
    gPool6p30_pool30_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0092 : BasePool := (.node gPool6p30_pool30_part_0084
    gPool6p30_pool30_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0093 : BasePool := (.node gPool6p30_pool30_part_0077
    gPool6p30_pool30_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0094 : BasePool := (.leaf ⟨((-2233, 6380,
    4756), (-7660, -385, -3080), (-2156, -5240, 6017)), 2, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0095 : BasePool := (.leaf ⟨((-1025, 8140,
    -1000), (6476, 185, -5132), (-5032, -1420, -6401)), 2, 2, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0096 : BasePool := (.node gPool6p30_pool30_part_0094
    gPool6p30_pool30_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0097 : BasePool := (.leaf ⟨((-4295,
    -140, -7060), (2324, 7775, -1568), (6668, -2800, -4001)), 2, 2, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0098 : BasePool := (.leaf ⟨((-4729,
    -6700, -1028), (6572, -4225, -2696), (1660, -2360, 7745)), 2, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0099 : BasePool := (.node gPool6p30_pool30_part_0097
    gPool6p30_pool30_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0100 : BasePool := (.node gPool6p30_pool30_part_0096
    gPool6p30_pool30_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0101 : BasePool := (.leaf ⟨((-2687, -7400, 2516), (7400,
    -3265, -1700), (2516, 1700, 7687)), 2, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0102 : BasePool := (.leaf ⟨((-7415, 3640, -280), (2744,
    5975, 5008), (2408, 4400, -6569)), 2, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0103 : BasePool := (.node gPool6p30_pool30_part_0101
    gPool6p30_pool30_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0104 : BasePool := (.leaf ⟨((3361, -3380, 6752), (6548,
    4985, -764), (-3760, 5660, 4705)), 2, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0105 : BasePool := (.leaf ⟨((4343,
    -5800, 3976), (4760, -1015, -6680), (5176, 5800, 2807)), 2, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0106 : BasePool := (.node gPool6p30_pool30_part_0104
    gPool6p30_pool30_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0107 : BasePool := (.node gPool6p30_pool30_part_0103
    gPool6p30_pool30_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0108 : BasePool := (.node gPool6p30_pool30_part_0100
    gPool6p30_pool30_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0109 : BasePool := (.leaf ⟨((-2849, 7660, 1232), (7732,
    2695, 1124), (640, 1540, -8095)), 2, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0110 : BasePool := (.leaf ⟨((7199, -4060, -32), (3332,
    5945,
    -4676), (2320, 4060, 6815)), 2, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0111 : BasePool := (.node gPool6p30_pool30_part_0109
    gPool6p30_pool30_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0112 : BasePool := (.leaf ⟨((2975, -7360, -2300), (2576,
    -1375, 7732), (-7268, -3500, 1799)), 2, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0113 : BasePool := (.leaf ⟨((-3233, -5456, 5300), (4544,
    3233, 6100), (-6100, 5300, 1735)), 2, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0114 : BasePool := (.node gPool6p30_pool30_part_0112
    gPool6p30_pool30_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0115 : BasePool := (.node gPool6p30_pool30_part_0111
    gPool6p30_pool30_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0116 : BasePool := (.leaf ⟨((-1975, 8000, 640), (-5312,
    -809, -6280), (-6016, -1912, 5335)), 2, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0117 : BasePool := (.leaf ⟨((-3031, -7192, -2720), (6680,
    -1015, -4760), (3808, -3944, 6185)), 2, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0118 : BasePool := (.node gPool6p30_pool30_part_0116
    gPool6p30_pool30_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0119 : BasePool := (.leaf ⟨((1721, -7228, -3620), (1340,
    3905, -7160), (7972, 904, 1985)), 2, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0120 : BasePool := (.leaf ⟨((-1537, 116, -8120), (-8116,
    263, 1540), (280, 8260, 65)), 2, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0121 : BasePool := (.node gPool6p30_pool30_part_0119
    gPool6p30_pool30_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0122 : BasePool := (.node gPool6p30_pool30_part_0118
    gPool6p30_pool30_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0123 : BasePool := (.node gPool6p30_pool30_part_0115
    gPool6p30_pool30_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0124 : BasePool := (.node gPool6p30_pool30_part_0108
    gPool6p30_pool30_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0125 : BasePool := (.node gPool6p30_pool30_part_0093
    gPool6p30_pool30_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0126 : BasePool := (.node gPool6p30_pool30_part_0062
    gPool6p30_pool30_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0127 : BasePool := (.leaf ⟨((-6815, 2320, -4060), (32,
    7199,
    4060), (4676,
    3332, -5945)), 2, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0128 : BasePool := (.leaf ⟨((1495, 6040, -5440), (7832,
    -2551, -680), (-2176, -5032,
    -6185)), 2, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0129 : BasePool := (.node gPool6p30_pool30_part_0127
    gPool6p30_pool30_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0130 : BasePool := (.leaf ⟨((-3839, -5048, 5300), (-5480,
    -1985, -5860), (4852,
    -6236, -2425)), 2, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0131 : BasePool := (.leaf ⟨((2807, -5176, 5800), (-3976,
    4343, 5800), (-6680,
    -4760, -1015)), 2, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0132 : BasePool := (.node gPool6p30_pool30_part_0130
    gPool6p30_pool30_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0133 : BasePool := (.node gPool6p30_pool30_part_0129
    gPool6p30_pool30_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0134 : BasePool := (.leaf ⟨((575, -8200, -860), (1208,
    -769,
    8140),
    (-8156, -692, 1145)), 2, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0135 : BasePool := (.leaf ⟨((-1799, -7868, -1780),
    (-4540,
    2495, -6440),
    (6668, -424, -4865)), 2, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0136 : BasePool := (.node gPool6p30_pool30_part_0134
    gPool6p30_pool30_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0137 : BasePool := (.leaf ⟨((-2425, -7900, -140), (-1508,
    319, 8120),
    (-7756, 2408, -1535)), 2, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0138 : BasePool := (.leaf ⟨((-6847, 3896, 2500), (-904,
    -5503, 6100), (4540,
    4780, 4985)), 2, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0139 : BasePool := (.node gPool6p30_pool30_part_0137
    gPool6p30_pool30_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0140 : BasePool := (.node gPool6p30_pool30_part_0136
    gPool6p30_pool30_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0141 : BasePool := (.node gPool6p30_pool30_part_0133
    gPool6p30_pool30_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0142 : BasePool := (.leaf ⟨((2465, -2320, 7540), (5792,
    -4831, -3380), (5356, 6292, 185)), 2, 4, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0143 : BasePool := (.leaf ⟨((-3335, -1820, 7340), (4988,
    -6559,
    640), (5684, 4688, 3745)), 2, 4, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0144 : BasePool := (.node gPool6p30_pool30_part_0142
    gPool6p30_pool30_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0145 : BasePool := (.leaf ⟨((3905, 5060, -5240), (6532,
    199,
    5060), (3224, -6532, -3905)), 2, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0146 : BasePool := (.leaf ⟨((-6215, 1420, -5260), (-3788,
    4609,
    5720), (3916, 6712, -2815)), 2, 4, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0147 : BasePool := (.node gPool6p30_pool30_part_0145
    gPool6p30_pool30_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0148 : BasePool := (.node gPool6p30_pool30_part_0144
    gPool6p30_pool30_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0149 : BasePool := (.leaf ⟨((6689, -4852, 160),
    (-4780, -6535, 1660), (-848, -1436, -8095)), 2, 4, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0150 : BasePool := (.leaf ⟨((7337, -3016, 2320),
    (584, -4087, -7160), (3760, 6520, -3415)), 2, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0151 : BasePool := (.node gPool6p30_pool30_part_0149
    gPool6p30_pool30_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0152 : BasePool := (.leaf ⟨((7337, 584, 3760),
    (-3016, -4087, 6520), (2320, -7160, -3415)), 2, 4, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0153 : BasePool := (.leaf ⟨((65, -7420, 3640),
    (-5180, -2873, -5764), (6440, -2236, -4673)), 2, 5, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0154 : BasePool := (.node gPool6p30_pool30_part_0152
    gPool6p30_pool30_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0155 : BasePool := (.node gPool6p30_pool30_part_0151
    gPool6p30_pool30_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0156 : BasePool := (.node gPool6p30_pool30_part_0148
    gPool6p30_pool30_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0157 : BasePool := (.node gPool6p30_pool30_part_0141
    gPool6p30_pool30_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0158 : BasePool := (.leaf ⟨((1985, -3556, 7192), (-4060,
    5945, 4060), (-6920, -4508, -319)), 2, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0159 : BasePool := (.leaf ⟨((575, 1208, -8156), (-8200,
    -769, -692), (-860, 8140, 1145)), 2, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0160 : BasePool := (.node gPool6p30_pool30_part_0158
    gPool6p30_pool30_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0161 : BasePool := (.leaf ⟨((-5335, -6016, 1912), (640,
    1975, 8000), (-6280, 5312, -809)), 2, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0162 : BasePool := (.leaf ⟨((55,
    6976, -4432), (7360, 1975, 3200), (3760, -3968, -6199)), 2, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0163 : BasePool := (.node gPool6p30_pool30_part_0161
    gPool6p30_pool30_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0164 : BasePool := (.node gPool6p30_pool30_part_0160
    gPool6p30_pool30_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0165 : BasePool := (.leaf ⟨((2495, 7496, 2428), (6040,
    -3455, 4460), (5060, 428, -6521)), 2, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0166 : BasePool := (.leaf ⟨((265,
    8200, -1000), (5960, 503, 5704), (5720, -904, -5897)), 2, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0167 : BasePool := (.node gPool6p30_pool30_part_0165
    gPool6p30_pool30_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0168 : BasePool := (.leaf ⟨((-1985,
    -7976, -868), (1960, 385, -8020), (7780, -2132, 1799)), 2, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0169 : BasePool := (.leaf ⟨((4985, -4540,
    4780), (-2500, -6847, -3896), (6100, 904, -5503)), 2, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0170 : BasePool := (.node gPool6p30_pool30_part_0168
    gPool6p30_pool30_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0171 : BasePool := (.node gPool6p30_pool30_part_0167
    gPool6p30_pool30_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0172 : BasePool := (.node gPool6p30_pool30_part_0164
    gPool6p30_pool30_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0173 : BasePool := (.leaf ⟨((-265, 7592, 3256), (-5720,
    -2519, 5408), (5960, -2080, 5335)), 2, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0174 : BasePool := (.leaf ⟨((3265, 5800, -4900), (-3080,
    5887, 4916), (6940, -116, 4487)), 2, 5, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0175 : BasePool := (.node gPool6p30_pool30_part_0173
    gPool6p30_pool30_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0176 : BasePool := (.leaf ⟨((-385, 812, -8216), (-6380,
    5191, 812), (5240, 6380, 385)), 2, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0177 : BasePool := (.leaf ⟨((2465,
    -3520, 7060), (2320, 7393, 2876), (-7540, 1124, 3193)), 2, 6, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0178 : BasePool := (.node gPool6p30_pool30_part_0176
    gPool6p30_pool30_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0179 : BasePool := (.node gPool6p30_pool30_part_0175
    gPool6p30_pool30_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0180 : BasePool := (.leaf ⟨((575, 4232, -7076), (-5800,
    5249, 2668), (5860, 4780, 3335)), 2, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0181 : BasePool := (.leaf ⟨((2815,
    7540, 1880), (-5260, 377, 6364), (5720, -3364, 4927)), 2, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0182 : BasePool := (.node gPool6p30_pool30_part_0180
    gPool6p30_pool30_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0183 : BasePool := (.leaf ⟨((3625,
    232, 7424), (7400, 599, -3632), (-640, 8240, 55)), 2, 6, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0184 : BasePool := (.leaf ⟨((-1015, -8200,
    -200), (-8120, 1033, -1144), (1160, 56, -8183)), 2, 6, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0185 : BasePool := (.node gPool6p30_pool30_part_0183
    gPool6p30_pool30_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0186 : BasePool := (.node gPool6p30_pool30_part_0182
    gPool6p30_pool30_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0187 : BasePool := (.node gPool6p30_pool30_part_0179
    gPool6p30_pool30_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0188 : BasePool := (.node gPool6p30_pool30_part_0172
    gPool6p30_pool30_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0189 : BasePool := (.node gPool6p30_pool30_part_0157
    gPool6p30_pool30_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0190 : BasePool := (.leaf ⟨((-1015, -7816, 2488), (-1160,
    -2345, -7840), (8120, -1312, -809)), 2,
    6, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0191 : BasePool := (.leaf ⟨((2015, 7820, -1760), (-6700,
    647, -4796), (-4400, 2596, 6497)), 2, 6, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0192 : BasePool := (.node gPool6p30_pool30_part_0190
    gPool6p30_pool30_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0193 : BasePool := (.leaf ⟨((-2785, 6320, 4540), (5120,
    -2143, 6124), (5860, 4876, -3193)), 2, 6,
    15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0194 : BasePool := (.leaf ⟨((4865, -2440, 6220), (-5080,
    3647, 5404), (-4340, -7004, 647)), 2, 6, 15,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0195 : BasePool := (.node gPool6p30_pool30_part_0193
    gPool6p30_pool30_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0196 : BasePool := (.node gPool6p30_pool30_part_0192
    gPool6p30_pool30_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0197 : BasePool := (.leaf ⟨((1415, 6644, 4708), (8140,
    -1025, -1000), (-220, 4808, -6719)),
    2, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0198 : BasePool := (.leaf ⟨((65, 6776, 4732), (3640,
    4225,
    -6100), (-7420, 2132, -2951)), 2, 6, 19,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0199 : BasePool := (.node gPool6p30_pool30_part_0197
    gPool6p30_pool30_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0200 : BasePool := (.leaf ⟨((-2615, -7760, -1120), (80,
    -1207, 8176), (-7840, 2576, 457)), 2, 6, 20,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0201 : BasePool := (.leaf ⟨((3625, -6488, -3616), (-5800,
    41, -5888), (4640, 5120, -4535)), 2, 6, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0202 : BasePool := (.node gPool6p30_pool30_part_0200
    gPool6p30_pool30_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0203 : BasePool := (.node gPool6p30_pool30_part_0199
    gPool6p30_pool30_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0204 : BasePool := (.node gPool6p30_pool30_part_0196
    gPool6p30_pool30_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0205 : BasePool := (.leaf ⟨((-3335, -7556, 308), (4060,
    -1505, 7040), (-6380, 2992, 4319)),
    2, 6, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0206 : BasePool := (.leaf ⟨((2593, -2176, 7540), (6224,
    5407, -580), (-4780, 5860, 3335)), 3, 1,
    2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0207 : BasePool := (.node gPool6p30_pool30_part_0205
    gPool6p30_pool30_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0208 : BasePool := (.leaf ⟨((-545, 7340, 3760), (-6388,
    -2759, 4460), (5216, -2612, 5855)), 3, 1,
    2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0209 : BasePool := (.leaf ⟨((-6401, 5132, 1000), (1420,
    185,
    8140), (5032, 6476, -1025)), 3, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0210 : BasePool := (.node gPool6p30_pool30_part_0208
    gPool6p30_pool30_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0211 : BasePool := (.node gPool6p30_pool30_part_0207
    gPool6p30_pool30_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0212 : BasePool := (.leaf ⟨((-6185, 2720, -4760), (-3808,
    3031, 6680), (3944, 7192, -1015)), 3, 1,
    3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0213 : BasePool := (.leaf ⟨((7105, -4060, -1160), (1628,
    4729, -6580), (3896, 5428, 4865)), 3, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0214 : BasePool := (.node gPool6p30_pool30_part_0212
    gPool6p30_pool30_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0215 : BasePool := (.leaf ⟨((-1663, -3284, 7400), (8084,
    -263, 1700), (-440, 7580, 3265)), 3, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0216 : BasePool := (.leaf ⟨((-1799, 7868, 1780), (4540,
    2495, -6440), (-6668, -424, -4865)), 3, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0217 : BasePool := (.node gPool6p30_pool30_part_0215
    gPool6p30_pool30_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0218 : BasePool := (.node gPool6p30_pool30_part_0214
    gPool6p30_pool30_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0219 : BasePool := (.node gPool6p30_pool30_part_0211
    gPool6p30_pool30_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0220 : BasePool := (.node gPool6p30_pool30_part_0204
    gPool6p30_pool30_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0221 : BasePool := (.leaf ⟨((5047, -6304, -1760), (6496,
    4553, 2320), (-800, -2800,
    7735)), 3, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0222 : BasePool := (.leaf ⟨((7175, -3500, -2140), (-2348,
    -7039, 3640), (-3364, -2552,
    -7105)), 3, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0223 : BasePool := (.node gPool6p30_pool30_part_0221
    gPool6p30_pool30_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0224 : BasePool := (.leaf ⟨((2695, 6860, -3740), (7052,
    -3839, -1960), (-3364,
    -2552, -7105)), 3, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0225 : BasePool := (.leaf ⟨((1537, -7384, -3380), (-3016,
    -3713, 6740), (-7540,
    -20, -3385)), 3, 1, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0226 : BasePool := (.node gPool6p30_pool30_part_0224
    gPool6p30_pool30_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0227 : BasePool := (.node gPool6p30_pool30_part_0223
    gPool6p30_pool30_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0228 : BasePool := (.leaf ⟨((-7511, 2552, 2320), (-3080,
    -7465,
    -1760), (1552, -2464, 7735)), 3, 1, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0229 : BasePool := (.leaf ⟨((319, 6692, 4840), (-4060,
    4345,
    -5740),
    (-7192, -2156, 3455)), 3, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0230 : BasePool := (.node gPool6p30_pool30_part_0228
    gPool6p30_pool30_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0231 : BasePool := (.leaf ⟨((-833, -3544, 7420), (-6856,
    4417,
    1340), (-4540, -6020, -3385)), 3, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0232 : BasePool := (.leaf ⟨((3041, 5488, -5380), (7360,
    -3745,
    340), (-2212, -4916, -6265)), 3, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0233 : BasePool := (.node gPool6p30_pool30_part_0231
    gPool6p30_pool30_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0234 : BasePool := (.node gPool6p30_pool30_part_0230
    gPool6p30_pool30_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0235 : BasePool := (.node gPool6p30_pool30_part_0227
    gPool6p30_pool30_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0236 : BasePool := (.leaf ⟨((2209, -7888,
    -1100), (6880, 2465, -3860), (4012, 116, 7225)), 3, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0237 : BasePool := (.leaf ⟨((-4823, -6664, -800),
    (-6136, 4777, -2800), (2720, -1040, -7735)), 3, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0238 : BasePool := (.node gPool6p30_pool30_part_0236
    gPool6p30_pool30_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0239 : BasePool := (.leaf ⟨((-3335, 1820,
    -7340), (-4988, -6559, 640), (-5684, 4688, 3745)), 3, 1, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0240 : BasePool := (.leaf ⟨((-1865, -7120,
    3760), (7888, -841, 2320), (-1616, 4112, 6985)), 3, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0241 : BasePool := (.node gPool6p30_pool30_part_0239
    gPool6p30_pool30_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0242 : BasePool := (.node gPool6p30_pool30_part_0238
    gPool6p30_pool30_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0243 : BasePool := (.leaf ⟨((3385, 3380, -6740), (2092,
    -7519, -2720), (-7244, -592, -3935)), 3, 1, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0244 : BasePool := (.leaf ⟨((6049, -2668, 4960), (-5620,
    -3335, 5060), (368, -7076, -4255)), 3, 1, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0245 : BasePool := (.node gPool6p30_pool30_part_0243
    gPool6p30_pool30_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0246 : BasePool := (.leaf ⟨((3905, -5060, 5240), (-6532,
    199, 5060), (-3224, -6532, -3905)), 3, 1, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0247 : BasePool := (.leaf ⟨((377, 7540, -3364), (-5260,
    2815, 5720), (6364, 1880, 4927)), 3, 2, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0248 : BasePool := (.node gPool6p30_pool30_part_0246
    gPool6p30_pool30_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0249 : BasePool := (.node gPool6p30_pool30_part_0245
    gPool6p30_pool30_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0250 : BasePool := (.node gPool6p30_pool30_part_0242
    gPool6p30_pool30_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0251 : BasePool := (.node gPool6p30_pool30_part_0235
    gPool6p30_pool30_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0252 : BasePool := (.node gPool6p30_pool30_part_0220
    gPool6p30_pool30_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0253 : BasePool := (.node gPool6p30_pool30_part_0189
    gPool6p30_pool30_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0254 : BasePool := (.node gPool6p30_pool30_part_0126
    gPool6p30_pool30_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0255 : BasePool := (.leaf ⟨((-4255, 4960, 5060), (6896,
    4255,
    1628), (-1628, 5060, -6329)), 3, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0256 : BasePool := (.leaf ⟨((-991, 2260, -7888), (-7412,
    -3655,
    -116), (-3520, 7060, 2465)), 3, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0257 : BasePool := (.node gPool6p30_pool30_part_0255
    gPool6p30_pool30_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0258 : BasePool := (.leaf ⟨((4927, 5660, -3464), (-6500,
    4985,
    -1100), (1336, 3380, 7423)), 3, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0259 : BasePool := (.leaf ⟨((223, 4640, -6836), (-7760,
    2465, 1420),
    (2836, 6380, 4423)), 3, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0260 : BasePool := (.node gPool6p30_pool30_part_0258
    gPool6p30_pool30_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0261 : BasePool := (.node gPool6p30_pool30_part_0257
    gPool6p30_pool30_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0262 : BasePool := (.leaf ⟨((-2615, -3760, 6880), (6224,
    3415,
    4232), (-4768, 6520, 1751)), 3, 2, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0263 : BasePool := (.leaf ⟨((-2057, 680, -7976), (4840,
    6665, -680),
    (6376, -4840, -2057)), 3, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0264 : BasePool := (.node gPool6p30_pool30_part_0262
    gPool6p30_pool30_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0265 : BasePool := (.leaf ⟨((2951, 6100, -4732), (-2132,
    -4225,
    -6776), (-7420, 3640, 65)), 3, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0266 : BasePool := (.leaf ⟨((-7169, 3020, -2792), (4108,
    4985, -5156),
    (-200, -5860, -5825)), 3, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0267 : BasePool := (.node gPool6p30_pool30_part_0265
    gPool6p30_pool30_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0268 : BasePool := (.node gPool6p30_pool30_part_0264
    gPool6p30_pool30_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0269 : BasePool := (.node gPool6p30_pool30_part_0261
    gPool6p30_pool30_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0270 : BasePool := (.leaf ⟨((-2849, -7660, -1232),
    (-7732, 2695, 1124), (-640, 1540, -8095)), 3, 2, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0271 : BasePool := (.leaf ⟨((4553, 6880, -496), (-4640,
    2615, -6320), (-5104, 3760, 5303)), 3, 2, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0272 : BasePool := (.node gPool6p30_pool30_part_0270
    gPool6p30_pool30_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0273 : BasePool := (.leaf ⟨((-2825, 2360, -7400),
    (-3464, 6665, 3448), (6952, 4280, -1289)), 3, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0274 : BasePool := (.leaf ⟨((-3487, -2960, 6884),
    (4640, -6815, -580), (5884, 3620, 4537)), 3, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0275 : BasePool := (.node gPool6p30_pool30_part_0273
    gPool6p30_pool30_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0276 : BasePool := (.node gPool6p30_pool30_part_0272
    gPool6p30_pool30_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0277 : BasePool := (.leaf ⟨((-4777,
    2800, -6136), (-1040, -7735, -2720), (-6664, -800, 4823)), 3, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0278 : BasePool := (.leaf ⟨((-6665,
    2360, -4280), (3464, -2825, -6952), (-3448, -7400, 1289)), 3, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0279 : BasePool := (.node gPool6p30_pool30_part_0277
    gPool6p30_pool30_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0280 : BasePool := (.leaf ⟨((-287, 5660, 6016), (8260,
    185,
    220), (16, 6020, -5663)), 3, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0281 : BasePool := (.leaf ⟨((4865,
    5260, -4120), (-2956, 6265, 4508), (5992, -1180, 5569)), 3, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0282 : BasePool := (.node gPool6p30_pool30_part_0280
    gPool6p30_pool30_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0283 : BasePool := (.node gPool6p30_pool30_part_0279
    gPool6p30_pool30_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0284 : BasePool := (.node gPool6p30_pool30_part_0276
    gPool6p30_pool30_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0285 : BasePool := (.node gPool6p30_pool30_part_0269
    gPool6p30_pool30_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0286 : BasePool := (.leaf ⟨((-71, -7900, 2428), (7972,
    575,
    2104), (-2180, 2360, 7615)), 3, 3, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0287 : BasePool := (.leaf ⟨((5897, -3080, 4904), (-3640,
    -7415, -280), (4504, -1960, -6647)), 3, 3, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0288 : BasePool := (.node gPool6p30_pool30_part_0286
    gPool6p30_pool30_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0289 : BasePool := (.leaf ⟨((7393, -3520, -1124), (2320,
    2465, 7540), (-2876, -7060, 3193)), 3, 3,
    13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0290 : BasePool := (.leaf ⟨((3905, -5240, 5060), (3224,
    -3905, -6532), (6532, 5060, 199)), 3, 3, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0291 : BasePool := (.node gPool6p30_pool30_part_0289
    gPool6p30_pool30_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0292 : BasePool := (.node gPool6p30_pool30_part_0288
    gPool6p30_pool30_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0293 : BasePool := (.leaf ⟨((4183, -7120, -344), (-3760,
    -1865, -7120), (6056, 3760,
    -4183)), 3, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0294 : BasePool := (.leaf ⟨((343, -8200, 976), (1160,
    1015,
    8120), (-8176, -200, 1193)),
    3, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0295 : BasePool := (.node gPool6p30_pool30_part_0293
    gPool6p30_pool30_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0296 : BasePool := (.leaf ⟨((-4831, 2320, -6292), (-5792,
    2465, 5356), (3380, 7540, 185)),
    3, 3, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0297 : BasePool := (.leaf ⟨((-1025, -8140, 1000), (-6476,
    185, -5132), (5032, -1420, -6401)), 3, 3,
    19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0298 : BasePool := (.node gPool6p30_pool30_part_0296
    gPool6p30_pool30_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0299 : BasePool := (.node gPool6p30_pool30_part_0295
    gPool6p30_pool30_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0300 : BasePool := (.node gPool6p30_pool30_part_0292
    gPool6p30_pool30_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0301 : BasePool := (.leaf ⟨((-2233, -6380, -4756), (7660,
    -385, -3080), (2156,
    -5240, 6017)), 3, 3, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0302 : BasePool := (.leaf ⟨((-3335, -7420, -1460), (4988,
    -959, -6520), (5684,
    -3512, 4865)), 3, 4, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0303 : BasePool := (.node gPool6p30_pool30_part_0301
    gPool6p30_pool30_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0304 : BasePool := (.leaf ⟨((-3871, 7228, 1040), (-1820,
    185, -8060),
    (-7072, -4004, 1505)), 3, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0305 : BasePool := (.leaf ⟨((377, 6364, -5260), (3364,
    -4927, -5720),
    (-7540, -1880, -2815)), 3, 4, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0306 : BasePool := (.node gPool6p30_pool30_part_0304
    gPool6p30_pool30_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0307 : BasePool := (.node gPool6p30_pool30_part_0303
    gPool6p30_pool30_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0308 : BasePool := (.leaf ⟨((-5063, 5684, 3220), (5516,
    1537, 5960), (3500, 5800, -4735)), 3, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0309 : BasePool := (.leaf ⟨((377, 3364, -7540), (-5564,
    -5473,
    -2720), (-6100, 5200, 2015)), 3, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0310 : BasePool := (.node gPool6p30_pool30_part_0308
    gPool6p30_pool30_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0311 : BasePool := (.leaf ⟨((2687, -2516, 7400), (-2516,
    -7687, -1700), (7400, -1700, -3265)), 3, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0312 : BasePool := (.leaf ⟨((1111, 7952, 1960), (-7280,
    1865,
    -3440), (-3752, -1264, 7255)), 3, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0313 : BasePool := (.node gPool6p30_pool30_part_0311
    gPool6p30_pool30_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0314 : BasePool := (.node gPool6p30_pool30_part_0310
    gPool6p30_pool30_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0315 : BasePool := (.node gPool6p30_pool30_part_0307
    gPool6p30_pool30_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0316 : BasePool := (.node gPool6p30_pool30_part_0300
    gPool6p30_pool30_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0317 : BasePool := (.node gPool6p30_pool30_part_0285
    gPool6p30_pool30_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0318 : BasePool := (.leaf ⟨((-4703, 4304, 5260), (-6304,
    -5153, -1420), (2540, -4820, 6215)), 3, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0319 : BasePool := (.leaf ⟨((5033, -5744, -3160), (6256,
    3017, 4480), (-1960, -5120, 6185)), 3, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0320 : BasePool := (.node gPool6p30_pool30_part_0318
    gPool6p30_pool30_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0321 : BasePool := (.leaf ⟨((1337, 4084, -7060), (-1484,
    -6913, -4280), (-8020, 1960, -385)), 3, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0322 : BasePool := (.leaf ⟨((2785, 6320, 4540), (4192,
    -5281, 4780), (6556, 692, -4985)), 3, 4, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0323 : BasePool := (.node gPool6p30_pool30_part_0321
    gPool6p30_pool30_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0324 : BasePool := (.node gPool6p30_pool30_part_0320
    gPool6p30_pool30_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0325 : BasePool := (.leaf ⟨((6881, -4508, 800), (-4540,
    -6905, 140), (592, -556, -8225)), 3, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0326 : BasePool := (.leaf ⟨((-3871, -6272, 3740), (-4400,
    -1375, -6860), (5828, -5204, -2695)), 3, 4, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0327 : BasePool := (.node gPool6p30_pool30_part_0325
    gPool6p30_pool30_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0328 : BasePool := (.leaf ⟨((-6535, 4780, -1660), (4852,
    6689, 160), (1436, -848, -8095)), 3, 4, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0329 : BasePool := (.leaf ⟨((4865, -6668, -424), (1780,
    1799, -7868), (6440, 4540, 2495)), 3, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0330 : BasePool := (.node gPool6p30_pool30_part_0328
    gPool6p30_pool30_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0331 : BasePool := (.node gPool6p30_pool30_part_0327
    gPool6p30_pool30_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0332 : BasePool := (.node gPool6p30_pool30_part_0324
    gPool6p30_pool30_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0333 : BasePool := (.leaf ⟨((-8135, 1460, -20), (-1420,
    -7937, -1816), (-340, -1784, 8063)), 3, 5,
    1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0334 : BasePool := (.leaf ⟨((3335, 7420, 1460), (-4060,
    3103, -6496), (-6380, 1904, 4897)), 3, 5, 1,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0335 : BasePool := (.node gPool6p30_pool30_part_0333
    gPool6p30_pool30_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0336 : BasePool := (.leaf ⟨((1015, -8200, -200), (1160,
    343,
    -8176), (8120, 976, 1193)), 3, 5, 1,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0337 : BasePool := (.leaf ⟨((-5945, 4676, -3332), (4060,
    6815, 2320), (4060, 32, -7199)), 3, 5, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0338 : BasePool := (.node gPool6p30_pool30_part_0336
    gPool6p30_pool30_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0339 : BasePool := (.node gPool6p30_pool30_part_0335
    gPool6p30_pool30_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0340 : BasePool := (.leaf ⟨((7295, -1172, 3704), (-3860,
    -3079, 6628), (440, -7580, -3265)), 3, 5,
    3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0341 : BasePool := (.leaf ⟨((-3335, -7540, 580), (-4780,
    2593, 6224), (-5860, 2176, -5407)), 3, 5, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0342 : BasePool := (.node gPool6p30_pool30_part_0340
    gPool6p30_pool30_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0343 : BasePool := (.leaf ⟨((-2785, 7780, -160), (-580,
    -377, -8236), (-7760, -2764, 673)), 3, 5, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0344 : BasePool := (.leaf ⟨((1025, -5912, 5684), (8200,
    641,
    -812), (140, 5740, 5945)), 3, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0345 : BasePool := (.node gPool6p30_pool30_part_0343
    gPool6p30_pool30_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0346 : BasePool := (.node gPool6p30_pool30_part_0342
    gPool6p30_pool30_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0347 : BasePool := (.node gPool6p30_pool30_part_0339
    gPool6p30_pool30_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0348 : BasePool := (.node gPool6p30_pool30_part_0332
    gPool6p30_pool30_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0349 : BasePool := (.leaf ⟨((-1975, 6976, 3968), (-7360,
    55,
    -3760), (-3200, -4432,
    6199)), 3, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0350 : BasePool := (.leaf ⟨((2785, -3520, 6940), (7120,
    4127, -764), (-3140, 6236, 4423)),
    3, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0351 : BasePool := (.node gPool6p30_pool30_part_0349
    gPool6p30_pool30_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0352 : BasePool := (.leaf ⟨((6985, -3760, 2320), (-4400,
    -6313, 3016), (400, -3784,
    -7337)), 3, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0353 : BasePool := (.leaf ⟨((2465, -4640, 6380), (-7760,
    -223, 2836), (-1420, -6836,
    -4423)), 3, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0354 : BasePool := (.node gPool6p30_pool30_part_0352
    gPool6p30_pool30_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0355 : BasePool := (.node gPool6p30_pool30_part_0351
    gPool6p30_pool30_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0356 : BasePool := (.leaf ⟨((2615, 6880, -3760), (4640,
    -4553, -5104),
    (-6320, -496, -5303)), 3, 5, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0357 : BasePool := (.leaf ⟨((5975, -5552, -1336), (5200,
    6089, -2048),
    (2360, 640, 7895)), 3, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0358 : BasePool := (.node gPool6p30_pool30_part_0356
    gPool6p30_pool30_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0359 : BasePool := (.leaf ⟨((-265, -7592, -3256), (5720,
    -2519, 5408),
    (-5960, -2080, 5335)), 3, 5, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0360 : BasePool := (.leaf ⟨((-1985, 7976, 868), (-1960,
    385,
    -8020),
    (-7780, -2132, 1799)), 3, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0361 : BasePool := (.node gPool6p30_pool30_part_0359
    gPool6p30_pool30_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0362 : BasePool := (.node gPool6p30_pool30_part_0358
    gPool6p30_pool30_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0363 : BasePool := (.node gPool6p30_pool30_part_0355
    gPool6p30_pool30_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0364 : BasePool := (.leaf ⟨((-2335, -7196, -3328),
    (-3140, 4025, -6500), (7280, -572, -3871)), 3, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0365 : BasePool := (.leaf ⟨((-3455, 6104, 4372), (6440,
    -65, 5180), (3860, 5572, -4729)), 3, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0366 : BasePool := (.node gPool6p30_pool30_part_0364
    gPool6p30_pool30_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0367 : BasePool := (.leaf ⟨((-2015, 4400, 6700), (8000,
    673, 1964), (500, 6964, -4423)), 3, 5, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0368 : BasePool := (.leaf ⟨((3385, 6044, -4508), (1340,
    -5345,
    -6160), (-7420, 1792, -3169)), 3, 5, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0369 : BasePool := (.node gPool6p30_pool30_part_0367
    gPool6p30_pool30_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0370 : BasePool := (.node gPool6p30_pool30_part_0366
    gPool6p30_pool30_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0371 : BasePool := (.leaf ⟨((4255, 6896, -1628),
    (4960, -4255, -5060), (-5060, 1628, -6329)), 3, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0372 : BasePool := (.leaf ⟨((5215, -3316, 5488),
    (-3860, 4025, 6100), (-5120, -6412, 991)), 3, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0373 : BasePool := (.node gPool6p30_pool30_part_0371
    gPool6p30_pool30_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0374 : BasePool := (.leaf ⟨((-1735, -3380,
    7340), (-5300, 6143, 1576), (-6100, -4376, -3457)), 3, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0375 : BasePool := (.leaf ⟨((-6905, 2612,
    -3716), (2260, 7841, 1312), (3940, 80, -7265)), 3, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0376 : BasePool := (.node gPool6p30_pool30_part_0374
    gPool6p30_pool30_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0377 : BasePool := (.node gPool6p30_pool30_part_0373
    gPool6p30_pool30_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0378 : BasePool := (.node gPool6p30_pool30_part_0370
    gPool6p30_pool30_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0379 : BasePool := (.node gPool6p30_pool30_part_0363
    gPool6p30_pool30_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0380 : BasePool := (.node gPool6p30_pool30_part_0348
    gPool6p30_pool30_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0381 : BasePool := (.node gPool6p30_pool30_part_0317
    gPool6p30_pool30_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0382 : BasePool := (.leaf ⟨((-3415, -7472, -904), (-7120,
    3529, -2272), (2440, -160,
    -7895)), 3, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0383 : BasePool := (.leaf ⟨((-575, 8156, -1208), (860,
    -1145, -8140), (-8200, -692,
    -769)), 3, 6, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0384 : BasePool := (.node gPool6p30_pool30_part_0382
    gPool6p30_pool30_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0385 : BasePool := (.leaf ⟨((2465, 3520, -7060), (-2320,
    7393, 2876), (7540, 1124,
    3193)), 3, 6, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0386 : BasePool := (.leaf ⟨((-6905, 3548, 2836), (-3940,
    -2111, -6952), (-2260, -7160,
    3455)), 3, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0387 : BasePool := (.node gPool6p30_pool30_part_0385
    gPool6p30_pool30_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0388 : BasePool := (.node gPool6p30_pool30_part_0384
    gPool6p30_pool30_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0389 : BasePool := (.leaf ⟨((1985, -6236, 5048), (5860,
    -2425, -5300),
    (5480, 4852, 3839)), 3, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0390 : BasePool := (.leaf ⟨((-185, -7540, -3380), (7540,
    -1537, 3016),
    (-3380, -3016, 6913)), 3, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0391 : BasePool := (.node gPool6p30_pool30_part_0389
    gPool6p30_pool30_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0392 : BasePool := (.leaf ⟨((3625, 6488, 3616), (5800,
    41,
    -5888),
    (-4640, 5120, -4535)), 3, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0393 : BasePool := (.leaf ⟨((-3335, 7556, -308), (-4060,
    -1505, 7040),
    (6380, 2992, 4319)), 3, 6, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0394 : BasePool := (.node gPool6p30_pool30_part_0392
    gPool6p30_pool30_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0395 : BasePool := (.node gPool6p30_pool30_part_0391
    gPool6p30_pool30_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0396 : BasePool := (.node gPool6p30_pool30_part_0388
    gPool6p30_pool30_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0397 : BasePool := (.leaf ⟨((-2465, -7888, -116),
    (6880, -2209, 4012), (-3860, 1100, 7225)), 3, 6, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0398 : BasePool := (.leaf ⟨((4193, 7024, 1180), (-5824,
    2593, 5260), (4100, -3500, 6265)), 4, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0399 : BasePool := (.node gPool6p30_pool30_part_0397
    gPool6p30_pool30_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0400 : BasePool := (.leaf ⟨((-7127, 4064, -1000), (736,
    -727, -8200), (-4120, -7160, 265)), 4, 1, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0401 : BasePool := (.leaf ⟨((7265, -80, 3940), (1312,
    7841,
    -2260), (-3716, 2612, 6905)), 4, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0402 : BasePool := (.node gPool6p30_pool30_part_0400
    gPool6p30_pool30_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0403 : BasePool := (.node gPool6p30_pool30_part_0399
    gPool6p30_pool30_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0404 : BasePool := (.leaf ⟨((6623, -4736, 1420),
    (1264, -673, -8140), (4780, 6740, 185)), 4, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0405 : BasePool := (.leaf ⟨((8057, -1124, -1460), (-476,
    5057, -6520), (1780, 6440, 4865)), 4, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0406 : BasePool := (.node gPool6p30_pool30_part_0404
    gPool6p30_pool30_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0407 : BasePool := (.leaf ⟨((-6647, 4904, -280),
    (-4504, -5897, 3640), (1960, 3080, 7415)), 4, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0408 : BasePool := (.leaf ⟨((1015, -5080, 6440), (-7192,
    2569, 3160), (-3944, -5992, -4105)), 4, 1, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0409 : BasePool := (.node gPool6p30_pool30_part_0407
    gPool6p30_pool30_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0410 : BasePool := (.node gPool6p30_pool30_part_0406
    gPool6p30_pool30_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0411 : BasePool := (.node gPool6p30_pool30_part_0403
    gPool6p30_pool30_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0412 : BasePool := (.node gPool6p30_pool30_part_0396
    gPool6p30_pool30_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0413 : BasePool := (.leaf ⟨((5953, -3196, 4760), (-3196,
    3847, 6580), (-4760, -6580, 1535)), 4, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0414 : BasePool := (.leaf ⟨((2785, 7580, 1760), (1348,
    -2311, 7820), (7664, -2348, -2015)), 4, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0415 : BasePool := (.node gPool6p30_pool30_part_0413
    gPool6p30_pool30_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0416 : BasePool := (.leaf ⟨((-4193, -5824, 4100), (7024,
    -2593, 3500), (-1180, 5260, 6265)), 4, 1, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0417 : BasePool := (.leaf ⟨((-4255, 4960, -5060), (6896,
    4255, -1628), (1628, -5060, -6329)), 4, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0418 : BasePool := (.node gPool6p30_pool30_part_0416
    gPool6p30_pool30_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0419 : BasePool := (.node gPool6p30_pool30_part_0415
    gPool6p30_pool30_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0420 : BasePool := (.leaf ⟨((-1247, 6380, -5104), (8140,
    1415, -220), (704, -5060, -6497)), 4, 3,
    3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0421 : BasePool := (.leaf ⟨((-4865, 1160, -6580), (3896,
    7105, -1628), (5428, -4060, -4729)), 4, 3, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0422 : BasePool := (.node gPool6p30_pool30_part_0420
    gPool6p30_pool30_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0423 : BasePool := (.leaf ⟨((3625, 4640, -5800), (5216,
    -6185, -1688), (-5288, -2920, -5641)), 4, 3,
    8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0424 : BasePool := (.leaf ⟨((4151, -4400, 5632), (-1232,
    5975, 5576), (-7040, -3640, 2345)), 4, 3, 9,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0425 : BasePool := (.node gPool6p30_pool30_part_0423
    gPool6p30_pool30_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0426 : BasePool := (.node gPool6p30_pool30_part_0422
    gPool6p30_pool30_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0427 : BasePool := (.node gPool6p30_pool30_part_0419
    gPool6p30_pool30_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0428 : BasePool := (.leaf ⟨((1609, 8000, -1312), (-4288,
    1975, 6784), (6880, -640,
    4535)), 4, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0429 : BasePool := (.leaf ⟨((-5663, 6020, -16), (-220,
    -185,
    8260), (6016, 5660, 287)), 4,
    3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0430 : BasePool := (.node gPool6p30_pool30_part_0428
    gPool6p30_pool30_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0431 : BasePool := (.leaf ⟨((-647, -6220, -5404), (-4340,
    4865, -5080), (7004, 2440, -3647)),
    4, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0432 : BasePool := (.leaf ⟨((-3199, 6100, -4568), (3668,
    5575, 4876), (6680, -140, -4865)), 4, 3,
    14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0433 : BasePool := (.node gPool6p30_pool30_part_0431
    gPool6p30_pool30_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0434 : BasePool := (.node gPool6p30_pool30_part_0430
    gPool6p30_pool30_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0435 : BasePool := (.leaf ⟨((505, -8140, 1340), (7732,
    -1,
    -2920), (2876, 1432, 7615)),
    4, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0436 : BasePool := (.leaf ⟨((-2335, 6880, 3940), (5648,
    -1439, 5860), (5564, 4348, -4295)), 4, 4, 1,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0437 : BasePool := (.node gPool6p30_pool30_part_0435
    gPool6p30_pool30_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0438 : BasePool := (.leaf ⟨((1145, 6940, -4340), (-5572,
    3871, 4720), (5996, 2272, 5215)), 4, 4, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0439 : BasePool := (.leaf ⟨((1721, 7972, -1340), (-3620,
    1985, 7160), (7228, -904, 3905)), 4, 4, 2,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0440 : BasePool := (.node gPool6p30_pool30_part_0438
    gPool6p30_pool30_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0441 : BasePool := (.node gPool6p30_pool30_part_0437
    gPool6p30_pool30_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0442 : BasePool := (.node gPool6p30_pool30_part_0434
    gPool6p30_pool30_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0443 : BasePool := (.node gPool6p30_pool30_part_0427
    gPool6p30_pool30_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0444 : BasePool := (.node gPool6p30_pool30_part_0412
    gPool6p30_pool30_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0445 : BasePool := (.leaf ⟨((511, -8248, 140), (4280,
    385,
    7060),
    (-7052, -364, 4295)), 4, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0446 : BasePool := (.leaf ⟨((6433, -844, 5120), (2156,
    -6983, -3860), (4720,
    4340, -5215)), 4, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0447 : BasePool := (.node gPool6p30_pool30_part_0445
    gPool6p30_pool30_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0448 : BasePool := (.leaf ⟨((4823, 6136, -2720), (-6664,
    4777, -1040), (800,
    2800, 7735)), 4, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0449 : BasePool := (.leaf ⟨((479, -7472, -3500), (-7840,
    -1505, 2140), (-2572, 3196,
    -7175)), 4, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0450 : BasePool := (.node gPool6p30_pool30_part_0448
    gPool6p30_pool30_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0451 : BasePool := (.node gPool6p30_pool30_part_0447
    gPool6p30_pool30_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0452 : BasePool := (.leaf ⟨((-71, -7972, 2180), (-7900,
    -575, -2360),
    (2428, -2104, -7615)), 4, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0453 : BasePool := (.leaf ⟨((4025, 6100, -3860), (6412,
    -991, 5120), (3316,
    -5488, -5215)), 4, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0454 : BasePool := (.node gPool6p30_pool30_part_0452
    gPool6p30_pool30_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0455 : BasePool := (.leaf ⟨((-673, 2764, -7760), (8236,
    377,
    -580), (160,
    -7780, -2785)), 4, 4, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0456 : BasePool := (.leaf ⟨((-7745, 2360, -1660), (232,
    5249, 6380), (2876, 5932,
    -4985)), 4, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0457 : BasePool := (.node gPool6p30_pool30_part_0455
    gPool6p30_pool30_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0458 : BasePool := (.node gPool6p30_pool30_part_0454
    gPool6p30_pool30_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0459 : BasePool := (.node gPool6p30_pool30_part_0451
    gPool6p30_pool30_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0460 : BasePool := (.leaf ⟨((7423, -2164, -2920), (2764,
    7673,
    1340), (2360, -2180, 7615)), 4, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0461 : BasePool := (.leaf ⟨((-1927, -7364, 3220), (-8036,
    1823, -640),
    (-140, -3280, -7585)), 4, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0462 : BasePool := (.node gPool6p30_pool30_part_0460
    gPool6p30_pool30_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0463 : BasePool := (.leaf ⟨((-641, -8212, 680), (-4780,
    -185,
    -6740), (6712, -916, -4735)), 4, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0464 : BasePool := (.leaf ⟨((-6215, 4820, 2540), (4652,
    2689, 6280),
    (2836, 6152, -4735)), 4, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0465 : BasePool := (.node gPool6p30_pool30_part_0463
    gPool6p30_pool30_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0466 : BasePool := (.node gPool6p30_pool30_part_0462
    gPool6p30_pool30_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0467 : BasePool := (.leaf ⟨((-3415, 2320, -7160), (7312,
    -841, -3760), (-1784, -7888, -1705)), 4, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0468 : BasePool := (.leaf ⟨((4487, -116, 6940), (-4916,
    -5887, 3080), (4900, -5800, -3265)), 4, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0469 : BasePool := (.node gPool6p30_pool30_part_0467
    gPool6p30_pool30_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0470 : BasePool := (.leaf ⟨((3871, 6272, 3740),
    (-4400, -1375, 6860), (5828, -5204, 2695)), 4, 4, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0471 : BasePool := (.leaf ⟨((545, 6796, 4672), (7340,
    1735, -3380), (-3760, 4372, -5921)), 4, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0472 : BasePool := (.node gPool6p30_pool30_part_0470
    gPool6p30_pool30_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0473 : BasePool := (.node gPool6p30_pool30_part_0469
    gPool6p30_pool30_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0474 : BasePool := (.node gPool6p30_pool30_part_0466
    gPool6p30_pool30_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0475 : BasePool := (.node gPool6p30_pool30_part_0459
    gPool6p30_pool30_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0476 : BasePool := (.leaf ⟨((-2815, 7732, -776), (3020,
    1849, 7468), (7160, 2260, -3455)), 4, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0477 : BasePool := (.leaf ⟨((2335,
    -976, 7868), (7840, 1505, -2140), (-1180, 8068, 1351)), 4, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0478 : BasePool := (.node gPool6p30_pool30_part_0476
    gPool6p30_pool30_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0479 : BasePool := (.leaf ⟨((2465,
    7060, 3520), (-7540, 3193, -1124), (-2320, -2876, 7393)), 4, 6, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0480 : BasePool := (.leaf ⟨((2465, 2668,
    -7424), (-1420, 7801, 2332), (7760, 580, 2785)), 4, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0481 : BasePool := (.node gPool6p30_pool30_part_0479
    gPool6p30_pool30_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0482 : BasePool := (.node gPool6p30_pool30_part_0478
    gPool6p30_pool30_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0483 : BasePool := (.leaf ⟨((-4985,
    -5932, 2876), (6380, -5249, 232), (1660, 2360, 7745)), 4, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0484 : BasePool := (.leaf ⟨((7585, -1420,
    2960), (2540, -2183, -7556), (2080, 7844, -1567)), 4, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0485 : BasePool := (.node gPool6p30_pool30_part_0483
    gPool6p30_pool30_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0486 : BasePool := (.leaf ⟨((-4735,
    -6152, 2836), (-6280, 2689, -4652), (2540, -4820, -6215)), 4, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0487 : BasePool := (.leaf ⟨((6185, -4760,
    -2720), (4760, 6697, -896), (2720, -896, 7753)), 4, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0488 : BasePool := (.node gPool6p30_pool30_part_0486
    gPool6p30_pool30_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0489 : BasePool := (.node gPool6p30_pool30_part_0485
    gPool6p30_pool30_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0490 : BasePool := (.node gPool6p30_pool30_part_0482
    gPool6p30_pool30_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0491 : BasePool := (.leaf ⟨((6985, -3760, -2320), (-4400,
    -6313, -3016), (-400, 3784, -7337)), 4, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0492 : BasePool := (.leaf ⟨((2465, -4640, -6380), (1040,
    6817, -4556), (7820, 556, 2617)), 4, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0493 : BasePool := (.node gPool6p30_pool30_part_0491
    gPool6p30_pool30_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0494 : BasePool := (.leaf ⟨((1705, -7984, -1288), (6160,
    2135, -5080), (5240, 88, 6391)), 4, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0495 : BasePool := (.leaf ⟨((2615,
    6880, 3760), (4640, -4553, 5104), (6320, 496, -5303)), 4, 6, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0496 : BasePool := (.node gPool6p30_pool30_part_0494
    gPool6p30_pool30_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0497 : BasePool := (.node gPool6p30_pool30_part_0493
    gPool6p30_pool30_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0498 : BasePool := (.leaf ⟨((6535, -4852, 1436), (-4780,
    -6689, -848), (1660, -160, -8095)), 4, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0499 : BasePool := (.leaf ⟨((545, -5216, 6388), (-3760,
    -5855, -4460), (7340, -2612, -2759)), 4, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0500 : BasePool := (.node gPool6p30_pool30_part_0498
    gPool6p30_pool30_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0501 : BasePool := (.leaf ⟨((5575, -4876, 3668), (140,
    -4865, -6680), (6100, 4568, -3199)), 4, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0502 : BasePool := (.leaf ⟨((-2465, 116, -7888), (-3860,
    -7225, 1100), (-6880, 4012, 2209)), 4, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0503 : BasePool := (.node gPool6p30_pool30_part_0501
    gPool6p30_pool30_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0504 : BasePool := (.node gPool6p30_pool30_part_0500
    gPool6p30_pool30_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0505 : BasePool := (.node gPool6p30_pool30_part_0497
    gPool6p30_pool30_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0506 : BasePool := (.node gPool6p30_pool30_part_0490
    gPool6p30_pool30_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0507 : BasePool := (.node gPool6p30_pool30_part_0475
    gPool6p30_pool30_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0508 : BasePool := (.node gPool6p30_pool30_part_0444
    gPool6p30_pool30_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0509 : BasePool := (.node gPool6p30_pool30_part_0381
    gPool6p30_pool30_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p30_pool30_part_0510 : BasePool := (.node gPool6p30_pool30_part_0254
    gPool6p30_pool30_part_0509)

/-- Generated certificate root. -/
noncomputable def pool30 : BasePool := gPool6p30_pool30_part_0510

theorem pool30_ok : poolValid 19 29 dirs19 dirs29 pool30 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
