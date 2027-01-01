/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p21 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool21` for the quad geo pool6p21 case. -/
noncomputable abbrev gPool6p21_pool21_part_0000 : BasePool := (.leaf ⟨((-5795, -5890, 190), (-5662,
    5491, -2470), (1634, -1862, -7885)), 3, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0001 : BasePool := (.leaf ⟨((1235, 2470, 7790), (-6422,
    -4579,
    2470), (5054, -6422, 1235)), 3, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0002 : BasePool := (.node gPool6p21_pool21_part_0000
    gPool6p21_pool21_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0003 : BasePool := (.leaf ⟨((4883, -494, -6650), (-6194,
    2717,
    -4750), (2470, 7790, 1235)), 4, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0004 : BasePool := (.leaf ⟨((-4865, -4340, -5080), (1780,
    5215,
    -6160), (6440, -4720, -2135)), 2, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0005 : BasePool := (.node gPool6p21_pool21_part_0003
    gPool6p21_pool21_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0006 : BasePool := (.node gPool6p21_pool21_part_0002
    gPool6p21_pool21_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0007 : BasePool := (.leaf ⟨((2815, -7540, 1880),
    (1420, 2465, 7760), (-7640, -2320, 2135)), 4, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0008 : BasePool := (.leaf ⟨((-6045, 3510, 4410), (4698,
    -435, 6786), (3114, 7470, -1677)), 0, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0009 : BasePool := (.node gPool6p21_pool21_part_0007
    gPool6p21_pool21_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0010 : BasePool := (.leaf ⟨((673, -4736, 6740), (1264,
    -6623, -4780), (8140, 1420, 185)), 2, 1, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0011 : BasePool := (.leaf ⟨((5345, -4768, -4124), (3760,
    6751,
    -2932), (5060, 20, 6535)), 2, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0012 : BasePool := (.node gPool6p21_pool21_part_0010
    gPool6p21_pool21_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0013 : BasePool := (.node gPool6p21_pool21_part_0009
    gPool6p21_pool21_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0014 : BasePool := (.node gPool6p21_pool21_part_0006
    gPool6p21_pool21_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0015 : BasePool := (.leaf ⟨((-2785, 3440,
    -6980), (-1760, 6943, 4124), (7580, 2876, -1607)), 2, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0016 : BasePool := (.leaf ⟨((-2695, 7052,
    3364), (-6860, -3839, 2552), (3740, -1960, 7105)), 2, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0017 : BasePool := (.node gPool6p21_pool21_part_0015
    gPool6p21_pool21_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0018 : BasePool := (.leaf ⟨((-1849, 6268,
    5060), (5660, 4705, -3760), (-5732, 2624, -5345)), 3, 1, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0019 : BasePool := (.leaf ⟨((-2143, 4876, 6320),
    (6124, -3193, 4540), (5120, 5860, -2785)), 3, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0020 : BasePool := (.node gPool6p21_pool21_part_0018
    gPool6p21_pool21_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0021 : BasePool := (.node gPool6p21_pool21_part_0017
    gPool6p21_pool21_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0022 : BasePool := (.leaf ⟨((-1033,
    8200, 56), (-8120, -1015, -1160), (-1144, -200, 8183)), 3, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0023 : BasePool := (.leaf ⟨((-2233, -956,
    -7900), (-6844, 4417, 1400), (4060, 6920, -1985)), 3, 4, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0024 : BasePool := (.node gPool6p21_pool21_part_0022
    gPool6p21_pool21_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0025 : BasePool := (.leaf ⟨((-2825,
    1400, 7640), (2552, -7511, 2320), (7336, 3152, 2135)), 4, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0026 : BasePool := (.leaf ⟨((5985, 1596,
    5472), (3420, -7353, -1596), (4560, 3420, -5985)), 0, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0027 : BasePool := (.node gPool6p21_pool21_part_0025
    gPool6p21_pool21_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0028 : BasePool := (.node gPool6p21_pool21_part_0024
    gPool6p21_pool21_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0029 : BasePool := (.node gPool6p21_pool21_part_0021
    gPool6p21_pool21_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0030 : BasePool := (.node gPool6p21_pool21_part_0014
    gPool6p21_pool21_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0031 : BasePool := (.leaf ⟨((3135, -3420, -6840), (-3420,
    -7239, 2052), (-6840, 2052, -4161)), 0, 6, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0032 : BasePool := (.leaf ⟨((-2465, 2320, -7540), (7888,
    841, -2320), (116, -7888, -2465)), 2, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0033 : BasePool := (.node gPool6p21_pool21_part_0031
    gPool6p21_pool21_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0034 : BasePool := (.leaf ⟨((6061, 3002, 4750), (-5510,
    1805, 5890), (1102, -7486, 3325)), 3, 4, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0035 : BasePool := (.leaf ⟨((4995, -4410, 4890), (-990,
    5565, 6030), (-6510, -4230, 2835)), 0, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0036 : BasePool := (.node gPool6p21_pool21_part_0034
    gPool6p21_pool21_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0037 : BasePool := (.node gPool6p21_pool21_part_0033
    gPool6p21_pool21_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0038 : BasePool := (.leaf ⟨((-1827, 1914, -7830), (1530,
    7965, 1590), (7914, -1098, -2115)), 0, 1, 18,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0039 : BasePool := (.leaf ⟨((1235, 2470, -7790), (-6422,
    -4579, -2470), (-5054, 6422, 1235)), 4, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0040 : BasePool := (.node gPool6p21_pool21_part_0038
    gPool6p21_pool21_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0041 : BasePool := (.leaf ⟨((621, -6678, 4830), (-8022,
    621,
    1890), (-1890, -4830, -6435)), 0, 4, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0042 : BasePool := (.leaf ⟨((2345, 1160, 7840), (-3640,
    -7105, 2140), (7040, -4060, -1505)), 2, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0043 : BasePool := (.node gPool6p21_pool21_part_0041
    gPool6p21_pool21_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0044 : BasePool := (.node gPool6p21_pool21_part_0040
    gPool6p21_pool21_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0045 : BasePool := (.node gPool6p21_pool21_part_0037
    gPool6p21_pool21_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0046 : BasePool := (.leaf ⟨((185, -6740, 4780), (-6020,
    -3385, -4540), (5660, -3380,
    -4985)), 4, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0047 : BasePool := (.leaf ⟨((-6905, -3940, -2260), (140,
    -4295, 7060), (-4540, 5860,
    3655)), 4, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0048 : BasePool := (.node gPool6p21_pool21_part_0046
    gPool6p21_pool21_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0049 : BasePool := (.leaf ⟨((-1053, 354, -8190), (7650,
    -2925, -1110), (-2946,
    -7722, 45)), 0, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0050 : BasePool := (.leaf ⟨((-4995, 6066, -2562), (-2190,
    -4563, -6534), (-6210,
    -3270, 4365)), 0, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0051 : BasePool := (.node gPool6p21_pool21_part_0049
    gPool6p21_pool21_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0052 : BasePool := (.node gPool6p21_pool21_part_0048
    gPool6p21_pool21_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0053 : BasePool := (.leaf ⟨((915, -6930, 4410), (6930,
    -1731,
    -4158), (4410, 4158, 5619)), 0, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0054 : BasePool := (.leaf ⟨((1721, 1340, -7972), (7228,
    -3905, 904),
    (-3620, -7160, -1985)), 1, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0055 : BasePool := (.node gPool6p21_pool21_part_0053
    gPool6p21_pool21_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0056 : BasePool := (.leaf ⟨((2815, -5720, 5260), (-1880,
    4927,
    6364), (-7540, -3364, 377)), 1, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0057 : BasePool := (.leaf ⟨((3713, 20, 7384), (-6740,
    3385,
    3380),
    (-3016, -7540, 1537)), 2, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0058 : BasePool := (.node gPool6p21_pool21_part_0056
    gPool6p21_pool21_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0059 : BasePool := (.node gPool6p21_pool21_part_0055
    gPool6p21_pool21_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0060 : BasePool := (.node gPool6p21_pool21_part_0052
    gPool6p21_pool21_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0061 : BasePool := (.node gPool6p21_pool21_part_0045
    gPool6p21_pool21_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0062 : BasePool := (.node gPool6p21_pool21_part_0030
    gPool6p21_pool21_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0063 : BasePool := (.leaf ⟨((-1375,
    6860, -4400), (4564, 4345, 5348), (6752, -1540, -4511)), 2, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0064 : BasePool := (.leaf ⟨((-3625,
    -5800, -4640), (6488, 41, -5120), (3616, -5888, 4535)), 2, 4, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0065 : BasePool := (.node gPool6p21_pool21_part_0063
    gPool6p21_pool21_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0066 : BasePool := (.leaf ⟨((-3625,
    -1000, 7360), (-232, 8201, 1000), (-7424, 232, -3625)), 2, 4, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0067 : BasePool := (.leaf ⟨((6017, -4456,
    -3500), (-5656, -4417, -4100), (340, 5380, -6265)), 2, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0068 : BasePool := (.node gPool6p21_pool21_part_0066
    gPool6p21_pool21_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0069 : BasePool := (.node gPool6p21_pool21_part_0065
    gPool6p21_pool21_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0070 : BasePool := (.leaf ⟨((-8135, -860, -1180), (580,
    -8033, 1856), (-1340, 1744, 7967)), 2, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0071 : BasePool := (.leaf ⟨((-2311, 1348, 7820), (7580,
    2785, 1760), (-2348, 7664, -2015)), 3, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0072 : BasePool := (.node gPool6p21_pool21_part_0070
    gPool6p21_pool21_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0073 : BasePool := (.leaf ⟨((-1535, 8120, 140), (-2408,
    -319, -7900), (-7756, -1508, 2425)), 4, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0074 : BasePool := (.leaf ⟨((-2465, 6380, -4640), (-2668,
    -5249, -5800), (-7424, -232, 3625)), 3, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0075 : BasePool := (.node gPool6p21_pool21_part_0073
    gPool6p21_pool21_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0076 : BasePool := (.node gPool6p21_pool21_part_0072
    gPool6p21_pool21_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0077 : BasePool := (.node gPool6p21_pool21_part_0069
    gPool6p21_pool21_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0078 : BasePool := (.leaf ⟨((-7885, 2318, 874), (-1330,
    -1501, -8018), (-2090, -7790, 1805)), 2, 5,
    0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0079 : BasePool := (.leaf ⟨((-7315, -3610, 1330), (-3610,
    5453, -5054), (1330, -5054, -6403)), 2, 6, 0,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0080 : BasePool := (.node gPool6p21_pool21_part_0078
    gPool6p21_pool21_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0081 : BasePool := (.leaf ⟨((-3325, 5890, 4750), (7486,
    1805, 3002), (1102, 5510, -6061)), 4, 3, 0,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0082 : BasePool := (.leaf ⟨((3325, 7562, -266), (6650,
    -3059, -3838), (-3610, 1330, -7315)), 3, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0083 : BasePool := (.node gPool6p21_pool21_part_0081
    gPool6p21_pool21_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0084 : BasePool := (.node gPool6p21_pool21_part_0080
    gPool6p21_pool21_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0085 : BasePool := (.leaf ⟨((2233, 6844, -4060), (7844,
    -1183, 2320), (1340, -4480, -6815)), 2, 1,
    14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0086 : BasePool := (.leaf ⟨((2135, 1880, -7760), (-6440,
    -4343, -2824), (-4720, 6776, 343)), 2, 5, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0087 : BasePool := (.node gPool6p21_pool21_part_0085
    gPool6p21_pool21_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0088 : BasePool := (.leaf ⟨((5057, 6520, -476), (6440,
    -4865, 1780), (1124, -1460, -8057)), 4, 3, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0089 : BasePool := (.leaf ⟨((-7239, -2052, -3420),
    (-2052,
    -4161, 6840), (-3420, 6840, 3135)), 0, 1, 0,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0090 : BasePool := (.node gPool6p21_pool21_part_0088
    gPool6p21_pool21_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0091 : BasePool := (.node gPool6p21_pool21_part_0087
    gPool6p21_pool21_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0092 : BasePool := (.node gPool6p21_pool21_part_0084
    gPool6p21_pool21_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0093 : BasePool := (.node gPool6p21_pool21_part_0077
    gPool6p21_pool21_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0094 : BasePool := (.leaf ⟨((-3335, -4988, -5684),
    (-6380,
    5191, -812),
    (4060, 4060, -5945)), 1, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0095 : BasePool := (.leaf ⟨((3335, -6380, 4060), (4988,
    5191, 4060), (-5684,
    812, 5945)), 4, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0096 : BasePool := (.node gPool6p21_pool21_part_0094
    gPool6p21_pool21_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0097 : BasePool := (.leaf ⟨((319, -1508, 8120), (4060,
    7105,
    1160), (-7192,
    3944, 1015)), 2, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0098 : BasePool := (.leaf ⟨((435, 7470, 3510), (-7830,
    1485,
    -2190), (-2610, -3210,
    7155)), 0, 0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0099 : BasePool := (.node gPool6p21_pool21_part_0097
    gPool6p21_pool21_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0100 : BasePool := (.node gPool6p21_pool21_part_0096
    gPool6p21_pool21_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0101 : BasePool := (.leaf ⟨((7315, 3610, 1330), (266,
    -3325,
    7562), (3838,
    -6650, -3059)), 1, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0102 : BasePool := (.leaf ⟨((-1485, 6450, 4950), (7050,
    -1485, 4050), (4050, 4950,
    -5235)), 0, 0, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0103 : BasePool := (.node gPool6p21_pool21_part_0101
    gPool6p21_pool21_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0104 : BasePool := (.leaf ⟨((7315, 1330, 3610), (3838,
    -3059, -6650), (266, 7562,
    -3325)), 1, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0105 : BasePool := (.leaf ⟨((3325, 3610, 6650), (-266,
    7315,
    -3838), (-7562, 1330, 3059)),
    2, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0106 : BasePool := (.node gPool6p21_pool21_part_0104
    gPool6p21_pool21_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0107 : BasePool := (.node gPool6p21_pool21_part_0103
    gPool6p21_pool21_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0108 : BasePool := (.node gPool6p21_pool21_part_0100
    gPool6p21_pool21_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0109 : BasePool := (.leaf ⟨((-2755, -7790, 190), (-1102,
    589, 8170),
    (-7714, 2698, -1235)), 4, 1, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0110 : BasePool := (.leaf ⟨((6403, -5054, 1330), (5054,
    5453, -3610), (1330,
    3610, 7315)), 1, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0111 : BasePool := (.node gPool6p21_pool21_part_0109
    gPool6p21_pool21_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0112 : BasePool := (.leaf ⟨((589, -1102, 8170), (-7790,
    -2755, 190), (2698,
    -7714, -1235)), 3, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0113 : BasePool := (.leaf ⟨((-2755, 5510, -5510), (4826,
    5795, 3382), (6118, -2090,
    -5149)), 2, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0114 : BasePool := (.node gPool6p21_pool21_part_0112
    gPool6p21_pool21_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0115 : BasePool := (.node gPool6p21_pool21_part_0111
    gPool6p21_pool21_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0116 : BasePool := (.leaf ⟨((-3415, -7120, -2440),
    (-3760,
    3935, -6220),
    (6520, -1460, -4865)), 1, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0117 : BasePool := (.leaf ⟨((-7105, -3640, -2140), (1160,
    2345, -7840),
    (4060, -7040, -1505)), 1, 0, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0118 : BasePool := (.node gPool6p21_pool21_part_0116
    gPool6p21_pool21_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0119 : BasePool := (.leaf ⟨((1015, -4760, 6680), (8120,
    1535,
    -140), (-1160, 6580, 4865)), 2, 0, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0120 : BasePool := (.leaf ⟨((2785, 3520, -6940), (1760,
    -7465, -3080),
    (-7580, -440, -3265)), 2, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0121 : BasePool := (.node gPool6p21_pool21_part_0119
    gPool6p21_pool21_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0122 : BasePool := (.node gPool6p21_pool21_part_0118
    gPool6p21_pool21_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0123 : BasePool := (.node gPool6p21_pool21_part_0115
    gPool6p21_pool21_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0124 : BasePool := (.node gPool6p21_pool21_part_0108
    gPool6p21_pool21_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0125 : BasePool := (.node gPool6p21_pool21_part_0093
    gPool6p21_pool21_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0126 : BasePool := (.node gPool6p21_pool21_part_0062
    gPool6p21_pool21_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0127 : BasePool := (.leaf ⟨((-2785, 160, 7780), (5120,
    -6185, 1960), (5860, 5480, 1985)), 4, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0128 : BasePool := (.leaf ⟨((-5215,
    -5120, -3860), (-640, -4535, 6880), (-6380, 4640, 2465)), 4, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0129 : BasePool := (.node gPool6p21_pool21_part_0127
    gPool6p21_pool21_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0130 : BasePool := (.leaf ⟨((6525, 1110, -4950), (-522,
    -7875, -2454), (-5046, 2250, -6147)), 0, 3, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0131 : BasePool := (.leaf ⟨((-8205, -990, 90), (90,
    -1485,
    -8130), (990, -8070, 1485)), 0, 0, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0132 : BasePool := (.node gPool6p21_pool21_part_0130
    gPool6p21_pool21_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0133 : BasePool := (.node gPool6p21_pool21_part_0129
    gPool6p21_pool21_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0134 : BasePool := (.leaf ⟨((-7315, -3686, 1102), (-2090,
    5795, 5510), (-3230, 4598, -6061)), 4, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0135 : BasePool := (.leaf ⟨((-2465, 3520, 7060), (4640,
    -5335, 4280), (6380, 5240, -385)), 1, 0, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0136 : BasePool := (.node gPool6p21_pool21_part_0134
    gPool6p21_pool21_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0137 : BasePool := (.leaf ⟨((-6265, -1180, -5260), (340,
    -8135, 1420), (-5380, 860, 6215)), 1, 0, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0138 : BasePool := (.leaf ⟨((7265, 2300, 3200), (2300,
    2975,
    -7360), (-3200, 7360, 1975)), 1, 0, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0139 : BasePool := (.node gPool6p21_pool21_part_0137
    gPool6p21_pool21_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0140 : BasePool := (.node gPool6p21_pool21_part_0136
    gPool6p21_pool21_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0141 : BasePool := (.node gPool6p21_pool21_part_0133
    gPool6p21_pool21_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0142 : BasePool := (.leaf ⟨((6815, 2960, 3620), (2320,
    3415,
    -7160), (-4060, 6920, 1985)), 1, 0,
    20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0143 : BasePool := (.leaf ⟨((5575, -6100, -140), (1700,
    1735, -7900), (5860, 5300, 2425)), 3, 0, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0144 : BasePool := (.node gPool6p21_pool21_part_0142
    gPool6p21_pool21_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0145 : BasePool := (.leaf ⟨((2135, 5080, 6160), (6440,
    -4865, 1780), (4720, 4340, -5215)), 4, 0, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0146 : BasePool := (.leaf ⟨((2335, -1180, -7840), (-3940,
    -7265, -80), (-6880, 3760, -2615)), 4, 0, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0147 : BasePool := (.node gPool6p21_pool21_part_0145
    gPool6p21_pool21_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0148 : BasePool := (.node gPool6p21_pool21_part_0144
    gPool6p21_pool21_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0149 : BasePool := (.leaf ⟨((4735, 680, 6740), (4760,
    -6185,
    -2720), (4820, 5440, -3935)),
    4, 0, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0150 : BasePool := (.leaf ⟨((6215, 5260, 1420), (-5380,
    6265, 340), (-860, -1180, 8135)), 4, 0, 18,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0151 : BasePool := (.node gPool6p21_pool21_part_0149
    gPool6p21_pool21_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0152 : BasePool := (.leaf ⟨((-1053, 8190, -354), (2946,
    45,
    -7722), (-7650, -1110, -2925)), 0, 2,
    20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0153 : BasePool := (.leaf ⟨((5613, 6030, 666), (6066,
    -5565,
    -738), (-90, 990, -8205)), 0, 3, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0154 : BasePool := (.node gPool6p21_pool21_part_0152
    gPool6p21_pool21_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0155 : BasePool := (.node gPool6p21_pool21_part_0151
    gPool6p21_pool21_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0156 : BasePool := (.node gPool6p21_pool21_part_0148
    gPool6p21_pool21_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0157 : BasePool := (.node gPool6p21_pool21_part_0141
    gPool6p21_pool21_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0158 : BasePool := (.leaf ⟨((-5619, -4410, -4158), (4410,
    915, -6930),
    (4158, -6930, 1731)), 0, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0159 : BasePool := (.leaf ⟨((2157, -3690, 7074), (-7974,
    -1245, 1782), (270,
    -7290, -3885)), 0, 3, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0160 : BasePool := (.node gPool6p21_pool21_part_0158
    gPool6p21_pool21_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0161 : BasePool := (.leaf ⟨((6003, 5670, -354), (-5046,
    5085, -4122),
    (-2610, 3210, 7155)), 0, 3, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0162 : BasePool := (.leaf ⟨((-5715, 2730, -5310), (-90,
    -7389, -3702),
    (-5970, -2502, 5139)), 0, 5, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0163 : BasePool := (.node gPool6p21_pool21_part_0161
    gPool6p21_pool21_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0164 : BasePool := (.node gPool6p21_pool21_part_0160
    gPool6p21_pool21_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0165 : BasePool := (.leaf ⟨((7875, 1650, -1890), (-1110,
    7875, 2250), (2250, -1890, 7725)), 0, 0, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0166 : BasePool := (.leaf ⟨((3655, 4540, 5860), (2260,
    -6905,
    3940), (7060, -140, -4295)), 1, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0167 : BasePool := (.node gPool6p21_pool21_part_0165
    gPool6p21_pool21_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0168 : BasePool := (.leaf ⟨((575, -3100, -7640), (7900,
    -1985, 1400), (-2360, -7400, 2825)), 2, 0, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0169 : BasePool := (.leaf ⟨((-385, 7660, 3080), (8020,
    -385,
    1960), (1960, 3080, -7415)), 3, 0, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0170 : BasePool := (.node gPool6p21_pool21_part_0168
    gPool6p21_pool21_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0171 : BasePool := (.node gPool6p21_pool21_part_0167
    gPool6p21_pool21_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0172 : BasePool := (.node gPool6p21_pool21_part_0164
    gPool6p21_pool21_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0173 : BasePool := (.leaf ⟨((6815, 4480,
    1340), (-4640, 6185, 2920), (580, -3160, 7615)), 3, 0, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0174 : BasePool := (.leaf ⟨((3335, 5860, 4780),
    (6380, -4985, 1660), (4060, 3020, -6535)), 4, 0, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0175 : BasePool := (.node gPool6p21_pool21_part_0173
    gPool6p21_pool21_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0176 : BasePool := (.leaf ⟨((-2465, -6880,
    3860), (-4640, 4535, 5120), (-6380, -640, -5215)), 4, 0, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0177 : BasePool := (.leaf ⟨((-819, 4410,
    -6942), (2730, -6435, -4410), (-7758, -2730, -819)), 0, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0178 : BasePool := (.node gPool6p21_pool21_part_0176
    gPool6p21_pool21_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0179 : BasePool := (.node gPool6p21_pool21_part_0175
    gPool6p21_pool21_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0180 : BasePool := (.leaf ⟨((-531, -4890, 6642), (-7290,
    -2835, -2670), (3858, -6030, -4131)), 0, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0181 : BasePool := (.leaf ⟨((2835, 1890, 7530), (2238,
    -7875, 1134), (7434, 1650, -3213)), 0, 2, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0182 : BasePool := (.node gPool6p21_pool21_part_0180
    gPool6p21_pool21_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0183 : BasePool := (.leaf ⟨((-7395, -3690, -90), (522,
    -1245, 8154), (-3654, 7290, 1347)), 0, 3, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0184 : BasePool := (.leaf ⟨((-2973, 630, -7686), (-7686,
    -915, 2898), (-630, 8190, 915)), 0, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0185 : BasePool := (.node gPool6p21_pool21_part_0183
    gPool6p21_pool21_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0186 : BasePool := (.node gPool6p21_pool21_part_0182
    gPool6p21_pool21_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0187 : BasePool := (.node gPool6p21_pool21_part_0179
    gPool6p21_pool21_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0188 : BasePool := (.node gPool6p21_pool21_part_0172
    gPool6p21_pool21_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0189 : BasePool := (.node gPool6p21_pool21_part_0157
    gPool6p21_pool21_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0190 : BasePool := (.leaf ⟨((-3507, 6930, 2826), (6174,
    915,
    5418), (4230, 4410,
    -5565)), 0, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0191 : BasePool := (.leaf ⟨((-6861, -2502, -3870),
    (-3798,
    -861, 7290), (-2610, 7830,
    -435)), 0, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0192 : BasePool := (.node gPool6p21_pool21_part_0190
    gPool6p21_pool21_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0193 : BasePool := (.leaf ⟨((-7155, -2610, -3210), (-354,
    -6003, 5670), (-4122,
    5046, 5085)), 0, 4, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0194 : BasePool := (.leaf ⟨((5715, 2730, 5310), (5706,
    -333,
    -5970), (-1758, 7794,
    -2115)), 0, 4, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0195 : BasePool := (.node gPool6p21_pool21_part_0193
    gPool6p21_pool21_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0196 : BasePool := (.node gPool6p21_pool21_part_0192
    gPool6p21_pool21_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0197 : BasePool := (.leaf ⟨((1677, -6786, -4410), (-7470,
    435, -3510),
    (3114, 4698, -6045)), 0, 4, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0198 : BasePool := (.leaf ⟨((2205, 1806, 7758), (-4590,
    6867, -294), (-6510,
    -4230, 2835)), 0, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0199 : BasePool := (.node gPool6p21_pool21_part_0197
    gPool6p21_pool21_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0200 : BasePool := (.leaf ⟨((915, -5418, -6174), (4410,
    5565, -4230), (6930,
    -2826, 3507)), 0, 5, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0201 : BasePool := (.leaf ⟨((6435, 2730, 4410), (4410,
    819,
    -6942), (-2730, 7758,
    -819)), 0, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0202 : BasePool := (.node gPool6p21_pool21_part_0200
    gPool6p21_pool21_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0203 : BasePool := (.node gPool6p21_pool21_part_0199
    gPool6p21_pool21_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0204 : BasePool := (.node gPool6p21_pool21_part_0196
    gPool6p21_pool21_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0205 : BasePool := (.leaf ⟨((4393, -6776, -1760), (6776,
    3593,
    3080), (-1760, -3080, 7465)), 1, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0206 : BasePool := (.leaf ⟨((5641, 6040, 88), (5912,
    -5545,
    1616),
    (1240, -1040, -8105)), 1, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0207 : BasePool := (.node gPool6p21_pool21_part_0205
    gPool6p21_pool21_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0208 : BasePool := (.leaf ⟨((5191, -6380, -812), (-6412,
    -5215,
    -16), (-500, 640, -8225)), 1, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0209 : BasePool := (.leaf ⟨((-1145, -860, 8140), (8156,
    575,
    1208),
    (-692, 8200, 769)), 1, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0210 : BasePool := (.node gPool6p21_pool21_part_0208
    gPool6p21_pool21_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0211 : BasePool := (.node gPool6p21_pool21_part_0207
    gPool6p21_pool21_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0212 : BasePool := (.leaf ⟨((4865, 5960, 3020), (-1736,
    4735,
    -6548), (-6452, 3220, 4039)), 1, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0213 : BasePool := (.leaf ⟨((55, 3760, 7360), (-5456,
    5545,
    -2792),
    (-6208, -4840, 2519)), 1, 3, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0214 : BasePool := (.node gPool6p21_pool21_part_0212
    gPool6p21_pool21_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0215 : BasePool := (.leaf ⟨((4927, -1880, 6364), (-5720,
    2815,
    5260), (-3364, -7540, 377)), 1, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0216 : BasePool := (.leaf ⟨((-5279, -1700, -6128), (3772,
    5575,
    -4796), (5120, -5860, -2785)), 1, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0217 : BasePool := (.node gPool6p21_pool21_part_0215
    gPool6p21_pool21_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0218 : BasePool := (.node gPool6p21_pool21_part_0214
    gPool6p21_pool21_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0219 : BasePool := (.node gPool6p21_pool21_part_0211
    gPool6p21_pool21_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0220 : BasePool := (.node gPool6p21_pool21_part_0204
    gPool6p21_pool21_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0221 : BasePool := (.leaf ⟨((-2495,
    4540, -6440), (-1796, -6905, -4172), (-7672, 140, 3071)), 1, 3, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0222 : BasePool := (.leaf ⟨((1537,
    -5960, -5516), (-5800, -4735, 3500), (-5684, 3220, -5063)), 1, 3, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0223 : BasePool := (.node gPool6p21_pool21_part_0221
    gPool6p21_pool21_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0224 : BasePool := (.leaf ⟨((-5951, -5732, -200), (3940,
    -4295, 5860), (-4168, 4124, 5825)), 1, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0225 : BasePool := (.leaf ⟨((-5215, -1780, -6160), (1172,
    -8071, 1340), (-6304, -28, 5345)), 1, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0226 : BasePool := (.node gPool6p21_pool21_part_0224
    gPool6p21_pool21_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0227 : BasePool := (.node gPool6p21_pool21_part_0223
    gPool6p21_pool21_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0228 : BasePool := (.leaf ⟨((343, 976, 8200), (-8176,
    1193,
    200), (-1160, -8120, 1015)), 1, 4, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0229 : BasePool := (.leaf ⟨((385, -7592, 3244), (3080,
    -2881, -7108), (7660, 1540, 2695)), 1, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0230 : BasePool := (.node gPool6p21_pool21_part_0228
    gPool6p21_pool21_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0231 : BasePool := (.leaf ⟨((-6625, -2692, -4144),
    (-4900,
    2681, 6092), (-640, 7340, -3745)), 1, 6, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0232 : BasePool := (.leaf ⟨((2015, -6700, 4400), (7820,
    647,
    -2596), (1760, 4796, 6497)), 1, 6, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0233 : BasePool := (.node gPool6p21_pool21_part_0231
    gPool6p21_pool21_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0234 : BasePool := (.node gPool6p21_pool21_part_0230
    gPool6p21_pool21_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0235 : BasePool := (.node gPool6p21_pool21_part_0227
    gPool6p21_pool21_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0236 : BasePool := (.leaf ⟨((-2465, 7540, -2320), (-5356,
    185, 6292), (5792, 3380, 4831)),
    2, 2, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0237 : BasePool := (.leaf ⟨((-71, -2180, -7972), (2428,
    7615, -2104), (7900, -2360, 575)), 2, 3,
    1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0238 : BasePool := (.node gPool6p21_pool21_part_0236
    gPool6p21_pool21_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0239 : BasePool := (.leaf ⟨((2887, 6700, 3884), (-2540,
    4735, -6280), (-7316, 1000, 3713)), 2, 3,
    20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0240 : BasePool := (.leaf ⟨((-3265, 440, -7580), (7400,
    -1663, -3284), (-1700, -8084, 263)), 2, 5, 1,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0241 : BasePool := (.node gPool6p21_pool21_part_0239
    gPool6p21_pool21_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0242 : BasePool := (.node gPool6p21_pool21_part_0238
    gPool6p21_pool21_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0243 : BasePool := (.leaf ⟨((7745, 2744, 892), (2440,
    -4865,
    -6220), (-1540, 6092, -5369)),
    2, 5, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0244 : BasePool := (.leaf ⟨((-2785, 3812, 6784), (6980,
    4409, 388), (-3440, 5860, -4705)), 2, 6,
    19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0245 : BasePool := (.node gPool6p21_pool21_part_0243
    gPool6p21_pool21_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0246 : BasePool := (.leaf ⟨((6313, 4280, 3184), (-2360,
    6665, -4280), (-4784, 2360, 6313)), 3,
    2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0247 : BasePool := (.leaf ⟨((-1081, 7708, 2780), (6980,
    2335, -3760), (-4292, 1856, -6815)), 3, 4, 11,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0248 : BasePool := (.node gPool6p21_pool21_part_0246
    gPool6p21_pool21_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0249 : BasePool := (.node gPool6p21_pool21_part_0245
    gPool6p21_pool21_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0250 : BasePool := (.node gPool6p21_pool21_part_0242
    gPool6p21_pool21_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0251 : BasePool := (.node gPool6p21_pool21_part_0235
    gPool6p21_pool21_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0252 : BasePool := (.node gPool6p21_pool21_part_0220
    gPool6p21_pool21_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0253 : BasePool := (.node gPool6p21_pool21_part_0189
    gPool6p21_pool21_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0254 : BasePool := (.node gPool6p21_pool21_part_0126
    gPool6p21_pool21_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0255 : BasePool := (.leaf ⟨((-185, -8260, 220),
    (-5660, 287, 6016), (-6020, -16, -5663)), 3, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0256 : BasePool := (.leaf ⟨((5215, -1780, 6160), (6380,
    2233, -4756), (-640, 7756, 2783)), 3, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0257 : BasePool := (.node gPool6p21_pool21_part_0255
    gPool6p21_pool21_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0258 : BasePool := (.leaf ⟨((2785, -4540, -6320),
    (-5860, 3193, -4876), (5120, 6124, -2143)), 3, 5, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0259 : BasePool := (.leaf ⟨((7255, 3752, 1264),
    (-1960, 1111, 7952), (3440, -7280, 1865)), 3, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0260 : BasePool := (.node gPool6p21_pool21_part_0258
    gPool6p21_pool21_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0261 : BasePool := (.node gPool6p21_pool21_part_0257
    gPool6p21_pool21_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0262 : BasePool := (.leaf ⟨((8225, 16,
    812), (-640, 5215, 6380), (-500, -6412, 5191)), 3, 6, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0263 : BasePool := (.leaf ⟨((4537, 6740, -1516),
    (6700, -4735, -1000), (-1684, -680, -8063)), 4, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0264 : BasePool := (.node gPool6p21_pool21_part_0262
    gPool6p21_pool21_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0265 : BasePool := (.leaf ⟨((4705, -3760,
    5660), (-2624, 5345, 5732), (-6268, -5060, 1849)), 4, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0266 : BasePool := (.leaf ⟨((2057, -680,
    -7976), (4840, 6665, 680), (6376, -4840, 2057)), 4, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0267 : BasePool := (.node gPool6p21_pool21_part_0265
    gPool6p21_pool21_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0268 : BasePool := (.node gPool6p21_pool21_part_0264
    gPool6p21_pool21_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0269 : BasePool := (.node gPool6p21_pool21_part_0261
    gPool6p21_pool21_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0270 : BasePool := (.leaf ⟨((-1495, 4960, -6440), (-8096,
    -1495, 728), (-728, 6440, 5129)), 4, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0271 : BasePool := (.leaf ⟨((-41, 5120, 6488), (-5888,
    4535,
    -3616), (-5800, -4640, 3625)), 4, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0272 : BasePool := (.node gPool6p21_pool21_part_0270
    gPool6p21_pool21_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0273 : BasePool := (.leaf ⟨((7615, 680, 3140), (3160,
    -127,
    -7636), (-580, 8236, -377)), 4, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0274 : BasePool := (.leaf ⟨((4025, 6412, 3316), (-6100,
    991,
    5488), (3860, -5120, 5215)), 4, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0275 : BasePool := (.node gPool6p21_pool21_part_0273
    gPool6p21_pool21_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0276 : BasePool := (.node gPool6p21_pool21_part_0272
    gPool6p21_pool21_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0277 : BasePool := (.leaf ⟨((-3415, 4336, -6152), (2960,
    6985, 3280), (6920, -848, -4439)), 4, 5, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0278 : BasePool := (.leaf ⟨((8105, -368, 1576), (1040,
    7351,
    -3632), (-1240, 3760, 7255)), 4, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0279 : BasePool := (.node gPool6p21_pool21_part_0277
    gPool6p21_pool21_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0280 : BasePool := (.leaf ⟨((185, -5132, -6476), (1420,
    6401, -5032), (8140, -1000, 1025)), 4, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0281 : BasePool := (.leaf ⟨((-2825, 2552, -7336), (-1400,
    7511, 3152), (7640, 2320, -2135)), 4, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0282 : BasePool := (.node gPool6p21_pool21_part_0280
    gPool6p21_pool21_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0283 : BasePool := (.node gPool6p21_pool21_part_0279
    gPool6p21_pool21_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0284 : BasePool := (.node gPool6p21_pool21_part_0276
    gPool6p21_pool21_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0285 : BasePool := (.node gPool6p21_pool21_part_0269
    gPool6p21_pool21_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0286 : BasePool := (.leaf ⟨((7585, -3280, 140), (640,
    1823,
    8036), (-3220, -7364, 1927)), 4,
    6, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0287 : BasePool := (.leaf ⟨((7465, 440, -3520), (440,
    8023,
    1936), (3520, -1936, 7223)), 4, 6, 14,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0288 : BasePool := (.node gPool6p21_pool21_part_0286
    gPool6p21_pool21_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0289 : BasePool := (.leaf ⟨((-2755, -5510, 5510), (-5510,
    -2755, -5510), (5510, -5510, -2755)), 3,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0290 : BasePool := (.leaf ⟨((2755, -5510, 5510), (-1102,
    -6061, -5510), (7714, 1102, -2755)), 2, 1, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0291 : BasePool := (.node gPool6p21_pool21_part_0289
    gPool6p21_pool21_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0292 : BasePool := (.node gPool6p21_pool21_part_0288
    gPool6p21_pool21_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0293 : BasePool := (.leaf ⟨((-1537, -5684, 5800), (116,
    5887, 5800), (-8120, 1160, -1015)),
    4, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0294 : BasePool := (.leaf ⟨((3335, 2668, -7076), (580,
    -7801, -2668), (-7540, 580, -3335)), 4, 5,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0295 : BasePool := (.node gPool6p21_pool21_part_0293
    gPool6p21_pool21_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0296 : BasePool := (.leaf ⟨((57, -7524, 3420), (3420,
    3135,
    6840), (-7524, 1368, 3135)), 0, 1, 0,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0297 : BasePool := (.leaf ⟨((1235, -6650, 4750), (-8170,
    -893, 874), (-190, -4826, -6707)), 4, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0298 : BasePool := (.node gPool6p21_pool21_part_0296
    gPool6p21_pool21_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0299 : BasePool := (.node gPool6p21_pool21_part_0295
    gPool6p21_pool21_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0300 : BasePool := (.node gPool6p21_pool21_part_0292
    gPool6p21_pool21_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0301 : BasePool := (.leaf ⟨((-1235, 4750, -6650), (7790,
    2717, 494), (2470, -6194, -4883)),
    1, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0302 : BasePool := (.leaf ⟨((-1705, -5240, 6160), (7160,
    -3905, -1340), (3760, 5060, 5345)), 4, 0,
    12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0303 : BasePool := (.node gPool6p21_pool21_part_0301
    gPool6p21_pool21_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0304 : BasePool := (.leaf ⟨((-6237, 3510, 4134), (4134,
    7155, 162), (-3510, 2190, -7155)), 0, 2,
    1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0305 : BasePool := (.leaf ⟨((3555, 2610, 6990), (-3102,
    -6525, 4014), (6786, -4350, -1827)), 0, 2, 4,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0306 : BasePool := (.node gPool6p21_pool21_part_0304
    gPool6p21_pool21_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0307 : BasePool := (.node gPool6p21_pool21_part_0303
    gPool6p21_pool21_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0308 : BasePool := (.leaf ⟨((333, 5970, -5706), (7794,
    -2115, -1758), (-2730, -5310, -5715)),
    0, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0309 : BasePool := (.leaf ⟨((2115, -5310, 5970), (1758,
    -5715, -5706), (7794, 2730, -333)), 0, 2,
    18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0310 : BasePool := (.node gPool6p21_pool21_part_0308
    gPool6p21_pool21_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0311 : BasePool := (.leaf ⟨((-8211, -702, 630), (702,
    -861,
    8190), (-630, 8190, 915)), 0, 4, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0312 : BasePool := (.leaf ⟨((-5613, 2934, -5310), (-2250,
    -7725, -1890), (-5634, 162, 6045)), 0, 4, 7,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0313 : BasePool := (.node gPool6p21_pool21_part_0311
    gPool6p21_pool21_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0314 : BasePool := (.node gPool6p21_pool21_part_0310
    gPool6p21_pool21_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0315 : BasePool := (.node gPool6p21_pool21_part_0307
    gPool6p21_pool21_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0316 : BasePool := (.node gPool6p21_pool21_part_0300
    gPool6p21_pool21_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0317 : BasePool := (.node gPool6p21_pool21_part_0285
    gPool6p21_pool21_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0318 : BasePool := (.leaf ⟨((-1725, -2502, 7686), (6390,
    -5235,
    -270), (4950, 5886, 3027)), 0, 6, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0319 : BasePool := (.leaf ⟨((4985, 6380, -1660), (-5932,
    5249, 2360),
    (2876, -232, 7745)), 1, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0320 : BasePool := (.node gPool6p21_pool21_part_0318
    gPool6p21_pool21_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0321 : BasePool := (.leaf ⟨((5345, 1340, 6160), (-6044,
    3385, 4508),
    (-1792, -7420, 3169)), 2, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0322 : BasePool := (.leaf ⟨((1415, 5060, -6380), (-7876,
    2495, 232), (2068,
    6040, 5249)), 2, 2, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0323 : BasePool := (.node gPool6p21_pool21_part_0321
    gPool6p21_pool21_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0324 : BasePool := (.node gPool6p21_pool21_part_0320
    gPool6p21_pool21_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0325 : BasePool := (.leaf ⟨((-6535, 4124, 2932), (-5060,
    -5345,
    -3760), (20, -4768, 6751)), 2, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0326 : BasePool := (.leaf ⟨((3335, 4988, -5684), (6380,
    -5191, -812),
    (-4060, -4060, -5945)), 2, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0327 : BasePool := (.node gPool6p21_pool21_part_0325
    gPool6p21_pool21_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0328 : BasePool := (.leaf ⟨((2115, 5970, 5310), (-3270,
    -4365,
    6210), (7290, -3690, 1245)), 0, 0, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0329 : BasePool := (.leaf ⟨((4365, -3270, -6210), (-5970,
    2115,
    -5310), (3690, 7290, -1245)), 0, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0330 : BasePool := (.node gPool6p21_pool21_part_0328
    gPool6p21_pool21_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0331 : BasePool := (.node gPool6p21_pool21_part_0327
    gPool6p21_pool21_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0332 : BasePool := (.node gPool6p21_pool21_part_0324
    gPool6p21_pool21_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0333 : BasePool := (.leaf ⟨((-867, 2610,
    -7794), (3006, 7395, 2142), (7650, -2610, -1725)), 0, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0334 : BasePool := (.leaf ⟨((-4959, -4560,
    -4788), (0, 5985, -5700), (6612, -3420, -3591)), 0, 3, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0335 : BasePool := (.node gPool6p21_pool21_part_0333
    gPool6p21_pool21_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0336 : BasePool := (.leaf ⟨((-2205, 7290,
    -3210), (7962, 2115, -666), (234, -3270, -7587)), 0, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0337 : BasePool := (.leaf ⟨((-45, 4410, -6990),
    (-5802, -4995, -3114), (-5886, 4890, 3123)), 0, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0338 : BasePool := (.node gPool6p21_pool21_part_0336
    gPool6p21_pool21_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0339 : BasePool := (.node gPool6p21_pool21_part_0335
    gPool6p21_pool21_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0340 : BasePool := (.leaf ⟨((-1917,
    5106, -6210), (6210, 4995, 2190), (5106, -4158, -4995)), 0, 4, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0341 : BasePool := (.leaf ⟨((-4535, 640,
    6880), (-6784, -1975, -4288), (1312, -8000, 1609)), 1, 3, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0342 : BasePool := (.node gPool6p21_pool21_part_0340
    gPool6p21_pool21_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0343 : BasePool := (.leaf ⟨((65, -3640,
    7420), (-6440, -4673, -2236), (5180, -5764, -2873)), 2, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0344 : BasePool := (.leaf ⟨((575, -7640,
    3100), (4904, 2815, 6028), (-6628, 1420, 4729)), 4, 3, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0345 : BasePool := (.node gPool6p21_pool21_part_0343
    gPool6p21_pool21_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0346 : BasePool := (.node gPool6p21_pool21_part_0342
    gPool6p21_pool21_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0347 : BasePool := (.node gPool6p21_pool21_part_0339
    gPool6p21_pool21_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0348 : BasePool := (.node gPool6p21_pool21_part_0332
    gPool6p21_pool21_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0349 : BasePool := (.leaf ⟨((5575, 5708, 2156), (6100,
    -5281, -1792), (140, 2800, -7775)), 4, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0350 : BasePool := (.leaf ⟨((2465, 116, -7888), (7540,
    -2465, 2320), (-2320, -7888, -841)), 1, 6, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0351 : BasePool := (.node gPool6p21_pool21_part_0349
    gPool6p21_pool21_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0352 : BasePool := (.leaf ⟨((-4365, -6930, -1110), (-630,
    -915, 8190), (-6990, 4410, -45)), 0, 0, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0353 : BasePool := (.leaf ⟨((5215, -4340, -4720), (1780,
    -4865, 6440), (-6160, -5080, -2135)), 2, 0, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0354 : BasePool := (.node gPool6p21_pool21_part_0352
    gPool6p21_pool21_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0355 : BasePool := (.node gPool6p21_pool21_part_0351
    gPool6p21_pool21_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0356 : BasePool := (.leaf ⟨((-3385, 3380, -6740), (4540,
    -4985, -4780), (-6020, -5660, 185)), 2, 0, 20,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0357 : BasePool := (.leaf ⟨((-1245, -3690, 7290), (6210,
    4365, 3270), (-5310, 5970, 2115)), 0, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0358 : BasePool := (.node gPool6p21_pool21_part_0356
    gPool6p21_pool21_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0359 : BasePool := (.leaf ⟨((-2835, 7530, -1890), (2670,
    2835, 7290), (7290, 1890, -3405)), 0, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0360 : BasePool := (.leaf ⟨((1015, -6680, -4760), (1160,
    4865, -6580), (8120, 140, 1535)), 1, 0, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0361 : BasePool := (.node gPool6p21_pool21_part_0359
    gPool6p21_pool21_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0362 : BasePool := (.node gPool6p21_pool21_part_0358
    gPool6p21_pool21_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0363 : BasePool := (.node gPool6p21_pool21_part_0355
    gPool6p21_pool21_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0364 : BasePool := (.leaf ⟨((1145, 860, -8140), (-4340,
    -6905, -1340), (-6940, 4460, -505)),
    1, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0365 : BasePool := (.leaf ⟨((-5345, -1340, 6160), (5060,
    3905, 5240), (-3760, 7160, -1705)), 1, 0,
    14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0366 : BasePool := (.node gPool6p21_pool21_part_0364
    gPool6p21_pool21_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0367 : BasePool := (.leaf ⟨((1683, 594, -8070), (-6510,
    4995, -990), (4806, 6558, 1485)), 0, 1,
    12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0368 : BasePool := (.leaf ⟨((-819, 8130, -1242), (4050,
    1485, 7050), (7158, 90, -4131)), 0, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0369 : BasePool := (.node gPool6p21_pool21_part_0367
    gPool6p21_pool21_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0370 : BasePool := (.node gPool6p21_pool21_part_0366
    gPool6p21_pool21_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0371 : BasePool := (.leaf ⟨((-2115, -3870, 6990), (5970,
    -5571, -1278), (5310, 4722, 4221)), 0, 5,
    7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0372 : BasePool := (.leaf ⟨((-6435, -462, -5166), (-1890,
    7875, 1650), (4830, 2466, -6237)), 0, 5, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0373 : BasePool := (.node gPool6p21_pool21_part_0371
    gPool6p21_pool21_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0374 : BasePool := (.leaf ⟨((1485, 5862, -5634), (90,
    5715,
    5970), (8130, -1134, 963)), 0, 5, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0375 : BasePool := (.leaf ⟨((-915, -2898, 7686), (8190,
    -915, 630), (630, 7686, 2973)), 0, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0376 : BasePool := (.node gPool6p21_pool21_part_0374
    gPool6p21_pool21_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0377 : BasePool := (.node gPool6p21_pool21_part_0373
    gPool6p21_pool21_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0378 : BasePool := (.node gPool6p21_pool21_part_0370
    gPool6p21_pool21_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0379 : BasePool := (.node gPool6p21_pool21_part_0363
    gPool6p21_pool21_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0380 : BasePool := (.node gPool6p21_pool21_part_0348
    gPool6p21_pool21_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0381 : BasePool := (.node gPool6p21_pool21_part_0317
    gPool6p21_pool21_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0382 : BasePool := (.leaf ⟨((-1805, 7486, 3002), (5890,
    3325, -4750),
    (-5510, 1102, -6061)), 2, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0383 : BasePool := (.leaf ⟨((-1505, 7040, 4060), (7840,
    2345, -1160),
    (-2140, 3640, -7105)), 3, 0, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0384 : BasePool := (.node gPool6p21_pool21_part_0382
    gPool6p21_pool21_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0385 : BasePool := (.leaf ⟨((-5149, 2090, 6118), (-3382,
    5795,
    -4826), (-5510, -5510, -2755)), 2, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0386 : BasePool := (.leaf ⟨((-1235, 5054, -6422), (-7790,
    1235,
    2470), (2470, 6422, 4579)), 3, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0387 : BasePool := (.node gPool6p21_pool21_part_0385
    gPool6p21_pool21_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0388 : BasePool := (.node gPool6p21_pool21_part_0384
    gPool6p21_pool21_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0389 : BasePool := (.leaf ⟨((-435, 7830, 2610), (7290,
    -861, 3798), (3870, 2502, -6861)), 0, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0390 : BasePool := (.leaf ⟨((5545, -6040, -1040), (-104,
    -1495,
    8128), (-6128, -5440, -1079)), 3, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0391 : BasePool := (.node gPool6p21_pool21_part_0389
    gPool6p21_pool21_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0392 : BasePool := (.leaf ⟨((1799, -7268, -3500), (-2300,
    2975, -7360), (7732, 2576, -1375)), 4, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0393 : BasePool := (.leaf ⟨((1235, -8170, 190), (-7790,
    -1235,
    -2470), (2470, 190, -7885)), 2, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0394 : BasePool := (.node gPool6p21_pool21_part_0392
    gPool6p21_pool21_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0395 : BasePool := (.node gPool6p21_pool21_part_0391
    gPool6p21_pool21_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0396 : BasePool := (.node gPool6p21_pool21_part_0388
    gPool6p21_pool21_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0397 : BasePool := (.leaf ⟨((-7239, -3420,
    -2052), (-3420, 3135, 6840), (-2052, 6840, -4161)), 0, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0398 : BasePool := (.leaf ⟨((-6327, 2736,
    -4560), (4560, -855, -6840), (-2736, -7752, -855)), 0, 4, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0399 : BasePool := (.node gPool6p21_pool21_part_0397
    gPool6p21_pool21_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0400 : BasePool := (.leaf ⟨((-7801,
    -580, 2668), (-2668, 3335, -7076), (-580, -7540, -3335)), 2, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0401 : BasePool := (.leaf ⟨((-2465, -6380,
    -4640), (2668, -5249, 5800), (-7424, 232, 3625)), 1, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0402 : BasePool := (.node gPool6p21_pool21_part_0400
    gPool6p21_pool21_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0403 : BasePool := (.node gPool6p21_pool21_part_0399
    gPool6p21_pool21_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0404 : BasePool := (.leaf ⟨((5795, 1634, -5662), (-190,
    -7885, -2470), (-5890, 1862, -5491)), 1, 6, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0405 : BasePool := (.leaf ⟨((-2717, -494, -7790), (-6194,
    -4883, 2470), (-4750, 6650, 1235)), 1, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0406 : BasePool := (.node gPool6p21_pool21_part_0404
    gPool6p21_pool21_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0407 : BasePool := (.leaf ⟨((-7965, 2190, 270), (1590,
    4995,
    6390), (1530, 6210, -5235)), 0, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0408 : BasePool := (.leaf ⟨((5715, 2610, -5370), (-90,
    -7395, -3690), (-5970, 2610, -5085)), 0, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0409 : BasePool := (.node gPool6p21_pool21_part_0407
    gPool6p21_pool21_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0410 : BasePool := (.node gPool6p21_pool21_part_0406
    gPool6p21_pool21_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0411 : BasePool := (.node gPool6p21_pool21_part_0403
    gPool6p21_pool21_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0412 : BasePool := (.node gPool6p21_pool21_part_0396
    gPool6p21_pool21_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0413 : BasePool := (.leaf ⟨((-5795, -5510, 2090), (-4826,
    2755, -6118), (3382, -5510,
    -5149)), 2, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0414 : BasePool := (.leaf ⟨((7885, 1330, 2090), (190,
    -7277,
    3914), (2470, -3686, -6973)),
    2, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0415 : BasePool := (.node gPool6p21_pool21_part_0413
    gPool6p21_pool21_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0416 : BasePool := (.leaf ⟨((-1805, -4978, 6346), (-5890,
    -3629, -4522), (5510, -5510,
    -2755)), 3, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0417 : BasePool := (.leaf ⟨((5715, 4830, -3510), (-2730,
    6435, 4410), (5310, -1890,
    6045)), 0, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0418 : BasePool := (.node gPool6p21_pool21_part_0416
    gPool6p21_pool21_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0419 : BasePool := (.node gPool6p21_pool21_part_0415
    gPool6p21_pool21_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0420 : BasePool := (.leaf ⟨((-915, -6930, 4410), (630,
    4365,
    6990), (-8190,
    1110, 45)), 0, 0, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0421 : BasePool := (.leaf ⟨((4541, 1862, 6650), (6650,
    -3325, -3610), (1862, 7334,
    -3325)), 1, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0422 : BasePool := (.node gPool6p21_pool21_part_0420
    gPool6p21_pool21_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0423 : BasePool := (.leaf ⟨((2335, -6980, 3760), (-3140,
    2785, 7120), (-7280,
    -3440, -1865)), 1, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0424 : BasePool := (.leaf ⟨((-6665, -4280, -2360), (4840,
    -6335, -2180), (-680,
    -3140, 7615)), 1, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0425 : BasePool := (.node gPool6p21_pool21_part_0423
    gPool6p21_pool21_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0426 : BasePool := (.node gPool6p21_pool21_part_0422
    gPool6p21_pool21_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0427 : BasePool := (.node gPool6p21_pool21_part_0419
    gPool6p21_pool21_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0428 : BasePool := (.leaf ⟨((-4735, -6700, -1000),
    (-3500,
    1375, 7360), (-5800, 4640, -3625)), 1, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0429 : BasePool := (.leaf ⟨((2345, -7840, 1160), (-7040,
    -1505,
    4060), (-3640, -2140, -7105)), 1, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0430 : BasePool := (.node gPool6p21_pool21_part_0428
    gPool6p21_pool21_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0431 : BasePool := (.leaf ⟨((185, -8260, 220), (1420,
    -185,
    -8140), (8140, 220, 1415)), 2, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0432 : BasePool := (.leaf ⟨((6435, 4410, 2730), (-1890,
    6045, -5310),
    (-4830, 3510, 5715)), 0, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0433 : BasePool := (.node gPool6p21_pool21_part_0431
    gPool6p21_pool21_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0434 : BasePool := (.node gPool6p21_pool21_part_0430
    gPool6p21_pool21_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0435 : BasePool := (.leaf ⟨((2835, 4230, 6510), (-6030,
    5565,
    -990), (-4890, -4410, 4995)), 0, 0, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0436 : BasePool := (.leaf ⟨((-7965, -1590, -1530),
    (-2190,
    4995,
    6210), (-270, 6390, -5235)), 0, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0437 : BasePool := (.node gPool6p21_pool21_part_0435
    gPool6p21_pool21_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0438 : BasePool := (.leaf ⟨((-2115, 5970, -5310), (-3270,
    4365, 6210), (7290, 3690, 1245)), 0, 0, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0439 : BasePool := (.leaf ⟨((6625, 4900, 640), (1700,
    -3265,
    7400), (4640, -5800, -3625)), 1, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0440 : BasePool := (.node gPool6p21_pool21_part_0438
    gPool6p21_pool21_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0441 : BasePool := (.node gPool6p21_pool21_part_0437
    gPool6p21_pool21_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0442 : BasePool := (.node gPool6p21_pool21_part_0434
    gPool6p21_pool21_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0443 : BasePool := (.node gPool6p21_pool21_part_0427
    gPool6p21_pool21_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0444 : BasePool := (.node gPool6p21_pool21_part_0412
    gPool6p21_pool21_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0445 : BasePool := (.leaf ⟨((-3625, -5800, 4640), (-1000,
    -4735, -6700), (7360, -3500, 1375)), 1, 0, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0446 : BasePool := (.leaf ⟨((5695, 5860, 1240), (5660,
    -4705, -3760), (-1960, 3440, -7255)), 1, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0447 : BasePool := (.node gPool6p21_pool21_part_0445
    gPool6p21_pool21_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0448 : BasePool := (.leaf ⟨((6335, 4280, 3140), (4840,
    -6665, -680), (2180, 2360, -7615)), 1, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0449 : BasePool := (.leaf ⟨((3335, 7340, 1820), (-580,
    -1735, 8060), (7540, -3380, -185)), 1, 0, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0450 : BasePool := (.node gPool6p21_pool21_part_0448
    gPool6p21_pool21_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0451 : BasePool := (.node gPool6p21_pool21_part_0447
    gPool6p21_pool21_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0452 : BasePool := (.leaf ⟨((2349, 7482, -2610), (-4518,
    3501, 5970), (6510, -270, 5085)), 0, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0453 : BasePool := (.leaf ⟨((1971, -8022, -270), (-7722,
    -1971, 2190), (-2190, -270, -7965)), 0, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0454 : BasePool := (.node gPool6p21_pool21_part_0452
    gPool6p21_pool21_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0455 : BasePool := (.leaf ⟨((-2925, -1110, 7650), (4350,
    6525, 2610), (-6390, 4950, -1725)), 0, 0, 19,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0456 : BasePool := (.leaf ⟨((7225, 2500, -3140), (-1100,
    -4985, -6500), (-3860, 6100, -4025)), 1, 0, 6,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0457 : BasePool := (.node gPool6p21_pool21_part_0455
    gPool6p21_pool21_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0458 : BasePool := (.node gPool6p21_pool21_part_0454
    gPool6p21_pool21_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0459 : BasePool := (.node gPool6p21_pool21_part_0451
    gPool6p21_pool21_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0460 : BasePool := (.leaf ⟨((1495, 4960, -6440), (-5440,
    -4255, -4540), (-6040,
    5060, 2495)), 1, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0461 : BasePool := (.leaf ⟨((-2425, 140, 7900), (-5860,
    -5575, -1700), (5300, -6100,
    1735)), 2, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0462 : BasePool := (.node gPool6p21_pool21_part_0460
    gPool6p21_pool21_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0463 : BasePool := (.leaf ⟨((-505, 1340, 8140), (4460,
    6905,
    -860), (-6940, 4340,
    -1145)), 2, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0464 : BasePool := (.leaf ⟨((5373, 2190, -5886), (4014,
    -7155, 1002), (-4830, -3510,
    -5715)), 0, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0465 : BasePool := (.node gPool6p21_pool21_part_0463
    gPool6p21_pool21_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0466 : BasePool := (.node gPool6p21_pool21_part_0462
    gPool6p21_pool21_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0467 : BasePool := (.leaf ⟨((-7155, -3510, 2190), (-1002,
    5715, 5886),
    (-4014, 4830, -5373)), 0, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0468 : BasePool := (.leaf ⟨((4509, 6138, -3210), (-5862,
    1341, -5670),
    (-3690, 5370, 5085)), 0, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0469 : BasePool := (.node gPool6p21_pool21_part_0467
    gPool6p21_pool21_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0470 : BasePool := (.leaf ⟨((7395, 2142, 3006), (2610,
    1725,
    -7650),
    (-2610, 7794, 867)), 0, 5, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0471 : BasePool := (.leaf ⟨((1485, -7470, -3210), (6450,
    3069, -4158), (4950,
    -1758, 6381)), 0, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0472 : BasePool := (.node gPool6p21_pool21_part_0470
    gPool6p21_pool21_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0473 : BasePool := (.node gPool6p21_pool21_part_0469
    gPool6p21_pool21_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0474 : BasePool := (.node gPool6p21_pool21_part_0466
    gPool6p21_pool21_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0475 : BasePool := (.node gPool6p21_pool21_part_0459
    gPool6p21_pool21_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0476 : BasePool := (.leaf ⟨((1245, 3618, -7326),
    (-6210, 5235, 1530), (5310, 5274, 3507)), 0, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0477 : BasePool := (.leaf ⟨((-3405, -6966, -2862),
    (7290, -3837, 666), (-1890, -2250, 7725)), 0, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0478 : BasePool := (.node gPool6p21_pool21_part_0476
    gPool6p21_pool21_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0479 : BasePool := (.leaf ⟨((-6525, -4698, 1914),
    (-4890, 4995, -4410), (1350, -4614, -6723)), 0, 6, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0480 : BasePool := (.leaf ⟨((7875, 1890, 1650),
    (-2250, 7725, 1890), (-1110, -2250, 7875)), 0, 0, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0481 : BasePool := (.node gPool6p21_pool21_part_0479
    gPool6p21_pool21_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0482 : BasePool := (.node gPool6p21_pool21_part_0478
    gPool6p21_pool21_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0483 : BasePool := (.leaf ⟨((-4255,
    -5440, -4540), (4960, 1495, -6440), (5060, -6040, 2495)), 1, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0484 : BasePool := (.leaf ⟨((-6185,
    -2720, -4760), (5440, -3935, -4820), (-680, -6740, 4735)), 1, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0485 : BasePool := (.node gPool6p21_pool21_part_0483
    gPool6p21_pool21_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0486 : BasePool := (.leaf ⟨((-1705, -6160, 5240), (-3760,
    5345, 5060), (-7160, -1340, -3905)), 1, 0, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0487 : BasePool := (.leaf ⟨((-1415, 8140, 220), (-220,
    185,
    -8260), (-8140, -1420, 185)), 1, 0, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0488 : BasePool := (.node gPool6p21_pool21_part_0486
    gPool6p21_pool21_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0489 : BasePool := (.node gPool6p21_pool21_part_0485
    gPool6p21_pool21_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0490 : BasePool := (.node gPool6p21_pool21_part_0482
    gPool6p21_pool21_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0491 : BasePool := (.leaf ⟨((2335, 7840, -1180), (6880,
    -2615, -3760), (-3940, 80, -7265)), 2, 0,
    3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0492 : BasePool := (.leaf ⟨((545, -3760, -7340), (8240,
    -55,
    640), (-340, -7360, 3745)), 2, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0493 : BasePool := (.node gPool6p21_pool21_part_0491
    gPool6p21_pool21_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0494 : BasePool := (.leaf ⟨((1735, 6100, 5300), (1700,
    -5575, 5860), (7900, -140, -2425)), 2, 0, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0495 : BasePool := (.leaf ⟨((-6905, -4460, 860), (-1340,
    505, -8140), (4340, -6940, -1145)), 2, 0, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0496 : BasePool := (.node gPool6p21_pool21_part_0494
    gPool6p21_pool21_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0497 : BasePool := (.node gPool6p21_pool21_part_0493
    gPool6p21_pool21_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0498 : BasePool := (.leaf ⟨((-3625, 5800, 4640), (7400,
    3265, 1700), (-640, 4900, -6625)), 3, 0, 5,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0499 : BasePool := (.leaf ⟨((-8095, 640, -1540), (160,
    7895,
    2440), (1660, 2360, -7745)), 3, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0500 : BasePool := (.node gPool6p21_pool21_part_0498
    gPool6p21_pool21_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0501 : BasePool := (.leaf ⟨((2335, 6980, 3760), (3140,
    2785,
    -7120), (-7280, 3440, -1865)), 3, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0502 : BasePool := (.leaf ⟨((6579, -4878, 1110), (-3378,
    -2979, 6930), (-3690, -5970, -4365)), 0, 1, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0503 : BasePool := (.node gPool6p21_pool21_part_0501
    gPool6p21_pool21_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0504 : BasePool := (.node gPool6p21_pool21_part_0500
    gPool6p21_pool21_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0505 : BasePool := (.node gPool6p21_pool21_part_0497
    gPool6p21_pool21_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0506 : BasePool := (.node gPool6p21_pool21_part_0490
    gPool6p21_pool21_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0507 : BasePool := (.node gPool6p21_pool21_part_0475
    gPool6p21_pool21_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0508 : BasePool := (.node gPool6p21_pool21_part_0444
    gPool6p21_pool21_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0509 : BasePool := (.node gPool6p21_pool21_part_0381
    gPool6p21_pool21_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21_part_0510 : BasePool := (.node gPool6p21_pool21_part_0254
    gPool6p21_pool21_part_0509)

/-- Generated certificate root. -/
noncomputable def pool21 : BasePool := gPool6p21_pool21_part_0510

theorem pool21_ok : poolValid 19 29 dirs19 dirs29 pool21 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
