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
noncomputable abbrev gPool6p21_pool21Part0000 : BasePool := (.leaf ⟨((-5795, -5890, 190), (-5662,
    5491, -2470), (1634, -1862, -7885)), 3, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0001 : BasePool := (.leaf ⟨((1235, 2470, 7790), (-6422,
    -4579,
    2470), (5054, -6422, 1235)), 3, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0002 : BasePool := (.node gPool6p21_pool21Part0000
    gPool6p21_pool21Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0003 : BasePool := (.leaf ⟨((4883, -494, -6650), (-6194,
    2717,
    -4750), (2470, 7790, 1235)), 4, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0004 : BasePool := (.leaf ⟨((-4865, -4340, -5080), (1780,
    5215,
    -6160), (6440, -4720, -2135)), 2, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0005 : BasePool := (.node gPool6p21_pool21Part0003
    gPool6p21_pool21Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0006 : BasePool := (.node gPool6p21_pool21Part0002
    gPool6p21_pool21Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0007 : BasePool := (.leaf ⟨((2815, -7540, 1880),
    (1420, 2465, 7760), (-7640, -2320, 2135)), 4, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0008 : BasePool := (.leaf ⟨((-6045, 3510, 4410), (4698,
    -435, 6786), (3114, 7470, -1677)), 0, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0009 : BasePool := (.node gPool6p21_pool21Part0007
    gPool6p21_pool21Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0010 : BasePool := (.leaf ⟨((673, -4736, 6740), (1264,
    -6623, -4780), (8140, 1420, 185)), 2, 1, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0011 : BasePool := (.leaf ⟨((5345, -4768, -4124), (3760,
    6751,
    -2932), (5060, 20, 6535)), 2, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0012 : BasePool := (.node gPool6p21_pool21Part0010
    gPool6p21_pool21Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0013 : BasePool := (.node gPool6p21_pool21Part0009
    gPool6p21_pool21Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0014 : BasePool := (.node gPool6p21_pool21Part0006
    gPool6p21_pool21Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0015 : BasePool := (.leaf ⟨((-2785, 3440,
    -6980), (-1760, 6943, 4124), (7580, 2876, -1607)), 2, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0016 : BasePool := (.leaf ⟨((-2695, 7052,
    3364), (-6860, -3839, 2552), (3740, -1960, 7105)), 2, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0017 : BasePool := (.node gPool6p21_pool21Part0015
    gPool6p21_pool21Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0018 : BasePool := (.leaf ⟨((-1849, 6268,
    5060), (5660, 4705, -3760), (-5732, 2624, -5345)), 3, 1, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0019 : BasePool := (.leaf ⟨((-2143, 4876, 6320),
    (6124, -3193, 4540), (5120, 5860, -2785)), 3, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0020 : BasePool := (.node gPool6p21_pool21Part0018
    gPool6p21_pool21Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0021 : BasePool := (.node gPool6p21_pool21Part0017
    gPool6p21_pool21Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0022 : BasePool := (.leaf ⟨((-1033,
    8200, 56), (-8120, -1015, -1160), (-1144, -200, 8183)), 3, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0023 : BasePool := (.leaf ⟨((-2233, -956,
    -7900), (-6844, 4417, 1400), (4060, 6920, -1985)), 3, 4, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0024 : BasePool := (.node gPool6p21_pool21Part0022
    gPool6p21_pool21Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0025 : BasePool := (.leaf ⟨((-2825,
    1400, 7640), (2552, -7511, 2320), (7336, 3152, 2135)), 4, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0026 : BasePool := (.leaf ⟨((5985, 1596,
    5472), (3420, -7353, -1596), (4560, 3420, -5985)), 0, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0027 : BasePool := (.node gPool6p21_pool21Part0025
    gPool6p21_pool21Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0028 : BasePool := (.node gPool6p21_pool21Part0024
    gPool6p21_pool21Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0029 : BasePool := (.node gPool6p21_pool21Part0021
    gPool6p21_pool21Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0030 : BasePool := (.node gPool6p21_pool21Part0014
    gPool6p21_pool21Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0031 : BasePool := (.leaf ⟨((3135, -3420, -6840), (-3420,
    -7239, 2052), (-6840, 2052, -4161)), 0, 6, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0032 : BasePool := (.leaf ⟨((-2465, 2320, -7540), (7888,
    841, -2320), (116, -7888, -2465)), 2, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0033 : BasePool := (.node gPool6p21_pool21Part0031
    gPool6p21_pool21Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0034 : BasePool := (.leaf ⟨((6061, 3002, 4750), (-5510,
    1805, 5890), (1102, -7486, 3325)), 3, 4, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0035 : BasePool := (.leaf ⟨((4995, -4410, 4890), (-990,
    5565, 6030), (-6510, -4230, 2835)), 0, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0036 : BasePool := (.node gPool6p21_pool21Part0034
    gPool6p21_pool21Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0037 : BasePool := (.node gPool6p21_pool21Part0033
    gPool6p21_pool21Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0038 : BasePool := (.leaf ⟨((-1827, 1914, -7830), (1530,
    7965, 1590), (7914, -1098, -2115)), 0, 1, 18,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0039 : BasePool := (.leaf ⟨((1235, 2470, -7790), (-6422,
    -4579, -2470), (-5054, 6422, 1235)), 4, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0040 : BasePool := (.node gPool6p21_pool21Part0038
    gPool6p21_pool21Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0041 : BasePool := (.leaf ⟨((621, -6678, 4830), (-8022,
    621,
    1890), (-1890, -4830, -6435)), 0, 4, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0042 : BasePool := (.leaf ⟨((2345, 1160, 7840), (-3640,
    -7105, 2140), (7040, -4060, -1505)), 2, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0043 : BasePool := (.node gPool6p21_pool21Part0041
    gPool6p21_pool21Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0044 : BasePool := (.node gPool6p21_pool21Part0040
    gPool6p21_pool21Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0045 : BasePool := (.node gPool6p21_pool21Part0037
    gPool6p21_pool21Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0046 : BasePool := (.leaf ⟨((185, -6740, 4780), (-6020,
    -3385, -4540), (5660, -3380,
    -4985)), 4, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0047 : BasePool := (.leaf ⟨((-6905, -3940, -2260), (140,
    -4295, 7060), (-4540, 5860,
    3655)), 4, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0048 : BasePool := (.node gPool6p21_pool21Part0046
    gPool6p21_pool21Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0049 : BasePool := (.leaf ⟨((-1053, 354, -8190), (7650,
    -2925, -1110), (-2946,
    -7722, 45)), 0, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0050 : BasePool := (.leaf ⟨((-4995, 6066, -2562), (-2190,
    -4563, -6534), (-6210,
    -3270, 4365)), 0, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0051 : BasePool := (.node gPool6p21_pool21Part0049
    gPool6p21_pool21Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0052 : BasePool := (.node gPool6p21_pool21Part0048
    gPool6p21_pool21Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0053 : BasePool := (.leaf ⟨((915, -6930, 4410), (6930,
    -1731,
    -4158), (4410, 4158, 5619)), 0, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0054 : BasePool := (.leaf ⟨((1721, 1340, -7972), (7228,
    -3905, 904),
    (-3620, -7160, -1985)), 1, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0055 : BasePool := (.node gPool6p21_pool21Part0053
    gPool6p21_pool21Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0056 : BasePool := (.leaf ⟨((2815, -5720, 5260), (-1880,
    4927,
    6364), (-7540, -3364, 377)), 1, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0057 : BasePool := (.leaf ⟨((3713, 20, 7384), (-6740,
    3385,
    3380),
    (-3016, -7540, 1537)), 2, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0058 : BasePool := (.node gPool6p21_pool21Part0056
    gPool6p21_pool21Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0059 : BasePool := (.node gPool6p21_pool21Part0055
    gPool6p21_pool21Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0060 : BasePool := (.node gPool6p21_pool21Part0052
    gPool6p21_pool21Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0061 : BasePool := (.node gPool6p21_pool21Part0045
    gPool6p21_pool21Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0062 : BasePool := (.node gPool6p21_pool21Part0030
    gPool6p21_pool21Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0063 : BasePool := (.leaf ⟨((-1375,
    6860, -4400), (4564, 4345, 5348), (6752, -1540, -4511)), 2, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0064 : BasePool := (.leaf ⟨((-3625,
    -5800, -4640), (6488, 41, -5120), (3616, -5888, 4535)), 2, 4, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0065 : BasePool := (.node gPool6p21_pool21Part0063
    gPool6p21_pool21Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0066 : BasePool := (.leaf ⟨((-3625,
    -1000, 7360), (-232, 8201, 1000), (-7424, 232, -3625)), 2, 4, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0067 : BasePool := (.leaf ⟨((6017, -4456,
    -3500), (-5656, -4417, -4100), (340, 5380, -6265)), 2, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0068 : BasePool := (.node gPool6p21_pool21Part0066
    gPool6p21_pool21Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0069 : BasePool := (.node gPool6p21_pool21Part0065
    gPool6p21_pool21Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0070 : BasePool := (.leaf ⟨((-8135, -860, -1180), (580,
    -8033, 1856), (-1340, 1744, 7967)), 2, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0071 : BasePool := (.leaf ⟨((-2311, 1348, 7820), (7580,
    2785, 1760), (-2348, 7664, -2015)), 3, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0072 : BasePool := (.node gPool6p21_pool21Part0070
    gPool6p21_pool21Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0073 : BasePool := (.leaf ⟨((-1535, 8120, 140), (-2408,
    -319, -7900), (-7756, -1508, 2425)), 4, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0074 : BasePool := (.leaf ⟨((-2465, 6380, -4640), (-2668,
    -5249, -5800), (-7424, -232, 3625)), 3, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0075 : BasePool := (.node gPool6p21_pool21Part0073
    gPool6p21_pool21Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0076 : BasePool := (.node gPool6p21_pool21Part0072
    gPool6p21_pool21Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0077 : BasePool := (.node gPool6p21_pool21Part0069
    gPool6p21_pool21Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0078 : BasePool := (.leaf ⟨((-7885, 2318, 874), (-1330,
    -1501, -8018), (-2090, -7790, 1805)), 2, 5,
    0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0079 : BasePool := (.leaf ⟨((-7315, -3610, 1330), (-3610,
    5453, -5054), (1330, -5054, -6403)), 2, 6, 0,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0080 : BasePool := (.node gPool6p21_pool21Part0078
    gPool6p21_pool21Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0081 : BasePool := (.leaf ⟨((-3325, 5890, 4750), (7486,
    1805, 3002), (1102, 5510, -6061)), 4, 3, 0,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0082 : BasePool := (.leaf ⟨((3325, 7562, -266), (6650,
    -3059, -3838), (-3610, 1330, -7315)), 3, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0083 : BasePool := (.node gPool6p21_pool21Part0081
    gPool6p21_pool21Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0084 : BasePool := (.node gPool6p21_pool21Part0080
    gPool6p21_pool21Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0085 : BasePool := (.leaf ⟨((2233, 6844, -4060), (7844,
    -1183, 2320), (1340, -4480, -6815)), 2, 1,
    14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0086 : BasePool := (.leaf ⟨((2135, 1880, -7760), (-6440,
    -4343, -2824), (-4720, 6776, 343)), 2, 5, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0087 : BasePool := (.node gPool6p21_pool21Part0085
    gPool6p21_pool21Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0088 : BasePool := (.leaf ⟨((5057, 6520, -476), (6440,
    -4865, 1780), (1124, -1460, -8057)), 4, 3, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0089 : BasePool := (.leaf ⟨((-7239, -2052, -3420),
    (-2052,
    -4161, 6840), (-3420, 6840, 3135)), 0, 1, 0,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0090 : BasePool := (.node gPool6p21_pool21Part0088
    gPool6p21_pool21Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0091 : BasePool := (.node gPool6p21_pool21Part0087
    gPool6p21_pool21Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0092 : BasePool := (.node gPool6p21_pool21Part0084
    gPool6p21_pool21Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0093 : BasePool := (.node gPool6p21_pool21Part0077
    gPool6p21_pool21Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0094 : BasePool := (.leaf ⟨((-3335, -4988, -5684),
    (-6380,
    5191, -812),
    (4060, 4060, -5945)), 1, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0095 : BasePool := (.leaf ⟨((3335, -6380, 4060), (4988,
    5191, 4060), (-5684,
    812, 5945)), 4, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0096 : BasePool := (.node gPool6p21_pool21Part0094
    gPool6p21_pool21Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0097 : BasePool := (.leaf ⟨((319, -1508, 8120), (4060,
    7105,
    1160), (-7192,
    3944, 1015)), 2, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0098 : BasePool := (.leaf ⟨((435, 7470, 3510), (-7830,
    1485,
    -2190), (-2610, -3210,
    7155)), 0, 0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0099 : BasePool := (.node gPool6p21_pool21Part0097
    gPool6p21_pool21Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0100 : BasePool := (.node gPool6p21_pool21Part0096
    gPool6p21_pool21Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0101 : BasePool := (.leaf ⟨((7315, 3610, 1330), (266,
    -3325,
    7562), (3838,
    -6650, -3059)), 1, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0102 : BasePool := (.leaf ⟨((-1485, 6450, 4950), (7050,
    -1485, 4050), (4050, 4950,
    -5235)), 0, 0, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0103 : BasePool := (.node gPool6p21_pool21Part0101
    gPool6p21_pool21Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0104 : BasePool := (.leaf ⟨((7315, 1330, 3610), (3838,
    -3059, -6650), (266, 7562,
    -3325)), 1, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0105 : BasePool := (.leaf ⟨((3325, 3610, 6650), (-266,
    7315,
    -3838), (-7562, 1330, 3059)),
    2, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0106 : BasePool := (.node gPool6p21_pool21Part0104
    gPool6p21_pool21Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0107 : BasePool := (.node gPool6p21_pool21Part0103
    gPool6p21_pool21Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0108 : BasePool := (.node gPool6p21_pool21Part0100
    gPool6p21_pool21Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0109 : BasePool := (.leaf ⟨((-2755, -7790, 190), (-1102,
    589, 8170),
    (-7714, 2698, -1235)), 4, 1, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0110 : BasePool := (.leaf ⟨((6403, -5054, 1330), (5054,
    5453, -3610), (1330,
    3610, 7315)), 1, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0111 : BasePool := (.node gPool6p21_pool21Part0109
    gPool6p21_pool21Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0112 : BasePool := (.leaf ⟨((589, -1102, 8170), (-7790,
    -2755, 190), (2698,
    -7714, -1235)), 3, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0113 : BasePool := (.leaf ⟨((-2755, 5510, -5510), (4826,
    5795, 3382), (6118, -2090,
    -5149)), 2, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0114 : BasePool := (.node gPool6p21_pool21Part0112
    gPool6p21_pool21Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0115 : BasePool := (.node gPool6p21_pool21Part0111
    gPool6p21_pool21Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0116 : BasePool := (.leaf ⟨((-3415, -7120, -2440),
    (-3760,
    3935, -6220),
    (6520, -1460, -4865)), 1, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0117 : BasePool := (.leaf ⟨((-7105, -3640, -2140), (1160,
    2345, -7840),
    (4060, -7040, -1505)), 1, 0, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0118 : BasePool := (.node gPool6p21_pool21Part0116
    gPool6p21_pool21Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0119 : BasePool := (.leaf ⟨((1015, -4760, 6680), (8120,
    1535,
    -140), (-1160, 6580, 4865)), 2, 0, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0120 : BasePool := (.leaf ⟨((2785, 3520, -6940), (1760,
    -7465, -3080),
    (-7580, -440, -3265)), 2, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0121 : BasePool := (.node gPool6p21_pool21Part0119
    gPool6p21_pool21Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0122 : BasePool := (.node gPool6p21_pool21Part0118
    gPool6p21_pool21Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0123 : BasePool := (.node gPool6p21_pool21Part0115
    gPool6p21_pool21Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0124 : BasePool := (.node gPool6p21_pool21Part0108
    gPool6p21_pool21Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0125 : BasePool := (.node gPool6p21_pool21Part0093
    gPool6p21_pool21Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0126 : BasePool := (.node gPool6p21_pool21Part0062
    gPool6p21_pool21Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0127 : BasePool := (.leaf ⟨((-2785, 160, 7780), (5120,
    -6185, 1960), (5860, 5480, 1985)), 4, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0128 : BasePool := (.leaf ⟨((-5215,
    -5120, -3860), (-640, -4535, 6880), (-6380, 4640, 2465)), 4, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0129 : BasePool := (.node gPool6p21_pool21Part0127
    gPool6p21_pool21Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0130 : BasePool := (.leaf ⟨((6525, 1110, -4950), (-522,
    -7875, -2454), (-5046, 2250, -6147)), 0, 3, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0131 : BasePool := (.leaf ⟨((-8205, -990, 90), (90,
    -1485,
    -8130), (990, -8070, 1485)), 0, 0, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0132 : BasePool := (.node gPool6p21_pool21Part0130
    gPool6p21_pool21Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0133 : BasePool := (.node gPool6p21_pool21Part0129
    gPool6p21_pool21Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0134 : BasePool := (.leaf ⟨((-7315, -3686, 1102), (-2090,
    5795, 5510), (-3230, 4598, -6061)), 4, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0135 : BasePool := (.leaf ⟨((-2465, 3520, 7060), (4640,
    -5335, 4280), (6380, 5240, -385)), 1, 0, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0136 : BasePool := (.node gPool6p21_pool21Part0134
    gPool6p21_pool21Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0137 : BasePool := (.leaf ⟨((-6265, -1180, -5260), (340,
    -8135, 1420), (-5380, 860, 6215)), 1, 0, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0138 : BasePool := (.leaf ⟨((7265, 2300, 3200), (2300,
    2975,
    -7360), (-3200, 7360, 1975)), 1, 0, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0139 : BasePool := (.node gPool6p21_pool21Part0137
    gPool6p21_pool21Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0140 : BasePool := (.node gPool6p21_pool21Part0136
    gPool6p21_pool21Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0141 : BasePool := (.node gPool6p21_pool21Part0133
    gPool6p21_pool21Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0142 : BasePool := (.leaf ⟨((6815, 2960, 3620), (2320,
    3415,
    -7160), (-4060, 6920, 1985)), 1, 0,
    20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0143 : BasePool := (.leaf ⟨((5575, -6100, -140), (1700,
    1735, -7900), (5860, 5300, 2425)), 3, 0, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0144 : BasePool := (.node gPool6p21_pool21Part0142
    gPool6p21_pool21Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0145 : BasePool := (.leaf ⟨((2135, 5080, 6160), (6440,
    -4865, 1780), (4720, 4340, -5215)), 4, 0, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0146 : BasePool := (.leaf ⟨((2335, -1180, -7840), (-3940,
    -7265, -80), (-6880, 3760, -2615)), 4, 0, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0147 : BasePool := (.node gPool6p21_pool21Part0145
    gPool6p21_pool21Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0148 : BasePool := (.node gPool6p21_pool21Part0144
    gPool6p21_pool21Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0149 : BasePool := (.leaf ⟨((4735, 680, 6740), (4760,
    -6185,
    -2720), (4820, 5440, -3935)),
    4, 0, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0150 : BasePool := (.leaf ⟨((6215, 5260, 1420), (-5380,
    6265, 340), (-860, -1180, 8135)), 4, 0, 18,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0151 : BasePool := (.node gPool6p21_pool21Part0149
    gPool6p21_pool21Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0152 : BasePool := (.leaf ⟨((-1053, 8190, -354), (2946,
    45,
    -7722), (-7650, -1110, -2925)), 0, 2,
    20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0153 : BasePool := (.leaf ⟨((5613, 6030, 666), (6066,
    -5565,
    -738), (-90, 990, -8205)), 0, 3, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0154 : BasePool := (.node gPool6p21_pool21Part0152
    gPool6p21_pool21Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0155 : BasePool := (.node gPool6p21_pool21Part0151
    gPool6p21_pool21Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0156 : BasePool := (.node gPool6p21_pool21Part0148
    gPool6p21_pool21Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0157 : BasePool := (.node gPool6p21_pool21Part0141
    gPool6p21_pool21Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0158 : BasePool := (.leaf ⟨((-5619, -4410, -4158), (4410,
    915, -6930),
    (4158, -6930, 1731)), 0, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0159 : BasePool := (.leaf ⟨((2157, -3690, 7074), (-7974,
    -1245, 1782), (270,
    -7290, -3885)), 0, 3, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0160 : BasePool := (.node gPool6p21_pool21Part0158
    gPool6p21_pool21Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0161 : BasePool := (.leaf ⟨((6003, 5670, -354), (-5046,
    5085, -4122),
    (-2610, 3210, 7155)), 0, 3, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0162 : BasePool := (.leaf ⟨((-5715, 2730, -5310), (-90,
    -7389, -3702),
    (-5970, -2502, 5139)), 0, 5, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0163 : BasePool := (.node gPool6p21_pool21Part0161
    gPool6p21_pool21Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0164 : BasePool := (.node gPool6p21_pool21Part0160
    gPool6p21_pool21Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0165 : BasePool := (.leaf ⟨((7875, 1650, -1890), (-1110,
    7875, 2250), (2250, -1890, 7725)), 0, 0, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0166 : BasePool := (.leaf ⟨((3655, 4540, 5860), (2260,
    -6905,
    3940), (7060, -140, -4295)), 1, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0167 : BasePool := (.node gPool6p21_pool21Part0165
    gPool6p21_pool21Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0168 : BasePool := (.leaf ⟨((575, -3100, -7640), (7900,
    -1985, 1400), (-2360, -7400, 2825)), 2, 0, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0169 : BasePool := (.leaf ⟨((-385, 7660, 3080), (8020,
    -385,
    1960), (1960, 3080, -7415)), 3, 0, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0170 : BasePool := (.node gPool6p21_pool21Part0168
    gPool6p21_pool21Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0171 : BasePool := (.node gPool6p21_pool21Part0167
    gPool6p21_pool21Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0172 : BasePool := (.node gPool6p21_pool21Part0164
    gPool6p21_pool21Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0173 : BasePool := (.leaf ⟨((6815, 4480,
    1340), (-4640, 6185, 2920), (580, -3160, 7615)), 3, 0, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0174 : BasePool := (.leaf ⟨((3335, 5860, 4780),
    (6380, -4985, 1660), (4060, 3020, -6535)), 4, 0, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0175 : BasePool := (.node gPool6p21_pool21Part0173
    gPool6p21_pool21Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0176 : BasePool := (.leaf ⟨((-2465, -6880,
    3860), (-4640, 4535, 5120), (-6380, -640, -5215)), 4, 0, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0177 : BasePool := (.leaf ⟨((-819, 4410,
    -6942), (2730, -6435, -4410), (-7758, -2730, -819)), 0, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0178 : BasePool := (.node gPool6p21_pool21Part0176
    gPool6p21_pool21Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0179 : BasePool := (.node gPool6p21_pool21Part0175
    gPool6p21_pool21Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0180 : BasePool := (.leaf ⟨((-531, -4890, 6642), (-7290,
    -2835, -2670), (3858, -6030, -4131)), 0, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0181 : BasePool := (.leaf ⟨((2835, 1890, 7530), (2238,
    -7875, 1134), (7434, 1650, -3213)), 0, 2, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0182 : BasePool := (.node gPool6p21_pool21Part0180
    gPool6p21_pool21Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0183 : BasePool := (.leaf ⟨((-7395, -3690, -90), (522,
    -1245, 8154), (-3654, 7290, 1347)), 0, 3, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0184 : BasePool := (.leaf ⟨((-2973, 630, -7686), (-7686,
    -915, 2898), (-630, 8190, 915)), 0, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0185 : BasePool := (.node gPool6p21_pool21Part0183
    gPool6p21_pool21Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0186 : BasePool := (.node gPool6p21_pool21Part0182
    gPool6p21_pool21Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0187 : BasePool := (.node gPool6p21_pool21Part0179
    gPool6p21_pool21Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0188 : BasePool := (.node gPool6p21_pool21Part0172
    gPool6p21_pool21Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0189 : BasePool := (.node gPool6p21_pool21Part0157
    gPool6p21_pool21Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0190 : BasePool := (.leaf ⟨((-3507, 6930, 2826), (6174,
    915,
    5418), (4230, 4410,
    -5565)), 0, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0191 : BasePool := (.leaf ⟨((-6861, -2502, -3870),
    (-3798,
    -861, 7290), (-2610, 7830,
    -435)), 0, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0192 : BasePool := (.node gPool6p21_pool21Part0190
    gPool6p21_pool21Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0193 : BasePool := (.leaf ⟨((-7155, -2610, -3210), (-354,
    -6003, 5670), (-4122,
    5046, 5085)), 0, 4, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0194 : BasePool := (.leaf ⟨((5715, 2730, 5310), (5706,
    -333,
    -5970), (-1758, 7794,
    -2115)), 0, 4, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0195 : BasePool := (.node gPool6p21_pool21Part0193
    gPool6p21_pool21Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0196 : BasePool := (.node gPool6p21_pool21Part0192
    gPool6p21_pool21Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0197 : BasePool := (.leaf ⟨((1677, -6786, -4410), (-7470,
    435, -3510),
    (3114, 4698, -6045)), 0, 4, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0198 : BasePool := (.leaf ⟨((2205, 1806, 7758), (-4590,
    6867, -294), (-6510,
    -4230, 2835)), 0, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0199 : BasePool := (.node gPool6p21_pool21Part0197
    gPool6p21_pool21Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0200 : BasePool := (.leaf ⟨((915, -5418, -6174), (4410,
    5565, -4230), (6930,
    -2826, 3507)), 0, 5, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0201 : BasePool := (.leaf ⟨((6435, 2730, 4410), (4410,
    819,
    -6942), (-2730, 7758,
    -819)), 0, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0202 : BasePool := (.node gPool6p21_pool21Part0200
    gPool6p21_pool21Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0203 : BasePool := (.node gPool6p21_pool21Part0199
    gPool6p21_pool21Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0204 : BasePool := (.node gPool6p21_pool21Part0196
    gPool6p21_pool21Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0205 : BasePool := (.leaf ⟨((4393, -6776, -1760), (6776,
    3593,
    3080), (-1760, -3080, 7465)), 1, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0206 : BasePool := (.leaf ⟨((5641, 6040, 88), (5912,
    -5545,
    1616),
    (1240, -1040, -8105)), 1, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0207 : BasePool := (.node gPool6p21_pool21Part0205
    gPool6p21_pool21Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0208 : BasePool := (.leaf ⟨((5191, -6380, -812), (-6412,
    -5215,
    -16), (-500, 640, -8225)), 1, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0209 : BasePool := (.leaf ⟨((-1145, -860, 8140), (8156,
    575,
    1208),
    (-692, 8200, 769)), 1, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0210 : BasePool := (.node gPool6p21_pool21Part0208
    gPool6p21_pool21Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0211 : BasePool := (.node gPool6p21_pool21Part0207
    gPool6p21_pool21Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0212 : BasePool := (.leaf ⟨((4865, 5960, 3020), (-1736,
    4735,
    -6548), (-6452, 3220, 4039)), 1, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0213 : BasePool := (.leaf ⟨((55, 3760, 7360), (-5456,
    5545,
    -2792),
    (-6208, -4840, 2519)), 1, 3, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0214 : BasePool := (.node gPool6p21_pool21Part0212
    gPool6p21_pool21Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0215 : BasePool := (.leaf ⟨((4927, -1880, 6364), (-5720,
    2815,
    5260), (-3364, -7540, 377)), 1, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0216 : BasePool := (.leaf ⟨((-5279, -1700, -6128), (3772,
    5575,
    -4796), (5120, -5860, -2785)), 1, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0217 : BasePool := (.node gPool6p21_pool21Part0215
    gPool6p21_pool21Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0218 : BasePool := (.node gPool6p21_pool21Part0214
    gPool6p21_pool21Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0219 : BasePool := (.node gPool6p21_pool21Part0211
    gPool6p21_pool21Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0220 : BasePool := (.node gPool6p21_pool21Part0204
    gPool6p21_pool21Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0221 : BasePool := (.leaf ⟨((-2495,
    4540, -6440), (-1796, -6905, -4172), (-7672, 140, 3071)), 1, 3, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0222 : BasePool := (.leaf ⟨((1537,
    -5960, -5516), (-5800, -4735, 3500), (-5684, 3220, -5063)), 1, 3, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0223 : BasePool := (.node gPool6p21_pool21Part0221
    gPool6p21_pool21Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0224 : BasePool := (.leaf ⟨((-5951, -5732, -200), (3940,
    -4295, 5860), (-4168, 4124, 5825)), 1, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0225 : BasePool := (.leaf ⟨((-5215, -1780, -6160), (1172,
    -8071, 1340), (-6304, -28, 5345)), 1, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0226 : BasePool := (.node gPool6p21_pool21Part0224
    gPool6p21_pool21Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0227 : BasePool := (.node gPool6p21_pool21Part0223
    gPool6p21_pool21Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0228 : BasePool := (.leaf ⟨((343, 976, 8200), (-8176,
    1193,
    200), (-1160, -8120, 1015)), 1, 4, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0229 : BasePool := (.leaf ⟨((385, -7592, 3244), (3080,
    -2881, -7108), (7660, 1540, 2695)), 1, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0230 : BasePool := (.node gPool6p21_pool21Part0228
    gPool6p21_pool21Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0231 : BasePool := (.leaf ⟨((-6625, -2692, -4144),
    (-4900,
    2681, 6092), (-640, 7340, -3745)), 1, 6, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0232 : BasePool := (.leaf ⟨((2015, -6700, 4400), (7820,
    647,
    -2596), (1760, 4796, 6497)), 1, 6, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0233 : BasePool := (.node gPool6p21_pool21Part0231
    gPool6p21_pool21Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0234 : BasePool := (.node gPool6p21_pool21Part0230
    gPool6p21_pool21Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0235 : BasePool := (.node gPool6p21_pool21Part0227
    gPool6p21_pool21Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0236 : BasePool := (.leaf ⟨((-2465, 7540, -2320), (-5356,
    185, 6292), (5792, 3380, 4831)),
    2, 2, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0237 : BasePool := (.leaf ⟨((-71, -2180, -7972), (2428,
    7615, -2104), (7900, -2360, 575)), 2, 3,
    1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0238 : BasePool := (.node gPool6p21_pool21Part0236
    gPool6p21_pool21Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0239 : BasePool := (.leaf ⟨((2887, 6700, 3884), (-2540,
    4735, -6280), (-7316, 1000, 3713)), 2, 3,
    20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0240 : BasePool := (.leaf ⟨((-3265, 440, -7580), (7400,
    -1663, -3284), (-1700, -8084, 263)), 2, 5, 1,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0241 : BasePool := (.node gPool6p21_pool21Part0239
    gPool6p21_pool21Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0242 : BasePool := (.node gPool6p21_pool21Part0238
    gPool6p21_pool21Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0243 : BasePool := (.leaf ⟨((7745, 2744, 892), (2440,
    -4865,
    -6220), (-1540, 6092, -5369)),
    2, 5, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0244 : BasePool := (.leaf ⟨((-2785, 3812, 6784), (6980,
    4409, 388), (-3440, 5860, -4705)), 2, 6,
    19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0245 : BasePool := (.node gPool6p21_pool21Part0243
    gPool6p21_pool21Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0246 : BasePool := (.leaf ⟨((6313, 4280, 3184), (-2360,
    6665, -4280), (-4784, 2360, 6313)), 3,
    2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0247 : BasePool := (.leaf ⟨((-1081, 7708, 2780), (6980,
    2335, -3760), (-4292, 1856, -6815)), 3, 4, 11,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0248 : BasePool := (.node gPool6p21_pool21Part0246
    gPool6p21_pool21Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0249 : BasePool := (.node gPool6p21_pool21Part0245
    gPool6p21_pool21Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0250 : BasePool := (.node gPool6p21_pool21Part0242
    gPool6p21_pool21Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0251 : BasePool := (.node gPool6p21_pool21Part0235
    gPool6p21_pool21Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0252 : BasePool := (.node gPool6p21_pool21Part0220
    gPool6p21_pool21Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0253 : BasePool := (.node gPool6p21_pool21Part0189
    gPool6p21_pool21Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0254 : BasePool := (.node gPool6p21_pool21Part0126
    gPool6p21_pool21Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0255 : BasePool := (.leaf ⟨((-185, -8260, 220),
    (-5660, 287, 6016), (-6020, -16, -5663)), 3, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0256 : BasePool := (.leaf ⟨((5215, -1780, 6160), (6380,
    2233, -4756), (-640, 7756, 2783)), 3, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0257 : BasePool := (.node gPool6p21_pool21Part0255
    gPool6p21_pool21Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0258 : BasePool := (.leaf ⟨((2785, -4540, -6320),
    (-5860, 3193, -4876), (5120, 6124, -2143)), 3, 5, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0259 : BasePool := (.leaf ⟨((7255, 3752, 1264),
    (-1960, 1111, 7952), (3440, -7280, 1865)), 3, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0260 : BasePool := (.node gPool6p21_pool21Part0258
    gPool6p21_pool21Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0261 : BasePool := (.node gPool6p21_pool21Part0257
    gPool6p21_pool21Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0262 : BasePool := (.leaf ⟨((8225, 16,
    812), (-640, 5215, 6380), (-500, -6412, 5191)), 3, 6, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0263 : BasePool := (.leaf ⟨((4537, 6740, -1516),
    (6700, -4735, -1000), (-1684, -680, -8063)), 4, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0264 : BasePool := (.node gPool6p21_pool21Part0262
    gPool6p21_pool21Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0265 : BasePool := (.leaf ⟨((4705, -3760,
    5660), (-2624, 5345, 5732), (-6268, -5060, 1849)), 4, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0266 : BasePool := (.leaf ⟨((2057, -680,
    -7976), (4840, 6665, 680), (6376, -4840, 2057)), 4, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0267 : BasePool := (.node gPool6p21_pool21Part0265
    gPool6p21_pool21Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0268 : BasePool := (.node gPool6p21_pool21Part0264
    gPool6p21_pool21Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0269 : BasePool := (.node gPool6p21_pool21Part0261
    gPool6p21_pool21Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0270 : BasePool := (.leaf ⟨((-1495, 4960, -6440), (-8096,
    -1495, 728), (-728, 6440, 5129)), 4, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0271 : BasePool := (.leaf ⟨((-41, 5120, 6488), (-5888,
    4535,
    -3616), (-5800, -4640, 3625)), 4, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0272 : BasePool := (.node gPool6p21_pool21Part0270
    gPool6p21_pool21Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0273 : BasePool := (.leaf ⟨((7615, 680, 3140), (3160,
    -127,
    -7636), (-580, 8236, -377)), 4, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0274 : BasePool := (.leaf ⟨((4025, 6412, 3316), (-6100,
    991,
    5488), (3860, -5120, 5215)), 4, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0275 : BasePool := (.node gPool6p21_pool21Part0273
    gPool6p21_pool21Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0276 : BasePool := (.node gPool6p21_pool21Part0272
    gPool6p21_pool21Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0277 : BasePool := (.leaf ⟨((-3415, 4336, -6152), (2960,
    6985, 3280), (6920, -848, -4439)), 4, 5, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0278 : BasePool := (.leaf ⟨((8105, -368, 1576), (1040,
    7351,
    -3632), (-1240, 3760, 7255)), 4, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0279 : BasePool := (.node gPool6p21_pool21Part0277
    gPool6p21_pool21Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0280 : BasePool := (.leaf ⟨((185, -5132, -6476), (1420,
    6401, -5032), (8140, -1000, 1025)), 4, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0281 : BasePool := (.leaf ⟨((-2825, 2552, -7336), (-1400,
    7511, 3152), (7640, 2320, -2135)), 4, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0282 : BasePool := (.node gPool6p21_pool21Part0280
    gPool6p21_pool21Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0283 : BasePool := (.node gPool6p21_pool21Part0279
    gPool6p21_pool21Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0284 : BasePool := (.node gPool6p21_pool21Part0276
    gPool6p21_pool21Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0285 : BasePool := (.node gPool6p21_pool21Part0269
    gPool6p21_pool21Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0286 : BasePool := (.leaf ⟨((7585, -3280, 140), (640,
    1823,
    8036), (-3220, -7364, 1927)), 4,
    6, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0287 : BasePool := (.leaf ⟨((7465, 440, -3520), (440,
    8023,
    1936), (3520, -1936, 7223)), 4, 6, 14,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0288 : BasePool := (.node gPool6p21_pool21Part0286
    gPool6p21_pool21Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0289 : BasePool := (.leaf ⟨((-2755, -5510, 5510), (-5510,
    -2755, -5510), (5510, -5510, -2755)), 3,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0290 : BasePool := (.leaf ⟨((2755, -5510, 5510), (-1102,
    -6061, -5510), (7714, 1102, -2755)), 2, 1, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0291 : BasePool := (.node gPool6p21_pool21Part0289
    gPool6p21_pool21Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0292 : BasePool := (.node gPool6p21_pool21Part0288
    gPool6p21_pool21Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0293 : BasePool := (.leaf ⟨((-1537, -5684, 5800), (116,
    5887, 5800), (-8120, 1160, -1015)),
    4, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0294 : BasePool := (.leaf ⟨((3335, 2668, -7076), (580,
    -7801, -2668), (-7540, 580, -3335)), 4, 5,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0295 : BasePool := (.node gPool6p21_pool21Part0293
    gPool6p21_pool21Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0296 : BasePool := (.leaf ⟨((57, -7524, 3420), (3420,
    3135,
    6840), (-7524, 1368, 3135)), 0, 1, 0,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0297 : BasePool := (.leaf ⟨((1235, -6650, 4750), (-8170,
    -893, 874), (-190, -4826, -6707)), 4, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0298 : BasePool := (.node gPool6p21_pool21Part0296
    gPool6p21_pool21Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0299 : BasePool := (.node gPool6p21_pool21Part0295
    gPool6p21_pool21Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0300 : BasePool := (.node gPool6p21_pool21Part0292
    gPool6p21_pool21Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0301 : BasePool := (.leaf ⟨((-1235, 4750, -6650), (7790,
    2717, 494), (2470, -6194, -4883)),
    1, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0302 : BasePool := (.leaf ⟨((-1705, -5240, 6160), (7160,
    -3905, -1340), (3760, 5060, 5345)), 4, 0,
    12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0303 : BasePool := (.node gPool6p21_pool21Part0301
    gPool6p21_pool21Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0304 : BasePool := (.leaf ⟨((-6237, 3510, 4134), (4134,
    7155, 162), (-3510, 2190, -7155)), 0, 2,
    1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0305 : BasePool := (.leaf ⟨((3555, 2610, 6990), (-3102,
    -6525, 4014), (6786, -4350, -1827)), 0, 2, 4,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0306 : BasePool := (.node gPool6p21_pool21Part0304
    gPool6p21_pool21Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0307 : BasePool := (.node gPool6p21_pool21Part0303
    gPool6p21_pool21Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0308 : BasePool := (.leaf ⟨((333, 5970, -5706), (7794,
    -2115, -1758), (-2730, -5310, -5715)),
    0, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0309 : BasePool := (.leaf ⟨((2115, -5310, 5970), (1758,
    -5715, -5706), (7794, 2730, -333)), 0, 2,
    18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0310 : BasePool := (.node gPool6p21_pool21Part0308
    gPool6p21_pool21Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0311 : BasePool := (.leaf ⟨((-8211, -702, 630), (702,
    -861,
    8190), (-630, 8190, 915)), 0, 4, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0312 : BasePool := (.leaf ⟨((-5613, 2934, -5310), (-2250,
    -7725, -1890), (-5634, 162, 6045)), 0, 4, 7,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0313 : BasePool := (.node gPool6p21_pool21Part0311
    gPool6p21_pool21Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0314 : BasePool := (.node gPool6p21_pool21Part0310
    gPool6p21_pool21Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0315 : BasePool := (.node gPool6p21_pool21Part0307
    gPool6p21_pool21Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0316 : BasePool := (.node gPool6p21_pool21Part0300
    gPool6p21_pool21Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0317 : BasePool := (.node gPool6p21_pool21Part0285
    gPool6p21_pool21Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0318 : BasePool := (.leaf ⟨((-1725, -2502, 7686), (6390,
    -5235,
    -270), (4950, 5886, 3027)), 0, 6, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0319 : BasePool := (.leaf ⟨((4985, 6380, -1660), (-5932,
    5249, 2360),
    (2876, -232, 7745)), 1, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0320 : BasePool := (.node gPool6p21_pool21Part0318
    gPool6p21_pool21Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0321 : BasePool := (.leaf ⟨((5345, 1340, 6160), (-6044,
    3385, 4508),
    (-1792, -7420, 3169)), 2, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0322 : BasePool := (.leaf ⟨((1415, 5060, -6380), (-7876,
    2495, 232), (2068,
    6040, 5249)), 2, 2, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0323 : BasePool := (.node gPool6p21_pool21Part0321
    gPool6p21_pool21Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0324 : BasePool := (.node gPool6p21_pool21Part0320
    gPool6p21_pool21Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0325 : BasePool := (.leaf ⟨((-6535, 4124, 2932), (-5060,
    -5345,
    -3760), (20, -4768, 6751)), 2, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0326 : BasePool := (.leaf ⟨((3335, 4988, -5684), (6380,
    -5191, -812),
    (-4060, -4060, -5945)), 2, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0327 : BasePool := (.node gPool6p21_pool21Part0325
    gPool6p21_pool21Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0328 : BasePool := (.leaf ⟨((2115, 5970, 5310), (-3270,
    -4365,
    6210), (7290, -3690, 1245)), 0, 0, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0329 : BasePool := (.leaf ⟨((4365, -3270, -6210), (-5970,
    2115,
    -5310), (3690, 7290, -1245)), 0, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0330 : BasePool := (.node gPool6p21_pool21Part0328
    gPool6p21_pool21Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0331 : BasePool := (.node gPool6p21_pool21Part0327
    gPool6p21_pool21Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0332 : BasePool := (.node gPool6p21_pool21Part0324
    gPool6p21_pool21Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0333 : BasePool := (.leaf ⟨((-867, 2610,
    -7794), (3006, 7395, 2142), (7650, -2610, -1725)), 0, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0334 : BasePool := (.leaf ⟨((-4959, -4560,
    -4788), (0, 5985, -5700), (6612, -3420, -3591)), 0, 3, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0335 : BasePool := (.node gPool6p21_pool21Part0333
    gPool6p21_pool21Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0336 : BasePool := (.leaf ⟨((-2205, 7290,
    -3210), (7962, 2115, -666), (234, -3270, -7587)), 0, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0337 : BasePool := (.leaf ⟨((-45, 4410, -6990),
    (-5802, -4995, -3114), (-5886, 4890, 3123)), 0, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0338 : BasePool := (.node gPool6p21_pool21Part0336
    gPool6p21_pool21Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0339 : BasePool := (.node gPool6p21_pool21Part0335
    gPool6p21_pool21Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0340 : BasePool := (.leaf ⟨((-1917,
    5106, -6210), (6210, 4995, 2190), (5106, -4158, -4995)), 0, 4, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0341 : BasePool := (.leaf ⟨((-4535, 640,
    6880), (-6784, -1975, -4288), (1312, -8000, 1609)), 1, 3, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0342 : BasePool := (.node gPool6p21_pool21Part0340
    gPool6p21_pool21Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0343 : BasePool := (.leaf ⟨((65, -3640,
    7420), (-6440, -4673, -2236), (5180, -5764, -2873)), 2, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0344 : BasePool := (.leaf ⟨((575, -7640,
    3100), (4904, 2815, 6028), (-6628, 1420, 4729)), 4, 3, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0345 : BasePool := (.node gPool6p21_pool21Part0343
    gPool6p21_pool21Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0346 : BasePool := (.node gPool6p21_pool21Part0342
    gPool6p21_pool21Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0347 : BasePool := (.node gPool6p21_pool21Part0339
    gPool6p21_pool21Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0348 : BasePool := (.node gPool6p21_pool21Part0332
    gPool6p21_pool21Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0349 : BasePool := (.leaf ⟨((5575, 5708, 2156), (6100,
    -5281, -1792), (140, 2800, -7775)), 4, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0350 : BasePool := (.leaf ⟨((2465, 116, -7888), (7540,
    -2465, 2320), (-2320, -7888, -841)), 1, 6, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0351 : BasePool := (.node gPool6p21_pool21Part0349
    gPool6p21_pool21Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0352 : BasePool := (.leaf ⟨((-4365, -6930, -1110), (-630,
    -915, 8190), (-6990, 4410, -45)), 0, 0, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0353 : BasePool := (.leaf ⟨((5215, -4340, -4720), (1780,
    -4865, 6440), (-6160, -5080, -2135)), 2, 0, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0354 : BasePool := (.node gPool6p21_pool21Part0352
    gPool6p21_pool21Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0355 : BasePool := (.node gPool6p21_pool21Part0351
    gPool6p21_pool21Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0356 : BasePool := (.leaf ⟨((-3385, 3380, -6740), (4540,
    -4985, -4780), (-6020, -5660, 185)), 2, 0, 20,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0357 : BasePool := (.leaf ⟨((-1245, -3690, 7290), (6210,
    4365, 3270), (-5310, 5970, 2115)), 0, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0358 : BasePool := (.node gPool6p21_pool21Part0356
    gPool6p21_pool21Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0359 : BasePool := (.leaf ⟨((-2835, 7530, -1890), (2670,
    2835, 7290), (7290, 1890, -3405)), 0, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0360 : BasePool := (.leaf ⟨((1015, -6680, -4760), (1160,
    4865, -6580), (8120, 140, 1535)), 1, 0, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0361 : BasePool := (.node gPool6p21_pool21Part0359
    gPool6p21_pool21Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0362 : BasePool := (.node gPool6p21_pool21Part0358
    gPool6p21_pool21Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0363 : BasePool := (.node gPool6p21_pool21Part0355
    gPool6p21_pool21Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0364 : BasePool := (.leaf ⟨((1145, 860, -8140), (-4340,
    -6905, -1340), (-6940, 4460, -505)),
    1, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0365 : BasePool := (.leaf ⟨((-5345, -1340, 6160), (5060,
    3905, 5240), (-3760, 7160, -1705)), 1, 0,
    14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0366 : BasePool := (.node gPool6p21_pool21Part0364
    gPool6p21_pool21Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0367 : BasePool := (.leaf ⟨((1683, 594, -8070), (-6510,
    4995, -990), (4806, 6558, 1485)), 0, 1,
    12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0368 : BasePool := (.leaf ⟨((-819, 8130, -1242), (4050,
    1485, 7050), (7158, 90, -4131)), 0, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0369 : BasePool := (.node gPool6p21_pool21Part0367
    gPool6p21_pool21Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0370 : BasePool := (.node gPool6p21_pool21Part0366
    gPool6p21_pool21Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0371 : BasePool := (.leaf ⟨((-2115, -3870, 6990), (5970,
    -5571, -1278), (5310, 4722, 4221)), 0, 5,
    7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0372 : BasePool := (.leaf ⟨((-6435, -462, -5166), (-1890,
    7875, 1650), (4830, 2466, -6237)), 0, 5, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0373 : BasePool := (.node gPool6p21_pool21Part0371
    gPool6p21_pool21Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0374 : BasePool := (.leaf ⟨((1485, 5862, -5634), (90,
    5715,
    5970), (8130, -1134, 963)), 0, 5, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0375 : BasePool := (.leaf ⟨((-915, -2898, 7686), (8190,
    -915, 630), (630, 7686, 2973)), 0, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0376 : BasePool := (.node gPool6p21_pool21Part0374
    gPool6p21_pool21Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0377 : BasePool := (.node gPool6p21_pool21Part0373
    gPool6p21_pool21Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0378 : BasePool := (.node gPool6p21_pool21Part0370
    gPool6p21_pool21Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0379 : BasePool := (.node gPool6p21_pool21Part0363
    gPool6p21_pool21Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0380 : BasePool := (.node gPool6p21_pool21Part0348
    gPool6p21_pool21Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0381 : BasePool := (.node gPool6p21_pool21Part0317
    gPool6p21_pool21Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0382 : BasePool := (.leaf ⟨((-1805, 7486, 3002), (5890,
    3325, -4750),
    (-5510, 1102, -6061)), 2, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0383 : BasePool := (.leaf ⟨((-1505, 7040, 4060), (7840,
    2345, -1160),
    (-2140, 3640, -7105)), 3, 0, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0384 : BasePool := (.node gPool6p21_pool21Part0382
    gPool6p21_pool21Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0385 : BasePool := (.leaf ⟨((-5149, 2090, 6118), (-3382,
    5795,
    -4826), (-5510, -5510, -2755)), 2, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0386 : BasePool := (.leaf ⟨((-1235, 5054, -6422), (-7790,
    1235,
    2470), (2470, 6422, 4579)), 3, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0387 : BasePool := (.node gPool6p21_pool21Part0385
    gPool6p21_pool21Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0388 : BasePool := (.node gPool6p21_pool21Part0384
    gPool6p21_pool21Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0389 : BasePool := (.leaf ⟨((-435, 7830, 2610), (7290,
    -861, 3798), (3870, 2502, -6861)), 0, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0390 : BasePool := (.leaf ⟨((5545, -6040, -1040), (-104,
    -1495,
    8128), (-6128, -5440, -1079)), 3, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0391 : BasePool := (.node gPool6p21_pool21Part0389
    gPool6p21_pool21Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0392 : BasePool := (.leaf ⟨((1799, -7268, -3500), (-2300,
    2975, -7360), (7732, 2576, -1375)), 4, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0393 : BasePool := (.leaf ⟨((1235, -8170, 190), (-7790,
    -1235,
    -2470), (2470, 190, -7885)), 2, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0394 : BasePool := (.node gPool6p21_pool21Part0392
    gPool6p21_pool21Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0395 : BasePool := (.node gPool6p21_pool21Part0391
    gPool6p21_pool21Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0396 : BasePool := (.node gPool6p21_pool21Part0388
    gPool6p21_pool21Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0397 : BasePool := (.leaf ⟨((-7239, -3420,
    -2052), (-3420, 3135, 6840), (-2052, 6840, -4161)), 0, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0398 : BasePool := (.leaf ⟨((-6327, 2736,
    -4560), (4560, -855, -6840), (-2736, -7752, -855)), 0, 4, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0399 : BasePool := (.node gPool6p21_pool21Part0397
    gPool6p21_pool21Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0400 : BasePool := (.leaf ⟨((-7801,
    -580, 2668), (-2668, 3335, -7076), (-580, -7540, -3335)), 2, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0401 : BasePool := (.leaf ⟨((-2465, -6380,
    -4640), (2668, -5249, 5800), (-7424, 232, 3625)), 1, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0402 : BasePool := (.node gPool6p21_pool21Part0400
    gPool6p21_pool21Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0403 : BasePool := (.node gPool6p21_pool21Part0399
    gPool6p21_pool21Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0404 : BasePool := (.leaf ⟨((5795, 1634, -5662), (-190,
    -7885, -2470), (-5890, 1862, -5491)), 1, 6, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0405 : BasePool := (.leaf ⟨((-2717, -494, -7790), (-6194,
    -4883, 2470), (-4750, 6650, 1235)), 1, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0406 : BasePool := (.node gPool6p21_pool21Part0404
    gPool6p21_pool21Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0407 : BasePool := (.leaf ⟨((-7965, 2190, 270), (1590,
    4995,
    6390), (1530, 6210, -5235)), 0, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0408 : BasePool := (.leaf ⟨((5715, 2610, -5370), (-90,
    -7395, -3690), (-5970, 2610, -5085)), 0, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0409 : BasePool := (.node gPool6p21_pool21Part0407
    gPool6p21_pool21Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0410 : BasePool := (.node gPool6p21_pool21Part0406
    gPool6p21_pool21Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0411 : BasePool := (.node gPool6p21_pool21Part0403
    gPool6p21_pool21Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0412 : BasePool := (.node gPool6p21_pool21Part0396
    gPool6p21_pool21Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0413 : BasePool := (.leaf ⟨((-5795, -5510, 2090), (-4826,
    2755, -6118), (3382, -5510,
    -5149)), 2, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0414 : BasePool := (.leaf ⟨((7885, 1330, 2090), (190,
    -7277,
    3914), (2470, -3686, -6973)),
    2, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0415 : BasePool := (.node gPool6p21_pool21Part0413
    gPool6p21_pool21Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0416 : BasePool := (.leaf ⟨((-1805, -4978, 6346), (-5890,
    -3629, -4522), (5510, -5510,
    -2755)), 3, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0417 : BasePool := (.leaf ⟨((5715, 4830, -3510), (-2730,
    6435, 4410), (5310, -1890,
    6045)), 0, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0418 : BasePool := (.node gPool6p21_pool21Part0416
    gPool6p21_pool21Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0419 : BasePool := (.node gPool6p21_pool21Part0415
    gPool6p21_pool21Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0420 : BasePool := (.leaf ⟨((-915, -6930, 4410), (630,
    4365,
    6990), (-8190,
    1110, 45)), 0, 0, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0421 : BasePool := (.leaf ⟨((4541, 1862, 6650), (6650,
    -3325, -3610), (1862, 7334,
    -3325)), 1, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0422 : BasePool := (.node gPool6p21_pool21Part0420
    gPool6p21_pool21Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0423 : BasePool := (.leaf ⟨((2335, -6980, 3760), (-3140,
    2785, 7120), (-7280,
    -3440, -1865)), 1, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0424 : BasePool := (.leaf ⟨((-6665, -4280, -2360), (4840,
    -6335, -2180), (-680,
    -3140, 7615)), 1, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0425 : BasePool := (.node gPool6p21_pool21Part0423
    gPool6p21_pool21Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0426 : BasePool := (.node gPool6p21_pool21Part0422
    gPool6p21_pool21Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0427 : BasePool := (.node gPool6p21_pool21Part0419
    gPool6p21_pool21Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0428 : BasePool := (.leaf ⟨((-4735, -6700, -1000),
    (-3500,
    1375, 7360), (-5800, 4640, -3625)), 1, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0429 : BasePool := (.leaf ⟨((2345, -7840, 1160), (-7040,
    -1505,
    4060), (-3640, -2140, -7105)), 1, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0430 : BasePool := (.node gPool6p21_pool21Part0428
    gPool6p21_pool21Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0431 : BasePool := (.leaf ⟨((185, -8260, 220), (1420,
    -185,
    -8140), (8140, 220, 1415)), 2, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0432 : BasePool := (.leaf ⟨((6435, 4410, 2730), (-1890,
    6045, -5310),
    (-4830, 3510, 5715)), 0, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0433 : BasePool := (.node gPool6p21_pool21Part0431
    gPool6p21_pool21Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0434 : BasePool := (.node gPool6p21_pool21Part0430
    gPool6p21_pool21Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0435 : BasePool := (.leaf ⟨((2835, 4230, 6510), (-6030,
    5565,
    -990), (-4890, -4410, 4995)), 0, 0, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0436 : BasePool := (.leaf ⟨((-7965, -1590, -1530),
    (-2190,
    4995,
    6210), (-270, 6390, -5235)), 0, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0437 : BasePool := (.node gPool6p21_pool21Part0435
    gPool6p21_pool21Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0438 : BasePool := (.leaf ⟨((-2115, 5970, -5310), (-3270,
    4365, 6210), (7290, 3690, 1245)), 0, 0, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0439 : BasePool := (.leaf ⟨((6625, 4900, 640), (1700,
    -3265,
    7400), (4640, -5800, -3625)), 1, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0440 : BasePool := (.node gPool6p21_pool21Part0438
    gPool6p21_pool21Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0441 : BasePool := (.node gPool6p21_pool21Part0437
    gPool6p21_pool21Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0442 : BasePool := (.node gPool6p21_pool21Part0434
    gPool6p21_pool21Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0443 : BasePool := (.node gPool6p21_pool21Part0427
    gPool6p21_pool21Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0444 : BasePool := (.node gPool6p21_pool21Part0412
    gPool6p21_pool21Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0445 : BasePool := (.leaf ⟨((-3625, -5800, 4640), (-1000,
    -4735, -6700), (7360, -3500, 1375)), 1, 0, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0446 : BasePool := (.leaf ⟨((5695, 5860, 1240), (5660,
    -4705, -3760), (-1960, 3440, -7255)), 1, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0447 : BasePool := (.node gPool6p21_pool21Part0445
    gPool6p21_pool21Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0448 : BasePool := (.leaf ⟨((6335, 4280, 3140), (4840,
    -6665, -680), (2180, 2360, -7615)), 1, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0449 : BasePool := (.leaf ⟨((3335, 7340, 1820), (-580,
    -1735, 8060), (7540, -3380, -185)), 1, 0, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0450 : BasePool := (.node gPool6p21_pool21Part0448
    gPool6p21_pool21Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0451 : BasePool := (.node gPool6p21_pool21Part0447
    gPool6p21_pool21Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0452 : BasePool := (.leaf ⟨((2349, 7482, -2610), (-4518,
    3501, 5970), (6510, -270, 5085)), 0, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0453 : BasePool := (.leaf ⟨((1971, -8022, -270), (-7722,
    -1971, 2190), (-2190, -270, -7965)), 0, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0454 : BasePool := (.node gPool6p21_pool21Part0452
    gPool6p21_pool21Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0455 : BasePool := (.leaf ⟨((-2925, -1110, 7650), (4350,
    6525, 2610), (-6390, 4950, -1725)), 0, 0, 19,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0456 : BasePool := (.leaf ⟨((7225, 2500, -3140), (-1100,
    -4985, -6500), (-3860, 6100, -4025)), 1, 0, 6,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0457 : BasePool := (.node gPool6p21_pool21Part0455
    gPool6p21_pool21Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0458 : BasePool := (.node gPool6p21_pool21Part0454
    gPool6p21_pool21Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0459 : BasePool := (.node gPool6p21_pool21Part0451
    gPool6p21_pool21Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0460 : BasePool := (.leaf ⟨((1495, 4960, -6440), (-5440,
    -4255, -4540), (-6040,
    5060, 2495)), 1, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0461 : BasePool := (.leaf ⟨((-2425, 140, 7900), (-5860,
    -5575, -1700), (5300, -6100,
    1735)), 2, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0462 : BasePool := (.node gPool6p21_pool21Part0460
    gPool6p21_pool21Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0463 : BasePool := (.leaf ⟨((-505, 1340, 8140), (4460,
    6905,
    -860), (-6940, 4340,
    -1145)), 2, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0464 : BasePool := (.leaf ⟨((5373, 2190, -5886), (4014,
    -7155, 1002), (-4830, -3510,
    -5715)), 0, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0465 : BasePool := (.node gPool6p21_pool21Part0463
    gPool6p21_pool21Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0466 : BasePool := (.node gPool6p21_pool21Part0462
    gPool6p21_pool21Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0467 : BasePool := (.leaf ⟨((-7155, -3510, 2190), (-1002,
    5715, 5886),
    (-4014, 4830, -5373)), 0, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0468 : BasePool := (.leaf ⟨((4509, 6138, -3210), (-5862,
    1341, -5670),
    (-3690, 5370, 5085)), 0, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0469 : BasePool := (.node gPool6p21_pool21Part0467
    gPool6p21_pool21Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0470 : BasePool := (.leaf ⟨((7395, 2142, 3006), (2610,
    1725,
    -7650),
    (-2610, 7794, 867)), 0, 5, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0471 : BasePool := (.leaf ⟨((1485, -7470, -3210), (6450,
    3069, -4158), (4950,
    -1758, 6381)), 0, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0472 : BasePool := (.node gPool6p21_pool21Part0470
    gPool6p21_pool21Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0473 : BasePool := (.node gPool6p21_pool21Part0469
    gPool6p21_pool21Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0474 : BasePool := (.node gPool6p21_pool21Part0466
    gPool6p21_pool21Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0475 : BasePool := (.node gPool6p21_pool21Part0459
    gPool6p21_pool21Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0476 : BasePool := (.leaf ⟨((1245, 3618, -7326),
    (-6210, 5235, 1530), (5310, 5274, 3507)), 0, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0477 : BasePool := (.leaf ⟨((-3405, -6966, -2862),
    (7290, -3837, 666), (-1890, -2250, 7725)), 0, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0478 : BasePool := (.node gPool6p21_pool21Part0476
    gPool6p21_pool21Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0479 : BasePool := (.leaf ⟨((-6525, -4698, 1914),
    (-4890, 4995, -4410), (1350, -4614, -6723)), 0, 6, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0480 : BasePool := (.leaf ⟨((7875, 1890, 1650),
    (-2250, 7725, 1890), (-1110, -2250, 7875)), 0, 0, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0481 : BasePool := (.node gPool6p21_pool21Part0479
    gPool6p21_pool21Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0482 : BasePool := (.node gPool6p21_pool21Part0478
    gPool6p21_pool21Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0483 : BasePool := (.leaf ⟨((-4255,
    -5440, -4540), (4960, 1495, -6440), (5060, -6040, 2495)), 1, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0484 : BasePool := (.leaf ⟨((-6185,
    -2720, -4760), (5440, -3935, -4820), (-680, -6740, 4735)), 1, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0485 : BasePool := (.node gPool6p21_pool21Part0483
    gPool6p21_pool21Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0486 : BasePool := (.leaf ⟨((-1705, -6160, 5240), (-3760,
    5345, 5060), (-7160, -1340, -3905)), 1, 0, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0487 : BasePool := (.leaf ⟨((-1415, 8140, 220), (-220,
    185,
    -8260), (-8140, -1420, 185)), 1, 0, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0488 : BasePool := (.node gPool6p21_pool21Part0486
    gPool6p21_pool21Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0489 : BasePool := (.node gPool6p21_pool21Part0485
    gPool6p21_pool21Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0490 : BasePool := (.node gPool6p21_pool21Part0482
    gPool6p21_pool21Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0491 : BasePool := (.leaf ⟨((2335, 7840, -1180), (6880,
    -2615, -3760), (-3940, 80, -7265)), 2, 0,
    3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0492 : BasePool := (.leaf ⟨((545, -3760, -7340), (8240,
    -55,
    640), (-340, -7360, 3745)), 2, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0493 : BasePool := (.node gPool6p21_pool21Part0491
    gPool6p21_pool21Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0494 : BasePool := (.leaf ⟨((1735, 6100, 5300), (1700,
    -5575, 5860), (7900, -140, -2425)), 2, 0, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0495 : BasePool := (.leaf ⟨((-6905, -4460, 860), (-1340,
    505, -8140), (4340, -6940, -1145)), 2, 0, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0496 : BasePool := (.node gPool6p21_pool21Part0494
    gPool6p21_pool21Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0497 : BasePool := (.node gPool6p21_pool21Part0493
    gPool6p21_pool21Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0498 : BasePool := (.leaf ⟨((-3625, 5800, 4640), (7400,
    3265, 1700), (-640, 4900, -6625)), 3, 0, 5,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0499 : BasePool := (.leaf ⟨((-8095, 640, -1540), (160,
    7895,
    2440), (1660, 2360, -7745)), 3, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0500 : BasePool := (.node gPool6p21_pool21Part0498
    gPool6p21_pool21Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0501 : BasePool := (.leaf ⟨((2335, 6980, 3760), (3140,
    2785,
    -7120), (-7280, 3440, -1865)), 3, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0502 : BasePool := (.leaf ⟨((6579, -4878, 1110), (-3378,
    -2979, 6930), (-3690, -5970, -4365)), 0, 1, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0503 : BasePool := (.node gPool6p21_pool21Part0501
    gPool6p21_pool21Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0504 : BasePool := (.node gPool6p21_pool21Part0500
    gPool6p21_pool21Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0505 : BasePool := (.node gPool6p21_pool21Part0497
    gPool6p21_pool21Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0506 : BasePool := (.node gPool6p21_pool21Part0490
    gPool6p21_pool21Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0507 : BasePool := (.node gPool6p21_pool21Part0475
    gPool6p21_pool21Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0508 : BasePool := (.node gPool6p21_pool21Part0444
    gPool6p21_pool21Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0509 : BasePool := (.node gPool6p21_pool21Part0381
    gPool6p21_pool21Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p21_pool21Part0510 : BasePool := (.node gPool6p21_pool21Part0254
    gPool6p21_pool21Part0509)

/-- Generated certificate root. -/
noncomputable def pool21 : BasePool := gPool6p21_pool21Part0510

theorem pool21_ok : poolValid 19 29 dirs19 dirs29 pool21 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
