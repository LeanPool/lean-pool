/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p36 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool36` for the quad geo pool6p36 case. -/
noncomputable abbrev gPool6p36_pool36_part_0000 : BasePool := (.leaf ⟨((-2465, -6380, 4640), (-3860,
    5215, 5120), (-6880, -640, -4535)), 2, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0001 : BasePool := (.leaf ⟨((3455, -7160, 2260), (-6440,
    -4105, -3160), (3860, -440, -7295)), 4, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0002 : BasePool := (.node gPool6p36_pool36_part_0000
    gPool6p36_pool36_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0003 : BasePool := (.leaf ⟨((-4131, 6642, -2670),
    (3858, -531, -7290), (-6030, -4890, -2835)), 0, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0004 : BasePool := (.leaf ⟨((-2115, 7830, 1590),
    (-7914, -1827, -1530), (-1098, -1914, 7965)), 0, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0005 : BasePool := (.node gPool6p36_pool36_part_0003
    gPool6p36_pool36_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0006 : BasePool := (.node gPool6p36_pool36_part_0002
    gPool6p36_pool36_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0007 : BasePool := (.leaf ⟨((-3501,
    7482, -270), (4518, 2349, 6510), (5970, 2610, -5085)), 0, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0008 : BasePool := (.leaf ⟨((-7101, -1218,
    -4050), (-3618, -2349, 7050), (-2190, 7830, 1485)), 0, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0009 : BasePool := (.node gPool6p36_pool36_part_0007
    gPool6p36_pool36_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0010 : BasePool := (.leaf ⟨((-6003,
    5046, 2610), (630, 4365, -6990), (-5646, -4878, -3555)), 0, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0011 : BasePool := (.leaf ⟨((7293, 1674,
    -3510), (3510, -6045, 4410), (-1674, -5382, -6045)), 0, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0012 : BasePool := (.node gPool6p36_pool36_part_0010
    gPool6p36_pool36_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0013 : BasePool := (.node gPool6p36_pool36_part_0009
    gPool6p36_pool36_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0014 : BasePool := (.node gPool6p36_pool36_part_0006
    gPool6p36_pool36_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0015 : BasePool := (.leaf ⟨((-3699, 7290, 1218), (-1590,
    -2115, 7830), (7218, 3270, 2349)), 0, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0016 : BasePool := (.leaf ⟨((2547, 7470, -2454), (-2946,
    -1485, -7578), (-7290, 3210, 2205)), 0, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0017 : BasePool := (.node gPool6p36_pool36_part_0015
    gPool6p36_pool36_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0018 : BasePool := (.leaf ⟨((6003, -630, 5646), (5046,
    4365,
    -4878), (-2610, 6990, 3555)), 0, 3, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0019 : BasePool := (.leaf ⟨((819, 4050, 7158), (-8130,
    1485,
    90), (-1242, -7050, 4131)), 0, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0020 : BasePool := (.node gPool6p36_pool36_part_0018
    gPool6p36_pool36_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0021 : BasePool := (.node gPool6p36_pool36_part_0017
    gPool6p36_pool36_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0022 : BasePool := (.leaf ⟨((5373, 5886, 2190), (4830,
    -5715, 3510), (4014, -1002, -7155)), 0, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0023 : BasePool := (.leaf ⟨((-4803, 4554, 4950), (4950,
    -1725, 6390), (4554, 6678, -1725)), 0, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0024 : BasePool := (.node gPool6p36_pool36_part_0022
    gPool6p36_pool36_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0025 : BasePool := (.leaf ⟨((-621, -8022, 1890), (-6678,
    -621, -4830), (4830, -1890, -6435)), 0, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0026 : BasePool := (.leaf ⟨((-3501, -4182, -6210), (2682,
    -7101, 3270), (-6990, -630, 4365)), 0, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0027 : BasePool := (.node gPool6p36_pool36_part_0025
    gPool6p36_pool36_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0028 : BasePool := (.node gPool6p36_pool36_part_0024
    gPool6p36_pool36_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0029 : BasePool := (.node gPool6p36_pool36_part_0021
    gPool6p36_pool36_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0030 : BasePool := (.node gPool6p36_pool36_part_0014
    gPool6p36_pool36_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0031 : BasePool := (.leaf ⟨((-6531, -3042, 4050), (5058,
    -4269, 4950), (270, 6390, 5235)),
    0, 4, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0032 : BasePool := (.leaf ⟨((3555, 5646, 4878), (2610,
    -6003, 5046), (6990, -630, -4365)), 0, 5,
    15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0033 : BasePool := (.node gPool6p36_pool36_part_0031
    gPool6p36_pool36_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0034 : BasePool := (.leaf ⟨((-7875, -2238, 1134), (-1890,
    2835, -7530), (1650, -7434, -3213)), 0,
    6, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0035 : BasePool := (.leaf ⟨((2785, -6940, -3520), (-7580,
    -3265, 440), (-1760, 3080, -7465)), 4, 0,
    9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0036 : BasePool := (.node gPool6p36_pool36_part_0034
    gPool6p36_pool36_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0037 : BasePool := (.node gPool6p36_pool36_part_0033
    gPool6p36_pool36_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0038 : BasePool := (.leaf ⟨((-8135, -340, -1420), (1180,
    -6265, -5260), (-860, -5380,
    6215)), 4, 0, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0039 : BasePool := (.leaf ⟨((-5571, -1278, -5970), (4722,
    4221, -5310), (3870, -6990,
    -2115)), 0, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0040 : BasePool := (.node gPool6p36_pool36_part_0038
    gPool6p36_pool36_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0041 : BasePool := (.leaf ⟨((3699, -7218, 1590), (-1218,
    -2349, -7830), (7290,
    3270, -2115)), 0, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0042 : BasePool := (.leaf ⟨((4509, -6138, -3210), (5862,
    1341, 5670), (-3690, -5370,
    5085)), 0, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0043 : BasePool := (.node gPool6p36_pool36_part_0041
    gPool6p36_pool36_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0044 : BasePool := (.node gPool6p36_pool36_part_0040
    gPool6p36_pool36_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0045 : BasePool := (.node gPool6p36_pool36_part_0037
    gPool6p36_pool36_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0046 : BasePool := (.leaf ⟨((5613, -6066, 90), (-6030,
    -5565,
    990), (-666, -738, -8205)), 0, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0047 : BasePool := (.leaf ⟨((-1917, -5106, -6210),
    (-6210,
    4995,
    -2190), (5106, 4158, -4995)), 0, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0048 : BasePool := (.node gPool6p36_pool36_part_0046
    gPool6p36_pool36_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0049 : BasePool := (.leaf ⟨((-8205, -990, 90), (-846,
    7347,
    3690), (-522, 3654, -7395)), 0, 1, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0050 : BasePool := (.leaf ⟨((-2115, 6990, -3870), (-7218,
    45, 4026),
    (3426, 4410, 6093)), 0, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0051 : BasePool := (.node gPool6p36_pool36_part_0049
    gPool6p36_pool36_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0052 : BasePool := (.node gPool6p36_pool36_part_0048
    gPool6p36_pool36_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0053 : BasePool := (.leaf ⟨((963, -8130, 1134), (-5634,
    -1485,
    -5862), (5970, -90, -5715)), 0, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0054 : BasePool := (.leaf ⟨((-2547, 7290, -2946), (-2454,
    2205, 7578),
    (7470, 3210, 1485)), 0, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0055 : BasePool := (.node gPool6p36_pool36_part_0053
    gPool6p36_pool36_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0056 : BasePool := (.leaf ⟨((-8109, -1530, -462), (-1590,
    7965, 1530),
    (162, 1590, -8109)), 0, 2, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0057 : BasePool := (.leaf ⟨((6435, 1890, 4830), (462,
    -7875,
    2466), (5166,
    -1650, -6237)), 0, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0058 : BasePool := (.node gPool6p36_pool36_part_0056
    gPool6p36_pool36_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0059 : BasePool := (.node gPool6p36_pool36_part_0055
    gPool6p36_pool36_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0060 : BasePool := (.node gPool6p36_pool36_part_0052
    gPool6p36_pool36_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0061 : BasePool := (.node gPool6p36_pool36_part_0045
    gPool6p36_pool36_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0062 : BasePool := (.node gPool6p36_pool36_part_0030
    gPool6p36_pool36_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0063 : BasePool := (.leaf ⟨((-1485, -90,
    -8130), (-5862, -5715, 1134), (-5634, 5970, 963)), 0, 2, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0064 : BasePool := (.leaf ⟨((7101, 3270, -2682),
    (630, 4365, 6990), (4182, -6210, 3501)), 0, 2, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0065 : BasePool := (.node gPool6p36_pool36_part_0063
    gPool6p36_pool36_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0066 : BasePool := (.leaf ⟨((-4365, 6210, -3270),
    (-2562, -4995, -6066), (-6534, -2190, 4563)), 0, 2, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0067 : BasePool := (.leaf ⟨((-4077, -4950, -5214),
    (1914, -6525, 4698), (-6930, 1110, 4365)), 0, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0068 : BasePool := (.node gPool6p36_pool36_part_0066
    gPool6p36_pool36_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0069 : BasePool := (.node gPool6p36_pool36_part_0065
    gPool6p36_pool36_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0070 : BasePool := (.leaf ⟨((-3501, 5970,
    4518), (270, 5085, -6510), (-7482, -2610, -2349)), 0, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0071 : BasePool := (.leaf ⟨((-3507, -4230,
    -6174), (-2826, -5565, 5418), (-6930, 4410, 915)), 0, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0072 : BasePool := (.node gPool6p36_pool36_part_0070
    gPool6p36_pool36_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0073 : BasePool := (.leaf ⟨((4995,
    6210, 2190), (-2562, 4365, -6534), (-6066, 3270, 4563)), 0, 3, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0074 : BasePool := (.leaf ⟨((-3, 7830,
    -2646), (8154, 435, 1278), (1350, -2610, -7725)), 0, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0075 : BasePool := (.node gPool6p36_pool36_part_0073
    gPool6p36_pool36_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0076 : BasePool := (.node gPool6p36_pool36_part_0072
    gPool6p36_pool36_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0077 : BasePool := (.node gPool6p36_pool36_part_0069
    gPool6p36_pool36_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0078 : BasePool := (.leaf ⟨((1725, 6390, 4950), (-6678,
    -1725, 4554), (4554, -4950, 4803)), 0, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0079 : BasePool := (.leaf ⟨((6531, 2142, 4590), (-2142,
    -5619, 5670), (4590, -5670, -3885)), 0, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0080 : BasePool := (.node gPool6p36_pool36_part_0078
    gPool6p36_pool36_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0081 : BasePool := (.leaf ⟨((-6093, -4026, 3870), (-4410,
    -45, -6990), (3426, -7218, -2115)), 0, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0082 : BasePool := (.leaf ⟨((-4077, -5214, 4950), (-6930,
    4365, -1110), (-1914, -4698, -6525)), 0, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0083 : BasePool := (.node gPool6p36_pool36_part_0081
    gPool6p36_pool36_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0084 : BasePool := (.node gPool6p36_pool36_part_0080
    gPool6p36_pool36_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0085 : BasePool := (.leaf ⟨((-819, -7758, -2730), (-6942,
    -819, 4410), (-4410, 2730, -6435)), 0, 4, 10,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0086 : BasePool := (.leaf ⟨((8205, -90, -990), (666,
    -5613,
    6030), (-738, -6066, -5565)), 0, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0087 : BasePool := (.node gPool6p36_pool36_part_0085
    gPool6p36_pool36_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0088 : BasePool := (.leaf ⟨((6525, 3858, 3294), (-2610,
    7155, -3210), (-4350, 1494, 6867)), 0, 5, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0089 : BasePool := (.leaf ⟨((-5565, -6066, -738), (-6030,
    5613, -666), (990, 90, -8205)), 0, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0090 : BasePool := (.node gPool6p36_pool36_part_0088
    gPool6p36_pool36_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0091 : BasePool := (.node gPool6p36_pool36_part_0087
    gPool6p36_pool36_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0092 : BasePool := (.node gPool6p36_pool36_part_0084
    gPool6p36_pool36_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0093 : BasePool := (.node gPool6p36_pool36_part_0077
    gPool6p36_pool36_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0094 : BasePool := (.leaf ⟨((-4995, -6462, 1266), (-6510,
    5085, 270), (-990, -834,
    -8163)), 0, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0095 : BasePool := (.leaf ⟨((-7725, -666, -2862), (2250,
    3837, -6966), (1890, -7290,
    -3405)), 0, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0096 : BasePool := (.node gPool6p36_pool36_part_0094
    gPool6p36_pool36_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0097 : BasePool := (.leaf ⟨((2835, -7290, -2670), (-7158,
    -3555, 2106), (-3006,
    1590, -7533)), 0, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0098 : BasePool := (.leaf ⟨((8109, 1590, 162), (-1530,
    7965,
    -1590), (-462, 1530,
    8109)), 0, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0099 : BasePool := (.node gPool6p36_pool36_part_0097
    gPool6p36_pool36_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0100 : BasePool := (.node gPool6p36_pool36_part_0096
    gPool6p36_pool36_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0101 : BasePool := (.leaf ⟨((-621, 1890, 8022), (4830,
    -6435, 1890),
    (6678, 4830, -621)), 0, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0102 : BasePool := (.leaf ⟨((8109, -162, 1590), (462,
    8109,
    -1530), (-1530,
    1590, 7965)), 0, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0103 : BasePool := (.node gPool6p36_pool36_part_0101
    gPool6p36_pool36_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0104 : BasePool := (.leaf ⟨((5473, 3364, 5200), (-5564,
    -377, 6100), (2720,
    -7540, 2015)), 1, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0105 : BasePool := (.leaf ⟨((71, 5828, -5860), (8060,
    -1345,
    -1240), (-1828, -5704,
    -5695)), 1, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0106 : BasePool := (.node gPool6p36_pool36_part_0104
    gPool6p36_pool36_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0107 : BasePool := (.node gPool6p36_pool36_part_0103
    gPool6p36_pool36_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0108 : BasePool := (.node gPool6p36_pool36_part_0100
    gPool6p36_pool36_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0109 : BasePool := (.leaf ⟨((1975, -8000, 640), (4288,
    1609,
    6880), (-6784, -1312, 4535)), 1, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0110 : BasePool := (.leaf ⟨((833, -6856, -4540), (-3544,
    -4417,
    6020), (-7420, 1340, -3385)), 1, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0111 : BasePool := (.node gPool6p36_pool36_part_0109
    gPool6p36_pool36_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0112 : BasePool := (.leaf ⟨((4423, -6836, 1420), (-2836,
    -223, 7760), (-6380, -4640, -2465)), 1, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0113 : BasePool := (.leaf ⟨((4105, -7160, -440), (-6392,
    -3881, 3520), (-3256, -1408, -7465)), 1, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0114 : BasePool := (.node gPool6p36_pool36_part_0112
    gPool6p36_pool36_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0115 : BasePool := (.node gPool6p36_pool36_part_0111
    gPool6p36_pool36_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0116 : BasePool := (.leaf ⟨((-5887, -3316,
    4760), (-116, -6713, -4820), (5800, -3500, 4735)), 1, 1, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0117 : BasePool := (.leaf ⟨((-1193, 8176,
    -200), (-976, -343, -8200), (-8120, -1160, 1015)), 1, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0118 : BasePool := (.node gPool6p36_pool36_part_0116
    gPool6p36_pool36_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0119 : BasePool := (.leaf ⟨((-6815,
    -3620, -2960), (4292, -6919, -1420), (-1856, -2708, 7585)), 1, 1, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0120 : BasePool := (.leaf ⟨((-4087,
    -3016, -6520), (584, 7337, -3760), (7160, -2320, -3415)), 1, 1, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0121 : BasePool := (.node gPool6p36_pool36_part_0119
    gPool6p36_pool36_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0122 : BasePool := (.node gPool6p36_pool36_part_0118
    gPool6p36_pool36_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0123 : BasePool := (.node gPool6p36_pool36_part_0115
    gPool6p36_pool36_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0124 : BasePool := (.node gPool6p36_pool36_part_0108
    gPool6p36_pool36_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0125 : BasePool := (.node gPool6p36_pool36_part_0093
    gPool6p36_pool36_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0126 : BasePool := (.node gPool6p36_pool36_part_0062
    gPool6p36_pool36_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0127 : BasePool := (.leaf ⟨((-2759, -4460, 6388), (-2612,
    -5855, -5216), (7340,
    -3760, 545)), 1, 2, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0128 : BasePool := (.leaf ⟨((-4927, 6500, -1336), (-5660,
    -4985, -3380), (-3464,
    -1100, 7423)), 1, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0129 : BasePool := (.node gPool6p36_pool36_part_0127
    gPool6p36_pool36_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0130 : BasePool := (.leaf ⟨((-2135, -7640, 2320), (7336,
    -2825, -2552),
    (3152, 1400, 7511)), 1, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0131 : BasePool := (.leaf ⟨((-4567, -6880, 344), (6880,
    -4535, 640), (-344,
    640, 8233)), 1, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0132 : BasePool := (.node gPool6p36_pool36_part_0130
    gPool6p36_pool36_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0133 : BasePool := (.node gPool6p36_pool36_part_0129
    gPool6p36_pool36_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0134 : BasePool := (.leaf ⟨((-3713, -6740, 3016), (-20,
    3385, 7540),
    (-7384, 3380, -1537)), 1, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0135 : BasePool := (.leaf ⟨((6881, 800, 4508), (-592,
    8225,
    -556), (-4540,
    140, 6905)), 1, 2, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0136 : BasePool := (.node gPool6p36_pool36_part_0134
    gPool6p36_pool36_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0137 : BasePool := (.leaf ⟨((5335, -5960, 2080), (3256,
    265,
    -7592), (5408,
    5720, 2519)), 1, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0138 : BasePool := (.leaf ⟨((-2233, -7900, 956), (-4060,
    1985, 6920), (-6844, 1400,
    -4417)), 1, 2, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0139 : BasePool := (.node gPool6p36_pool36_part_0137
    gPool6p36_pool36_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0140 : BasePool := (.node gPool6p36_pool36_part_0136
    gPool6p36_pool36_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0141 : BasePool := (.node gPool6p36_pool36_part_0133
    gPool6p36_pool36_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0142 : BasePool := (.leaf ⟨((6583, 2080, -4544), (4640,
    -5335,
    4280), (-1856, -5960, -5417)), 1, 3, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0143 : BasePool := (.leaf ⟨((-1271, -8120, -872), (7928,
    -1015,
    -2104), (1960, -1160, 7945)), 1, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0144 : BasePool := (.node gPool6p36_pool36_part_0142
    gPool6p36_pool36_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0145 : BasePool := (.leaf ⟨((-7175, -140, -4100), (4084,
    -1025, -7112), (-388, -8200, 959)), 1, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0146 : BasePool := (.leaf ⟨((4729, 4060, 5428), (1628,
    -7105,
    3896), (6580, -1160, -4865)), 1, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0147 : BasePool := (.node gPool6p36_pool36_part_0145
    gPool6p36_pool36_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0148 : BasePool := (.node gPool6p36_pool36_part_0144
    gPool6p36_pool36_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0149 : BasePool := (.leaf ⟨((-503, 8200, 904), (-5960,
    265, -5720), (-5704, -1000, 5897)), 1, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0150 : BasePool := (.leaf ⟨((2873, 5180, -5764), (7420,
    -65,
    3640), (2236, -6440, -4673)), 1, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0151 : BasePool := (.node gPool6p36_pool36_part_0149
    gPool6p36_pool36_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0152 : BasePool := (.leaf ⟨((-2593, -4780, 6224), (-7540,
    3335, -580), (-2176, -5860, -5407)), 1, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0153 : BasePool := (.leaf ⟨((-3455, 4840, 5740), (56,
    6335,
    -5308), (-7508, -2180, -2681)), 1, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0154 : BasePool := (.node gPool6p36_pool36_part_0152
    gPool6p36_pool36_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0155 : BasePool := (.node gPool6p36_pool36_part_0151
    gPool6p36_pool36_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0156 : BasePool := (.node gPool6p36_pool36_part_0148
    gPool6p36_pool36_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0157 : BasePool := (.node gPool6p36_pool36_part_0141
    gPool6p36_pool36_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0158 : BasePool := (.leaf ⟨((5063,
    3500, 5516), (3220, 4735, -5960), (-5684, 5800, 1537)), 1, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0159 : BasePool := (.leaf ⟨((-5887, -5800,
    116), (-3080, 3265, 6940), (-4916, 4900, -4487)), 1, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0160 : BasePool := (.node gPool6p36_pool36_part_0158
    gPool6p36_pool36_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0161 : BasePool := (.leaf ⟨((7199, 860,
    3968), (-1532, -6905, 4276), (3760, -4460, -5855)), 1, 3, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0162 : BasePool := (.leaf ⟨((4865, 140, 6680),
    (-4876, -5575, 3668), (4568, -6100, -3199)), 1, 3, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0163 : BasePool := (.node gPool6p36_pool36_part_0161
    gPool6p36_pool36_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0164 : BasePool := (.node gPool6p36_pool36_part_0160
    gPool6p36_pool36_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0165 : BasePool := (.leaf ⟨((-97,
    -7120, 4196), (2720, 3935, 6740), (-7804, 1460, 2297)), 1, 3, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0166 : BasePool := (.leaf ⟨((-1823, -8036,
    640), (-7364, 1927, 3220), (-3280, 140, -7585)), 1, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0167 : BasePool := (.node gPool6p36_pool36_part_0165
    gPool6p36_pool36_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0168 : BasePool := (.leaf ⟨((-5057, -1124,
    -6440), (476, 8057, -1780), (6520, -1460, -4865)), 1, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0169 : BasePool := (.leaf ⟨((-8135, -20, -1460),
    (-1268, -4001, 7120), (-724, 7232, 3935)), 1, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0170 : BasePool := (.node gPool6p36_pool36_part_0168
    gPool6p36_pool36_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0171 : BasePool := (.node gPool6p36_pool36_part_0167
    gPool6p36_pool36_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0172 : BasePool := (.node gPool6p36_pool36_part_0164
    gPool6p36_pool36_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0173 : BasePool := (.leaf ⟨((-1289, 8152, -440), (4120,
    265,
    -7160), (-7048, -1336, -4105)), 1, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0174 : BasePool := (.leaf ⟨((7679, 2828, 1160), (3020,
    -6535, -4060), (-472, 4196, -7105)), 1, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0175 : BasePool := (.node gPool6p36_pool36_part_0173
    gPool6p36_pool36_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0176 : BasePool := (.leaf ⟨((553, 6496, 5080), (3104,
    4553,
    -6160), (-7640, 2320, -2135)), 1, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0177 : BasePool := (.leaf ⟨((4193,
    -7024, -1180), (5824, 2593, 5260), (-4100, -3500, 6265)), 1, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0178 : BasePool := (.node gPool6p36_pool36_part_0176
    gPool6p36_pool36_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0179 : BasePool := (.node gPool6p36_pool36_part_0175
    gPool6p36_pool36_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0180 : BasePool := (.leaf ⟨((5897, 4904, 3080), (4504,
    -6647, 1960), (3640, 280, -7415)), 1, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0181 : BasePool := (.leaf ⟨((2047,
    5704, 5620), (-2696, 5953, -5060), (-7540, -580, 3335)), 1, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0182 : BasePool := (.node gPool6p36_pool36_part_0180
    gPool6p36_pool36_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0183 : BasePool := (.leaf ⟨((-2689, 6152, 4820), (-6280,
    -4735, 2540), (4652, -2836, 6215)), 1, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0184 : BasePool := (.leaf ⟨((3455, -4840, -5740), (-7192,
    -319, -4060), (2156, 6692, -4345)), 1, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0185 : BasePool := (.node gPool6p36_pool36_part_0183
    gPool6p36_pool36_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0186 : BasePool := (.node gPool6p36_pool36_part_0182
    gPool6p36_pool36_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0187 : BasePool := (.node gPool6p36_pool36_part_0179
    gPool6p36_pool36_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0188 : BasePool := (.node gPool6p36_pool36_part_0172
    gPool6p36_pool36_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0189 : BasePool := (.node gPool6p36_pool36_part_0157
    gPool6p36_pool36_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0190 : BasePool := (.leaf ⟨((6049, 2668, 4960), (5620,
    -3335, -5060), (368, 7076,
    -4255)), 1, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0191 : BasePool := (.leaf ⟨((-3071, -4172, -6440), (-140,
    -6905, 4540), (-7672, 1796,
    2495)), 1, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0192 : BasePool := (.node gPool6p36_pool36_part_0190
    gPool6p36_pool36_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0193 : BasePool := (.leaf ⟨((2785, -7580, -1760), (-1348,
    -2311, 7820), (-7664,
    -2348, -2015)), 1, 4, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0194 : BasePool := (.leaf ⟨((-3415, 7472, -904), (7120,
    3529, 2272), (2440, 160,
    -7895)), 1, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0195 : BasePool := (.node gPool6p36_pool36_part_0193
    gPool6p36_pool36_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0196 : BasePool := (.node gPool6p36_pool36_part_0192
    gPool6p36_pool36_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0197 : BasePool := (.leaf ⟨((4295, 4124, 5732), (-5860,
    5825, 200),
    (-3940, -4168, 5951)), 1, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0198 : BasePool := (.leaf ⟨((385, -812, -8216), (6380,
    -5191, 812), (-5240,
    -6380, 385)), 1, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0199 : BasePool := (.node gPool6p36_pool36_part_0197
    gPool6p36_pool36_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0200 : BasePool := (.leaf ⟨((3415, 2440, 7120), (6920,
    2057,
    -4024), (-2960,
    7624, -1193)), 1, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0201 : BasePool := (.leaf ⟨((7615, 3196, 328), (-3140,
    7225,
    2500), (680, -2428,
    7871)), 1, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0202 : BasePool := (.node gPool6p36_pool36_part_0200
    gPool6p36_pool36_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0203 : BasePool := (.node gPool6p36_pool36_part_0199
    gPool6p36_pool36_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0204 : BasePool := (.node gPool6p36_pool36_part_0196
    gPool6p36_pool36_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0205 : BasePool := (.leaf ⟨((-5855, -2612, -5216),
    (-4460,
    -2759,
    6388), (-3760, 7340, 545)), 1, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0206 : BasePool := (.leaf ⟨((-5215, 5996, -2272), (4340,
    1145, -6940),
    (-4720, -5572, -3871)), 1, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0207 : BasePool := (.node gPool6p36_pool36_part_0205
    gPool6p36_pool36_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0208 : BasePool := (.leaf ⟨((-265, 7160, -4120), (-8200,
    -727,
    -736), (-1000, 4064, 7127)), 1, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0209 : BasePool := (.leaf ⟨((4295, 5564, -4348), (-3940,
    -2335,
    -6880), (-5860, 5648, 1439)), 1, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0210 : BasePool := (.node gPool6p36_pool36_part_0208
    gPool6p36_pool36_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0211 : BasePool := (.node gPool6p36_pool36_part_0207
    gPool6p36_pool36_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0212 : BasePool := (.leaf ⟨((-5545, 6128, 104),
    (-1040, -1079, 8128), (6040, 5440, 1495)), 1, 5, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0213 : BasePool := (.leaf ⟨((1415, -8140, -220),
    (-6380, -1247, 5104), (-5060, -704, -6497)), 1, 5, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0214 : BasePool := (.node gPool6p36_pool36_part_0212
    gPool6p36_pool36_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0215 : BasePool := (.leaf ⟨((-5825, -4124,
    4168), (-5860, 4295, -3940), (-200, -5732, -5951)), 1, 5, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0216 : BasePool := (.leaf ⟨((2015, 2348,
    7664), (7820, -2311, -1348), (1760, 7580, -2785)), 1, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0217 : BasePool := (.node gPool6p36_pool36_part_0215
    gPool6p36_pool36_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0218 : BasePool := (.node gPool6p36_pool36_part_0214
    gPool6p36_pool36_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0219 : BasePool := (.node gPool6p36_pool36_part_0211
    gPool6p36_pool36_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0220 : BasePool := (.node gPool6p36_pool36_part_0204
    gPool6p36_pool36_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0221 : BasePool := (.leaf ⟨((1345, 3844, 7192), (-8060,
    1735, 580), (-1240, -7108, 4031)), 1, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0222 : BasePool := (.leaf ⟨((3415, -7160, 2320), (-6520,
    -4087, -3016), (3760, -584, -7337)), 1, 5, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0223 : BasePool := (.node gPool6p36_pool36_part_0221
    gPool6p36_pool36_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0224 : BasePool := (.leaf ⟨((6535, 3052, 4036), (-4820,
    5761, 3448), (-1540, -5080, 6335)), 1, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0225 : BasePool := (.leaf ⟨((-2015, 6700, -4400), (500,
    -4423, -6964), (-8000, -1964, 673)), 1, 5, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0226 : BasePool := (.node gPool6p36_pool36_part_0224
    gPool6p36_pool36_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0227 : BasePool := (.node gPool6p36_pool36_part_0223
    gPool6p36_pool36_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0228 : BasePool := (.leaf ⟨((2815, -7160, -3020), (-7640,
    -3137, 316), (-1420, 2684, -7687)), 1, 6,
    1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0229 : BasePool := (.leaf ⟨((1375, -8144, -308), (-7360,
    -1375, 3500), (-3500, -308, -7481)), 1, 6, 1,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0230 : BasePool := (.node gPool6p36_pool36_part_0228
    gPool6p36_pool36_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0231 : BasePool := (.leaf ⟨((-4735, 6152, -2836), (6280,
    2689, -4652), (-2540, -4820, -6215)), 1, 6,
    2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0232 : BasePool := (.leaf ⟨((3385, 4540, -6020), (-7420,
    833, -3544), (-1340, 6856, 4417)), 1, 6, 5,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0233 : BasePool := (.node gPool6p36_pool36_part_0231
    gPool6p36_pool36_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0234 : BasePool := (.node gPool6p36_pool36_part_0230
    gPool6p36_pool36_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0235 : BasePool := (.node gPool6p36_pool36_part_0227
    gPool6p36_pool36_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0236 : BasePool := (.leaf ⟨((5335, 1144, 6208), (-5240,
    5335, 3520), (-3520, -6208,
    4169)), 1, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0237 : BasePool := (.leaf ⟨((4735, 6700, 1000), (2540,
    -2887, 7316), (6280, -3884, -3713)),
    1, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0238 : BasePool := (.node gPool6p36_pool36_part_0236
    gPool6p36_pool36_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0239 : BasePool := (.leaf ⟨((-6185, 160, -5480), (-4640,
    -4553, 5104), (-2920, 6896,
    3497)), 1, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0240 : BasePool := (.leaf ⟨((65, 6104, -5572), (-6440,
    -3455, -3860), (-5180, 4372,
    4729)), 1, 6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0241 : BasePool := (.node gPool6p36_pool36_part_0239
    gPool6p36_pool36_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0242 : BasePool := (.node gPool6p36_pool36_part_0238
    gPool6p36_pool36_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0243 : BasePool := (.leaf ⟨((185, 8060, 1820), (-8060,
    577,
    -1736),
    (-1820, -1736, 7873)), 1, 6, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0244 : BasePool := (.leaf ⟨((-5575, 4964, 3548), (-5860,
    -5695, -1240),
    (1700, -3352, 7361)), 1, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0245 : BasePool := (.node gPool6p36_pool36_part_0243
    gPool6p36_pool36_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0246 : BasePool := (.leaf ⟨((2425, -6404, -4628), (5860,
    4705,
    -3440), (5300, -2272, 5921)), 1, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0247 : BasePool := (.leaf ⟨((6535, 4852, -1436), (4780,
    -6689,
    -848), (-1660, -160, -8095)), 1, 6, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0248 : BasePool := (.node gPool6p36_pool36_part_0246
    gPool6p36_pool36_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0249 : BasePool := (.node gPool6p36_pool36_part_0245
    gPool6p36_pool36_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0250 : BasePool := (.node gPool6p36_pool36_part_0242
    gPool6p36_pool36_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0251 : BasePool := (.node gPool6p36_pool36_part_0235
    gPool6p36_pool36_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0252 : BasePool := (.node gPool6p36_pool36_part_0220
    gPool6p36_pool36_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0253 : BasePool := (.node gPool6p36_pool36_part_0189
    gPool6p36_pool36_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0254 : BasePool := (.node gPool6p36_pool36_part_0126
    gPool6p36_pool36_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0255 : BasePool := (.leaf ⟨((-2465, -5792, 5356), (-2320,
    -4831, -6292), (7540, -3380, -185)), 1, 6, 16,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0256 : BasePool := (.leaf ⟨((-5215, -6304, 1172), (-6160,
    5345, 1340), (-1780, -28, -8071)), 1, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0257 : BasePool := (.node gPool6p36_pool36_part_0255
    gPool6p36_pool36_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0258 : BasePool := (.leaf ⟨((6199, 4432, 3200), (-3760,
    -55,
    7360), (3968, -6976, 1975)), 2, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0259 : BasePool := (.leaf ⟨((1111, -7952, -1960), (7280,
    1865, -3440), (3752, -1264, 7255)), 2, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0260 : BasePool := (.node gPool6p36_pool36_part_0258
    gPool6p36_pool36_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0261 : BasePool := (.node gPool6p36_pool36_part_0257
    gPool6p36_pool36_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0262 : BasePool := (.leaf ⟨((1015, -6680, 4760), (-7192,
    -3031, -2720), (3944, -3808, -6185)), 2,
    1, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0263 : BasePool := (.leaf ⟨((4487, 116, 6940), (4916,
    -5887,
    -3080), (4900, 5800, -3265)), 2, 1, 13,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0264 : BasePool := (.node gPool6p36_pool36_part_0262
    gPool6p36_pool36_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0265 : BasePool := (.leaf ⟨((5761, 3448, 4820), (5080,
    -6335, -1540), (3052, 4036, -6535)), 2, 1, 13,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0266 : BasePool := (.leaf ⟨((5335, 2080, 5960), (-5408,
    -2519, 5720), (3256, -7592, -265)), 2, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0267 : BasePool := (.node gPool6p36_pool36_part_0265
    gPool6p36_pool36_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0268 : BasePool := (.node gPool6p36_pool36_part_0264
    gPool6p36_pool36_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0269 : BasePool := (.node gPool6p36_pool36_part_0261
    gPool6p36_pool36_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0270 : BasePool := (.leaf ⟨((-6905, -140, -4540), (-4172,
    -3071, 6440), (-1796, 7672,
    2495)), 2, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0271 : BasePool := (.leaf ⟨((-5369, -6092, -1540),
    (-6220,
    4865, 2440), (-892, 2744,
    -7745)), 2, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0272 : BasePool := (.node gPool6p36_pool36_part_0270
    gPool6p36_pool36_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0273 : BasePool := (.leaf ⟨((5033, -5800, -3056), (5080,
    1015, 6440), (-4144,
    -5800, 4183)), 2, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0274 : BasePool := (.leaf ⟨((-287, 8260, -16), (-5660,
    -185,
    6020), (6016, 220,
    5663)), 2, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0275 : BasePool := (.node gPool6p36_pool36_part_0273
    gPool6p36_pool36_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0276 : BasePool := (.node gPool6p36_pool36_part_0272
    gPool6p36_pool36_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0277 : BasePool := (.leaf ⟨((-5417, -4280, 4544), (5960,
    -5335, 2080),
    (1856, 4640, 6583)), 2, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0278 : BasePool := (.leaf ⟨((505, -1340, -8140), (2876,
    -7615, 1432), (-7732,
    -2920, 1)), 2, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0279 : BasePool := (.node gPool6p36_pool36_part_0277
    gPool6p36_pool36_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0280 : BasePool := (.leaf ⟨((-7865, -2540, 20), (-2444,
    7585, 2192), (-692,
    2080, -7969)), 2, 3, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0281 : BasePool := (.leaf ⟨((-3385, -7540, -20), (-5524,
    2465, 5632), (-5132, 2320,
    -6049)), 2, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0282 : BasePool := (.node gPool6p36_pool36_part_0280
    gPool6p36_pool36_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0283 : BasePool := (.node gPool6p36_pool36_part_0279
    gPool6p36_pool36_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0284 : BasePool := (.node gPool6p36_pool36_part_0276
    gPool6p36_pool36_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0285 : BasePool := (.node gPool6p36_pool36_part_0269
    gPool6p36_pool36_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0286 : BasePool := (.leaf ⟨((377, -7540, 3364), (5260,
    2815, 5720), (-6364, 1880, 4927)), 2, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0287 : BasePool := (.leaf ⟨((-7169, -3020, 2792), (-4108,
    4985,
    -5156), (200, -5860, -5825)), 2, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0288 : BasePool := (.node gPool6p36_pool36_part_0286
    gPool6p36_pool36_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0289 : BasePool := (.leaf ⟨((1537, 5800, 5684), (-5960,
    4735, -3220), (-5516, -3500, 5063)), 2, 3, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0290 : BasePool := (.leaf ⟨((199, -5060, -6532), (-6532,
    3905, -3224), (5060, 5240, -3905)), 2, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0291 : BasePool := (.node gPool6p36_pool36_part_0289
    gPool6p36_pool36_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0292 : BasePool := (.node gPool6p36_pool36_part_0288
    gPool6p36_pool36_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0293 : BasePool := (.leaf ⟨((2297, 6740,
    -4196), (1460, 3935, 7120), (7804, -2720, -97)), 2, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0294 : BasePool := (.leaf ⟨((-3041, 7360, -2212),
    (5488, 3745, 4916), (5380, 340, -6265)), 2, 3, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0295 : BasePool := (.node gPool6p36_pool36_part_0293
    gPool6p36_pool36_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0296 : BasePool := (.leaf ⟨((-7895, -2360, -640),
    (1336, -5975, 5552), (-2048, 5200, 6089)), 2, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0297 : BasePool := (.leaf ⟨((-545, -7340, -3760),
    (6388, -2759, 4460), (-5216, -2612, 5855)), 2, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0298 : BasePool := (.node gPool6p36_pool36_part_0296
    gPool6p36_pool36_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0299 : BasePool := (.node gPool6p36_pool36_part_0295
    gPool6p36_pool36_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0300 : BasePool := (.node gPool6p36_pool36_part_0292
    gPool6p36_pool36_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0301 : BasePool := (.leaf ⟨((-6401, -5132, -1000),
    (-1420,
    185, 8140), (-5032, 6476, -1025)), 2, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0302 : BasePool := (.leaf ⟨((2873, -5764, -5180), (2236,
    -4673, 6440), (-7420, -3640, -65)), 2, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0303 : BasePool := (.node gPool6p36_pool36_part_0301
    gPool6p36_pool36_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0304 : BasePool := (.leaf ⟨((-1705, -6160, -5240),
    (-3472,
    -4279, 6160), (-7304, 3472, -1705)), 2, 4, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0305 : BasePool := (.leaf ⟨((-4927, -3364, -5720),
    (-6364,
    377, 5260), (-1880, 7540, -2815)), 2, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0306 : BasePool := (.node gPool6p36_pool36_part_0304
    gPool6p36_pool36_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0307 : BasePool := (.node gPool6p36_pool36_part_0303
    gPool6p36_pool36_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0308 : BasePool := (.leaf ⟨((-3487, -5884, -4640),
    (-6884,
    4537, -580), (2960, 3620, -6815)), 2, 4,
    13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0309 : BasePool := (.leaf ⟨((-8033, -1856, -580), (-1744,
    7967, -1340), (860, -1180, -8135)), 2, 4, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0310 : BasePool := (.node gPool6p36_pool36_part_0308
    gPool6p36_pool36_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0311 : BasePool := (.leaf ⟨((1183, -7844, -2320), (-6844,
    -2233, 4060), (-4480, 1340, -6815)), 2, 4,
    16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0312 : BasePool := (.leaf ⟨((-3455, 6040, 4460), (1688,
    -4159, 6940), (7316, 3812, 505)), 2, 4, 16,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0313 : BasePool := (.node gPool6p36_pool36_part_0311
    gPool6p36_pool36_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0314 : BasePool := (.node gPool6p36_pool36_part_0310
    gPool6p36_pool36_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0315 : BasePool := (.node gPool6p36_pool36_part_0307
    gPool6p36_pool36_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0316 : BasePool := (.node gPool6p36_pool36_part_0300
    gPool6p36_pool36_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0317 : BasePool := (.node gPool6p36_pool36_part_0285
    gPool6p36_pool36_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0318 : BasePool := (.leaf ⟨((1927, -8036, 140), (-7364,
    -1823,
    -3280), (3220, 640, -7585)), 2, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0319 : BasePool := (.leaf ⟨((4225, -6776, 2132), (3640,
    -65,
    -7420),
    (6100, 4732, 2951)), 2, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0320 : BasePool := (.node gPool6p36_pool36_part_0318
    gPool6p36_pool36_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0321 : BasePool := (.leaf ⟨((1985, -7780, 1960), (-7900,
    -1543, 1876),
    (-1400, -2324, -7807)), 2, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0322 : BasePool := (.leaf ⟨((7105, 3364, 2552), (2140,
    -7175, 3500), (3640,
    -2348, -7039)), 2, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0323 : BasePool := (.node gPool6p36_pool36_part_0321
    gPool6p36_pool36_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0324 : BasePool := (.node gPool6p36_pool36_part_0320
    gPool6p36_pool36_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0325 : BasePool := (.leaf ⟨((-4985, -6500, 1100), (-1660,
    -97,
    -8096), (6380, -5104, -1247)), 2, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0326 : BasePool := (.leaf ⟨((-6335, -2180, -4840),
    (-1540,
    -6457,
    4924), (-5080, 4676, 4543)), 2, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0327 : BasePool := (.node gPool6p36_pool36_part_0325
    gPool6p36_pool36_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0328 : BasePool := (.leaf ⟨((-6815, -4388, 1616), (-580,
    -2041, -7988), (4640, -6700, 1375)), 2, 5, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0329 : BasePool := (.leaf ⟨((-7585, -2080, -2540),
    (-2960,
    1567, 7556), (-1420, 7844, -2183)), 2, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0330 : BasePool := (.node gPool6p36_pool36_part_0328
    gPool6p36_pool36_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0331 : BasePool := (.node gPool6p36_pool36_part_0327
    gPool6p36_pool36_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0332 : BasePool := (.node gPool6p36_pool36_part_0324
    gPool6p36_pool36_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0333 : BasePool := (.leaf ⟨((8105,
    1616, 88), (-1040, 5545, -6040), (-1240, 5912, 5641)), 2, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0334 : BasePool := (.leaf ⟨((-5975, 5704,
    272), (-2360, -2825, 7400), (5200, 5272, 3671)), 2, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0335 : BasePool := (.node gPool6p36_pool36_part_0333
    gPool6p36_pool36_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0336 : BasePool := (.leaf ⟨((6985, 400,
    4400), (2320, -7337, -3016), (3760, 3784, -6313)), 2, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0337 : BasePool := (.leaf ⟨((4865, 6092,
    -2744), (6220, -5369, -892), (-2440, -1540, -7745)), 2, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0338 : BasePool := (.node gPool6p36_pool36_part_0336
    gPool6p36_pool36_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0339 : BasePool := (.node gPool6p36_pool36_part_0335
    gPool6p36_pool36_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0340 : BasePool := (.leaf ⟨((-2815, 7640, 1420), (-7160,
    -3137, 2684), (3020, -316, 7687)), 2, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0341 : BasePool := (.leaf ⟨((185,
    6740, 4780), (-8140, -673, 1264), (1420, -4736, 6623)), 2, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0342 : BasePool := (.node gPool6p36_pool36_part_0340
    gPool6p36_pool36_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0343 : BasePool := (.leaf ⟨((4735,
    -3500, -5800), (3220, -5063, 5684), (-5960, -5516, -1537)), 2, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0344 : BasePool := (.leaf ⟨((-7415,
    -2408, 2744), (-280, 6569, 5008), (-3640, 4400, -5975)), 2, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0345 : BasePool := (.node gPool6p36_pool36_part_0343
    gPool6p36_pool36_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0346 : BasePool := (.node gPool6p36_pool36_part_0342
    gPool6p36_pool36_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0347 : BasePool := (.node gPool6p36_pool36_part_0339
    gPool6p36_pool36_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0348 : BasePool := (.node gPool6p36_pool36_part_0332
    gPool6p36_pool36_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0349 : BasePool := (.leaf ⟨((-4865, -5684, 3512), (-1460,
    -3335, -7420), (6520, -4988, 959)), 2, 6,
    9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0350 : BasePool := (.leaf ⟨((2015, -7312, -3284), (2720,
    3809, -6812), (7540, 580, 3335)), 2, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0351 : BasePool := (.node gPool6p36_pool36_part_0349
    gPool6p36_pool36_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0352 : BasePool := (.leaf ⟨((2815, 1420, 7640), (-3020,
    7687, -316), (-7160, -2684, 3137)), 2, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0353 : BasePool := (.leaf ⟨((575, 8168, -1124), (-8200,
    449,
    -932), (-860, 1180, 8135)), 2, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0354 : BasePool := (.node gPool6p36_pool36_part_0352
    gPool6p36_pool36_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0355 : BasePool := (.node gPool6p36_pool36_part_0351
    gPool6p36_pool36_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0356 : BasePool := (.leaf ⟨((-2465, 5356, 5792), (7540,
    -185, 3380), (2320, 6292, -4831)), 2, 6, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0357 : BasePool := (.leaf ⟨((-6017, -5656, 340), (-4456,
    4417, -5380), (3500, -4100, -6265)), 3, 1, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0358 : BasePool := (.node gPool6p36_pool36_part_0356
    gPool6p36_pool36_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0359 : BasePool := (.leaf ⟨((-4873, -2264, -6280), (4136,
    -7127, -640), (-5240, -3520, 5335)), 3, 1, 4,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0360 : BasePool := (.leaf ⟨((-2887, -7316, 2540), (-3884,
    3713, 6280), (-6700, 1000, -4735)), 3, 1, 7,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0361 : BasePool := (.node gPool6p36_pool36_part_0359
    gPool6p36_pool36_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0362 : BasePool := (.node gPool6p36_pool36_part_0358
    gPool6p36_pool36_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0363 : BasePool := (.node gPool6p36_pool36_part_0355
    gPool6p36_pool36_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0364 : BasePool := (.leaf ⟨((2047, -5704, 5620), (2696,
    5953, 5060), (-7540, 580,
    3335)), 3, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0365 : BasePool := (.leaf ⟨((4103, -5996, -3940), (6796,
    4703, -80), (2300, -3200, 7265)),
    3, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0366 : BasePool := (.node gPool6p36_pool36_part_0364
    gPool6p36_pool36_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0367 : BasePool := (.leaf ⟨((4295, 7060, 140), (6668,
    -4001,
    -2800), (-2324, 1568, -7775)),
    3, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0368 : BasePool := (.leaf ⟨((4193, 5824, 4100), (7024,
    -2593, -3500), (-1180, 5260, -6265)), 3, 1,
    15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0369 : BasePool := (.node gPool6p36_pool36_part_0367
    gPool6p36_pool36_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0370 : BasePool := (.node gPool6p36_pool36_part_0366
    gPool6p36_pool36_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0371 : BasePool := (.leaf ⟨((-1567, -7556, 2960), (7844,
    -2183, -1420), (2080, 2540,
    7585)), 3, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0372 : BasePool := (.leaf ⟨((-1985, 6920, 4060), (7192,
    -319, 4060), (3556, 4508, -5945)),
    3, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0373 : BasePool := (.node gPool6p36_pool36_part_0371
    gPool6p36_pool36_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0374 : BasePool := (.leaf ⟨((-1015, -8120, 1160), (-2488,
    -809, -7840), (7816, -1312,
    -2345)), 3, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0375 : BasePool := (.leaf ⟨((7337, 3016, -2320), (-584,
    -4087, -7160), (-3760, 6520,
    -3415)), 3, 1, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0376 : BasePool := (.node gPool6p36_pool36_part_0374
    gPool6p36_pool36_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0377 : BasePool := (.node gPool6p36_pool36_part_0373
    gPool6p36_pool36_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0378 : BasePool := (.node gPool6p36_pool36_part_0370
    gPool6p36_pool36_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0379 : BasePool := (.node gPool6p36_pool36_part_0363
    gPool6p36_pool36_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0380 : BasePool := (.node gPool6p36_pool36_part_0348
    gPool6p36_pool36_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0381 : BasePool := (.node gPool6p36_pool36_part_0317
    gPool6p36_pool36_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0382 : BasePool := (.leaf ⟨((-1927, 3220,
    7364), (140, 7585, -3280), (-8036, -640, -1823)), 3, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0383 : BasePool := (.leaf ⟨((-1799, -5740, 5668),
    (332, -5855, -5824), (8060, -1040, 1505)), 3, 2, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0384 : BasePool := (.node gPool6p36_pool36_part_0382
    gPool6p36_pool36_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0385 : BasePool := (.leaf ⟨((6457, 3620, 3676),
    (-3100, -1985, 7400), (4124, -7160, -193)), 3, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0386 : BasePool := (.leaf ⟨((-3871, 6940, -2272),
    (5572, 1145, -5996), (-4720, -4340, -5215)), 3, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0387 : BasePool := (.node gPool6p36_pool36_part_0385
    gPool6p36_pool36_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0388 : BasePool := (.node gPool6p36_pool36_part_0384
    gPool6p36_pool36_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0389 : BasePool := (.leaf ⟨((-505,
    8140, 1340), (596, 1375, -8128), (-8228, -400, -671)), 3, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0390 : BasePool := (.leaf ⟨((4871, 6220,
    -2428), (-6572, 3935, -3104), (-1180, 3760, 7265)), 3, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0391 : BasePool := (.node gPool6p36_pool36_part_0389
    gPool6p36_pool36_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0392 : BasePool := (.leaf ⟨((6623, 1420,
    4736), (4780, 185, -6740), (-1264, 8140, -673)), 3, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0393 : BasePool := (.leaf ⟨((-3937, -5060, 5216),
    (-860, 6215, 5380), (-7216, 2020, -3487)), 3, 3, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0394 : BasePool := (.node gPool6p36_pool36_part_0392
    gPool6p36_pool36_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0395 : BasePool := (.node gPool6p36_pool36_part_0391
    gPool6p36_pool36_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0396 : BasePool := (.node gPool6p36_pool36_part_0388
    gPool6p36_pool36_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0397 : BasePool := (.leaf ⟨((-5191, -500, -6412), (812,
    -8225, -16), (-6380, -640, 5215)), 3, 3, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0398 : BasePool := (.leaf ⟨((2425, -5860, -5300), (-6404,
    -4705, 2272), (-4628, 3440, -5921)), 3, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0399 : BasePool := (.node gPool6p36_pool36_part_0397
    gPool6p36_pool36_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0400 : BasePool := (.leaf ⟨((-4193, 4100, 5824), (-1180,
    6265, -5260), (-7024, -3500, -2593)), 3, 3, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0401 : BasePool := (.leaf ⟨((-6689, -4780, -848), (4852,
    -6535, -1436), (160, -1660, 8095)), 3, 3, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0402 : BasePool := (.node gPool6p36_pool36_part_0400
    gPool6p36_pool36_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0403 : BasePool := (.node gPool6p36_pool36_part_0399
    gPool6p36_pool36_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0404 : BasePool := (.leaf ⟨((-6535, -3020, -4060),
    (-2828,
    7679, -1160), (4196, 472, -7105)), 3, 4,
    2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0405 : BasePool := (.leaf ⟨((7417, 3644, -140), (-2044,
    4417, 6680), (3020, -5960, 4865)), 3, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0406 : BasePool := (.node gPool6p36_pool36_part_0404
    gPool6p36_pool36_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0407 : BasePool := (.leaf ⟨((3169, 4508, 6160), (-7420,
    3385, 1340), (-1792, -6044, 5345)), 3, 4, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0408 : BasePool := (.leaf ⟨((-3713, 3884, 6280), (-7316,
    -2887, -2540), (1000, -6700, 4735)), 3, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0409 : BasePool := (.node gPool6p36_pool36_part_0407
    gPool6p36_pool36_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0410 : BasePool := (.node gPool6p36_pool36_part_0406
    gPool6p36_pool36_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0411 : BasePool := (.node gPool6p36_pool36_part_0403
    gPool6p36_pool36_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0412 : BasePool := (.node gPool6p36_pool36_part_0396
    gPool6p36_pool36_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0413 : BasePool := (.leaf ⟨((-5825, -5800, -860), (-4568,
    5249, -4460), (3676, -2668,
    -6905)), 3, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0414 : BasePool := (.leaf ⟨((-3071, 7028, -3080), (4340,
    -1145, -6940), (-6328, -4196,
    -3265)), 3, 4, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0415 : BasePool := (.node gPool6p36_pool36_part_0413
    gPool6p36_pool36_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0416 : BasePool := (.leaf ⟨((7895, 640, 2360), (-2048,
    6089,
    5200), (-1336,
    -5552, 5975)), 3, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0417 : BasePool := (.leaf ⟨((-2135, -4720, -6440), (-368,
    -6601, 4960), (-7976,
    1568, 1495)), 3, 4, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0418 : BasePool := (.node gPool6p36_pool36_part_0416
    gPool6p36_pool36_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0419 : BasePool := (.node gPool6p36_pool36_part_0415
    gPool6p36_pool36_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0420 : BasePool := (.leaf ⟨((1823, -7664, -2500), (-5536,
    673,
    -6100), (5860, 3020, -4985)), 3, 4, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0421 : BasePool := (.leaf ⟨((-6815, -4060, 2320), (1340,
    2233,
    7844), (-4480, 6844, -1183)), 3, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0422 : BasePool := (.node gPool6p36_pool36_part_0420
    gPool6p36_pool36_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0423 : BasePool := (.leaf ⟨((-5335, -5240, -3520),
    (-6280,
    4873, 2264), (640, 4136, -7127)), 3, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0424 : BasePool := (.leaf ⟨((2465, 2668, 7424), (-1420,
    7801,
    -2332), (-7760, -580, 2785)), 3, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0425 : BasePool := (.node gPool6p36_pool36_part_0423
    gPool6p36_pool36_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0426 : BasePool := (.node gPool6p36_pool36_part_0422
    gPool6p36_pool36_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0427 : BasePool := (.node gPool6p36_pool36_part_0419
    gPool6p36_pool36_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0428 : BasePool := (.leaf ⟨((7225, 1436,
    3748), (-3140, -2785, 7120), (2500, -7648, -1889)), 3, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0429 : BasePool := (.leaf ⟨((65, 7420, -3640),
    (5180, -2873, -5764), (-6440, -2236, -4673)), 3, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0430 : BasePool := (.node gPool6p36_pool36_part_0428
    gPool6p36_pool36_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0431 : BasePool := (.leaf ⟨((-7895, -2272,
    904), (160, -3529, -7472), (2440, -7120, 3415)), 3, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0432 : BasePool := (.leaf ⟨((-3625, 3616, 6488),
    (-4640, 4535, -5120), (-5800, -5888, 41)), 3, 5, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0433 : BasePool := (.node gPool6p36_pool36_part_0431
    gPool6p36_pool36_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0434 : BasePool := (.node gPool6p36_pool36_part_0430
    gPool6p36_pool36_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0435 : BasePool := (.leaf ⟨((3625,
    -7192, -1856), (-7400, -3319, -1592), (640, 2360, -7895)), 3, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0436 : BasePool := (.leaf ⟨((3265,
    -5800, 4900), (3080, 5887, 4916), (-6940, -116, 4487)), 3, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0437 : BasePool := (.node gPool6p36_pool36_part_0435
    gPool6p36_pool36_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0438 : BasePool := (.leaf ⟨((3385,
    20, 7540), (6740, -3713, -3016), (3380, 7384, -1537)), 3, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0439 : BasePool := (.leaf ⟨((-3935, 7232,
    724), (-7120, -4001, 1268), (1460, -20, 8135)), 3, 6, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0440 : BasePool := (.node gPool6p36_pool36_part_0438
    gPool6p36_pool36_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0441 : BasePool := (.node gPool6p36_pool36_part_0437
    gPool6p36_pool36_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0442 : BasePool := (.node gPool6p36_pool36_part_0434
    gPool6p36_pool36_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0443 : BasePool := (.node gPool6p36_pool36_part_0427
    gPool6p36_pool36_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0444 : BasePool := (.node gPool6p36_pool36_part_0412
    gPool6p36_pool36_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0445 : BasePool := (.leaf ⟨((2335, -7708, -1856), (6980,
    1081, 4292), (-3760, -2780, 6815)), 3, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0446 : BasePool := (.leaf ⟨((575, -6044, -5608), (5860,
    -3655, 4540), (-5800, -4292, 4031)), 3, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0447 : BasePool := (.node gPool6p36_pool36_part_0445
    gPool6p36_pool36_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0448 : BasePool := (.leaf ⟨((-2615, 7760, 1120), (-80,
    -1207, 8176), (7840, 2576, 457)), 3, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0449 : BasePool := (.leaf ⟨((2465, 7540, -2320), (-7060,
    3193, 2876), (3520, 1124, 7393)), 3, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0450 : BasePool := (.node gPool6p36_pool36_part_0448
    gPool6p36_pool36_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0451 : BasePool := (.node gPool6p36_pool36_part_0447
    gPool6p36_pool36_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0452 : BasePool := (.leaf ⟨((-6185, -4288, -3416), (5120,
    -6359, -1288), (-1960, -3080, 7415)), 3,
    6, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0453 : BasePool := (.leaf ⟨((-55, 7360, 3760), (6208,
    2519,
    -4840), (-5456, 2792, -5545)), 4, 1, 4,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0454 : BasePool := (.node gPool6p36_pool36_part_0452
    gPool6p36_pool36_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0455 : BasePool := (.leaf ⟨((2401, 7868, 800), (7900,
    -2425,
    140), (368, 724, -8225)), 4, 1, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0456 : BasePool := (.leaf ⟨((1849, -7468, 3020), (-2260,
    -3455, -7160), (7732, 776, -2815)), 4, 1, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0457 : BasePool := (.node gPool6p36_pool36_part_0455
    gPool6p36_pool36_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0458 : BasePool := (.node gPool6p36_pool36_part_0454
    gPool6p36_pool36_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0459 : BasePool := (.node gPool6p36_pool36_part_0451
    gPool6p36_pool36_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0460 : BasePool := (.leaf ⟨((4663, 5984, -3280), (5216,
    -5687, -2960), (-4400, -400,
    -6985)), 4, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0461 : BasePool := (.leaf ⟨((1289, 6952, -4280), (7400,
    -2825, -2360), (-3448, -3464,
    -6665)), 4, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0462 : BasePool := (.node gPool6p36_pool36_part_0460
    gPool6p36_pool36_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0463 : BasePool := (.leaf ⟨((-6335, -5080, -1540),
    (-3448,
    5761, -4820), (4036,
    -3052, -6535)), 4, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0464 : BasePool := (.leaf ⟨((-3071, -6328, 4340), (3080,
    3265, 6940), (-7028,
    4196, 1145)), 4, 1, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0465 : BasePool := (.node gPool6p36_pool36_part_0463
    gPool6p36_pool36_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0466 : BasePool := (.node gPool6p36_pool36_part_0462
    gPool6p36_pool36_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0467 : BasePool := (.leaf ⟨((3233, 3244, 6880), (-7244,
    -967, 3860),
    (2320, -7540, 2465)), 4, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0468 : BasePool := (.leaf ⟨((385, -8020, -1960), (2132,
    -1799, 7780), (-7976,
    -868, 1985)), 4, 1, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0469 : BasePool := (.node gPool6p36_pool36_part_0467
    gPool6p36_pool36_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0470 : BasePool := (.leaf ⟨((4673, 5764, 3640), (-2236,
    -2873, 7420), (6440,
    -5180, -65)), 4, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0471 : BasePool := (.leaf ⟨((-1145, -8140, 860), (7636,
    -1375, -2848), (2948, 400,
    7711)), 4, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0472 : BasePool := (.node gPool6p36_pool36_part_0470
    gPool6p36_pool36_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0473 : BasePool := (.node gPool6p36_pool36_part_0469
    gPool6p36_pool36_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0474 : BasePool := (.node gPool6p36_pool36_part_0466
    gPool6p36_pool36_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0475 : BasePool := (.node gPool6p36_pool36_part_0459
    gPool6p36_pool36_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0476 : BasePool := (.leaf ⟨((185, 8140, 1420), (-6476,
    1025, -5032), (-5132, -1000, 6401)), 4, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0477 : BasePool := (.leaf ⟨((6881, 4540, 592), (-4508,
    6905,
    -556), (-800, 140, 8225)), 4, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0478 : BasePool := (.node gPool6p36_pool36_part_0476
    gPool6p36_pool36_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0479 : BasePool := (.leaf ⟨((-55, -8240, 640), (8144, 55,
    1408),
    (-1408, 640, 8119)), 4, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0480 : BasePool := (.leaf ⟨((1289, -7400, 3448), (6952,
    2825, 3464), (-4280,
    2360, 6665)), 4, 3, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0481 : BasePool := (.node gPool6p36_pool36_part_0479
    gPool6p36_pool36_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0482 : BasePool := (.node gPool6p36_pool36_part_0478
    gPool6p36_pool36_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0483 : BasePool := (.leaf ⟨((-7745, -2440, -1540),
    (-2744,
    4865,
    6092), (-892, 6220, -5369)), 4, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0484 : BasePool := (.leaf ⟨((7609, 500, 3188), (-212,
    8225,
    -784),
    (-3220, 640, 7585)), 4, 3, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0485 : BasePool := (.node gPool6p36_pool36_part_0483
    gPool6p36_pool36_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0486 : BasePool := (.leaf ⟨((2233, -4060, -6844), (1340,
    -6815,
    4480), (-7844, -2320, -1183)), 4, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0487 : BasePool := (.leaf ⟨((-4735, -4760, -4820),
    (-4984,
    -1535,
    6412), (-4588, 6580, -1991)), 4, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0488 : BasePool := (.node gPool6p36_pool36_part_0486
    gPool6p36_pool36_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0489 : BasePool := (.node gPool6p36_pool36_part_0485
    gPool6p36_pool36_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0490 : BasePool := (.node gPool6p36_pool36_part_0482
    gPool6p36_pool36_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0491 : BasePool := (.leaf ⟨((-4543, 4840,
    4924), (-5080, -6335, 1540), (4676, -2180, 6457)), 4, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0492 : BasePool := (.leaf ⟨((3847, -6580,
    -3196), (-6580, -1535, -4760), (3196, 4760, -5953)), 4, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0493 : BasePool := (.node gPool6p36_pool36_part_0491
    gPool6p36_pool36_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0494 : BasePool := (.leaf ⟨((3193,
    -7060, 2876), (7540, 2465, -2320), (1124, 3520, 7393)), 4, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0495 : BasePool := (.leaf ⟨((-4087, -7160,
    -584), (6520, -3415, -3760), (3016, -2320, 7337)), 4, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0496 : BasePool := (.node gPool6p36_pool36_part_0494
    gPool6p36_pool36_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0497 : BasePool := (.node gPool6p36_pool36_part_0493
    gPool6p36_pool36_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0498 : BasePool := (.leaf ⟨((-2975, -7360, 2300), (2576,
    1375, 7732), (-7268, 3500, 1799)), 4, 3, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0499 : BasePool := (.leaf ⟨((5545, -4840, -3760), (4456,
    6665, -2008), (4208, -680, 7081)), 4, 3, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0500 : BasePool := (.node gPool6p36_pool36_part_0498
    gPool6p36_pool36_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0501 : BasePool := (.leaf ⟨((6047, 3760, -4196), (-4640,
    6815, -580), (3196, 2780, 7097)), 4, 3, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0502 : BasePool := (.leaf ⟨((1567, 8060, 944), (-7900,
    1735,
    -1700), (-1856, -580, 8033)), 4, 3, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0503 : BasePool := (.node gPool6p36_pool36_part_0501
    gPool6p36_pool36_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0504 : BasePool := (.node gPool6p36_pool36_part_0500
    gPool6p36_pool36_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0505 : BasePool := (.node gPool6p36_pool36_part_0497
    gPool6p36_pool36_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0506 : BasePool := (.node gPool6p36_pool36_part_0490
    gPool6p36_pool36_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0507 : BasePool := (.node gPool6p36_pool36_part_0475
    gPool6p36_pool36_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0508 : BasePool := (.node gPool6p36_pool36_part_0444
    gPool6p36_pool36_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0509 : BasePool := (.node gPool6p36_pool36_part_0381
    gPool6p36_pool36_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p36_pool36_part_0510 : BasePool := (.node gPool6p36_pool36_part_0254
    gPool6p36_pool36_part_0509)

/-- Generated certificate root. -/
noncomputable def pool36 : BasePool := gPool6p36_pool36_part_0510

theorem pool36_ok : poolValid 19 29 dirs19 dirs29 pool36 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
