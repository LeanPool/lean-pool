/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p13 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool13` for the quad geo pool6p13 case. -/
noncomputable abbrev gPool6p13_pool13_part_0000 : BasePool := (.leaf ⟨((5235, -1530, -6210), (-4950,
    -6051, -2682), (-4050, 5418, -4749)), 0, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0001 : BasePool := (.leaf ⟨((4345, 4060, -5740), (5740,
    -5945, 140), (-4060, -4060, -5945)), 2, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0002 : BasePool := (.node gPool6p13_pool13_part_0000
    gPool6p13_pool13_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0003 : BasePool := (.leaf ⟨((6815, -2320, 4060),
    (-3760, -6985, 2320), (2780, -3760, -6815)), 2, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0004 : BasePool := (.leaf ⟨((-1985, 3100, 7400), (7900,
    -575, 2360), (1400, 7640, -2825)), 2, 0, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0005 : BasePool := (.node gPool6p13_pool13_part_0003
    gPool6p13_pool13_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0006 : BasePool := (.node gPool6p13_pool13_part_0002
    gPool6p13_pool13_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0007 : BasePool := (.leaf ⟨((-3265, -4900,
    5800), (1700, -6625, -4640), (7400, -640, 3625)), 2, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0008 : BasePool := (.leaf ⟨((-7585, -3220, 640),
    (2540, -4735, 6280), (-2080, 5960, 5335)), 2, 0, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0009 : BasePool := (.node gPool6p13_pool13_part_0007
    gPool6p13_pool13_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0010 : BasePool := (.leaf ⟨((-6185, 5120,
    1960), (160, -2785, 7780), (5480, 5860, 1985)), 3, 0, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0011 : BasePool := (.leaf ⟨((-65, 5180, -6440),
    (-1540, -6335, -5080), (-8120, 1160, 1015)), 3, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0012 : BasePool := (.node gPool6p13_pool13_part_0010
    gPool6p13_pool13_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0013 : BasePool := (.node gPool6p13_pool13_part_0009
    gPool6p13_pool13_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0014 : BasePool := (.node gPool6p13_pool13_part_0006
    gPool6p13_pool13_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0015 : BasePool := (.leaf ⟨((-6815, -4540, -1120), (580,
    -2785, 7760), (-4640, 6320, 2615)), 4, 0, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0016 : BasePool := (.leaf ⟨((4295, 5860, 3940), (-7060,
    3655, 2260), (-140, -4540, 6905)), 4, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0017 : BasePool := (.node gPool6p13_pool13_part_0015
    gPool6p13_pool13_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0018 : BasePool := (.leaf ⟨((6905, 4540, -140), (-2260,
    3655, 7060), (3940, -5860, 4295)), 4, 0, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0019 : BasePool := (.leaf ⟨((7895,
    640, -2360), (-160, 8095, 1660), (2440, -1540, 7745)), 4, 0, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0020 : BasePool := (.node gPool6p13_pool13_part_0018
    gPool6p13_pool13_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0021 : BasePool := (.node gPool6p13_pool13_part_0017
    gPool6p13_pool13_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0022 : BasePool := (.leaf ⟨((-6237, -4134, 3510), (3510,
    -7155, -2190), (4134, -162, 7155)), 0, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0023 : BasePool := (.leaf ⟨((2979, 4878, 5970), (3378,
    -6579, 3690), (6930, 1110, -4365)), 0, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0024 : BasePool := (.node gPool6p13_pool13_part_0022
    gPool6p13_pool13_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0025 : BasePool := (.leaf ⟨((-5235, 1530, 6210), (-5274,
    3507, -5310), (-3618, -7326, -1245)), 0, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0026 : BasePool := (.leaf ⟨((-7155, 2190, 3510), (-4014,
    -5373, -4830), (1002, -5886, 5715)), 0, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0027 : BasePool := (.node gPool6p13_pool13_part_0025
    gPool6p13_pool13_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0028 : BasePool := (.node gPool6p13_pool13_part_0024
    gPool6p13_pool13_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0029 : BasePool := (.node gPool6p13_pool13_part_0021
    gPool6p13_pool13_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0030 : BasePool := (.node gPool6p13_pool13_part_0014
    gPool6p13_pool13_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0031 : BasePool := (.leaf ⟨((-5565, 4410, -4230), (4230,
    6909, 1638), (4410, -1062, -6909)),
    0, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0032 : BasePool := (.leaf ⟨((-4995, 4158, 5106), (2190,
    -4995, 6210), (6210, 5106, 1917)), 0, 6,
    18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0033 : BasePool := (.node gPool6p13_pool13_part_0031
    gPool6p13_pool13_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0034 : BasePool := (.leaf ⟨((3871, 4720, 5572), (2272,
    5215,
    -5996), (-6940, 4340, 1145)), 1, 3,
    6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0035 : BasePool := (.leaf ⟨((4103, -3940, 5996), (2300,
    7265, 3200), (-6796, 80, 4703)), 1, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0036 : BasePool := (.node gPool6p13_pool13_part_0034
    gPool6p13_pool13_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0037 : BasePool := (.node gPool6p13_pool13_part_0033
    gPool6p13_pool13_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0038 : BasePool := (.leaf ⟨((-3455, -7160, 2260), (6952,
    -2111, 3940), (-2836, 3548, 6905)), 1, 4,
    2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0039 : BasePool := (.leaf ⟨((-505, 1340, -8140), (-8228,
    -671, 400), (-596, 8128, 1375)), 1, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0040 : BasePool := (.node gPool6p13_pool13_part_0038
    gPool6p13_pool13_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0041 : BasePool := (.leaf ⟨((-4225, -6100, -3640),
    (-5908,
    5369, -2140), (3944, 1508, -7105)), 1, 4, 15,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0042 : BasePool := (.leaf ⟨((7585, 3220, 640), (140,
    -1927,
    8036), (3280, -7364, -1823)), 1, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0043 : BasePool := (.node gPool6p13_pool13_part_0041
    gPool6p13_pool13_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0044 : BasePool := (.node gPool6p13_pool13_part_0040
    gPool6p13_pool13_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0045 : BasePool := (.node gPool6p13_pool13_part_0037
    gPool6p13_pool13_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0046 : BasePool := (.leaf ⟨((7255, 3760, -1240), (496,
    1705,
    8072), (3928, -7160, 1271)), 2,
    3, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0047 : BasePool := (.leaf ⟨((5503, 6100, -904), (4780,
    -4985, -4540), (-3896, 2500, -6847)), 2, 3,
    18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0048 : BasePool := (.node gPool6p13_pool13_part_0046
    gPool6p13_pool13_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0049 : BasePool := (.leaf ⟨((-7423, -1336, -3380),
    (-3464,
    4927, 5660), (1100, 6500, -4985)), 2,
    4, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0050 : BasePool := (.leaf ⟨((3625, 4640, 5800), (-6304,
    5335, -328), (-3928, -4280, 5879)), 3, 3, 7,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0051 : BasePool := (.node gPool6p13_pool13_part_0049
    gPool6p13_pool13_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0052 : BasePool := (.node gPool6p13_pool13_part_0048
    gPool6p13_pool13_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0053 : BasePool := (.leaf ⟨((-4423, 6700, 1964), (500,
    -2015, 8000), (6964, 4400, 673)), 3,
    3, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0054 : BasePool := (.leaf ⟨((7415, 280, -3640), (-2408,
    6569, -4400), (2744, 5008, 5975)), 3, 4, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0055 : BasePool := (.node gPool6p13_pool13_part_0053
    gPool6p13_pool13_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0056 : BasePool := (.leaf ⟨((3457, -1576, -7340), (4376,
    -6143, 3380), (-6100, -5300, -1735)), 3, 4,
    8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0057 : BasePool := (.leaf ⟨((7511, -248, 3440), (-1160,
    -7945, 1960), (3248, -2264, -7255)), 3, 4, 10,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0058 : BasePool := (.node gPool6p13_pool13_part_0056
    gPool6p13_pool13_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0059 : BasePool := (.node gPool6p13_pool13_part_0055
    gPool6p13_pool13_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0060 : BasePool := (.node gPool6p13_pool13_part_0052
    gPool6p13_pool13_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0061 : BasePool := (.node gPool6p13_pool13_part_0045
    gPool6p13_pool13_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0062 : BasePool := (.node gPool6p13_pool13_part_0030
    gPool6p13_pool13_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0063 : BasePool := (.leaf ⟨((223, 6836, -4640), (2836,
    -4423,
    -6380), (-7760, -1420, -2465)), 3, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0064 : BasePool := (.leaf ⟨((-7735, -2720, 1040), (2912,
    -7241,
    2720), (16, 2912, 7735)), 3, 4, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0065 : BasePool := (.node gPool6p13_pool13_part_0063
    gPool6p13_pool13_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0066 : BasePool := (.leaf ⟨((7105, 3896, -1628), (1160,
    -4865,
    -6580), (-4060, 5428, -4729)), 3, 6, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0067 : BasePool := (.leaf ⟨((-2785, 2332, 7424), (-580,
    7801,
    -2668), (-7760, -1420, -2465)), 3, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0068 : BasePool := (.node gPool6p13_pool13_part_0066
    gPool6p13_pool13_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0069 : BasePool := (.node gPool6p13_pool13_part_0065
    gPool6p13_pool13_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0070 : BasePool := (.leaf ⟨((4735, 5960, 3220),
    (-5800, 1537, 5684), (3500, -5516, 5063)), 3, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0071 : BasePool := (.leaf ⟨((6569, 280, 5008), (2408,
    -7415, -2744), (4400, 3640, -5975)), 4, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0072 : BasePool := (.node gPool6p13_pool13_part_0070
    gPool6p13_pool13_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0073 : BasePool := (.leaf ⟨((-5695, 1240, 5860),
    (-5704, 1345, -5828), (-1828, -8060, -71)), 4, 3, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0074 : BasePool := (.leaf ⟨((6815, -1340, 4480), (3364,
    6905, -3052), (-3248, 4340, 6239)), 4, 3, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0075 : BasePool := (.node gPool6p13_pool13_part_0073
    gPool6p13_pool13_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0076 : BasePool := (.node gPool6p13_pool13_part_0072
    gPool6p13_pool13_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0077 : BasePool := (.node gPool6p13_pool13_part_0069
    gPool6p13_pool13_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0078 : BasePool := (.leaf ⟨((-5345,
    6044, -1792), (-1340, -3385, -7420), (-6160, -4508, 3169)), 4, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0079 : BasePool := (.leaf ⟨((5335,
    5960, -2080), (-4280, 5417, 4544), (4640, -1856, 6583)), 4, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0080 : BasePool := (.node gPool6p13_pool13_part_0078
    gPool6p13_pool13_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0081 : BasePool := (.leaf ⟨((4161, 2052, -6840), (2052,
    7239, 3420), (6840, -3420, 3135)), 0, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0082 : BasePool := (.leaf ⟨((3135,
    7524, 1368), (-3420, 57, 7524), (6840, -3420, 3135)), 0, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0083 : BasePool := (.node gPool6p13_pool13_part_0081
    gPool6p13_pool13_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0084 : BasePool := (.node gPool6p13_pool13_part_0080
    gPool6p13_pool13_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0085 : BasePool := (.leaf ⟨((-2755, -5510, 5510), (-4522,
    -3629, -5890), (6346, -4978, -1805)), 3, 4, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0086 : BasePool := (.leaf ⟨((-7353, -1596, 3420), (3420,
    -5985, 4560), (1596, 5472, 5985)), 0, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0087 : BasePool := (.node gPool6p13_pool13_part_0085
    gPool6p13_pool13_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0088 : BasePool := (.leaf ⟨((-2925, 6390, -4350), (7650,
    1725, -2610), (-1110, -4950, -6525)), 0, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0089 : BasePool := (.leaf ⟨((-6525, 1350, 4890), (-2610,
    -7725, -1350), (4350, -2610, 6525)), 0, 0, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0090 : BasePool := (.node gPool6p13_pool13_part_0088
    gPool6p13_pool13_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0091 : BasePool := (.node gPool6p13_pool13_part_0087
    gPool6p13_pool13_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0092 : BasePool := (.node gPool6p13_pool13_part_0084
    gPool6p13_pool13_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0093 : BasePool := (.node gPool6p13_pool13_part_0077
    gPool6p13_pool13_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0094 : BasePool := (.leaf ⟨((-1235, -6422, -5054), (2470,
    4579, -6422), (7790, -2470,
    1235)), 1, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0095 : BasePool := (.leaf ⟨((7875, -1890, 1650), (2250,
    7725, -1890), (-1110, 2250, 7875)),
    0, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0096 : BasePool := (.node gPool6p13_pool13_part_0094
    gPool6p13_pool13_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0097 : BasePool := (.leaf ⟨((-7155, 3210, 2610), (-2190,
    1485, -7830), (-3510, -7470,
    -435)), 0, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0098 : BasePool := (.leaf ⟨((1015, -6680, 4760), (1160,
    4865, 6580), (-8120, -140, 1535)),
    2, 0, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0099 : BasePool := (.node gPool6p13_pool13_part_0097
    gPool6p13_pool13_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0100 : BasePool := (.node gPool6p13_pool13_part_0096
    gPool6p13_pool13_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0101 : BasePool := (.leaf ⟨((-1025, 8200, 140), (1000,
    265,
    -8200), (-8140, -1000,
    -1025)), 2, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0102 : BasePool := (.leaf ⟨((6815, -3620, 2960), (4060,
    1985, -6920), (2320, 7160,
    3415)), 3, 0, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0103 : BasePool := (.node gPool6p13_pool13_part_0101
    gPool6p13_pool13_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0104 : BasePool := (.leaf ⟨((-189, -7530, 3402), (-4230,
    -2835, -6510), (7098,
    -1890, -3789)), 0, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0105 : BasePool := (.leaf ⟨((2547, -7290, -2946), (2454,
    -2205, 7578), (-7470,
    -3210, 1485)), 0, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0106 : BasePool := (.node gPool6p13_pool13_part_0104
    gPool6p13_pool13_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0107 : BasePool := (.node gPool6p13_pool13_part_0103
    gPool6p13_pool13_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0108 : BasePool := (.node gPool6p13_pool13_part_0100
    gPool6p13_pool13_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0109 : BasePool := (.leaf ⟨((-963, 8130, 1134), (5634,
    1485,
    -5862), (-5970, 90, -5715)), 0, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0110 : BasePool := (.leaf ⟨((-2205, -4590, -6510), (6942,
    2205, -3906),
    (3906, -6510, 3267)), 0, 3, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0111 : BasePool := (.node gPool6p13_pool13_part_0109
    gPool6p13_pool13_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0112 : BasePool := (.leaf ⟨((7395, 3690, 90), (3654,
    -7347,
    990),
    (522, -846, -8205)), 0, 4, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0113 : BasePool := (.leaf ⟨((2115, -1098, 7914), (-1590,
    7965, 1530), (-7830,
    -1914, 1827)), 0, 6, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0114 : BasePool := (.node gPool6p13_pool13_part_0112
    gPool6p13_pool13_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0115 : BasePool := (.node gPool6p13_pool13_part_0111
    gPool6p13_pool13_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0116 : BasePool := (.leaf ⟨((1025, 6644, 4808), (-8140,
    1415,
    -220), (-1000, -4708, 6719)), 1, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0117 : BasePool := (.leaf ⟨((65, -4732, 6776), (7420,
    -2951,
    -2132),
    (3640, 6100, 4225)), 1, 6, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0118 : BasePool := (.node gPool6p13_pool13_part_0116
    gPool6p13_pool13_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0119 : BasePool := (.leaf ⟨((4865, 140, 6680), (-3020,
    7417,
    2044),
    (-5960, -3644, 4417)), 1, 6, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0120 : BasePool := (.leaf ⟨((5335, -4280, 4640), (-328,
    5879, 5800),
    (-6304, -3928, 3625)), 2, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0121 : BasePool := (.node gPool6p13_pool13_part_0119
    gPool6p13_pool13_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0122 : BasePool := (.node gPool6p13_pool13_part_0118
    gPool6p13_pool13_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0123 : BasePool := (.node gPool6p13_pool13_part_0115
    gPool6p13_pool13_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0124 : BasePool := (.node gPool6p13_pool13_part_0108
    gPool6p13_pool13_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0125 : BasePool := (.node gPool6p13_pool13_part_0093
    gPool6p13_pool13_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0126 : BasePool := (.node gPool6p13_pool13_part_0062
    gPool6p13_pool13_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0127 : BasePool := (.leaf ⟨((-1865, 3440, -7280), (1264,
    -7255, -3752), (-7952, -1960, 1111)), 3, 3, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0128 : BasePool := (.leaf ⟨((3455, -4460, -6040), (7316,
    505, 3812), (-1688, -6940, 4159)), 3, 3, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0129 : BasePool := (.node gPool6p13_pool13_part_0127
    gPool6p13_pool13_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0130 : BasePool := (.leaf ⟨((1271, 1240, 8072), (3928,
    -7255, 496), (7160, 3760, -1705)), 3, 3, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0131 : BasePool := (.leaf ⟨((-2135, 7760, -1880), (-4720,
    343, 6776), (6440, 2824, 4343)), 3, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0132 : BasePool := (.node gPool6p13_pool13_part_0130
    gPool6p13_pool13_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0133 : BasePool := (.node gPool6p13_pool13_part_0129
    gPool6p13_pool13_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0134 : BasePool := (.leaf ⟨((1805, 7790, -2090), (-5510,
    2755, 5510), (5890, 190, 5795)), 2, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0135 : BasePool := (.leaf ⟨((5191, -4988, -4060), (6380,
    3335, 4060), (-812, -5684, 5945)), 2, 4, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0136 : BasePool := (.node gPool6p13_pool13_part_0134
    gPool6p13_pool13_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0137 : BasePool := (.leaf ⟨((7105, -1160, -4060), (-1160,
    7105, -4060), (4060, 4060, 5945)), 2, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0138 : BasePool := (.leaf ⟨((-2465, -2668, 7424), (-6380,
    5249, -232), (-4640, -5800, -3625)), 4, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0139 : BasePool := (.node gPool6p13_pool13_part_0137
    gPool6p13_pool13_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0140 : BasePool := (.node gPool6p13_pool13_part_0136
    gPool6p13_pool13_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0141 : BasePool := (.node gPool6p13_pool13_part_0133
    gPool6p13_pool13_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0142 : BasePool := (.leaf ⟨((385, 7060, 4280), (6380,
    2465,
    -4640), (-5240, 3520, -5335)), 2, 0, 5,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0143 : BasePool := (.leaf ⟨((3415, 6520, -3760), (-2440,
    4865, 6220), (7120, -1460, 3935)), 2, 0, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0144 : BasePool := (.node gPool6p13_pool13_part_0142
    gPool6p13_pool13_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0145 : BasePool := (.leaf ⟨((-4025, 6500, -3140), (6100,
    4985, 2500), (3860, -1100, -7225)), 3, 0, 20,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0146 : BasePool := (.leaf ⟨((4865, 6580, -1160), (-140,
    1535, 8120), (6680, -4760, 1015)), 4, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0147 : BasePool := (.node gPool6p13_pool13_part_0145
    gPool6p13_pool13_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0148 : BasePool := (.node gPool6p13_pool13_part_0144
    gPool6p13_pool13_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0149 : BasePool := (.leaf ⟨((6003, -1590, -5454), (3654,
    -4995, 5478), (-4350, -6390, -2925)), 0,
    3, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0150 : BasePool := (.leaf ⟨((-3871, 4400, 5828), (6272,
    -1375, 5204), (3740, 6860, -2695)), 1, 3, 6,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0151 : BasePool := (.node gPool6p13_pool13_part_0149
    gPool6p13_pool13_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0152 : BasePool := (.leaf ⟨((4609, 3788, -5720), (-1420,
    -6215, -5260), (-6712, 3916, -2815)), 3, 4,
    19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0153 : BasePool := (.leaf ⟨((1375, 4400, 6860), (400,
    -6985,
    4400), (8140, -400, -1375)), 4, 0, 20,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0154 : BasePool := (.node gPool6p13_pool13_part_0152
    gPool6p13_pool13_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0155 : BasePool := (.node gPool6p13_pool13_part_0151
    gPool6p13_pool13_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0156 : BasePool := (.node gPool6p13_pool13_part_0148
    gPool6p13_pool13_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0157 : BasePool := (.node gPool6p13_pool13_part_0141
    gPool6p13_pool13_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0158 : BasePool := (.leaf ⟨((-2205, -7290, 3210), (-4590,
    3885, 5670),
    (-6510, -270, -5085)), 0, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0159 : BasePool := (.leaf ⟨((8225, -812, 16), (500, 5191,
    6412), (-640,
    -6380, 5215)), 4, 6, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0160 : BasePool := (.node gPool6p13_pool13_part_0158
    gPool6p13_pool13_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0161 : BasePool := (.leaf ⟨((-5795, 5890, -190), (-2090,
    -1805, 7790),
    (5510, 5510, 2755)), 2, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0162 : BasePool := (.leaf ⟨((4365, -6210, 3270), (3690,
    -1245, -7290), (5970,
    5310, 2115)), 0, 0, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0163 : BasePool := (.node gPool6p13_pool13_part_0161
    gPool6p13_pool13_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0164 : BasePool := (.node gPool6p13_pool13_part_0160
    gPool6p13_pool13_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0165 : BasePool := (.leaf ⟨((7315, -3610, 1330), (-266,
    -3325,
    -7562), (3838, 6650, -3059)), 3, 3, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0166 : BasePool := (.leaf ⟨((-5215, 4720, 4340), (6160,
    2135, 5080),
    (1780, 6440, -4865)), 3, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0167 : BasePool := (.node gPool6p13_pool13_part_0165
    gPool6p13_pool13_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0168 : BasePool := (.leaf ⟨((5715, -4830, -3510), (2730,
    6435,
    -4410), (5310, 1890, 6045)), 0, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0169 : BasePool := (.leaf ⟨((6185, -4480, -3160), (4640,
    6815, -580),
    (2920, -1340, 7615)), 1, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0170 : BasePool := (.node gPool6p13_pool13_part_0168
    gPool6p13_pool13_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0171 : BasePool := (.node gPool6p13_pool13_part_0167
    gPool6p13_pool13_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0172 : BasePool := (.node gPool6p13_pool13_part_0164
    gPool6p13_pool13_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0173 : BasePool := (.leaf ⟨((-7533, 2670, -2106),
    (3006, 2835, -7158), (-1590, -7290, -3555)), 0, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0174 : BasePool := (.leaf ⟨((45, 7218, 4026), (-6990,
    -2115, 3870), (4410, -3426, 6093)), 0, 6, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0175 : BasePool := (.node gPool6p13_pool13_part_0173
    gPool6p13_pool13_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0176 : BasePool := (.leaf ⟨((3905, 5240, 5060),
    (-3224, -3905, 6532), (6532, -5060, 199)), 1, 3, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0177 : BasePool := (.leaf ⟨((3199, -7532, 1160),
    (-6380, -3335, -4060), (4168, 676, -7105)), 2, 4, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0178 : BasePool := (.node gPool6p13_pool13_part_0176
    gPool6p13_pool13_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0179 : BasePool := (.node gPool6p13_pool13_part_0175
    gPool6p13_pool13_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0180 : BasePool := (.leaf ⟨((-5191,
    -6412, -500), (-6380, 5215, -640), (812, -16, -8225)), 2, 4, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0181 : BasePool := (.leaf ⟨((-6265, -3500,
    4100), (-5260, 2593, -5824), (1180, -7024, -4193)), 3, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0182 : BasePool := (.node gPool6p13_pool13_part_0180
    gPool6p13_pool13_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0183 : BasePool := (.leaf ⟨((-3265,
    6940, 3080), (-4900, -4487, 4916), (5800, 116, 5887)), 3, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0184 : BasePool := (.leaf ⟨((4959, -6612,
    0), (-6612, -4959, 0), (0, 0, -8265)), 0, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0185 : BasePool := (.node gPool6p13_pool13_part_0183
    gPool6p13_pool13_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0186 : BasePool := (.node gPool6p13_pool13_part_0182
    gPool6p13_pool13_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0187 : BasePool := (.node gPool6p13_pool13_part_0179
    gPool6p13_pool13_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0188 : BasePool := (.node gPool6p13_pool13_part_0172
    gPool6p13_pool13_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0189 : BasePool := (.node gPool6p13_pool13_part_0157
    gPool6p13_pool13_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0190 : BasePool := (.leaf ⟨((6525, -2610, 4350), (-4350,
    -6525, 2610), (2610, -4350, -6525)), 0, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0191 : BasePool := (.leaf ⟨((-5985, -4560, 3420), (-4560,
    855, -6840), (3420, -6840, -3135)), 0, 0, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0192 : BasePool := (.node gPool6p13_pool13_part_0190
    gPool6p13_pool13_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0193 : BasePool := (.leaf ⟨((-3335, 7540, -580), (-6380,
    -2465, 4640), (4060, 2320, 6815)), 2, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0194 : BasePool := (.leaf ⟨((7105, 4060, 1160), (-4060,
    5945, 4060), (1160, -4060, 7105)), 2, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0195 : BasePool := (.node gPool6p13_pool13_part_0193
    gPool6p13_pool13_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0196 : BasePool := (.node gPool6p13_pool13_part_0192
    gPool6p13_pool13_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0197 : BasePool := (.leaf ⟨((7105, -4060, 1160), (4060,
    5945, -4060), (1160, 4060, 7105)), 4, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0198 : BasePool := (.leaf ⟨((-3335, -4060, 6380), (-580,
    -6815, -4640), (7540, -2320, 2465)), 4, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0199 : BasePool := (.node gPool6p13_pool13_part_0197
    gPool6p13_pool13_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0200 : BasePool := (.leaf ⟨((7395, 2610, 2610), (-522,
    6525,
    -5046), (-3654, 4350, 6003)), 0, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0201 : BasePool := (.leaf ⟨((-435, 2610, 7830), (4698,
    6525,
    -1914), (-6786, 4350, -1827)), 0, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0202 : BasePool := (.node gPool6p13_pool13_part_0200
    gPool6p13_pool13_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0203 : BasePool := (.node gPool6p13_pool13_part_0199
    gPool6p13_pool13_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0204 : BasePool := (.node gPool6p13_pool13_part_0196
    gPool6p13_pool13_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0205 : BasePool := (.leaf ⟨((-1235, 7790, 2470), (8170,
    1235, 190), (-190, 2470, -7885)), 3,
    0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0206 : BasePool := (.leaf ⟨((-7885, -2470, 190), (-190,
    1235, 8170), (-2470, 7790, -1235)), 2, 0, 0,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0207 : BasePool := (.node gPool6p13_pool13_part_0205
    gPool6p13_pool13_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0208 : BasePool := (.leaf ⟨((1805, -7790, -2090), (5510,
    2755, -5510), (5890, -190, 5795)), 4, 0, 0,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0209 : BasePool := (.leaf ⟨((-3325, 5890, 4750), (-3610,
    3325, -6650), (-6650, -4750, 1235)), 4, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0210 : BasePool := (.node gPool6p13_pool13_part_0208
    gPool6p13_pool13_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0211 : BasePool := (.node gPool6p13_pool13_part_0207
    gPool6p13_pool13_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0212 : BasePool := (.leaf ⟨((3591, -6612, 3420), (4788,
    4959, 4560), (-5700, 0, 5985)), 0, 1, 0,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0213 : BasePool := (.leaf ⟨((5985, -3420, -4560), (1596,
    7353, -3420), (5472, 1596, 5985)), 0, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0214 : BasePool := (.node gPool6p13_pool13_part_0212
    gPool6p13_pool13_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0215 : BasePool := (.leaf ⟨((-855, 2736, 7752), (4560,
    -6327, 2736), (6840, 4560, -855)), 0, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0216 : BasePool := (.leaf ⟨((-5985, 4560, 3420), (0,
    -4959,
    6612), (5700, 4788, 3591)), 0, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0217 : BasePool := (.node gPool6p13_pool13_part_0215
    gPool6p13_pool13_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0218 : BasePool := (.node gPool6p13_pool13_part_0214
    gPool6p13_pool13_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0219 : BasePool := (.node gPool6p13_pool13_part_0211
    gPool6p13_pool13_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0220 : BasePool := (.node gPool6p13_pool13_part_0204
    gPool6p13_pool13_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0221 : BasePool := (.leaf ⟨((-4959, 0, 6612), (4560,
    -5985,
    3420), (4788, 5700, 3591)), 0,
    3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0222 : BasePool := (.leaf ⟨((8151, 0, 1368), (0, 8265,
    0),
    (-1368, 0, 8151)), 0, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0223 : BasePool := (.node gPool6p13_pool13_part_0221
    gPool6p13_pool13_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0224 : BasePool := (.leaf ⟨((-7353, -3420, 1596), (-1596,
    5985, 5472), (-3420, 4560, -5985)), 0, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0225 : BasePool := (.leaf ⟨((-5985, 3420, -4560), (-5700,
    -3591, 4788), (0, 6612, 4959)), 0, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0226 : BasePool := (.node gPool6p13_pool13_part_0224
    gPool6p13_pool13_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0227 : BasePool := (.node gPool6p13_pool13_part_0223
    gPool6p13_pool13_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0228 : BasePool := (.leaf ⟨((5887, -1160, 5684), (-5800,
    -1015, 5800), (-116, -8120, -1537)), 2, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0229 : BasePool := (.leaf ⟨((2233, 4060, -6844), (6380,
    3335, 4060), (4756, -6380, -2233)), 2, 3, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0230 : BasePool := (.node gPool6p13_pool13_part_0228
    gPool6p13_pool13_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0231 : BasePool := (.leaf ⟨((7337, -2320, 3016), (2320,
    -2465, -7540), (3016, 7540, -1537)), 2, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0232 : BasePool := (.leaf ⟨((-8033, -580, -1856), (580,
    6815, -4640), (1856, -4640, -6583)), 3, 3, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0233 : BasePool := (.node gPool6p13_pool13_part_0231
    gPool6p13_pool13_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0234 : BasePool := (.node gPool6p13_pool13_part_0230
    gPool6p13_pool13_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0235 : BasePool := (.node gPool6p13_pool13_part_0227
    gPool6p13_pool13_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0236 : BasePool := (.leaf ⟨((7511, -1160, -3248), (-2552,
    -7105, -3364), (-2320, 4060, -6815)), 4,
    3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0237 : BasePool := (.leaf ⟨((6583, 4640, 1856), (4640,
    -6815, 580), (1856, 580, -8033)), 4, 3, 19,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0238 : BasePool := (.node gPool6p13_pool13_part_0236
    gPool6p13_pool13_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0239 : BasePool := (.leaf ⟨((-3625, 1856, 7192), (4640,
    6815, 580), (-5800, 4292, -4031)), 2, 6, 14,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0240 : BasePool := (.leaf ⟨((-1537, 5684, 5800), (-116,
    5887, -5800), (-8120, -1160, -1015)), 2, 1, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0241 : BasePool := (.node gPool6p13_pool13_part_0239
    gPool6p13_pool13_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0242 : BasePool := (.node gPool6p13_pool13_part_0238
    gPool6p13_pool13_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0243 : BasePool := (.leaf ⟨((-7105, -3944, -1508),
    (-1160,
    -1015, 8120), (-4060, 7192, 319)), 4, 6,
    14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0244 : BasePool := (.leaf ⟨((3103, -6496, 4060), (-6496,
    -4553, -2320), (4060, -2320, -6815)), 3, 1, 4,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0245 : BasePool := (.node gPool6p13_pool13_part_0243
    gPool6p13_pool13_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0246 : BasePool := (.leaf ⟨((6815, 2320, -4060), (-3248,
    7511, -1160), (3364, 2552, 7105)), 3, 1, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0247 : BasePool := (.leaf ⟨((5887, 116, -5800), (-5684,
    -1537, -5800), (-1160, 8120, -1015)), 4, 1, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0248 : BasePool := (.node gPool6p13_pool13_part_0246
    gPool6p13_pool13_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0249 : BasePool := (.node gPool6p13_pool13_part_0245
    gPool6p13_pool13_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0250 : BasePool := (.node gPool6p13_pool13_part_0242
    gPool6p13_pool13_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0251 : BasePool := (.node gPool6p13_pool13_part_0235
    gPool6p13_pool13_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0252 : BasePool := (.node gPool6p13_pool13_part_0220
    gPool6p13_pool13_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0253 : BasePool := (.node gPool6p13_pool13_part_0189
    gPool6p13_pool13_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0254 : BasePool := (.node gPool6p13_pool13_part_0126
    gPool6p13_pool13_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0255 : BasePool := (.leaf ⟨((2717, -6194, -4750),
    (-494, 4883, -6650), (7790, 2470, 1235)), 3, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0256 : BasePool := (.leaf ⟨((-3325, 3610, 6650), (7334,
    3325, 1862), (-1862, 6650, -4541)), 3, 2, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0257 : BasePool := (.node gPool6p13_pool13_part_0255
    gPool6p13_pool13_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0258 : BasePool := (.leaf ⟨((5985, -5472, 1596), (4560,
    5985, 3420), (-3420, -1596, 7353)), 0, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0259 : BasePool := (.leaf ⟨((3629, -4978, -5510), (5890,
    -1805,
    5510), (-4522, -6346, 2755)), 2, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0260 : BasePool := (.node gPool6p13_pool13_part_0258
    gPool6p13_pool13_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0261 : BasePool := (.node gPool6p13_pool13_part_0257
    gPool6p13_pool13_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0262 : BasePool := (.leaf ⟨((-3325, 7486, 1102),
    (-5890, -1805, -5510), (-4750, -3002, 6061)), 4, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0263 : BasePool := (.leaf ⟨((7885, -1330, 2090),
    (-190, -7277, -3914), (2470, 3686, -6973)), 4, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0264 : BasePool := (.node gPool6p13_pool13_part_0262
    gPool6p13_pool13_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0265 : BasePool := (.leaf ⟨((-8189, -190,
    -1102), (-1102, 2755, 7714), (190, 7790, -2755)), 4, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0266 : BasePool := (.leaf ⟨((6973, 2090, 3914),
    (-2470, 7885, 190), (-3686, -1330, 7277)), 4, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0267 : BasePool := (.node gPool6p13_pool13_part_0265
    gPool6p13_pool13_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0268 : BasePool := (.node gPool6p13_pool13_part_0264
    gPool6p13_pool13_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0269 : BasePool := (.node gPool6p13_pool13_part_0261
    gPool6p13_pool13_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0270 : BasePool := (.leaf ⟨((1805, -5890, -5510), (7486,
    3325, -1102), (3002, -4750, 6061)), 2, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0271 : BasePool := (.leaf ⟨((7277, -190, -3914), (-1330,
    -7885, -2090), (-3686, 2470, -6973)), 2, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0272 : BasePool := (.node gPool6p13_pool13_part_0270
    gPool6p13_pool13_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0273 : BasePool := (.leaf ⟨((2717, -4750, -6194), (7790,
    1235, 2470), (-494, -6650, 4883)), 2, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0274 : BasePool := (.leaf ⟨((1805, -2090, -7790), (874,
    -7885, 2318), (-8018, -1330, -1501)), 4, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0275 : BasePool := (.node gPool6p13_pool13_part_0273
    gPool6p13_pool13_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0276 : BasePool := (.node gPool6p13_pool13_part_0272
    gPool6p13_pool13_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0277 : BasePool := (.leaf ⟨((-4883, -2470, 6194), (6650,
    -1235, 4750), (-494, 7790, 2717)), 4, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0278 : BasePool := (.leaf ⟨((-5491, 5890, -1862), (5662,
    5795, 1634), (2470, -190, -7885)), 4, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0279 : BasePool := (.node gPool6p13_pool13_part_0277
    gPool6p13_pool13_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0280 : BasePool := (.leaf ⟨((-7885, -2090, 1330), (874,
    1805, 8018), (-2318, 7790, -1501)), 4, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0281 : BasePool := (.leaf ⟨((1235, -7790, 2470), (5054,
    -1235, -6422), (6422, 2470, 4579)), 4, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0282 : BasePool := (.node gPool6p13_pool13_part_0280
    gPool6p13_pool13_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0283 : BasePool := (.node gPool6p13_pool13_part_0279
    gPool6p13_pool13_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0284 : BasePool := (.node gPool6p13_pool13_part_0276
    gPool6p13_pool13_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0285 : BasePool := (.node gPool6p13_pool13_part_0269
    gPool6p13_pool13_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0286 : BasePool := (.leaf ⟨((-6973, 2470, -3686), (2090,
    7885, 1330), (3914, 190, -7277)),
    4, 3, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0287 : BasePool := (.leaf ⟨((3059, -1330, -7562), (-3838,
    -7315, -266), (-6650, 3610, -3325)), 2,
    3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0288 : BasePool := (.node gPool6p13_pool13_part_0286
    gPool6p13_pool13_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0289 : BasePool := (.leaf ⟨((435, -7830, -2610), (7470,
    1485, -3210), (3510, -2190, 7155)), 0,
    0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0290 : BasePool := (.leaf ⟨((-7965, 270, -2190), (1530,
    -5235, -6210), (-1590, -6390, 4995)), 0, 0, 8,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0291 : BasePool := (.node gPool6p13_pool13_part_0289
    gPool6p13_pool13_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0292 : BasePool := (.node gPool6p13_pool13_part_0288
    gPool6p13_pool13_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0293 : BasePool := (.leaf ⟨((-6525, 1110, -4950), (4350,
    -2925, -6390), (-2610, -7650,
    1725)), 0, 0, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0294 : BasePool := (.leaf ⟨((7875, -1110, 2250), (1650,
    7875, -1890), (-1890, 2250, 7725)),
    0, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0295 : BasePool := (.node gPool6p13_pool13_part_0293
    gPool6p13_pool13_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0296 : BasePool := (.leaf ⟨((-7965, -1530, 1590), (-270,
    -5235, -6390), (2190, -6210,
    4995)), 0, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0297 : BasePool := (.leaf ⟨((-5085, 5670, -3210), (-270,
    3885, 7290), (6510, 4590,
    -2205)), 0, 0, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0298 : BasePool := (.node gPool6p13_pool13_part_0296
    gPool6p13_pool13_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0299 : BasePool := (.node gPool6p13_pool13_part_0295
    gPool6p13_pool13_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0300 : BasePool := (.node gPool6p13_pool13_part_0292
    gPool6p13_pool13_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0301 : BasePool := (.leaf ⟨((2925, -1110, -7650), (-4350,
    6525,
    -2610), (6390, 4950, 1725)), 0, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0302 : BasePool := (.leaf ⟨((-5715, 90, 5970), (-2610,
    7395,
    -2610),
    (-5370, -3690, -5085)), 0, 0, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0303 : BasePool := (.node gPool6p13_pool13_part_0301
    gPool6p13_pool13_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0304 : BasePool := (.leaf ⟨((-7395, -90, -3690), (2610,
    5715,
    -5370), (2610, -5970, -5085)), 0, 0, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0305 : BasePool := (.leaf ⟨((-2925, 4350, 6390), (1110,
    -6525,
    4950), (7650, 2610, 1725)), 0, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0306 : BasePool := (.node gPool6p13_pool13_part_0304
    gPool6p13_pool13_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0307 : BasePool := (.node gPool6p13_pool13_part_0303
    gPool6p13_pool13_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0308 : BasePool := (.leaf ⟨((-3555, 1590, 7290), (-6990,
    2115, -3870), (-2610, -7830, 435)), 0, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0309 : BasePool := (.leaf ⟨((2925, -7650, 1110), (6390,
    1725,
    -4950), (4350, 2610, 6525)), 0, 0, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0310 : BasePool := (.node gPool6p13_pool13_part_0308
    gPool6p13_pool13_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0311 : BasePool := (.leaf ⟨((1725, -7650, 2610), (-6390,
    -2925, -4350), (4950, -1110, -6525)), 0, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0312 : BasePool := (.leaf ⟨((4995, -1590, -6390), (-2190,
    -7965, 270), (-6210, 1530, -5235)), 0, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0313 : BasePool := (.node gPool6p13_pool13_part_0311
    gPool6p13_pool13_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0314 : BasePool := (.node gPool6p13_pool13_part_0310
    gPool6p13_pool13_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0315 : BasePool := (.node gPool6p13_pool13_part_0307
    gPool6p13_pool13_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0316 : BasePool := (.node gPool6p13_pool13_part_0300
    gPool6p13_pool13_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0317 : BasePool := (.node gPool6p13_pool13_part_0285
    gPool6p13_pool13_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0318 : BasePool := (.leaf ⟨((-6525, -2610, 4350), (1350,
    -7725, -2610), (4890, -1350, 6525)), 0, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0319 : BasePool := (.leaf ⟨((-8205, -90, -990), (-990,
    1485,
    8070), (90, 8130, -1485)), 0, 0, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0320 : BasePool := (.node gPool6p13_pool13_part_0318
    gPool6p13_pool13_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0321 : BasePool := (.leaf ⟨((-1485, 7830, 2190), (-7470,
    -435, -3510), (-3210, -2610, 7155)), 0, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0322 : BasePool := (.leaf ⟨((1485, -7830, 2190), (7470,
    435,
    -3510), (3210, 2610, 7155)), 0, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0323 : BasePool := (.node gPool6p13_pool13_part_0321
    gPool6p13_pool13_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0324 : BasePool := (.node gPool6p13_pool13_part_0320
    gPool6p13_pool13_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0325 : BasePool := (.leaf ⟨((-2835, 1890, 7530), (-7290,
    -3405, -1890), (2670, -7290, 2835)), 0, 0, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0326 : BasePool := (.leaf ⟨((3885, -270, -7290), (-5670,
    5085, -3210), (4590, 6510, 2205)), 0, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0327 : BasePool := (.node gPool6p13_pool13_part_0325
    gPool6p13_pool13_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0328 : BasePool := (.leaf ⟨((-2925, 6390, 4350), (7650,
    1725, 2610), (1110, 4950, -6525)), 0, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0329 : BasePool := (.leaf ⟨((-1485, 7050, 4050), (6450,
    -1485, 4950), (4950, 4050, -5235)), 0, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0330 : BasePool := (.node gPool6p13_pool13_part_0328
    gPool6p13_pool13_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0331 : BasePool := (.node gPool6p13_pool13_part_0327
    gPool6p13_pool13_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0332 : BasePool := (.node gPool6p13_pool13_part_0324
    gPool6p13_pool13_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0333 : BasePool := (.leaf ⟨((7725, 1890, 2250), (-2250,
    7875, 1110), (-1890, -1650, 7875)),
    0, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0334 : BasePool := (.leaf ⟨((-5235, 4950, 4050), (4050,
    -1485, 7050), (4950, 6450, -1485)), 0, 0,
    7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0335 : BasePool := (.node gPool6p13_pool13_part_0333
    gPool6p13_pool13_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0336 : BasePool := (.leaf ⟨((5565, 990, -6030), (4410,
    4995,
    4890), (4230, -6510, 2835)), 0, 0,
    7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0337 : BasePool := (.leaf ⟨((-7155, 3510, -2190), (2610,
    435, -7830), (-3210, -7470, -1485)), 0, 0, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0338 : BasePool := (.node gPool6p13_pool13_part_0336
    gPool6p13_pool13_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0339 : BasePool := (.node gPool6p13_pool13_part_0335
    gPool6p13_pool13_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0340 : BasePool := (.leaf ⟨((-6525, -2610, 4350), (4950,
    -1725, 6390), (-1110, 7650, 2925)),
    0, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0341 : BasePool := (.leaf ⟨((-1245, 7290, 3690), (-5310,
    2115, -5970), (-6210, -3270, 4365)), 0, 0,
    16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0342 : BasePool := (.node gPool6p13_pool13_part_0340
    gPool6p13_pool13_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0343 : BasePool := (.leaf ⟨((-3405, 1890, 7290), (7290,
    2835, 2670), (-1890, 7530, -2835)), 0,
    0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0344 : BasePool := (.leaf ⟨((4995, -2190, -6210), (-1590,
    -7965, 1530), (-6390, 270, -5235)), 0, 0,
    17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0345 : BasePool := (.node gPool6p13_pool13_part_0343
    gPool6p13_pool13_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0346 : BasePool := (.node gPool6p13_pool13_part_0342
    gPool6p13_pool13_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0347 : BasePool := (.node gPool6p13_pool13_part_0339
    gPool6p13_pool13_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0348 : BasePool := (.node gPool6p13_pool13_part_0332
    gPool6p13_pool13_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0349 : BasePool := (.leaf ⟨((-7725, -1350, -2610), (2610,
    -6525, -4350),
    (-1350, -4890, 6525)), 0, 0, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0350 : BasePool := (.leaf ⟨((6435, -4830, -1890), (2730,
    5715, -5310),
    (4410, 3510, 6045)), 0, 0, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0351 : BasePool := (.node gPool6p13_pool13_part_0349
    gPool6p13_pool13_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0352 : BasePool := (.leaf ⟨((4995, -4890, 4410), (6510,
    2835, -4230),
    (990, 6030, 5565)), 0, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0353 : BasePool := (.leaf ⟨((5085, 3690, -5370), (-2610,
    7395, 2610), (5970,
    90, 5715)), 0, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0354 : BasePool := (.node gPool6p13_pool13_part_0352
    gPool6p13_pool13_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0355 : BasePool := (.node gPool6p13_pool13_part_0351
    gPool6p13_pool13_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0356 : BasePool := (.leaf ⟨((-6525, 4950, 1110), (2610,
    1725, 7650),
    (4350, 6390, -2925)), 0, 0, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0357 : BasePool := (.leaf ⟨((-5235, -4050, 4950), (-4950,
    -1485, -6450),
    (4050, -7050, -1485)), 0, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0358 : BasePool := (.node gPool6p13_pool13_part_0356
    gPool6p13_pool13_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0359 : BasePool := (.leaf ⟨((-1485, 8070, 990), (-8130,
    -1485, -90),
    (90, -990, 8205)), 0, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0360 : BasePool := (.leaf ⟨((8205, -990, -90), (90, 1485,
    -8130), (990, 8070,
    1485)), 0, 0, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0361 : BasePool := (.node gPool6p13_pool13_part_0359
    gPool6p13_pool13_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0362 : BasePool := (.node gPool6p13_pool13_part_0358
    gPool6p13_pool13_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0363 : BasePool := (.node gPool6p13_pool13_part_0355
    gPool6p13_pool13_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0364 : BasePool := (.leaf ⟨((1485, -3210, -7470), (-2190,
    7155,
    -3510), (7830, 2610, 435)), 0, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0365 : BasePool := (.leaf ⟨((-5085, 5970, -2610), (5370,
    5715, 2610),
    (3690, -90, -7395)), 0, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0366 : BasePool := (.node gPool6p13_pool13_part_0364
    gPool6p13_pool13_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0367 : BasePool := (.leaf ⟨((-4365, -1110, 6930), (-6990,
    -45, -4410),
    (630, -8190, -915)), 0, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0368 : BasePool := (.leaf ⟨((2345, -3640, -7040), (1160,
    -7105, 4060), (-7840,
    -2140, -1505)), 2, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0369 : BasePool := (.node gPool6p13_pool13_part_0367
    gPool6p13_pool13_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0370 : BasePool := (.node gPool6p13_pool13_part_0366
    gPool6p13_pool13_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0371 : BasePool := (.leaf ⟨((-3385, 6020, 4540), (6740,
    185,
    4780),
    (3380, 5660, -4985)), 2, 0, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0372 : BasePool := (.leaf ⟨((-545, -7340, -3760), (340,
    3745, -7360), (8240,
    -640, 55)), 2, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0373 : BasePool := (.node gPool6p13_pool13_part_0371
    gPool6p13_pool13_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0374 : BasePool := (.leaf ⟨((-2335, -1180, 7840), (-3940,
    7265, -80), (-6880,
    -3760, -2615)), 2, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0375 : BasePool := (.leaf ⟨((7895, -160, 2440), (-640,
    -8095, 1540), (2360, -1660,
    -7745)), 2, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0376 : BasePool := (.node gPool6p13_pool13_part_0374
    gPool6p13_pool13_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0377 : BasePool := (.node gPool6p13_pool13_part_0373
    gPool6p13_pool13_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0378 : BasePool := (.node gPool6p13_pool13_part_0370
    gPool6p13_pool13_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0379 : BasePool := (.node gPool6p13_pool13_part_0363
    gPool6p13_pool13_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0380 : BasePool := (.node gPool6p13_pool13_part_0348
    gPool6p13_pool13_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0381 : BasePool := (.node gPool6p13_pool13_part_0317
    gPool6p13_pool13_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0382 : BasePool := (.leaf ⟨((-1705, 5240,
    6160), (-7160, -3905, 1340), (3760, -5060, 5345)), 2, 0, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0383 : BasePool := (.leaf ⟨((-6265, -5260,
    1180), (-5380, 6215, -860), (-340, -1420, -8135)), 2, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0384 : BasePool := (.node gPool6p13_pool13_part_0382
    gPool6p13_pool13_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0385 : BasePool := (.leaf ⟨((5825,
    -200, -5860), (-5800, 1015, -5800), (860, 8200, 575)), 3, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0386 : BasePool := (.leaf ⟨((-6185, 4760,
    -2720), (680, 4735, 6740), (5440, 4820, -3935)), 3, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0387 : BasePool := (.node gPool6p13_pool13_part_0385
    gPool6p13_pool13_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0388 : BasePool := (.node gPool6p13_pool13_part_0384
    gPool6p13_pool13_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0389 : BasePool := (.leaf ⟨((-6535, 1660, -4780), (3020,
    -4985, -5860), (-4060, -6380, 3335)), 3, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0390 : BasePool := (.leaf ⟨((7895, 640, 2360), (-160,
    8095,
    -1660), (-2440, 1540, 7745)), 3, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0391 : BasePool := (.node gPool6p13_pool13_part_0389
    gPool6p13_pool13_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0392 : BasePool := (.leaf ⟨((-7225, -3860, 1100), (3140,
    -4025, 6500), (-2500, 6100, 4985)), 3, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0393 : BasePool := (.leaf ⟨((6265, -5380, 340), (5260,
    6215,
    1420), (-1180, -860, 8135)), 3, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0394 : BasePool := (.node gPool6p13_pool13_part_0392
    gPool6p13_pool13_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0395 : BasePool := (.node gPool6p13_pool13_part_0391
    gPool6p13_pool13_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0396 : BasePool := (.node gPool6p13_pool13_part_0388
    gPool6p13_pool13_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0397 : BasePool := (.leaf ⟨((-6625, -1700, 4640), (-4900,
    3265, -5800), (-640, -7400, -3625)), 3,
    0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0398 : BasePool := (.leaf ⟨((-7585, -2540, -2080), (3220,
    -4735, -5960), (640, -6280, 5335)), 3, 0,
    18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0399 : BasePool := (.node gPool6p13_pool13_part_0397
    gPool6p13_pool13_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0400 : BasePool := (.leaf ⟨((4535, -5120, 4640), (640,
    -5215, -6380), (6880, 3860, -2465)), 3,
    0, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0401 : BasePool := (.leaf ⟨((6905, -140, -4540), (3940,
    4295, 5860), (2260, -7060, 3655)), 3, 0, 19,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0402 : BasePool := (.node gPool6p13_pool13_part_0400
    gPool6p13_pool13_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0403 : BasePool := (.node gPool6p13_pool13_part_0399
    gPool6p13_pool13_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0404 : BasePool := (.leaf ⟨((-5345, 1340, 6160), (-5060,
    3905, -5240), (-3760, -7160,
    -1705)), 3, 0, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0405 : BasePool := (.leaf ⟨((-7225, -3140, 2500), (3860,
    -4025, 6100), (-1100, 6500,
    4985)), 4, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0406 : BasePool := (.node gPool6p13_pool13_part_0404
    gPool6p13_pool13_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0407 : BasePool := (.leaf ⟨((-4225, 6700, -2360), (-6100,
    -2015, 5200), (3640,
    4400, 5975)), 4, 0, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0408 : BasePool := (.leaf ⟨((4225, 2360, -6700), (3640,
    5975, 4400), (6100, -5200,
    2015)), 4, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0409 : BasePool := (.node gPool6p13_pool13_part_0407
    gPool6p13_pool13_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0410 : BasePool := (.node gPool6p13_pool13_part_0406
    gPool6p13_pool13_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0411 : BasePool := (.node gPool6p13_pool13_part_0403
    gPool6p13_pool13_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0412 : BasePool := (.node gPool6p13_pool13_part_0396
    gPool6p13_pool13_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0413 : BasePool := (.leaf ⟨((1015, 4760, 6680), (-8120,
    1535, 140), (-1160, -6580, 4865)), 4, 0, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0414 : BasePool := (.leaf ⟨((5345, -5060, 3760), (1340,
    -3905,
    -7160), (6160, 5240, -1705)), 4, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0415 : BasePool := (.node gPool6p13_pool13_part_0413
    gPool6p13_pool13_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0416 : BasePool := (.leaf ⟨((-2465, 4640, 6380), (-3520,
    5335, -5240), (-7060, -4280, 385)), 4, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0417 : BasePool := (.leaf ⟨((3335, -1820, -7340), (-7540,
    -185,
    -3380), (580, 8060, -1735)), 4, 0, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0418 : BasePool := (.node gPool6p13_pool13_part_0416
    gPool6p13_pool13_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0419 : BasePool := (.node gPool6p13_pool13_part_0415
    gPool6p13_pool13_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0420 : BasePool := (.leaf ⟨((6815, -1340, 4480),
    (-580, 7615, 3160), (-4640, -2920, 6185)), 4, 0, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0421 : BasePool := (.leaf ⟨((5335, -2080, 5960), (640,
    -7585, -3220), (6280, 2540, -4735)), 4, 0, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0422 : BasePool := (.node gPool6p13_pool13_part_0420
    gPool6p13_pool13_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0423 : BasePool := (.leaf ⟨((-4365, 3270, -6210),
    (-5970, 2115, 5310), (3690, 7290, 1245)), 0, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0424 : BasePool := (.leaf ⟨((-6665, -680, -4840), (2360,
    -7615, -2180), (-4280, -3140, 6335)), 2, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0425 : BasePool := (.node gPool6p13_pool13_part_0423
    gPool6p13_pool13_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0426 : BasePool := (.node gPool6p13_pool13_part_0422
    gPool6p13_pool13_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0427 : BasePool := (.node gPool6p13_pool13_part_0419
    gPool6p13_pool13_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0428 : BasePool := (.leaf ⟨((-2785,
    5120, 5860), (-160, 6185, -5480), (-7780, -1960, -1985)), 2, 0, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0429 : BasePool := (.leaf ⟨((-2015, 7540,
    2720), (-7820, -2465, 1040), (1760, -2320, 7735)), 2, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0430 : BasePool := (.node gPool6p13_pool13_part_0428
    gPool6p13_pool13_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0431 : BasePool := (.leaf ⟨((1535, 140,
    -8120), (-6580, 4865, -1160), (4760, 6680, 1015)), 2, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0432 : BasePool := (.leaf ⟨((7585, 3280, 140),
    (2960, -6985, 3280), (1420, -2960, -7585)), 2, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0433 : BasePool := (.node gPool6p13_pool13_part_0431
    gPool6p13_pool13_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0434 : BasePool := (.node gPool6p13_pool13_part_0430
    gPool6p13_pool13_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0435 : BasePool := (.leaf ⟨((-5945,
    4060, -4060), (140, 5945, 5740), (5740, 4060, -4345)), 2, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0436 : BasePool := (.leaf ⟨((6815, -580,
    -4640), (4540, 2785, 6320), (1120, -7760, 2615)), 2, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0437 : BasePool := (.node gPool6p13_pool13_part_0435
    gPool6p13_pool13_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0438 : BasePool := (.leaf ⟨((-7105,
    -2140, 3640), (4060, -1505, 7040), (-1160, 7840, 2345)), 2, 0, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0439 : BasePool := (.leaf ⟨((-2815, 7540,
    1880), (-1420, -2465, 7760), (7640, 2320, 2135)), 3, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0440 : BasePool := (.node gPool6p13_pool13_part_0438
    gPool6p13_pool13_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0441 : BasePool := (.node gPool6p13_pool13_part_0437
    gPool6p13_pool13_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0442 : BasePool := (.node gPool6p13_pool13_part_0434
    gPool6p13_pool13_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0443 : BasePool := (.node gPool6p13_pool13_part_0427
    gPool6p13_pool13_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0444 : BasePool := (.node gPool6p13_pool13_part_0412
    gPool6p13_pool13_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0445 : BasePool := (.leaf ⟨((-7295, -2260, 3160), (3860,
    -3455, 6440), (-440, 7160, 4105)), 3, 0,
    2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0446 : BasePool := (.leaf ⟨((7295, 3160, -2260), (-440,
    -4105, -7160), (-3860, 6440, -3455)), 3, 0, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0447 : BasePool := (.node gPool6p13_pool13_part_0445
    gPool6p13_pool13_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0448 : BasePool := (.leaf ⟨((-7465, -3080, 1760), (-440,
    -3265, -7580), (3520, -6940, 2785)), 3, 0,
    8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0449 : BasePool := (.leaf ⟨((3625, -7360, 1000), (4640,
    1375, -6700), (5800, 3500, 4735)), 3, 0, 12,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0450 : BasePool := (.node gPool6p13_pool13_part_0448
    gPool6p13_pool13_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0451 : BasePool := (.node gPool6p13_pool13_part_0447
    gPool6p13_pool13_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0452 : BasePool := (.leaf ⟨((6905, 4540, 140), (-2260,
    3655,
    -7060), (-3940, 5860, 4295)),
    3, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0453 : BasePool := (.leaf ⟨((-7735, -1040, 2720), (-2320,
    -2465, -7540), (1760, -7820, 2015)), 3,
    0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0454 : BasePool := (.node gPool6p13_pool13_part_0452
    gPool6p13_pool13_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0455 : BasePool := (.leaf ⟨((6185, 3160, -4480), (-2920,
    7615, 1340), (4640, 580, 6815)), 3,
    0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0456 : BasePool := (.leaf ⟨((2425, -5860, -5300), (140,
    5575, -6100), (7900, 1700, 1735)), 3, 0, 17,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0457 : BasePool := (.node gPool6p13_pool13_part_0455
    gPool6p13_pool13_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0458 : BasePool := (.node gPool6p13_pool13_part_0454
    gPool6p13_pool13_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0459 : BasePool := (.node gPool6p13_pool13_part_0451
    gPool6p13_pool13_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0460 : BasePool := (.leaf ⟨((6185, -680, -5440), (-4760,
    -4735, -4820), (-2720,
    6740, -3935)), 3, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0461 : BasePool := (.leaf ⟨((4985, 6100, -2500), (6500,
    -4025, 3140), (1100, -3860,
    -7225)), 3, 0, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0462 : BasePool := (.node gPool6p13_pool13_part_0460
    gPool6p13_pool13_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0463 : BasePool := (.leaf ⟨((-1375, 8140, -400), (6860,
    1375, 4400), (4400, 400,
    -6985)), 3, 0, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0464 : BasePool := (.leaf ⟨((7265, -3200, 2300), (3200,
    1975, -7360), (2300, 7360, 2975)),
    3, 0, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0465 : BasePool := (.node gPool6p13_pool13_part_0463
    gPool6p13_pool13_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0466 : BasePool := (.node gPool6p13_pool13_part_0462
    gPool6p13_pool13_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0467 : BasePool := (.leaf ⟨((7745, 2440, -1540), (-2360,
    7895, 640), (1660, -160,
    8095)), 3, 0, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0468 : BasePool := (.leaf ⟨((4025, -3860, 6100), (3140,
    7225, 2500), (-6500, 1100, 4985)),
    4, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0469 : BasePool := (.node gPool6p13_pool13_part_0467
    gPool6p13_pool13_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0470 : BasePool := (.leaf ⟨((2785, -7780, -160), (-5860,
    -1985, -5480), (5120, 1960,
    -6185)), 4, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0471 : BasePool := (.leaf ⟨((6815, 3760, -2780), (2320,
    -6985, -3760), (-4060, 2320,
    -6815)), 4, 0, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0472 : BasePool := (.node gPool6p13_pool13_part_0470
    gPool6p13_pool13_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0473 : BasePool := (.node gPool6p13_pool13_part_0469
    gPool6p13_pool13_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0474 : BasePool := (.node gPool6p13_pool13_part_0466
    gPool6p13_pool13_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0475 : BasePool := (.node gPool6p13_pool13_part_0459
    gPool6p13_pool13_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0476 : BasePool := (.leaf ⟨((-185, -8140, -1420), (-220,
    -1415, 8140), (-8260, 220, -185)), 4, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0477 : BasePool := (.leaf ⟨((-7865, -1540, -2020), (-20,
    -6535,
    5060), (-2540, 4820, 6215)), 4, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0478 : BasePool := (.node gPool6p13_pool13_part_0476
    gPool6p13_pool13_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0479 : BasePool := (.leaf ⟨((-8225, 500, -640), (-500,
    2015,
    8000), (640, 8000, -1975)), 4, 0, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0480 : BasePool := (.leaf ⟨((7105, -1960, 3740), (-1160,
    -7945, -1960),
    (4060, 1160, -7105)), 4, 0, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0481 : BasePool := (.node gPool6p13_pool13_part_0479
    gPool6p13_pool13_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0482 : BasePool := (.node gPool6p13_pool13_part_0478
    gPool6p13_pool13_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0483 : BasePool := (.leaf ⟨((-6815, -1120, -4540),
    (-4640,
    2615, 6320), (580, 7760, -2785)), 4, 0, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0484 : BasePool := (.leaf ⟨((3415, -3760, -6520), (7120,
    3935,
    1460), (2440, -6220, 4865)), 4, 0, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0485 : BasePool := (.node gPool6p13_pool13_part_0483
    gPool6p13_pool13_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0486 : BasePool := (.leaf ⟨((-385, 1960, 8020), (3080,
    -7415,
    1960), (7660, 3080, -385)), 4, 0, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0487 : BasePool := (.leaf ⟨((-435, -7830, -2610), (-8154,
    3,
    1350),
    (-1278, 2646, -7725)), 0, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0488 : BasePool := (.node gPool6p13_pool13_part_0486
    gPool6p13_pool13_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0489 : BasePool := (.node gPool6p13_pool13_part_0485
    gPool6p13_pool13_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0490 : BasePool := (.node gPool6p13_pool13_part_0482
    gPool6p13_pool13_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0491 : BasePool := (.leaf ⟨((-4365, 6930, -1110),
    (5214, 4077, 4950), (4698, 1914, -6525)), 0, 1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0492 : BasePool := (.leaf ⟨((-4995, 6390, -1590), (1974,
    3357, 7290), (6282, 4026, -3555)), 0, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0493 : BasePool := (.node gPool6p13_pool13_part_0491
    gPool6p13_pool13_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0494 : BasePool := (.leaf ⟨((6003, -5646, -630), (2610,
    3555, -6990), (5046, 4878, 4365)), 0, 1, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0495 : BasePool := (.leaf ⟨((-915, 6930, 4410), (6174,
    3507,
    -4230), (-5418, 2826, -5565)), 0, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0496 : BasePool := (.node gPool6p13_pool13_part_0494
    gPool6p13_pool13_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0497 : BasePool := (.node gPool6p13_pool13_part_0493
    gPool6p13_pool13_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0498 : BasePool := (.leaf ⟨((6525, 1350, -4890),
    (5046, -2547, 6030), (-522, -7746, -2835)), 0, 1, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0499 : BasePool := (.leaf ⟨((6525, -1350, -4890),
    (1914, -6723, 4410), (-4698, -4614, -4995)), 0, 1, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0500 : BasePool := (.node gPool6p13_pool13_part_0498
    gPool6p13_pool13_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0501 : BasePool := (.leaf ⟨((-3555, 6990,
    2610), (4878, 4365, -5046), (-5646, -630, -6003)), 0, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0502 : BasePool := (.leaf ⟨((-4995, -4410, 4890),
    (-5802, 45, -5886), (3114, -6990, -3123)), 0, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0503 : BasePool := (.node gPool6p13_pool13_part_0501
    gPool6p13_pool13_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0504 : BasePool := (.node gPool6p13_pool13_part_0500
    gPool6p13_pool13_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0505 : BasePool := (.node gPool6p13_pool13_part_0497
    gPool6p13_pool13_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0506 : BasePool := (.node gPool6p13_pool13_part_0490
    gPool6p13_pool13_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0507 : BasePool := (.node gPool6p13_pool13_part_0475
    gPool6p13_pool13_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0508 : BasePool := (.node gPool6p13_pool13_part_0444
    gPool6p13_pool13_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0509 : BasePool := (.node gPool6p13_pool13_part_0381
    gPool6p13_pool13_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p13_pool13_part_0510 : BasePool := (.node gPool6p13_pool13_part_0254
    gPool6p13_pool13_part_0509)

/-- Generated certificate root. -/
noncomputable def pool13 : BasePool := gPool6p13_pool13_part_0510

theorem pool13_ok : poolValid 19 29 dirs19 dirs29 pool13 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
