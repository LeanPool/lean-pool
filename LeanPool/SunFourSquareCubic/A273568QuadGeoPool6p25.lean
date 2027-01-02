/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p25 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool25` for the quad geo pool6p25 case. -/
noncomputable abbrev gPool6p25_pool25Part0000 : BasePool := (.leaf ⟨((7277, 190, -3914), (1330,
    -7885, 2090), (-3686, -2470, -6973)), 4, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0001 : BasePool := (.leaf ⟨((-385, 6380, 5240), (7060,
    -2465,
    3520), (4280, 4640, -5335)), 1, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0002 : BasePool := (.node gPool6p25_pool25Part0000
    gPool6p25_pool25Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0003 : BasePool := (.leaf ⟨((-1985, 7160, 3620), (6920,
    3415,
    -2960), (-4060, 2320, -6815)), 4, 0, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0004 : BasePool := (.leaf ⟨((-7395, 90, 3690), (3654,
    1347,
    7290),
    (-522, 8154, -1245)), 0, 1, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0005 : BasePool := (.node gPool6p25_pool25Part0003
    gPool6p25_pool25Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0006 : BasePool := (.node gPool6p25_pool25Part0002
    gPool6p25_pool25Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0007 : BasePool := (.leaf ⟨((1827, 6990, -4014), (6786,
    -3555, -3102), (-4350, -2610, -6525)), 0, 2, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0008 : BasePool := (.leaf ⟨((319, 6692, -4840), (-4060,
    4345, 5740), (7192, 2156, 3455)), 4, 1, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0009 : BasePool := (.node gPool6p25_pool25Part0007
    gPool6p25_pool25Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0010 : BasePool := (.leaf ⟨((-2615, -1120, 7760), (-7840,
    457, -2576), (-80, -8176, -1207)), 4, 6, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0011 : BasePool := (.leaf ⟨((-7353, 3420, 1596), (1596,
    5985,
    -5472), (-3420, -4560, -5985)), 0, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0012 : BasePool := (.node gPool6p25_pool25Part0010
    gPool6p25_pool25Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0013 : BasePool := (.node gPool6p25_pool25Part0009
    gPool6p25_pool25Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0014 : BasePool := (.node gPool6p25_pool25Part0006
    gPool6p25_pool25Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0015 : BasePool := (.leaf ⟨((1725, -4950,
    -6390), (2610, 6525, -4350), (7650, -1110, 2925)), 0, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0016 : BasePool := (.leaf ⟨((2835, -4890,
    -6030), (7290, -531, 3858), (-2670, -6642, 4131)), 0, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0017 : BasePool := (.node gPool6p25_pool25Part0015
    gPool6p25_pool25Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0018 : BasePool := (.leaf ⟨((5235, 3618,
    -5274), (6210, -1245, 5310), (1530, -7326, -3507)), 0, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0019 : BasePool := (.leaf ⟨((-6815, 2320,
    4060), (-3760, -6985, -2320), (2780, -3760, 6815)), 1, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0020 : BasePool := (.node gPool6p25_pool25Part0018
    gPool6p25_pool25Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0021 : BasePool := (.node gPool6p25_pool25Part0017
    gPool6p25_pool25Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0022 : BasePool := (.leaf ⟨((-7615, 1340, -2920), (-580,
    6815, 4640), (3160, 4480, -6185)), 1, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0023 : BasePool := (.leaf ⟨((-4985, -3380, 5660), (-4540,
    -3385, -6020), (4780, -6740, 185)), 2, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0024 : BasePool := (.node gPool6p25_pool25Part0022
    gPool6p25_pool25Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0025 : BasePool := (.leaf ⟨((-7105, 4060, 1160), (2140,
    1505, 7840), (3640, 7040, -2345)), 3, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0026 : BasePool := (.leaf ⟨((-6215, 5060, -2020), (-4820,
    -6535, -1540), (-2540, 20, 7865)), 4, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0027 : BasePool := (.node gPool6p25_pool25Part0025
    gPool6p25_pool25Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0028 : BasePool := (.node gPool6p25_pool25Part0024
    gPool6p25_pool25Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0029 : BasePool := (.node gPool6p25_pool25Part0021
    gPool6p25_pool25Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0030 : BasePool := (.node gPool6p25_pool25Part0014
    gPool6p25_pool25Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0031 : BasePool := (.leaf ⟨((2975, 7360, -2300), (-7360,
    1975, -3200), (-2300, 3200, 7265)),
    4, 0, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0032 : BasePool := (.leaf ⟨((-4295, -7060, 140), (-5860,
    3655, 4540), (-3940, 2260, -6905)), 4, 0,
    19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0033 : BasePool := (.node gPool6p25_pool25Part0031
    gPool6p25_pool25Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0034 : BasePool := (.leaf ⟨((7725, -2250, -1890), (666,
    -3837, 7290), (-2862, -6966, -3405)), 0,
    1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0035 : BasePool := (.leaf ⟨((45, -8190, 1110), (2946,
    1053,
    7650), (-7722, 354, 2925)), 0, 1, 14,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0036 : BasePool := (.node gPool6p25_pool25Part0034
    gPool6p25_pool25Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0037 : BasePool := (.node gPool6p25_pool25Part0033
    gPool6p25_pool25Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0038 : BasePool := (.leaf ⟨((7725, -1350, -2610), (2646,
    3,
    7830), (-1278, -8154, 435)), 0,
    1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0039 : BasePool := (.leaf ⟨((3123, 7314, -2250), (7650,
    -2925, 1110), (186, -2502, -7875)), 0, 1, 18,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0040 : BasePool := (.node gPool6p25_pool25Part0038
    gPool6p25_pool25Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0041 : BasePool := (.leaf ⟨((-4563, -3270, 6066), (-6534,
    4365, -2562), (-2190, -6210, -4995)), 0,
    2, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0042 : BasePool := (.leaf ⟨((5235, 1530, 6210), (4950,
    -6051, -2682), (4050, 5418, -4749)), 0, 6, 1,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0043 : BasePool := (.node gPool6p25_pool25Part0041
    gPool6p25_pool25Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0044 : BasePool := (.node gPool6p25_pool25Part0040
    gPool6p25_pool25Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0045 : BasePool := (.node gPool6p25_pool25Part0037
    gPool6p25_pool25Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0046 : BasePool := (.leaf ⟨((-6815, 4540, 1120), (-580,
    -2785, 7760), (4640, 6320,
    2615)), 1, 0, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0047 : BasePool := (.leaf ⟨((7895, -640, 2360), (160,
    8095,
    1660), (-2440, -1540, 7745)),
    1, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0048 : BasePool := (.node gPool6p25_pool25Part0046
    gPool6p25_pool25Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0049 : BasePool := (.leaf ⟨((6905, -4540, 140), (2260,
    3655,
    7060), (-3940, -5860, 4295)),
    1, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0050 : BasePool := (.leaf ⟨((4295, -5860, -3940), (7060,
    3655, 2260), (140, -4540, 6905)), 1, 0,
    19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0051 : BasePool := (.node gPool6p25_pool25Part0049
    gPool6p25_pool25Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0052 : BasePool := (.node gPool6p25_pool25Part0048
    gPool6p25_pool25Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0053 : BasePool := (.leaf ⟨((-6185, -5120, -1960), (-160,
    -2785, 7780), (-5480, 5860,
    1985)), 2, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0054 : BasePool := (.leaf ⟨((-65, -5180, 6440), (1540,
    -6335, -5080), (8120, 1160, 1015)),
    2, 0, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0055 : BasePool := (.node gPool6p25_pool25Part0053
    gPool6p25_pool25Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0056 : BasePool := (.leaf ⟨((-1985, -3100, -7400),
    (-7900,
    -575, 2360), (-1400, 7640,
    -2825)), 3, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0057 : BasePool := (.leaf ⟨((-3265, 4900, -5800), (-1700,
    -6625, -4640), (-7400, -640,
    3625)), 3, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0058 : BasePool := (.node gPool6p25_pool25Part0056
    gPool6p25_pool25Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0059 : BasePool := (.node gPool6p25_pool25Part0055
    gPool6p25_pool25Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0060 : BasePool := (.node gPool6p25_pool25Part0052
    gPool6p25_pool25Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0061 : BasePool := (.node gPool6p25_pool25Part0045
    gPool6p25_pool25Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0062 : BasePool := (.node gPool6p25_pool25Part0030
    gPool6p25_pool25Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0063 : BasePool := (.leaf ⟨((-7585, 3220, -640),
    (-2540, -4735, 6280), (2080, 5960, 5335)), 3, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0064 : BasePool := (.leaf ⟨((-5235, -1530, -6210),
    (5274, 3507, -5310), (3618, -7326, -1245)), 0, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0065 : BasePool := (.node gPool6p25_pool25Part0063
    gPool6p25_pool25Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0066 : BasePool := (.leaf ⟨((2979, -4878,
    -5970), (-3378, -6579, 3690), (-6930, 1110, -4365)), 0, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0067 : BasePool := (.leaf ⟨((-6237, 4134,
    -3510), (-3510, -7155, -2190), (-4134, -162, 7155)), 0, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0068 : BasePool := (.node gPool6p25_pool25Part0066
    gPool6p25_pool25Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0069 : BasePool := (.node gPool6p25_pool25Part0065
    gPool6p25_pool25Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0070 : BasePool := (.leaf ⟨((-7155, -2190, -3510), (4014,
    -5373, -4830), (-1002, -5886, 5715)), 0, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0071 : BasePool := (.leaf ⟨((-5565, -4410, 4230), (-4230,
    6909, 1638), (-4410, -1062, -6909)), 0, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0072 : BasePool := (.node gPool6p25_pool25Part0070
    gPool6p25_pool25Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0073 : BasePool := (.leaf ⟨((-4995, -4158, -5106),
    (-2190,
    -4995, 6210), (-6210, 5106, 1917)), 0, 6, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0074 : BasePool := (.leaf ⟨((6569, -280, -5008), (-2408,
    -7415, -2744), (-4400, 3640, -5975)), 1, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0075 : BasePool := (.node gPool6p25_pool25Part0073
    gPool6p25_pool25Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0076 : BasePool := (.node gPool6p25_pool25Part0072
    gPool6p25_pool25Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0077 : BasePool := (.node gPool6p25_pool25Part0069
    gPool6p25_pool25Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0078 : BasePool := (.leaf ⟨((-5695, -1240, -5860), (5704,
    1345, -5828), (1828, -8060, -71)),
    1, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0079 : BasePool := (.leaf ⟨((6815, 1340, -4480), (-3364,
    6905, -3052), (3248, 4340, 6239)), 1, 2,
    19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0080 : BasePool := (.node gPool6p25_pool25Part0078
    gPool6p25_pool25Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0081 : BasePool := (.leaf ⟨((-5345, -6044, 1792), (1340,
    -3385, -7420), (6160, -4508, 3169)), 1,
    6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0082 : BasePool := (.leaf ⟨((5335, -5960, 2080), (4280,
    5417, 4544), (-4640, -1856, 6583)), 1, 6, 14,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0083 : BasePool := (.node gPool6p25_pool25Part0081
    gPool6p25_pool25Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0084 : BasePool := (.node gPool6p25_pool25Part0080
    gPool6p25_pool25Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0085 : BasePool := (.leaf ⟨((3457, 1576, 7340), (-4376,
    -6143, 3380), (6100, -5300, -1735)),
    2, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0086 : BasePool := (.leaf ⟨((7415, -280, 3640), (2408,
    6569,
    -4400), (-2744, 5008, 5975)), 2, 1, 2,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0087 : BasePool := (.node gPool6p25_pool25Part0085
    gPool6p25_pool25Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0088 : BasePool := (.leaf ⟨((223, -6836, 4640), (-2836,
    -4423, -6380), (7760, -1420, -2465)), 2, 1,
    9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0089 : BasePool := (.leaf ⟨((7511, 248, -3440), (1160,
    -7945, 1960), (-3248, -2264, -7255)), 2, 1, 11,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0090 : BasePool := (.node gPool6p25_pool25Part0088
    gPool6p25_pool25Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0091 : BasePool := (.node gPool6p25_pool25Part0087
    gPool6p25_pool25Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0092 : BasePool := (.node gPool6p25_pool25Part0084
    gPool6p25_pool25Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0093 : BasePool := (.node gPool6p25_pool25Part0077
    gPool6p25_pool25Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0094 : BasePool := (.leaf ⟨((-7735, 2720, -1040), (-2912,
    -7241, 2720),
    (-16, 2912, 7735)), 2, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0095 : BasePool := (.leaf ⟨((3625, -4640, -5800), (6304,
    5335, -328), (3928,
    -4280, 5879)), 2, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0096 : BasePool := (.node gPool6p25_pool25Part0094
    gPool6p25_pool25Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0097 : BasePool := (.leaf ⟨((-4423, -6700, -1964), (-500,
    -2015, 8000),
    (-6964, 4400, 673)), 2, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0098 : BasePool := (.leaf ⟨((7105, -3896, 1628), (-1160,
    -4865, -6580),
    (4060, 5428, -4729)), 2, 6, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0099 : BasePool := (.node gPool6p25_pool25Part0097
    gPool6p25_pool25Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0100 : BasePool := (.node gPool6p25_pool25Part0096
    gPool6p25_pool25Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0101 : BasePool := (.leaf ⟨((-2785, -2332, -7424), (580,
    7801, -2668), (7760, -1420, -2465)), 2, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0102 : BasePool := (.leaf ⟨((-7423, 1336, 3380), (3464,
    4927,
    5660), (-1100, 6500, -4985)), 3, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0103 : BasePool := (.node gPool6p25_pool25Part0101
    gPool6p25_pool25Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0104 : BasePool := (.leaf ⟨((5503, -6100, 904), (-4780,
    -4985, -4540), (3896, 2500, -6847)), 3, 2, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0105 : BasePool := (.leaf ⟨((-505, -1340, 8140), (8228,
    -671,
    400), (596, 8128, 1375)), 4, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0106 : BasePool := (.node gPool6p25_pool25Part0104
    gPool6p25_pool25Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0107 : BasePool := (.node gPool6p25_pool25Part0103
    gPool6p25_pool25Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0108 : BasePool := (.node gPool6p25_pool25Part0100
    gPool6p25_pool25Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0109 : BasePool := (.leaf ⟨((-3455, 7160, -2260),
    (-6952, -2111, 3940), (2836, 3548, 6905)), 4, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0110 : BasePool := (.leaf ⟨((-4225, 6100, 3640), (5908,
    5369, -2140), (-3944, 1508, -7105)), 4, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0111 : BasePool := (.node gPool6p25_pool25Part0109
    gPool6p25_pool25Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0112 : BasePool := (.leaf ⟨((3871, -4720, -5572),
    (-2272, 5215, -5996), (6940, 4340, 1145)), 4, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0113 : BasePool := (.leaf ⟨((4103, 3940, -5996), (-2300,
    7265, 3200), (6796, 80, 4703)), 4, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0114 : BasePool := (.node gPool6p25_pool25Part0112
    gPool6p25_pool25Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0115 : BasePool := (.node gPool6p25_pool25Part0111
    gPool6p25_pool25Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0116 : BasePool := (.leaf ⟨((7585, -3220, -640),
    (-140, -1927, 8036), (-3280, -7364, -1823)), 4, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0117 : BasePool := (.leaf ⟨((4161, -2052, 6840),
    (-2052, 7239, 3420), (-6840, -3420, 3135)), 0, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0118 : BasePool := (.node gPool6p25_pool25Part0116
    gPool6p25_pool25Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0119 : BasePool := (.leaf ⟨((3135, -7524,
    -1368), (3420, 57, 7524), (-6840, -3420, 3135)), 0, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0120 : BasePool := (.leaf ⟨((-2755, 5510, -5510),
    (4522, -3629, -5890), (-6346, -4978, -1805)), 2, 1, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0121 : BasePool := (.node gPool6p25_pool25Part0119
    gPool6p25_pool25Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0122 : BasePool := (.node gPool6p25_pool25Part0118
    gPool6p25_pool25Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0123 : BasePool := (.node gPool6p25_pool25Part0115
    gPool6p25_pool25Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0124 : BasePool := (.node gPool6p25_pool25Part0108
    gPool6p25_pool25Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0125 : BasePool := (.node gPool6p25_pool25Part0093
    gPool6p25_pool25Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0126 : BasePool := (.node gPool6p25_pool25Part0062
    gPool6p25_pool25Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0127 : BasePool := (.leaf ⟨((-7353, 1596, -3420), (-3420,
    -5985, 4560), (-1596, 5472, 5985)), 0, 1,
    0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0128 : BasePool := (.leaf ⟨((-2925, -6390, 4350), (-7650,
    1725, -2610), (1110, -4950, -6525)), 0, 0, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0129 : BasePool := (.node gPool6p25_pool25Part0127
    gPool6p25_pool25Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0130 : BasePool := (.leaf ⟨((-6525, -1350, -4890), (2610,
    -7725, -1350), (-4350, -2610, 6525)), 0, 0,
    17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0131 : BasePool := (.leaf ⟨((-1235, 6422, 5054), (-2470,
    4579, -6422), (-7790, -2470, 1235)), 4, 6, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0132 : BasePool := (.node gPool6p25_pool25Part0130
    gPool6p25_pool25Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0133 : BasePool := (.node gPool6p25_pool25Part0129
    gPool6p25_pool25Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0134 : BasePool := (.leaf ⟨((7875, 1890, -1650), (-2250,
    7725, -1890), (1110, 2250, 7875)),
    0, 0, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0135 : BasePool := (.leaf ⟨((-7155, -3210, -2610), (2190,
    1485, -7830), (3510, -7470, -435)), 0, 0,
    16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0136 : BasePool := (.node gPool6p25_pool25Part0134
    gPool6p25_pool25Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0137 : BasePool := (.leaf ⟨((6815, 3620, -2960), (-4060,
    1985, -6920), (-2320, 7160, 3415)), 2,
    0, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0138 : BasePool := (.leaf ⟨((1015, 6680, -4760), (-1160,
    4865, 6580), (8120, -140, 1535)), 3, 0, 7,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0139 : BasePool := (.node gPool6p25_pool25Part0137
    gPool6p25_pool25Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0140 : BasePool := (.node gPool6p25_pool25Part0136
    gPool6p25_pool25Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0141 : BasePool := (.node gPool6p25_pool25Part0133
    gPool6p25_pool25Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0142 : BasePool := (.leaf ⟨((-1025, -8200, -140), (-1000,
    265, -8200), (8140, -1000,
    -1025)), 3, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0143 : BasePool := (.leaf ⟨((7395, -3690, -90), (-3654,
    -7347, 990), (-522, -846, -8205)),
    0, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0144 : BasePool := (.node gPool6p25_pool25Part0142
    gPool6p25_pool25Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0145 : BasePool := (.leaf ⟨((-963, -8130, -1134), (-5634,
    1485, -5862), (5970, 90, -5715)),
    0, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0146 : BasePool := (.leaf ⟨((2547, 7290, 2946), (-2454,
    -2205, 7578), (7470, -3210, 1485)), 0, 2,
    3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0147 : BasePool := (.node gPool6p25_pool25Part0145
    gPool6p25_pool25Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0148 : BasePool := (.node gPool6p25_pool25Part0144
    gPool6p25_pool25Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0149 : BasePool := (.leaf ⟨((-2205, 4590, 6510), (-6942,
    2205, -3906), (-3906, -6510,
    3267)), 0, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0150 : BasePool := (.leaf ⟨((2115, 1098, -7914), (1590,
    7965, 1530), (7830, -1914, 1827)),
    0, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0151 : BasePool := (.node gPool6p25_pool25Part0149
    gPool6p25_pool25Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0152 : BasePool := (.leaf ⟨((-1865, -3440, 7280), (-1264,
    -7255, -3752), (7952, -1960,
    1111)), 2, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0153 : BasePool := (.leaf ⟨((1271, -1240, -8072), (-3928,
    -7255, 496), (-7160, 3760,
    -1705)), 2, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0154 : BasePool := (.node gPool6p25_pool25Part0152
    gPool6p25_pool25Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0155 : BasePool := (.node gPool6p25_pool25Part0151
    gPool6p25_pool25Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0156 : BasePool := (.node gPool6p25_pool25Part0148
    gPool6p25_pool25Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0157 : BasePool := (.node gPool6p25_pool25Part0141
    gPool6p25_pool25Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0158 : BasePool := (.leaf ⟨((3455, 4460, 6040), (-7316,
    505, 3812), (1688, -6940, 4159)), 2, 2, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0159 : BasePool := (.leaf ⟨((5335, 4280, -4640), (328,
    5879,
    5800), (6304, -3928, 3625)), 3, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0160 : BasePool := (.node gPool6p25_pool25Part0158
    gPool6p25_pool25Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0161 : BasePool := (.leaf ⟨((1025, -6644, -4808), (8140,
    1415,
    -220), (1000, -4708, 6719)), 4, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0162 : BasePool := (.leaf ⟨((4865, -140, -6680), (3020,
    7417, 2044),
    (5960, -3644, 4417)), 4, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0163 : BasePool := (.node gPool6p25_pool25Part0161
    gPool6p25_pool25Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0164 : BasePool := (.node gPool6p25_pool25Part0160
    gPool6p25_pool25Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0165 : BasePool := (.leaf ⟨((65, 4732, -6776), (-7420,
    -2951, -2132), (-3640, 6100, 4225)), 4, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0166 : BasePool := (.leaf ⟨((1805, -7790, 2090), (5510,
    2755,
    5510), (-5890, 190, 5795)), 3, 0, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0167 : BasePool := (.node gPool6p25_pool25Part0165
    gPool6p25_pool25Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0168 : BasePool := (.leaf ⟨((5191, 4988, 4060), (-6380,
    3335,
    4060), (812, -5684, 5945)), 3, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0169 : BasePool := (.leaf ⟨((7105, 1160, 4060), (1160,
    7105,
    -4060),
    (-4060, 4060, 5945)), 3, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0170 : BasePool := (.node gPool6p25_pool25Part0168
    gPool6p25_pool25Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0171 : BasePool := (.node gPool6p25_pool25Part0167
    gPool6p25_pool25Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0172 : BasePool := (.node gPool6p25_pool25Part0164
    gPool6p25_pool25Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0173 : BasePool := (.leaf ⟨((-2465, 2668, -7424),
    (6380, 5249, -232), (4640, -5800, -3625)), 1, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0174 : BasePool := (.leaf ⟨((-4025, -6500, 3140), (-6100,
    4985, 2500), (-3860, -1100, -7225)), 2, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0175 : BasePool := (.node gPool6p25_pool25Part0173
    gPool6p25_pool25Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0176 : BasePool := (.leaf ⟨((385, -7060, -4280),
    (-6380, 2465, -4640), (5240, 3520, -5335)), 3, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0177 : BasePool := (.leaf ⟨((3415, -6520, 3760), (2440,
    4865, 6220), (-7120, -1460, 3935)), 3, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0178 : BasePool := (.node gPool6p25_pool25Part0176
    gPool6p25_pool25Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0179 : BasePool := (.node gPool6p25_pool25Part0175
    gPool6p25_pool25Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0180 : BasePool := (.leaf ⟨((-3871, -4400,
    -5828), (-6272, -1375, 5204), (-3740, 6860, -2695)), 4, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0181 : BasePool := (.leaf ⟨((1375, -4400,
    -6860), (-400, -6985, 4400), (-8140, -400, -1375)), 1, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0182 : BasePool := (.node gPool6p25_pool25Part0180
    gPool6p25_pool25Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0183 : BasePool := (.leaf ⟨((-2205,
    7290, -3210), (4590, 3885, 5670), (6510, -270, -5085)), 0, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0184 : BasePool := (.leaf ⟨((8225, 812,
    -16), (-500, 5191, 6412), (640, -6380, 5215)), 1, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0185 : BasePool := (.node gPool6p25_pool25Part0183
    gPool6p25_pool25Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0186 : BasePool := (.node gPool6p25_pool25Part0182
    gPool6p25_pool25Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0187 : BasePool := (.node gPool6p25_pool25Part0179
    gPool6p25_pool25Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0188 : BasePool := (.node gPool6p25_pool25Part0172
    gPool6p25_pool25Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0189 : BasePool := (.node gPool6p25_pool25Part0157
    gPool6p25_pool25Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0190 : BasePool := (.leaf ⟨((4365, 6210, -3270), (-3690,
    -1245, -7290), (-5970, 5310, 2115)), 0, 0, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0191 : BasePool := (.leaf ⟨((7315, 3610, -1330), (266,
    -3325, -7562), (-3838, 6650, -3059)), 2, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0192 : BasePool := (.node gPool6p25_pool25Part0190
    gPool6p25_pool25Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0193 : BasePool := (.leaf ⟨((-5215, -4720, -4340),
    (-6160,
    2135, 5080), (-1780, 6440, -4865)), 2, 0, 9,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0194 : BasePool := (.leaf ⟨((5715, 4830, 3510), (-2730,
    6435, -4410), (-5310, 1890, 6045)), 0, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0195 : BasePool := (.node gPool6p25_pool25Part0193
    gPool6p25_pool25Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0196 : BasePool := (.node gPool6p25_pool25Part0192
    gPool6p25_pool25Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0197 : BasePool := (.leaf ⟨((6185, 4480, 3160), (-4640,
    6815, -580), (-2920, -1340, 7615)), 4, 0,
    19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0198 : BasePool := (.leaf ⟨((-7533, -2670, 2106), (-3006,
    2835, -7158), (1590, -7290, -3555)), 0, 2, 7,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0199 : BasePool := (.node gPool6p25_pool25Part0197
    gPool6p25_pool25Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0200 : BasePool := (.leaf ⟨((45, -7218, -4026), (6990,
    -2115, 3870), (-4410, -3426, 6093)), 0, 6, 9,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0201 : BasePool := (.leaf ⟨((-3265, -6940, -3080), (4900,
    -4487, 4916), (-5800, 116, 5887)), 2, 6, 19,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0202 : BasePool := (.node gPool6p25_pool25Part0200
    gPool6p25_pool25Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0203 : BasePool := (.node gPool6p25_pool25Part0199
    gPool6p25_pool25Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0204 : BasePool := (.node gPool6p25_pool25Part0196
    gPool6p25_pool25Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0205 : BasePool := (.leaf ⟨((3199, 7532, -1160), (6380,
    -3335, -4060), (-4168, 676,
    -7105)), 3, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0206 : BasePool := (.leaf ⟨((-5191, 6412, 500), (6380,
    5215,
    -640), (-812, -16, -8225)),
    3, 1, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0207 : BasePool := (.node gPool6p25_pool25Part0205
    gPool6p25_pool25Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0208 : BasePool := (.leaf ⟨((1235, -8170, -190), (-7790,
    -1235, 2470), (-2470, -190,
    -7885)), 1, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0209 : BasePool := (.leaf ⟨((-1827, 6786, 4350), (7830,
    435,
    2610), (1914, 4698, -6525)),
    0, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0210 : BasePool := (.node gPool6p25_pool25Part0208
    gPool6p25_pool25Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0211 : BasePool := (.node gPool6p25_pool25Part0207
    gPool6p25_pool25Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0212 : BasePool := (.leaf ⟨((855, -6840, -4560), (7752,
    -855, 2736), (-2736, -4560,
    6327)), 0, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0213 : BasePool := (.leaf ⟨((855, 6840, 4560), (-7752,
    -855,
    2736), (2736, -4560, 6327)),
    0, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0214 : BasePool := (.node gPool6p25_pool25Part0212
    gPool6p25_pool25Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0215 : BasePool := (.leaf ⟨((6525, 4698, -1914), (-2610,
    435, -7830), (-4350, 6786, 1827)),
    0, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0216 : BasePool := (.leaf ⟨((3335, 7540, 580), (7076,
    -3335,
    2668), (2668, -580, -7801)), 4, 2, 3,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0217 : BasePool := (.node gPool6p25_pool25Part0215
    gPool6p25_pool25Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0218 : BasePool := (.node gPool6p25_pool25Part0214
    gPool6p25_pool25Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0219 : BasePool := (.node gPool6p25_pool25Part0211
    gPool6p25_pool25Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0220 : BasePool := (.node gPool6p25_pool25Part0204
    gPool6p25_pool25Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0221 : BasePool := (.leaf ⟨((5945, 4060, 4060), (5684,
    -3335, -4988), (-812,
    6380, -5191)), 4, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0222 : BasePool := (.leaf ⟨((2233, 6844, 4060), (4756,
    2233,
    -6380), (-6380, 4060,
    -3335)), 1, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0223 : BasePool := (.node gPool6p25_pool25Part0221
    gPool6p25_pool25Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0224 : BasePool := (.leaf ⟨((-2465, 7540, 2320), (-116,
    -2465, 7888), (7888, 2320,
    841)), 1, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0225 : BasePool := (.leaf ⟨((589, 8170, 1102), (-2698,
    1235,
    -7714), (-7790, 190, 2755)), 1,
    2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0226 : BasePool := (.node gPool6p25_pool25Part0224
    gPool6p25_pool25Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0227 : BasePool := (.node gPool6p25_pool25Part0223
    gPool6p25_pool25Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0228 : BasePool := (.leaf ⟨((-1805, 5510, -5890), (-6346,
    2755, 4522), (4978, 5510,
    3629)), 4, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0229 : BasePool := (.leaf ⟨((6061, 5510, -1102), (-3002,
    1805, -7486), (-4750, 5890, 3325)),
    4, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0230 : BasePool := (.node gPool6p25_pool25Part0228
    gPool6p25_pool25Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0231 : BasePool := (.leaf ⟨((-5149, -2090, 6118), (3382,
    5795, 4826), (-5510, 5510, -2755)),
    4, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0232 : BasePool := (.leaf ⟨((3325, 7334, 1862), (3610,
    -3325, 6650), (6650, -1862, -4541)), 4, 5,
    0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0233 : BasePool := (.node gPool6p25_pool25Part0231
    gPool6p25_pool25Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0234 : BasePool := (.node gPool6p25_pool25Part0230
    gPool6p25_pool25Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0235 : BasePool := (.node gPool6p25_pool25Part0227
    gPool6p25_pool25Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0236 : BasePool := (.leaf ⟨((1805, 7790, 2090), (-8018,
    1501, 1330), (874, -2318,
    7885)), 1, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0237 : BasePool := (.leaf ⟨((-3059, 3838, -6650), (1330,
    7315, 3610), (7562, 266, -3325)),
    1, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0238 : BasePool := (.node gPool6p25_pool25Part0236
    gPool6p25_pool25Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0239 : BasePool := (.leaf ⟨((2717, 7106, 3230), (-7106,
    3667, -2090), (-3230, -2090,
    7315)), 1, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0240 : BasePool := (.leaf ⟨((2835, -6030, 4890), (4230,
    5565, 4410), (-6510, 990, 4995)),
    0, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0241 : BasePool := (.node gPool6p25_pool25Part0239
    gPool6p25_pool25Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0242 : BasePool := (.node gPool6p25_pool25Part0238
    gPool6p25_pool25Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0243 : BasePool := (.leaf ⟨((-5085, -6510, 270), (3210,
    -2205, 7290), (-5670, 4590,
    3885)), 0, 0, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0244 : BasePool := (.leaf ⟨((5085, 5670, 3210), (-270,
    -3885, 7290), (6510, -4590, -2205)),
    0, 0, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0245 : BasePool := (.node gPool6p25_pool25Part0243
    gPool6p25_pool25Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0246 : BasePool := (.leaf ⟨((-45, -6990, -4410), (-1110,
    -4365, 6930), (-8190, 630,
    -915)), 0, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0247 : BasePool := (.leaf ⟨((5565, 4230, 4410), (-6030,
    2835, 4890), (990, -6510, 4995)),
    0, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0248 : BasePool := (.node gPool6p25_pool25Part0246
    gPool6p25_pool25Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0249 : BasePool := (.node gPool6p25_pool25Part0245
    gPool6p25_pool25Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0250 : BasePool := (.node gPool6p25_pool25Part0242
    gPool6p25_pool25Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0251 : BasePool := (.node gPool6p25_pool25Part0235
    gPool6p25_pool25Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0252 : BasePool := (.node gPool6p25_pool25Part0220
    gPool6p25_pool25Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0253 : BasePool := (.node gPool6p25_pool25Part0189
    gPool6p25_pool25Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0254 : BasePool := (.node gPool6p25_pool25Part0126
    gPool6p25_pool25Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0255 : BasePool := (.leaf ⟨((2835, 6030,
    -4890), (-4230, 5565, 4410), (6510, 990, 4995)), 0, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0256 : BasePool := (.leaf ⟨((-1725, 4950, -6390),
    (-2610, -6525, -4350), (-7650, 1110, 2925)), 0, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0257 : BasePool := (.node gPool6p25_pool25Part0255
    gPool6p25_pool25Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0258 : BasePool := (.leaf ⟨((4995, 6390,
    1590), (6210, -5235, 1530), (2190, 270, -7965)), 0, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0259 : BasePool := (.leaf ⟨((2835, -7290, 2670),
    (1890, 3405, 7290), (-7530, -1890, 2835)), 0, 0, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0260 : BasePool := (.node gPool6p25_pool25Part0258
    gPool6p25_pool25Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0261 : BasePool := (.node gPool6p25_pool25Part0257
    gPool6p25_pool25Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0262 : BasePool := (.leaf ⟨((5565, 6030,
    -990), (-4230, 2835, -6510), (-4410, 4890, 4995)), 0, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0263 : BasePool := (.leaf ⟨((-3405, 7290,
    -1890), (-1890, -2835, -7530), (-7290, -2670, 2835)), 0, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0264 : BasePool := (.node gPool6p25_pool25Part0262
    gPool6p25_pool25Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0265 : BasePool := (.leaf ⟨((-4365,
    630, 6990), (6930, -915, 4410), (1110, 8190, -45)), 0, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0266 : BasePool := (.leaf ⟨((4365, 6990, 630),
    (-1110, -45, 8190), (6930, -4410, 915)), 0, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0267 : BasePool := (.node gPool6p25_pool25Part0265
    gPool6p25_pool25Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0268 : BasePool := (.node gPool6p25_pool25Part0264
    gPool6p25_pool25Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0269 : BasePool := (.node gPool6p25_pool25Part0261
    gPool6p25_pool25Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0270 : BasePool := (.leaf ⟨((-6335, -2180, 4840), (3140,
    -7615, 680), (4280, 2360, 6665)), 1, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0271 : BasePool := (.leaf ⟨((-2495, 4540, -6440), (5060,
    -4255, -4960), (-6040, -5440, -1495)), 1, 0, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0272 : BasePool := (.node gPool6p25_pool25Part0270
    gPool6p25_pool25Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0273 : BasePool := (.leaf ⟨((5335, -5960, 2080), (-6280,
    -4735, 2540), (-640, -3220, -7585)), 1, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0274 : BasePool := (.leaf ⟨((-4025, -6500, -3140),
    (-6100,
    4985, -2500), (3860, 1100, -7225)), 1, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0275 : BasePool := (.node gPool6p25_pool25Part0273
    gPool6p25_pool25Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0276 : BasePool := (.node gPool6p25_pool25Part0272
    gPool6p25_pool25Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0277 : BasePool := (.leaf ⟨((-4865, 5080, -4340), (-6440,
    -2135, 4720), (1780, 6160, 5215)), 1, 0,
    17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0278 : BasePool := (.leaf ⟨((3455, 2260, -7160), (3860,
    -7295, -440), (-6440, -3160, -4105)), 4, 0, 4,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0279 : BasePool := (.node gPool6p25_pool25Part0277
    gPool6p25_pool25Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0280 : BasePool := (.leaf ⟨((2015, -500, -8000), (500,
    -8225, 640), (-8000, -640, -1975)), 4, 0, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0281 : BasePool := (.leaf ⟨((3415, 6920, 2960), (-7160,
    1985, 3620), (2320, -4060, 6815)), 4, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0282 : BasePool := (.node gPool6p25_pool25Part0280
    gPool6p25_pool25Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0283 : BasePool := (.node gPool6p25_pool25Part0279
    gPool6p25_pool25Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0284 : BasePool := (.node gPool6p25_pool25Part0276
    gPool6p25_pool25Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0285 : BasePool := (.node gPool6p25_pool25Part0269
    gPool6p25_pool25Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0286 : BasePool := (.leaf ⟨((1975, 3200, -7360), (-3200,
    7265, 2300), (7360, 2300,
    2975)), 4, 0, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0287 : BasePool := (.leaf ⟨((-2615, 7760, -1120), (-6320,
    -2785, -4540), (-4640, -580,
    6815)), 4, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0288 : BasePool := (.node gPool6p25_pool25Part0286
    gPool6p25_pool25Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0289 : BasePool := (.leaf ⟨((-2465, -7540, -2320), (1420,
    -2815, 7640), (-7760,
    1880, 2135)), 4, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0290 : BasePool := (.leaf ⟨((-3335, 5060, -5620), (-6380,
    1415, 5060), (4060, 6380,
    3335)), 4, 0, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0291 : BasePool := (.node gPool6p25_pool25Part0289
    gPool6p25_pool25Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0292 : BasePool := (.node gPool6p25_pool25Part0288
    gPool6p25_pool25Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0293 : BasePool := (.leaf ⟨((-2115, 6990, 3870), (-1590,
    3555, -7290),
    (-7830, -2610, 435)), 0, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0294 : BasePool := (.leaf ⟨((-545, -8240, 340), (-3760,
    -55,
    -7360), (7340,
    -640, -3745)), 1, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0295 : BasePool := (.node gPool6p25_pool25Part0293
    gPool6p25_pool25Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0296 : BasePool := (.leaf ⟨((-4985, -6500, -1100), (6100,
    -4025, -3860),
    (2500, -3140, 7225)), 1, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0297 : BasePool := (.leaf ⟨((-2615, -7760, 1120), (6320,
    -2785, -4540),
    (4640, -580, 6815)), 1, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0298 : BasePool := (.node gPool6p25_pool25Part0296
    gPool6p25_pool25Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0299 : BasePool := (.node gPool6p25_pool25Part0295
    gPool6p25_pool25Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0300 : BasePool := (.node gPool6p25_pool25Part0292
    gPool6p25_pool25Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0301 : BasePool := (.leaf ⟨((4865, -6440, 1780),
    (-5080, -2135, 6160), (-4340, -4720, -5215)), 4, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0302 : BasePool := (.leaf ⟨((-7295, -3160, -2260),
    (440, 4105, -7160), (3860, -6440, -3455)), 4, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0303 : BasePool := (.node gPool6p25_pool25Part0301
    gPool6p25_pool25Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0304 : BasePool := (.leaf ⟨((-2785, -6980,
    -3440), (-3140, -2335, 7280), (-7120, 3760, -1865)), 4, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0305 : BasePool := (.leaf ⟨((-1025, -8140,
    -1000), (140, -1025, 8200), (-8200, 1000, 265)), 4, 0, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0306 : BasePool := (.node gPool6p25_pool25Part0304
    gPool6p25_pool25Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0307 : BasePool := (.node gPool6p25_pool25Part0303
    gPool6p25_pool25Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0308 : BasePool := (.leaf ⟨((8135, 1180, -860), (-340,
    6265,
    5380), (1420, -5260, 6215)), 4, 0, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0309 : BasePool := (.leaf ⟨((1245,
    -5310, 6210), (-7290, 2115, 3270), (-3690, -5970, -4365)), 0, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0310 : BasePool := (.node gPool6p25_pool25Part0308
    gPool6p25_pool25Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0311 : BasePool := (.leaf ⟨((-2115, -6990, -3870), (1590,
    3555, -7290), (7830, -2610, 435)), 0, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0312 : BasePool := (.leaf ⟨((2115, -3270, 7290), (5970,
    -4365, -3690), (5310, 6210, 1245)), 0, 0, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0313 : BasePool := (.node gPool6p25_pool25Part0311
    gPool6p25_pool25Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0314 : BasePool := (.node gPool6p25_pool25Part0310
    gPool6p25_pool25Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0315 : BasePool := (.node gPool6p25_pool25Part0307
    gPool6p25_pool25Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0316 : BasePool := (.node gPool6p25_pool25Part0300
    gPool6p25_pool25Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0317 : BasePool := (.node gPool6p25_pool25Part0285
    gPool6p25_pool25Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0318 : BasePool := (.leaf ⟨((-5085, 6510, -270), (-3210,
    -2205, 7290), (5670, 4590,
    3885)), 0, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0319 : BasePool := (.leaf ⟨((5825, 860, -5800), (5860,
    -575,
    5800), (200, -8200, -1015)),
    1, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0320 : BasePool := (.node gPool6p25_pool25Part0318
    gPool6p25_pool25Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0321 : BasePool := (.leaf ⟨((-55, 8240, -640), (3760,
    -545,
    -7340), (-7360, -340, -3745)),
    1, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0322 : BasePool := (.leaf ⟨((-65, -8120, 1540), (6440,
    -1015, -5080), (5180, 1160, 6335)), 1, 0,
    18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0323 : BasePool := (.node gPool6p25_pool25Part0321
    gPool6p25_pool25Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0324 : BasePool := (.node gPool6p25_pool25Part0320
    gPool6p25_pool25Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0325 : BasePool := (.leaf ⟨((-1985, 7400, -3100), (1400,
    -2825, -7640), (-7900, -2360,
    -575)), 4, 0, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0326 : BasePool := (.leaf ⟨((5945, 5740, -140), (4060,
    -4345, -5740), (-4060, 4060,
    -5945)), 4, 0, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0327 : BasePool := (.node gPool6p25_pool25Part0325
    gPool6p25_pool25Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0328 : BasePool := (.leaf ⟨((-4865, -6520, 1460), (2440,
    -3415, -7120), (6220,
    -3760, 3935)), 4, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0329 : BasePool := (.leaf ⟨((2115, 3270, -7290), (-5970,
    -4365, -3690), (-5310,
    6210, 1245)), 0, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0330 : BasePool := (.node gPool6p25_pool25Part0328
    gPool6p25_pool25Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0331 : BasePool := (.node gPool6p25_pool25Part0327
    gPool6p25_pool25Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0332 : BasePool := (.node gPool6p25_pool25Part0324
    gPool6p25_pool25Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0333 : BasePool := (.leaf ⟨((-575, 5860, 5800), (-860,
    -5825,
    5800), (8200, -200, 1015)), 1, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0334 : BasePool := (.leaf ⟨((2205, 7290, 3210), (-2454,
    -2547, 7470),
    (7578, -2946, 1485)), 0, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0335 : BasePool := (.node gPool6p25_pool25Part0333
    gPool6p25_pool25Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0336 : BasePool := (.leaf ⟨((-1245, -6210, -5310), (8046,
    3,
    -1890),
    (1422, -5454, 6045)), 0, 1, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0337 : BasePool := (.leaf ⟨((-3555, -6990, -2610),
    (-6786,
    1827, 4350),
    (-3102, 4014, -6525)), 0, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0338 : BasePool := (.node gPool6p25_pool25Part0336
    gPool6p25_pool25Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0339 : BasePool := (.node gPool6p25_pool25Part0335
    gPool6p25_pool25Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0340 : BasePool := (.leaf ⟨((6003, -5646, 630), (2610,
    3555,
    6990), (-5046, -4878, 4365)), 0, 1, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0341 : BasePool := (.leaf ⟨((2547, 5046, 6030), (1350,
    -6525, 4890),
    (7746, -522, -2835)), 0, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0342 : BasePool := (.node gPool6p25_pool25Part0340
    gPool6p25_pool25Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0343 : BasePool := (.leaf ⟨((-3, 2646, -7830), (-1350,
    -7725, -2610),
    (-8154, 1278, 435)), 0, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0344 : BasePool := (.leaf ⟨((2205, 4590, -6510), (1806,
    -6867, -4230), (-7758,
    -294, -2835)), 0, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0345 : BasePool := (.node gPool6p25_pool25Part0343
    gPool6p25_pool25Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0346 : BasePool := (.node gPool6p25_pool25Part0342
    gPool6p25_pool25Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0347 : BasePool := (.node gPool6p25_pool25Part0339
    gPool6p25_pool25Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0348 : BasePool := (.node gPool6p25_pool25Part0332
    gPool6p25_pool25Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0349 : BasePool := (.leaf ⟨((-7389, -3702, 90),
    (-2502, 5139, 5970), (-2730, 5310, -5715)), 0, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0350 : BasePool := (.leaf ⟨((-4995, -6210, -2190),
    (-5106, 1917, 6210), (-4158, 5106, -4995)), 0, 1, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0351 : BasePool := (.node gPool6p25_pool25Part0349
    gPool6p25_pool25Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0352 : BasePool := (.leaf ⟨((-435, 7470,
    3510), (6786, -1677, 4410), (4698, 3114, -6045)), 0, 1, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0353 : BasePool := (.leaf ⟨((-7101, -1218,
    4050), (-3618, -2349, -7050), (2190, -7830, 1485)), 0, 1, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0354 : BasePool := (.node gPool6p25_pool25Part0352
    gPool6p25_pool25Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0355 : BasePool := (.node gPool6p25_pool25Part0351
    gPool6p25_pool25Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0356 : BasePool := (.leaf ⟨((-621, 8022, 1890), (6678,
    -621,
    4830), (4830, 1890, -6435)), 0, 1, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0357 : BasePool := (.leaf ⟨((5373,
    -4830, 4014), (-5886, -5715, 1002), (2190, -3510, -7155)), 0, 2, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0358 : BasePool := (.node gPool6p25_pool25Part0356
    gPool6p25_pool25Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0359 : BasePool := (.leaf ⟨((-2115, -7290, -3270),
    (-7962,
    2205, 234), (666, 3210, -7587)), 0, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0360 : BasePool := (.leaf ⟨((6045, 5310, -1890), (-1422,
    -1245, -8046), (-5454, 6210, 3)), 0, 2, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0361 : BasePool := (.node gPool6p25_pool25Part0359
    gPool6p25_pool25Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0362 : BasePool := (.node gPool6p25_pool25Part0358
    gPool6p25_pool25Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0363 : BasePool := (.node gPool6p25_pool25Part0355
    gPool6p25_pool25Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0364 : BasePool := (.leaf ⟨((6525, 2610, -4350), (-3858,
    7155, -1494), (3294, 3210, 6867)), 0, 2,
    14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0365 : BasePool := (.leaf ⟨((-1917, 6210, -5106), (-5106,
    -4995, -4158), (-6210, 2190, 4995)), 0, 2, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0366 : BasePool := (.node gPool6p25_pool25Part0364
    gPool6p25_pool25Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0367 : BasePool := (.leaf ⟨((3789, -6510, 3402), (1890,
    -2835, -7530), (7098, 4230, 189)), 0, 2, 14,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0368 : BasePool := (.leaf ⟨((-3267, 6510, -3906), (-3906,
    2205, 6942), (6510, 4590, 2205)), 0, 2, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0369 : BasePool := (.node gPool6p25_pool25Part0367
    gPool6p25_pool25Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0370 : BasePool := (.node gPool6p25_pool25Part0366
    gPool6p25_pool25Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0371 : BasePool := (.leaf ⟨((1725, 6390, 4950), (-2502,
    5235, -5886), (-7686, -270, 3027)), 0, 2,
    18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0372 : BasePool := (.leaf ⟨((5613, 6030, -666), (6066,
    -5565, 738), (90, -990, -8205)), 0, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0373 : BasePool := (.node gPool6p25_pool25Part0371
    gPool6p25_pool25Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0374 : BasePool := (.leaf ⟨((2925, 1110, -7650), (-7722,
    45,
    -2946), (-354, 8190, 1053)), 0, 2, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0375 : BasePool := (.leaf ⟨((-7101, -2190, 3618), (-4050,
    1485, -7050), (1218, -7830, -2349)), 0, 3, 7,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0376 : BasePool := (.node gPool6p25_pool25Part0374
    gPool6p25_pool25Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0377 : BasePool := (.node gPool6p25_pool25Part0373
    gPool6p25_pool25Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0378 : BasePool := (.node gPool6p25_pool25Part0370
    gPool6p25_pool25Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0379 : BasePool := (.node gPool6p25_pool25Part0363
    gPool6p25_pool25Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0380 : BasePool := (.node gPool6p25_pool25Part0348
    gPool6p25_pool25Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0381 : BasePool := (.node gPool6p25_pool25Part0317
    gPool6p25_pool25Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0382 : BasePool := (.leaf ⟨((2349, -7830, 1218), (3270,
    2115, 7290), (-7218, -1590, 3699)), 0, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0383 : BasePool := (.leaf ⟨((1725, -6390, -4950), (2502,
    5235,
    -5886), (7686, -270, 3027)), 0, 3, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0384 : BasePool := (.node gPool6p25_pool25Part0382
    gPool6p25_pool25Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0385 : BasePool := (.leaf ⟨((-3405, 7290, 1890), (-4698,
    -435, -6786), (-5886, -3870, 4323)), 0, 3, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0386 : BasePool := (.leaf ⟨((4269, 4950, 5058), (-6390,
    5235,
    270), (-3042, -4050, 6531)), 0, 3, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0387 : BasePool := (.node gPool6p25_pool25Part0385
    gPool6p25_pool25Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0388 : BasePool := (.node gPool6p25_pool25Part0384
    gPool6p25_pool25Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0389 : BasePool := (.leaf ⟨((3501, 7482, 270), (4518,
    -2349, 6510), (5970, -2610, -5085)), 0, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0390 : BasePool := (.leaf ⟨((-3123, 3114, -6990), (4890,
    -4995, -4410), (-5886, -5802, 45)), 0, 4, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0391 : BasePool := (.node gPool6p25_pool25Part0389
    gPool6p25_pool25Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0392 : BasePool := (.leaf ⟨((6525, 4350, 2610), (4014,
    -1827, -6990), (-3102, 6786, -3555)), 0, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0393 : BasePool := (.leaf ⟨((-3027, 7686, -270), (-4950,
    -1725, 6390), (5886, 2502, 5235)), 0, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0394 : BasePool := (.node gPool6p25_pool25Part0392
    gPool6p25_pool25Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0395 : BasePool := (.node gPool6p25_pool25Part0391
    gPool6p25_pool25Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0396 : BasePool := (.node gPool6p25_pool25Part0388
    gPool6p25_pool25Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0397 : BasePool := (.leaf ⟨((-1485,
    -8070, -990), (-4806, 1683, -6510), (6558, -594, -4995)), 0, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0398 : BasePool := (.leaf ⟨((-4851,
    -1782, 6450), (6618, -99, 4950), (-990, 8070, 1485)), 0, 4, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0399 : BasePool := (.node gPool6p25_pool25Part0397
    gPool6p25_pool25Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0400 : BasePool := (.leaf ⟨((4365,
    4878, -5046), (6990, -3555, 2610), (-630, -5646, -6003)), 0, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0401 : BasePool := (.leaf ⟨((45, 5886,
    -5802), (6990, -3123, -3114), (-4410, -4890, -4995)), 0, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0402 : BasePool := (.node gPool6p25_pool25Part0400
    gPool6p25_pool25Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0403 : BasePool := (.node gPool6p25_pool25Part0399
    gPool6p25_pool25Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0404 : BasePool := (.leaf ⟨((8205, -522, -846), (-90,
    -7395,
    3690), (-990, -3654, -7347)), 0, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0405 : BasePool := (.leaf ⟨((-2835, -2670, 7290), (6030,
    4131, 3858), (-4890, 6642, 531)), 0, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0406 : BasePool := (.node gPool6p25_pool25Part0404
    gPool6p25_pool25Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0407 : BasePool := (.leaf ⟨((-1725, 7686, -2502), (-4950,
    -3027, -5886), (-6390, 270, 5235)), 0, 5, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0408 : BasePool := (.leaf ⟨((-5715, -5310, -2730), (5970,
    -5139, -2502), (-90, -3702, 7389)), 0, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0409 : BasePool := (.node gPool6p25_pool25Part0407
    gPool6p25_pool25Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0410 : BasePool := (.node gPool6p25_pool25Part0406
    gPool6p25_pool25Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0411 : BasePool := (.node gPool6p25_pool25Part0403
    gPool6p25_pool25Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0412 : BasePool := (.node gPool6p25_pool25Part0396
    gPool6p25_pool25Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0413 : BasePool := (.leaf ⟨((4365, 6210, -3270), (-6990,
    3501, -2682), (-630, 4182, 7101)),
    0, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0414 : BasePool := (.leaf ⟨((-7875, -186, 2502), (2250,
    3123, 7314), (-1110, 7650, -2925)), 0, 5,
    18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0415 : BasePool := (.node gPool6p25_pool25Part0413
    gPool6p25_pool25Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0416 : BasePool := (.leaf ⟨((-1245, 1782, -7974), (7290,
    3885, -270), (3690, -7074, -2157)), 0,
    5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0417 : BasePool := (.leaf ⟨((-5715, -1758, 5706), (5310,
    2115, 5970), (-2730, 7794, -333)), 0, 5, 20,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0418 : BasePool := (.node gPool6p25_pool25Part0416
    gPool6p25_pool25Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0419 : BasePool := (.node gPool6p25_pool25Part0415
    gPool6p25_pool25Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0420 : BasePool := (.leaf ⟨((-2115, -5970, -5310),
    (-3870,
    5571, -4722), (6990, 1278,
    -4221)), 0, 5, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0421 : BasePool := (.leaf ⟨((7965, 1914, 1098), (-1530,
    1827, 7914), (1590, -7830,
    2115)), 0, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0422 : BasePool := (.node gPool6p25_pool25Part0420
    gPool6p25_pool25Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0423 : BasePool := (.leaf ⟨((5235, 5274, 3618), (1530,
    3507,
    -7326), (-6210, 5310,
    1245)), 0, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0424 : BasePool := (.leaf ⟨((-435, -6786, 4698), (-7470,
    -1677, -3114), (3510, -4410,
    -6045)), 0, 6, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0425 : BasePool := (.node gPool6p25_pool25Part0423
    gPool6p25_pool25Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0426 : BasePool := (.node gPool6p25_pool25Part0422
    gPool6p25_pool25Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0427 : BasePool := (.node gPool6p25_pool25Part0419
    gPool6p25_pool25Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0428 : BasePool := (.leaf ⟨((5235, 6390, -270), (-4950,
    4269,
    5058), (4050, -3042, 6531)), 0, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0429 : BasePool := (.leaf ⟨((435, 8154, 1278), (7830, -3,
    -2646),
    (-2610, 1350, -7725)), 0, 6, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0430 : BasePool := (.node gPool6p25_pool25Part0428
    gPool6p25_pool25Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0431 : BasePool := (.leaf ⟨((-4995, -6066, -2562), (2190,
    -4563,
    6534), (-6210, 3270, 4365)), 0, 6, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0432 : BasePool := (.leaf ⟨((4131, -6642, -2670), (3858,
    -531, 7290),
    (-6030, -4890, 2835)), 0, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0433 : BasePool := (.node gPool6p25_pool25Part0431
    gPool6p25_pool25Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0434 : BasePool := (.node gPool6p25_pool25Part0430
    gPool6p25_pool25Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0435 : BasePool := (.leaf ⟨((-819, -6942, -4410), (-7758,
    -819, 2730), (-2730, 4410, -6435)), 0, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0436 : BasePool := (.leaf ⟨((-4995, -6510, 990), (594,
    -1683,
    -8070), (6558, -4806, 1485)), 0, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0437 : BasePool := (.node gPool6p25_pool25Part0435
    gPool6p25_pool25Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0438 : BasePool := (.leaf ⟨((1245, 6210, -5310), (8046,
    3,
    1890), (1422, -5454, -6045)), 0, 1, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0439 : BasePool := (.leaf ⟨((-2541, -7038, -3510), (738,
    3459,
    -7470), (7830, -2610, -435)), 0, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0440 : BasePool := (.node gPool6p25_pool25Part0438
    gPool6p25_pool25Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0441 : BasePool := (.node gPool6p25_pool25Part0437
    gPool6p25_pool25Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0442 : BasePool := (.node gPool6p25_pool25Part0434
    gPool6p25_pool25Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0443 : BasePool := (.node gPool6p25_pool25Part0427
    gPool6p25_pool25Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0444 : BasePool := (.node gPool6p25_pool25Part0412
    gPool6p25_pool25Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0445 : BasePool := (.leaf ⟨((3357, -6174, -4350), (5970,
    5085, -2610), (4626, -2082, 6525)), 0, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0446 : BasePool := (.leaf ⟨((3459, -738, -7470), (7038,
    -2541, 3510), (-2610, -7830, -435)), 0, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0447 : BasePool := (.node gPool6p25_pool25Part0445
    gPool6p25_pool25Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0448 : BasePool := (.leaf ⟨((-4131, -7158, 90), (-1242,
    819,
    8130), (-7050, 4050, -1485)), 0, 1, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0449 : BasePool := (.leaf ⟨((819, -7158, 4050), (1242,
    4131,
    7050), (-8130, -90, 1485)), 0, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0450 : BasePool := (.node gPool6p25_pool25Part0448
    gPool6p25_pool25Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0451 : BasePool := (.node gPool6p25_pool25Part0447
    gPool6p25_pool25Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0452 : BasePool := (.leaf ⟨((45, -8190, -1110), (2946,
    1053,
    -7650), (7722, -354, 2925)), 0, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0453 : BasePool := (.leaf ⟨((5613, -5310, 2934), (-5634,
    -6045, -162), (2250, -1890, -7725)), 0, 2, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0454 : BasePool := (.node gPool6p25_pool25Part0452
    gPool6p25_pool25Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0455 : BasePool := (.leaf ⟨((-2835, 4890, -6030), (-522,
    -6525, -5046), (-7746, -1350, 2547)), 0, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0456 : BasePool := (.leaf ⟨((7587, 3210, 666), (-234,
    2205,
    -7962), (-3270, 7290, 2115)), 0, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0457 : BasePool := (.node gPool6p25_pool25Part0455
    gPool6p25_pool25Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0458 : BasePool := (.node gPool6p25_pool25Part0454
    gPool6p25_pool25Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0459 : BasePool := (.node gPool6p25_pool25Part0451
    gPool6p25_pool25Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0460 : BasePool := (.leaf ⟨((-6861, -3870, 2502), (-2610,
    -435, -7830), (3798, -7290, -861)), 0, 2,
    11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0461 : BasePool := (.leaf ⟨((-7827, -2610, -486), (-2286,
    7395, -2898), (1350, -2610, -7725)), 0, 2, 17,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0462 : BasePool := (.node gPool6p25_pool25Part0460
    gPool6p25_pool25Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0463 : BasePool := (.leaf ⟨((-7965, -1590, 1530), (-1098,
    -2115, -7914), (1914, -7830, 1827)), 0, 2,
    18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0464 : BasePool := (.leaf ⟨((-2643, -7830, -126), (-1674,
    435, 8082), (-7650, 2610, -1725)), 0, 3, 2,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0465 : BasePool := (.node gPool6p25_pool25Part0463
    gPool6p25_pool25Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0466 : BasePool := (.node gPool6p25_pool25Part0462
    gPool6p25_pool25Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0467 : BasePool := (.leaf ⟨((-6531, -4590, -2142), (4590,
    -3885, -5670), (2142, -5670,
    5619)), 0, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0468 : BasePool := (.leaf ⟨((-435, -2610, 7830), (1278,
    7725, 2646), (-8154, 1350, -3)), 0,
    3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0469 : BasePool := (.node gPool6p25_pool25Part0467
    gPool6p25_pool25Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0470 : BasePool := (.leaf ⟨((-6003, -1590, 5454), (-3654,
    -4995, -5478), (4350, -6390, 2925)),
    0, 3, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0471 : BasePool := (.leaf ⟨((-3357, 7290, -1974), (-4026,
    -3555, -6282), (-6390, -1590, 4995)), 0,
    3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0472 : BasePool := (.node gPool6p25_pool25Part0470
    gPool6p25_pool25Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0473 : BasePool := (.node gPool6p25_pool25Part0469
    gPool6p25_pool25Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0474 : BasePool := (.node gPool6p25_pool25Part0466
    gPool6p25_pool25Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0475 : BasePool := (.node gPool6p25_pool25Part0459
    gPool6p25_pool25Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0476 : BasePool := (.leaf ⟨((-1725, -2610, 7650), (-8082,
    435, -1674),
    (126, -7830, -2643)), 0, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0477 : BasePool := (.leaf ⟨((7395, 2610, -2610), (2142,
    1725, 7794), (3006,
    -7650, 867)), 0, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0478 : BasePool := (.node gPool6p25_pool25Part0476
    gPool6p25_pool25Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0479 : BasePool := (.leaf ⟨((-1053, 8190, 354), (2946,
    45,
    7722), (7650,
    1110, -2925)), 0, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0480 : BasePool := (.leaf ⟨((2925, -1110, -7650), (-2502,
    -7875, 186), (-7314,
    2250, -3123)), 0, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0481 : BasePool := (.node gPool6p25_pool25Part0479
    gPool6p25_pool25Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0482 : BasePool := (.node gPool6p25_pool25Part0478
    gPool6p25_pool25Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0483 : BasePool := (.leaf ⟨((-963, -5970, 5634), (1134,
    -5715,
    -5862), (8130, 90, 1485)), 0, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0484 : BasePool := (.leaf ⟨((-5085, 3210, -5670), (-4122,
    -7155, -354),
    (-5046, 2610, 6003)), 0, 3, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0485 : BasePool := (.node gPool6p25_pool25Part0483
    gPool6p25_pool25Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0486 : BasePool := (.leaf ⟨((435, -7830, 2610), (-8154,
    -3,
    1350),
    (-1278, -2646, -7725)), 0, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0487 : BasePool := (.leaf ⟨((-819, 6942, 4410), (7758,
    -819,
    2730), (2730,
    4410, -6435)), 0, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0488 : BasePool := (.node gPool6p25_pool25Part0486
    gPool6p25_pool25Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0489 : BasePool := (.node gPool6p25_pool25Part0485
    gPool6p25_pool25Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0490 : BasePool := (.node gPool6p25_pool25Part0482
    gPool6p25_pool25Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0491 : BasePool := (.leaf ⟨((-4995, -4890, -4410),
    (-3114,
    -3123, 6990), (-5802, 5886, 45)), 0, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0492 : BasePool := (.leaf ⟨((3357, -4026, 6390), (-7290,
    -3555,
    1590), (1974, -6282, -4995)), 0, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0493 : BasePool := (.node gPool6p25_pool25Part0491
    gPool6p25_pool25Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0494 : BasePool := (.leaf ⟨((-4995, 6510, -990), (-594,
    -1683, -8070), (-6558, -4806, 1485)), 0, 4, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0495 : BasePool := (.leaf ⟨((-3, -8046, -1890), (-6210,
    -1245, 5310), (-5454, 1422, -6045)), 0, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0496 : BasePool := (.node gPool6p25_pool25Part0494
    gPool6p25_pool25Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0497 : BasePool := (.node gPool6p25_pool25Part0493
    gPool6p25_pool25Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0498 : BasePool := (.leaf ⟨((2349, 7218,
    3270), (1218, -3699, 7290), (7830, -1590, -2115)), 0, 4, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0499 : BasePool := (.leaf ⟨((2835, -7530,
    -1890), (-7434, -3213, 1650), (-2238, 1134, -7875)), 0, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0500 : BasePool := (.node gPool6p25_pool25Part0498
    gPool6p25_pool25Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0501 : BasePool := (.leaf ⟨((6867,
    3294, -3210), (4350, -6525, 2610), (-1494, -3858, -7155)), 0, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0502 : BasePool := (.leaf ⟨((-4995,
    6210, 2190), (5106, 1917, 6210), (4158, 5106, -4995)), 0, 4, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0503 : BasePool := (.node gPool6p25_pool25Part0501
    gPool6p25_pool25Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0504 : BasePool := (.node gPool6p25_pool25Part0500
    gPool6p25_pool25Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0505 : BasePool := (.node gPool6p25_pool25Part0497
    gPool6p25_pool25Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0506 : BasePool := (.node gPool6p25_pool25Part0490
    gPool6p25_pool25Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0507 : BasePool := (.node gPool6p25_pool25Part0475
    gPool6p25_pool25Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0508 : BasePool := (.node gPool6p25_pool25Part0444
    gPool6p25_pool25Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0509 : BasePool := (.node gPool6p25_pool25Part0381
    gPool6p25_pool25Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p25_pool25Part0510 : BasePool := (.node gPool6p25_pool25Part0254
    gPool6p25_pool25Part0509)

/-- Generated certificate root. -/
noncomputable def pool25 : BasePool := gPool6p25_pool25Part0510

theorem pool25_ok : poolValid 19 29 dirs19 dirs29 pool25 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
