/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p39 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool39` for the quad geo pool6p39 case. -/
noncomputable abbrev gPool6p39_pool39_part_0000 : BasePool := (.leaf ⟨((3455, -2260, 7160), (-7468,
    -1849, 3020), (776, -7732, -2815)), 1, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0001 : BasePool := (.leaf ⟨((-3961, 7052, 1700), (6380,
    2465,
    4640), (3452, 3536, -6625)), 1, 1, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0002 : BasePool := (.node gPool6p39_pool39_part_0000
    gPool6p39_pool39_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0003 : BasePool := (.leaf ⟨((-3713, 3016, -6740), (7384,
    1537,
    -3380), (20, -7540, -3385)), 1, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0004 : BasePool := (.leaf ⟨((1609, 1312, -8000), (6880,
    -4535, 640),
    (-4288, -6784, -1975)), 1, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0005 : BasePool := (.node gPool6p39_pool39_part_0003
    gPool6p39_pool39_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0006 : BasePool := (.node gPool6p39_pool39_part_0002
    gPool6p39_pool39_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0007 : BasePool := (.leaf ⟨((4537, -6884, 580), (-5884,
    -3487, 4640), (-3620, -2960, -6815)), 1, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0008 : BasePool := (.leaf ⟨((-6943, 2876, 3440), (-4124,
    -1607, -6980), (-1760, -7580, 2785)), 1, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0009 : BasePool := (.node gPool6p39_pool39_part_0007
    gPool6p39_pool39_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0010 : BasePool := (.leaf ⟨((-2815, -1420, 7640),
    (6028, 4729, 3100), (-4904, 6628, -575)), 1, 1, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0011 : BasePool := (.leaf ⟨((-3487, -7216, -2020), (5216,
    -3937, 5060), (-5380, 860, 6215)), 1, 1, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0012 : BasePool := (.node gPool6p39_pool39_part_0010
    gPool6p39_pool39_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0013 : BasePool := (.node gPool6p39_pool39_part_0009
    gPool6p39_pool39_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0014 : BasePool := (.node gPool6p39_pool39_part_0006
    gPool6p39_pool39_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0015 : BasePool := (.leaf ⟨((-2465,
    -1040, -7820), (7424, 2465, -2668), (2668, -7820, 199)), 1, 2, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0016 : BasePool := (.leaf ⟨((505, -1340,
    8140), (2876, -7615, -1432), (7732, 2920, 1)), 1, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0017 : BasePool := (.node gPool6p39_pool39_part_0015
    gPool6p39_pool39_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0018 : BasePool := (.leaf ⟨((4423, 1420,
    -6836), (6380, 2465, 4640), (2836, -7760, 223)), 1, 2, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0019 : BasePool := (.leaf ⟨((-4393, 1760, 6776),
    (1760, -7465, 3080), (6776, 3080, 3593)), 1, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0020 : BasePool := (.node gPool6p39_pool39_part_0018
    gPool6p39_pool39_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0021 : BasePool := (.node gPool6p39_pool39_part_0017
    gPool6p39_pool39_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0022 : BasePool := (.leaf ⟨((-4087,
    -6520, -3016), (-7160, 3415, 2320), (-584, 3760, -7337)), 1, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0023 : BasePool := (.leaf ⟨((3457, -4376,
    6100), (-1576, 6143, 5300), (-7340, -3380, 1735)), 1, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0024 : BasePool := (.node gPool6p39_pool39_part_0022
    gPool6p39_pool39_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0025 : BasePool := (.leaf ⟨((-4873, 2264,
    -6280), (-4136, -7127, 640), (-5240, 3520, 5335)), 1, 4, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0026 : BasePool := (.leaf ⟨((-1985, -6920,
    4060), (-7192, -319, -4060), (3556, -4508, -5945)), 1, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0027 : BasePool := (.node gPool6p39_pool39_part_0025
    gPool6p39_pool39_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0028 : BasePool := (.node gPool6p39_pool39_part_0024
    gPool6p39_pool39_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0029 : BasePool := (.node gPool6p39_pool39_part_0021
    gPool6p39_pool39_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0030 : BasePool := (.node gPool6p39_pool39_part_0014
    gPool6p39_pool39_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0031 : BasePool := (.leaf ⟨((1415, -2068, -7876), (-6380,
    -5249, 232), (-5060, 6040, -2495)), 1, 6, 3,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0032 : BasePool := (.leaf ⟨((-1015, 200, -8200), (-1160,
    -8183, -56), (-8120, 1144, 1033)), 1, 6, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0033 : BasePool := (.node gPool6p39_pool39_part_0031
    gPool6p39_pool39_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0034 : BasePool := (.leaf ⟨((-4985, -6500, -1100),
    (-1660,
    -97, 8096), (-6380, 5104, -1247)), 1, 6, 10,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0035 : BasePool := (.leaf ⟨((-7615, -1432, 2876), (2920,
    1,
    7732), (-1340, 8140, 505)), 1, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0036 : BasePool := (.node gPool6p39_pool39_part_0034
    gPool6p39_pool39_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0037 : BasePool := (.node gPool6p39_pool39_part_0033
    gPool6p39_pool39_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0038 : BasePool := (.leaf ⟨((-4295, 364, -7052), (-7060,
    -385, 4280), (-140, 8248, 511)), 1, 6, 11,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0039 : BasePool := (.leaf ⟨((-6335, -2180, 4840), (-1540,
    -6457, -4924), (5080, -4676, 4543)), 1, 6, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0040 : BasePool := (.node gPool6p39_pool39_part_0038
    gPool6p39_pool39_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0041 : BasePool := (.leaf ⟨((3335, 1820, 7340), (4060,
    6337,
    -3416), (-6380, 4984, 1663)), 1, 6, 19,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0042 : BasePool := (.leaf ⟨((-2815, 1880, 7540), (-3448,
    -7489, 580), (6964, -2948, 3335)), 2, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0043 : BasePool := (.node gPool6p39_pool39_part_0041
    gPool6p39_pool39_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0044 : BasePool := (.node gPool6p39_pool39_part_0040
    gPool6p39_pool39_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0045 : BasePool := (.node gPool6p39_pool39_part_0037
    gPool6p39_pool39_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0046 : BasePool := (.leaf ⟨((-3745, -7360, 340), (-5488,
    3041, 5380), (-4916, 2212, -6265)),
    2, 1, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0047 : BasePool := (.leaf ⟨((-841, 4112, 7120), (2320,
    6985,
    -3760), (-7888, 1616, -1865)), 2, 1,
    5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0048 : BasePool := (.node gPool6p39_pool39_part_0046
    gPool6p39_pool39_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0049 : BasePool := (.leaf ⟨((-6751, -4768, -20), (-3760,
    5345, -5060), (2932, -4124, -6535)), 2,
    1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0050 : BasePool := (.leaf ⟨((1193, -976, -8120), (-8176,
    -343, -1160), (-200, 8200, -1015)), 2, 1,
    12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0051 : BasePool := (.node gPool6p39_pool39_part_0049
    gPool6p39_pool39_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0052 : BasePool := (.node gPool6p39_pool39_part_0048
    gPool6p39_pool39_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0053 : BasePool := (.leaf ⟨((2615, 80, 7840), (-3248,
    -7511,
    1160), (7136, -3448,
    -2345)), 2, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0054 : BasePool := (.leaf ⟨((5249, -232, -6380), (-2360,
    -7745, -1660), (-5932, 2876,
    -4985)), 2, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0055 : BasePool := (.node gPool6p39_pool39_part_0053
    gPool6p39_pool39_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0056 : BasePool := (.leaf ⟨((-7801, -2332, 1420), (580,
    2785, 7760), (-2668,
    7424, -2465)), 2, 4, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0057 : BasePool := (.leaf ⟨((-7255, 3248, -2264), (-3440,
    -7511, 248), (-1960,
    1160, 7945)), 2, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0058 : BasePool := (.node gPool6p39_pool39_part_0056
    gPool6p39_pool39_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0059 : BasePool := (.node gPool6p39_pool39_part_0055
    gPool6p39_pool39_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0060 : BasePool := (.node gPool6p39_pool39_part_0052
    gPool6p39_pool39_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0061 : BasePool := (.node gPool6p39_pool39_part_0045
    gPool6p39_pool39_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0062 : BasePool := (.node gPool6p39_pool39_part_0030
    gPool6p39_pool39_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0063 : BasePool := (.leaf ⟨((6815, -4672,
    196), (2320, 3679, 7028), (-4060, -5740, 4345)), 2, 6, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0064 : BasePool := (.leaf ⟨((8225, -500, -640),
    (812, 5191, 6380), (16, -6412, 5215)), 3, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0065 : BasePool := (.node gPool6p39_pool39_part_0063
    gPool6p39_pool39_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0066 : BasePool := (.leaf ⟨((3679, -5740, 4672),
    (7028, 4345, -196), (-2320, 4060, 6815)), 3, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0067 : BasePool := (.leaf ⟨((-1, 2920, -7732), (-1432,
    7615, 2876), (8140, 1340, 505)), 3, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0068 : BasePool := (.node gPool6p39_pool39_part_0066
    gPool6p39_pool39_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0069 : BasePool := (.node gPool6p39_pool39_part_0065
    gPool6p39_pool39_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0070 : BasePool := (.leaf ⟨((-4345, 4060, -5740),
    (-196, -6815, -4672), (-7028, -2320, 3679)), 3, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0071 : BasePool := (.leaf ⟨((-193, -7160, 4124), (7400,
    -1985, -3100), (3676, 3620, 6457)), 3, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0072 : BasePool := (.node gPool6p39_pool39_part_0070
    gPool6p39_pool39_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0073 : BasePool := (.leaf ⟨((-6943, -1760, 4124),
    (3440, 2785, 6980), (-2876, 7580, -1607)), 3, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0074 : BasePool := (.leaf ⟨((3647, 2440, 7004), (-5080,
    -4865, 4340), (5404, -6220, -647)), 3, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0075 : BasePool := (.node gPool6p39_pool39_part_0073
    gPool6p39_pool39_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0076 : BasePool := (.node gPool6p39_pool39_part_0072
    gPool6p39_pool39_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0077 : BasePool := (.node gPool6p39_pool39_part_0069
    gPool6p39_pool39_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0078 : BasePool := (.leaf ⟨((3655,
    -4540, 5860), (-7004, -4255, 1072), (2428, -5440, -5729)), 3, 3, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0079 : BasePool := (.leaf ⟨((-2015,
    8000, -500), (4400, 673, -6964), (-6700, -1964, -4423)), 3, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0080 : BasePool := (.node gPool6p39_pool39_part_0078
    gPool6p39_pool39_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0081 : BasePool := (.leaf ⟨((-2825, -6328, 4504), (-1400,
    5129, 6328), (-7640, 1400, -2825)), 3, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0082 : BasePool := (.leaf ⟨((-3385, -4508, 6044), (7420,
    -3169, 1792), (1340, 6160, 5345)), 3, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0083 : BasePool := (.node gPool6p39_pool39_part_0081
    gPool6p39_pool39_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0084 : BasePool := (.node gPool6p39_pool39_part_0080
    gPool6p39_pool39_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0085 : BasePool := (.leaf ⟨((-1805, 5510, 5890), (7790,
    2755, -190), (-2090, 5510, -5795)), 3, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0086 : BasePool := (.leaf ⟨((-6815, -1856, -4292), (4640,
    -3625, -5800), (-580, -7192, 4031)), 1, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0087 : BasePool := (.node gPool6p39_pool39_part_0085
    gPool6p39_pool39_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0088 : BasePool := (.leaf ⟨((4995, -4890, -4410), (6510,
    2835, 4230), (-990, -6030, 5565)), 0, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0089 : BasePool := (.leaf ⟨((-5085, -3210, -5670), (6510,
    -2205, -4590), (270, -7290, 3885)), 0, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0090 : BasePool := (.node gPool6p39_pool39_part_0088
    gPool6p39_pool39_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0091 : BasePool := (.node gPool6p39_pool39_part_0087
    gPool6p39_pool39_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0092 : BasePool := (.node gPool6p39_pool39_part_0084
    gPool6p39_pool39_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0093 : BasePool := (.node gPool6p39_pool39_part_0077
    gPool6p39_pool39_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0094 : BasePool := (.leaf ⟨((-7885, -1330, 2090), (-2318,
    1501, -7790), (874, -8018,
    -1805)), 1, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0095 : BasePool := (.leaf ⟨((2205, 4590, -6510), (-7290,
    3885, 270), (3210, 5670, 5085)),
    0, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0096 : BasePool := (.node gPool6p39_pool39_part_0094
    gPool6p39_pool39_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0097 : BasePool := (.leaf ⟨((-3625, -5800, 4640), (-7400,
    3265, -1700), (-640, -4900,
    -6625)), 1, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0098 : BasePool := (.leaf ⟨((-385, 3080, -7660), (1960,
    -7415, -3080), (-8020, -1960,
    -385)), 1, 0, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0099 : BasePool := (.node gPool6p39_pool39_part_0097
    gPool6p39_pool39_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0100 : BasePool := (.node gPool6p39_pool39_part_0096
    gPool6p39_pool39_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0101 : BasePool := (.leaf ⟨((-1485, -4050, -7050),
    (-4950,
    -5235, 4050),
    (-6450, 4950, -1485)), 0, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0102 : BasePool := (.leaf ⟨((-7585, 2960, -1420), (-3280,
    -6985, 2960),
    (-140, 3280, 7585)), 1, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0103 : BasePool := (.node gPool6p39_pool39_part_0101
    gPool6p39_pool39_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0104 : BasePool := (.leaf ⟨((-4865, 5260, 4120), (3020,
    -2815, 7160),
    (5960, 5720, -265)), 1, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0105 : BasePool := (.leaf ⟨((1375, -4640, -6700), (7360,
    3625, -1000), (3500,
    -5800, 4735)), 2, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0106 : BasePool := (.node gPool6p39_pool39_part_0104
    gPool6p39_pool39_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0107 : BasePool := (.node gPool6p39_pool39_part_0103
    gPool6p39_pool39_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0108 : BasePool := (.node gPool6p39_pool39_part_0100
    gPool6p39_pool39_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0109 : BasePool := (.leaf ⟨((6045, -1890, 5310), (162,
    -7725,
    -2934), (5634, 2250, -5613)), 0, 2, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0110 : BasePool := (.leaf ⟨((-915, -8190, -630), (-8190,
    861, 702),
    (-630, 702, -8211)), 0, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0111 : BasePool := (.node gPool6p39_pool39_part_0109
    gPool6p39_pool39_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0112 : BasePool := (.leaf ⟨((-2835, 7158, 3006), (7290,
    3555, -1590),
    (-2670, 2106, -7533)), 0, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0113 : BasePool := (.leaf ⟨((-6435, 1890, 4830), (-4830,
    621, -6678),
    (-1890, -8022, 621)), 0, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0114 : BasePool := (.node gPool6p39_pool39_part_0112
    gPool6p39_pool39_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0115 : BasePool := (.node gPool6p39_pool39_part_0111
    gPool6p39_pool39_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0116 : BasePool := (.leaf ⟨((3905, 1340, 7160), (-7228,
    1721, 3620), (-904, -7972, 1985)), 1, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0117 : BasePool := (.leaf ⟨((-2785, -580, 7760), (2332,
    7801,
    1420), (-7424, 2668, -2465)), 1, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0118 : BasePool := (.node gPool6p39_pool39_part_0116
    gPool6p39_pool39_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0119 : BasePool := (.leaf ⟨((-1375, 3500, -7360), (-7732,
    1799, 2300), (2576, 7268, 2975)), 1, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0120 : BasePool := (.leaf ⟨((-6647, 4504, 1960), (4904,
    5897,
    3080), (280, 3640, -7415)), 1, 1, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0121 : BasePool := (.node gPool6p39_pool39_part_0119
    gPool6p39_pool39_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0122 : BasePool := (.node gPool6p39_pool39_part_0118
    gPool6p39_pool39_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0123 : BasePool := (.node gPool6p39_pool39_part_0115
    gPool6p39_pool39_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0124 : BasePool := (.node gPool6p39_pool39_part_0108
    gPool6p39_pool39_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0125 : BasePool := (.node gPool6p39_pool39_part_0093
    gPool6p39_pool39_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0126 : BasePool := (.node gPool6p39_pool39_part_0062
    gPool6p39_pool39_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0127 : BasePool := (.leaf ⟨((4865, -1780, 6440), (6668,
    1799, -4540), (-424, 7868, 2495)), 1, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0128 : BasePool := (.leaf ⟨((4409, -388, 6980), (5860,
    4705,
    -3440), (-3812, 6784, 2785)), 1, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0129 : BasePool := (.node gPool6p39_pool39_part_0127
    gPool6p39_pool39_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0130 : BasePool := (.leaf ⟨((6559, -2912, -4100), (-3280,
    -7585, 140), (-3812, 1516, -7175)), 1, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0131 : BasePool := (.leaf ⟨((-1849, -6268, 5060), (-5660,
    4705, 3760), (-5732, -2624, -5345)), 1, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0132 : BasePool := (.node gPool6p39_pool39_part_0130
    gPool6p39_pool39_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0133 : BasePool := (.node gPool6p39_pool39_part_0129
    gPool6p39_pool39_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0134 : BasePool := (.leaf ⟨((-71, 2428, 7900), (-2180,
    7615,
    -2360), (-7972, -2104, 575)), 1, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0135 : BasePool := (.leaf ⟨((4025, -3316, -6412), (-3860,
    5215, -5120), (6100, 5488, 991)), 1, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0136 : BasePool := (.node gPool6p39_pool39_part_0134
    gPool6p39_pool39_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0137 : BasePool := (.leaf ⟨((-2495, 4540, 6440), (-1796,
    -6905, 4172), (7672, -140, 3071)), 2, 2, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0138 : BasePool := (.leaf ⟨((7225, -1012, -3884), (1100,
    8191, -88), (3860, -440, 7295)), 3, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0139 : BasePool := (.node gPool6p39_pool39_part_0137
    gPool6p39_pool39_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0140 : BasePool := (.node gPool6p39_pool39_part_0136
    gPool6p39_pool39_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0141 : BasePool := (.node gPool6p39_pool39_part_0133
    gPool6p39_pool39_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0142 : BasePool := (.leaf ⟨((-1537, 116, 8120), (5684,
    -5887, 1160), (5800, 5800, 1015)), 1, 4, 1,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0143 : BasePool := (.leaf ⟨((-5235, -6210, -1530),
    (-6390,
    4995, 1590), (-270, 2190, -7965)), 0, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0144 : BasePool := (.node gPool6p39_pool39_part_0142
    gPool6p39_pool39_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0145 : BasePool := (.leaf ⟨((-7965, -2190, 270), (-1590,
    4995, -6390), (1530, -6210, -5235)), 0, 0, 6,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0146 : BasePool := (.leaf ⟨((-385, -7060, 4280), (-6380,
    -2465, -4640), (5240, -3520, -5335)), 1, 0, 6,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0147 : BasePool := (.node gPool6p39_pool39_part_0145
    gPool6p39_pool39_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0148 : BasePool := (.node gPool6p39_pool39_part_0144
    gPool6p39_pool39_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0149 : BasePool := (.leaf ⟨((-2115, -5310, -5970),
    (-6990,
    4221, -1278), (3870, 4722,
    -5571)), 0, 6, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0150 : BasePool := (.leaf ⟨((7223, -3520, -1936), (3520,
    7465, -440), (1936, -440,
    8023)), 1, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0151 : BasePool := (.node gPool6p39_pool39_part_0149
    gPool6p39_pool39_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0152 : BasePool := (.leaf ⟨((1495, 6040, 5440), (7832,
    -2551, 680), (2176, 5032,
    -6185)), 1, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0153 : BasePool := (.leaf ⟨((-3839, -5048, -5300),
    (-5480,
    -1985, 5860), (-4852, 6236,
    -2425)), 1, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0154 : BasePool := (.node gPool6p39_pool39_part_0152
    gPool6p39_pool39_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0155 : BasePool := (.node gPool6p39_pool39_part_0151
    gPool6p39_pool39_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0156 : BasePool := (.node gPool6p39_pool39_part_0148
    gPool6p39_pool39_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0157 : BasePool := (.node gPool6p39_pool39_part_0141
    gPool6p39_pool39_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0158 : BasePool := (.leaf ⟨((7945, 1160, 1960), (248,
    -7511, 3440), (2264, -3248, -7255)), 3, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0159 : BasePool := (.leaf ⟨((-6973, -3686, -2470),
    (-3914,
    7277, 190), (2090, 1330, -7885)), 3, 4, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0160 : BasePool := (.node gPool6p39_pool39_part_0158
    gPool6p39_pool39_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0161 : BasePool := (.leaf ⟨((7255, 1240, 3760), (-1960,
    -5695, 5660), (3440, -5860, -4705)), 1, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0162 : BasePool := (.leaf ⟨((6335, 3140, 4280), (2180,
    -7615,
    2360), (4840, -680, -6665)), 1, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0163 : BasePool := (.node gPool6p39_pool39_part_0161
    gPool6p39_pool39_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0164 : BasePool := (.node gPool6p39_pool39_part_0160
    gPool6p39_pool39_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0165 : BasePool := (.leaf ⟨((7735, 2800, 800), (2800,
    -7775, 140), (800, 140, -8225)), 2, 0, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0166 : BasePool := (.leaf ⟨((959, 3512, -7420), (6520,
    -4865,
    -1460), (-4988, -5684, -3335)), 1, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0167 : BasePool := (.node gPool6p39_pool39_part_0165
    gPool6p39_pool39_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0168 : BasePool := (.leaf ⟨((-5279, -6128, -1700), (5120,
    -2785, -5860), (3772, -4796, 5575)), 1, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0169 : BasePool := (.leaf ⟨((6905, 860, 4460), (1532,
    7199,
    -3760), (-4276, 3968, 5855)), 1, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0170 : BasePool := (.node gPool6p39_pool39_part_0168
    gPool6p39_pool39_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0171 : BasePool := (.node gPool6p39_pool39_part_0167
    gPool6p39_pool39_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0172 : BasePool := (.node gPool6p39_pool39_part_0164
    gPool6p39_pool39_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0173 : BasePool := (.leaf ⟨((-5545, 1616,
    5912), (-1040, -8105, 1240), (6040, 88, 5641)), 1, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0174 : BasePool := (.leaf ⟨((1865, 3440, 7280),
    (-7280, 3913, 16), (-3440, -6416, 3913)), 1, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0175 : BasePool := (.node gPool6p39_pool39_part_0173
    gPool6p39_pool39_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0176 : BasePool := (.leaf ⟨((-2551, 3640, 6968),
    (-6968, 2345, -3776), (-3640, -7040, 2345)), 3, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0177 : BasePool := (.leaf ⟨((127, -7636, 3160), (8236,
    377, 580), (-680, 3140, 7615)), 3, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0178 : BasePool := (.node gPool6p39_pool39_part_0176
    gPool6p39_pool39_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0179 : BasePool := (.node gPool6p39_pool39_part_0175
    gPool6p39_pool39_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0180 : BasePool := (.leaf ⟨((7277, 3914, 190),
    (3686, -6973, 2470), (1330, -2090, -7885)), 2, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0181 : BasePool := (.leaf ⟨((2785, -1760, -7580), (3520,
    7465, -440), (6940, -3080, 3265)), 1, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0182 : BasePool := (.node gPool6p39_pool39_part_0180
    gPool6p39_pool39_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0183 : BasePool := (.leaf ⟨((5795, -4826, -3382),
    (-5510, -2755, -5510), (2090, 6118, -5149)), 3, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0184 : BasePool := (.leaf ⟨((-2815, 5720, -5260),
    (-7160, 265, 4120), (3020, 5960, 4865)), 1, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0185 : BasePool := (.node gPool6p39_pool39_part_0183
    gPool6p39_pool39_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0186 : BasePool := (.node gPool6p39_pool39_part_0182
    gPool6p39_pool39_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0187 : BasePool := (.node gPool6p39_pool39_part_0179
    gPool6p39_pool39_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0188 : BasePool := (.node gPool6p39_pool39_part_0172
    gPool6p39_pool39_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0189 : BasePool := (.node gPool6p39_pool39_part_0157
    gPool6p39_pool39_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0190 : BasePool := (.leaf ⟨((3455, -4840, -5740), (6040,
    5545, -1040), (4460, -3760, 5855)), 1, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0191 : BasePool := (.leaf ⟨((3885, -5670, 4590), (-5994,
    483, 5670), (-4158, -5994, -3885)), 0, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0192 : BasePool := (.node gPool6p39_pool39_part_0190
    gPool6p39_pool39_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0193 : BasePool := (.leaf ⟨((5373, -4014, -4830), (-2190,
    -7155, 3510), (-5886, -1002, -5715)), 0, 4, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0194 : BasePool := (.leaf ⟨((5085, -5370, -3690), (-5670,
    -1341, -5862), (3210, 6138, -4509)), 0, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0195 : BasePool := (.node gPool6p39_pool39_part_0193
    gPool6p39_pool39_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0196 : BasePool := (.node gPool6p39_pool39_part_0192
    gPool6p39_pool39_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0197 : BasePool := (.leaf ⟨((5831, 3740, 4508), (-1508,
    7105, -3944), (-5660, 1960, 5695)), 1, 2,
    15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0198 : BasePool := (.leaf ⟨((-8095, -160, -1660), (1616,
    -2785, -7612), (-412, -7780, 2759)), 1, 2, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0199 : BasePool := (.node gPool6p39_pool39_part_0197
    gPool6p39_pool39_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0200 : BasePool := (.leaf ⟨((2815, -3020, -7160), (-7732,
    -1849, -2260), (-776, 7468, -3455)), 1, 4,
    3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0201 : BasePool := (.leaf ⟨((-2465, 2320, 7540), (5632,
    6049, -20), (-5524, 5132, -3385)), 1, 4, 18,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0202 : BasePool := (.node gPool6p39_pool39_part_0200
    gPool6p39_pool39_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0203 : BasePool := (.node gPool6p39_pool39_part_0199
    gPool6p39_pool39_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0204 : BasePool := (.node gPool6p39_pool39_part_0196
    gPool6p39_pool39_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0205 : BasePool := (.leaf ⟨((185, -3748, 7364), (-220,
    7361,
    3752), (-8260, -280,
    65)), 1, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0206 : BasePool := (.leaf ⟨((-2135, -1880, -7760), (6440,
    4343, -2824), (4720, -6776, 343)),
    1, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0207 : BasePool := (.node gPool6p39_pool39_part_0205
    gPool6p39_pool39_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0208 : BasePool := (.leaf ⟨((-2695, -3244, -7108), (7660,
    385, -3080), (1540, -7592,
    2881)), 1, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0209 : BasePool := (.leaf ⟨((7255, -3440, -1960), (-3248,
    -7511, 1160), (-2264, -248,
    -7945)), 2, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0210 : BasePool := (.node gPool6p39_pool39_part_0208
    gPool6p39_pool39_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0211 : BasePool := (.node gPool6p39_pool39_part_0207
    gPool6p39_pool39_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0212 : BasePool := (.leaf ⟨((3655, 2260, -7060), (-7412,
    991, -3520),
    (-116, 7888, 2465)), 2, 4, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0213 : BasePool := (.leaf ⟨((-6601, 368, 4960), (4720,
    -2135, 6440), (1568,
    7976, 1495)), 2, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0214 : BasePool := (.node gPool6p39_pool39_part_0212
    gPool6p39_pool39_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0215 : BasePool := (.leaf ⟨((7735, 2800, 800), (-2320,
    4553,
    6496), (1760,
    -6304, 5047)), 2, 6, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0216 : BasePool := (.leaf ⟨((3385, 6740, -3380), (7244,
    -3935, -592), (-2092, -2720,
    -7519)), 3, 3, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0217 : BasePool := (.node gPool6p39_pool39_part_0215
    gPool6p39_pool39_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0218 : BasePool := (.node gPool6p39_pool39_part_0214
    gPool6p39_pool39_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0219 : BasePool := (.node gPool6p39_pool39_part_0211
    gPool6p39_pool39_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0220 : BasePool := (.node gPool6p39_pool39_part_0204
    gPool6p39_pool39_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0221 : BasePool := (.leaf ⟨((-5795, -190, 5890), (5510,
    2755, 5510), (-2090, 7790, -1805)), 3, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0222 : BasePool := (.leaf ⟨((-589, -2698, 7790), (8170,
    -1235,
    190), (1102, 7714, 2755)), 1, 4, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0223 : BasePool := (.node gPool6p39_pool39_part_0221
    gPool6p39_pool39_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0224 : BasePool := (.leaf ⟨((-7735, -2720, 1040), (-1760,
    2015,
    -7820), (2320, -7540, -2465)), 3, 0, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0225 : BasePool := (.leaf ⟨((-6815, -2780, 3760), (4060,
    -6815,
    2320), (2320, 3760, 6985)), 1, 0, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0226 : BasePool := (.node gPool6p39_pool39_part_0224
    gPool6p39_pool39_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0227 : BasePool := (.node gPool6p39_pool39_part_0223
    gPool6p39_pool39_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0228 : BasePool := (.leaf ⟨((-1985, -3620, 7160),
    (4060, -6815, -2320), (6920, 2960, 3415)), 2, 0, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0229 : BasePool := (.leaf ⟨((-1345, -8060, -1240),
    (-8060, 1505, -1040), (1240, 1040, -8105)), 3, 0, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0230 : BasePool := (.node gPool6p39_pool39_part_0228
    gPool6p39_pool39_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0231 : BasePool := (.leaf ⟨((-3385, -6740,
    3380), (-6020, 185, -5660), (4540, -4780, -4985)), 3, 0, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0232 : BasePool := (.leaf ⟨((-5373, -4014,
    4830), (2190, -7155, -3510), (5886, -1002, 5715)), 0, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0233 : BasePool := (.node gPool6p39_pool39_part_0231
    gPool6p39_pool39_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0234 : BasePool := (.node gPool6p39_pool39_part_0230
    gPool6p39_pool39_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0235 : BasePool := (.node gPool6p39_pool39_part_0227
    gPool6p39_pool39_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0236 : BasePool := (.leaf ⟨((6525, -4950, -1110), (1914,
    4077, -6930), (4698, 5214, 4365)), 0, 1, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0237 : BasePool := (.leaf ⟨((4509, 3210, -6138), (3690,
    5085, 5370), (5862, -5670, 1341)), 0, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0238 : BasePool := (.node gPool6p39_pool39_part_0236
    gPool6p39_pool39_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0239 : BasePool := (.leaf ⟨((-3555, -2610, 6990), (-3102,
    -6525, -4014), (6786, -4350, 1827)), 0, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0240 : BasePool := (.leaf ⟨((-1245, -522, 8154), (3690,
    -7395, 90), (7290, 3654, 1347)), 0, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0241 : BasePool := (.node gPool6p39_pool39_part_0239
    gPool6p39_pool39_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0242 : BasePool := (.node gPool6p39_pool39_part_0238
    gPool6p39_pool39_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0243 : BasePool := (.leaf ⟨((3905, 5240, 5060), (7160,
    -1705, -3760), (-1340, 6160, -5345)), 1, 0, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0244 : BasePool := (.leaf ⟨((-4563, 2190, -6534), (-6066,
    -4995, 2562), (-3270, 6210, 4365)), 0, 2, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0245 : BasePool := (.node gPool6p39_pool39_part_0243
    gPool6p39_pool39_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0246 : BasePool := (.leaf ⟨((-5373, -5886, 2190), (-4830,
    5715, 3510), (-4014, 1002, -7155)), 0, 4, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0247 : BasePool := (.leaf ⟨((6867, 294, -4590), (4230,
    2835,
    6510), (1806, -7758, 2205)), 0, 4, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0248 : BasePool := (.node gPool6p39_pool39_part_0246
    gPool6p39_pool39_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0249 : BasePool := (.node gPool6p39_pool39_part_0245
    gPool6p39_pool39_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0250 : BasePool := (.node gPool6p39_pool39_part_0242
    gPool6p39_pool39_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0251 : BasePool := (.node gPool6p39_pool39_part_0235
    gPool6p39_pool39_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0252 : BasePool := (.node gPool6p39_pool39_part_0220
    gPool6p39_pool39_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0253 : BasePool := (.node gPool6p39_pool39_part_0189
    gPool6p39_pool39_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0254 : BasePool := (.node gPool6p39_pool39_part_0126
    gPool6p39_pool39_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0255 : BasePool := (.leaf ⟨((3459, 738, -7470),
    (-7038, -2541, -3510), (-2610, 7830, -435)), 0, 4, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0256 : BasePool := (.leaf ⟨((7347, -846, -3690),
    (-990, -8205, -90), (-3654, 522, -7395)), 0, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0257 : BasePool := (.node gPool6p39_pool39_part_0255
    gPool6p39_pool39_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0258 : BasePool := (.leaf ⟨((5715, -3510, -4830),
    (-5370, -99, -6282), (2610, 7482, -2349)), 0, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0259 : BasePool := (.leaf ⟨((3885, -5994, -4158),
    (-5670, 483, -5994), (4590, 5670, -3885)), 0, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0260 : BasePool := (.node gPool6p39_pool39_part_0258
    gPool6p39_pool39_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0261 : BasePool := (.node gPool6p39_pool39_part_0257
    gPool6p39_pool39_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0262 : BasePool := (.leaf ⟨((-575, 5800,
    5860), (-5608, 4031, -4540), (-6044, -4292, 3655)), 1, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0263 : BasePool := (.leaf ⟨((8225, 800, 140),
    (-368, 2401, 7900), (724, -7868, 2425)), 1, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0264 : BasePool := (.node gPool6p39_pool39_part_0262
    gPool6p39_pool39_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0265 : BasePool := (.leaf ⟨((-1033, 56, -8200),
    (1144, -8183, -200), (-8120, -1160, 1015)), 1, 1, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0266 : BasePool := (.leaf ⟨((-2015, -7820, -1760),
    (2348, -2311, 7580), (-7664, 1348, 2785)), 1, 1, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0267 : BasePool := (.node gPool6p39_pool39_part_0265
    gPool6p39_pool39_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0268 : BasePool := (.node gPool6p39_pool39_part_0264
    gPool6p39_pool39_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0269 : BasePool := (.node gPool6p39_pool39_part_0261
    gPool6p39_pool39_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0270 : BasePool := (.leaf ⟨((-3335, -6380, 4060), (308,
    4319, 7040), (-7556, 2992, -1505)), 1, 1, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0271 : BasePool := (.leaf ⟨((-2825, -7640, -1400), (7336,
    -2135, -3152), (2552, -2320, 7511)), 1, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0272 : BasePool := (.node gPool6p39_pool39_part_0270
    gPool6p39_pool39_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0273 : BasePool := (.leaf ⟨((-2681, -7340, 2692), (6092,
    -3745, -4144), (4900, 640, 6625)), 1, 2, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0274 : BasePool := (.leaf ⟨((5033, -3160, 5744), (1960,
    -6185, -5120), (6256, 4480, -3017)), 1, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0275 : BasePool := (.node gPool6p39_pool39_part_0273
    gPool6p39_pool39_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0276 : BasePool := (.node gPool6p39_pool39_part_0272
    gPool6p39_pool39_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0277 : BasePool := (.leaf ⟨((3265, 6940, -3080), (-4196,
    -1145, -7028), (-6328, 4340, 3071)), 1, 2, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0278 : BasePool := (.leaf ⟨((2873, -5764, 5180), (2236,
    -4673, -6440), (7420, 3640, -65)), 1, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0279 : BasePool := (.node gPool6p39_pool39_part_0277
    gPool6p39_pool39_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0280 : BasePool := (.leaf ⟨((3265, 6628, -3704), (-7580,
    3079, -1172), (440, 3860, 7295)), 1, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0281 : BasePool := (.leaf ⟨((3385, 3364, 6748), (-4540,
    6815, -1120), (-6020, -3248, 4639)), 1, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0282 : BasePool := (.node gPool6p39_pool39_part_0280
    gPool6p39_pool39_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0283 : BasePool := (.node gPool6p39_pool39_part_0279
    gPool6p39_pool39_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0284 : BasePool := (.node gPool6p39_pool39_part_0276
    gPool6p39_pool39_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0285 : BasePool := (.node gPool6p39_pool39_part_0269
    gPool6p39_pool39_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0286 : BasePool := (.leaf ⟨((1015, 5800, 5800), (-5080,
    5033, -4144), (-6440, -3056,
    4183)), 1, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0287 : BasePool := (.leaf ⟨((-3265, 7400, 1700), (-440,
    1663, -8084), (-7580, -3284,
    -263)), 1, 6, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0288 : BasePool := (.node gPool6p39_pool39_part_0286
    gPool6p39_pool39_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0289 : BasePool := (.leaf ⟨((1985, -5860, 5480), (3100,
    5767, 5044), (-7400, 844,
    3583)), 1, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0290 : BasePool := (.leaf ⟨((-1985, 7900, -1400), (-7780,
    -1543, 2324), (1960, 1876,
    7807)), 1, 6, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0291 : BasePool := (.node gPool6p39_pool39_part_0289
    gPool6p39_pool39_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0292 : BasePool := (.node gPool6p39_pool39_part_0288
    gPool6p39_pool39_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0293 : BasePool := (.leaf ⟨((-3385, 6020, 4540), (-6748,
    -4639, 1120),
    (3364, -3248, 6815)), 2, 1, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0294 : BasePool := (.leaf ⟨((3935, -5440, -4820), (-7024,
    -4255, -932),
    (-1868, 4540, -6649)), 2, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0295 : BasePool := (.node gPool6p39_pool39_part_0293
    gPool6p39_pool39_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0296 : BasePool := (.leaf ⟨((2335, 7840, -1180), (-976,
    1505,
    8068), (7868, -2140, 1351)), 2, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0297 : BasePool := (.leaf ⟨((3415, 7120, -2440), (-2960,
    -1193,
    -7624), (-6920, 4024, 2057)), 2, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0298 : BasePool := (.node gPool6p39_pool39_part_0296
    gPool6p39_pool39_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0299 : BasePool := (.node gPool6p39_pool39_part_0295
    gPool6p39_pool39_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0300 : BasePool := (.node gPool6p39_pool39_part_0292
    gPool6p39_pool39_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0301 : BasePool := (.leaf ⟨((2015, -7540,
    -2720), (-6100, 377, -5564), (5200, 3364, -5473)), 2, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0302 : BasePool := (.leaf ⟨((5855, -5824, -332),
    (1040, 1505, -8060), (5740, 5668, 1799)), 2, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0303 : BasePool := (.node gPool6p39_pool39_part_0301
    gPool6p39_pool39_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0304 : BasePool := (.leaf ⟨((4735, -6548, 1736),
    (3220, 4039, 6452), (-5960, -3020, 4865)), 2, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0305 : BasePool := (.leaf ⟨((-4831, -5708, -3520),
    (-4460, -505, 6940), (-5008, 5956, -2785)), 3, 1, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0306 : BasePool := (.node gPool6p39_pool39_part_0304
    gPool6p39_pool39_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0307 : BasePool := (.node gPool6p39_pool39_part_0303
    gPool6p39_pool39_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0308 : BasePool := (.leaf ⟨((-7105,
    -1160, -4060), (-3896, 4865, 5428), (1628, 6580, -4729)), 3, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0309 : BasePool := (.leaf ⟨((3415, -7120,
    2440), (7472, 3529, -160), (-904, 2272, 7895)), 3, 4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0310 : BasePool := (.node gPool6p39_pool39_part_0308
    gPool6p39_pool39_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0311 : BasePool := (.leaf ⟨((-7775, -2800,
    -140), (-1792, 5281, -6100), (2156, -5708, -5575)), 3, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0312 : BasePool := (.leaf ⟨((2695, -3364,
    -7052), (3740, 7105, -1960), (6860, -2552, 3839)), 3, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0313 : BasePool := (.node gPool6p39_pool39_part_0311
    gPool6p39_pool39_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0314 : BasePool := (.node gPool6p39_pool39_part_0310
    gPool6p39_pool39_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0315 : BasePool := (.node gPool6p39_pool39_part_0307
    gPool6p39_pool39_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0316 : BasePool := (.node gPool6p39_pool39_part_0300
    gPool6p39_pool39_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0317 : BasePool := (.node gPool6p39_pool39_part_0285
    gPool6p39_pool39_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0318 : BasePool := (.leaf ⟨((-4985, 3380, -5660), (1100,
    7423, 3464), (6500, 1336, -4927)), 3, 5,
    10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0319 : BasePool := (.leaf ⟨((1375, -7732, -2576), (3500,
    -1799, 7268), (-7360, -2300, 2975)), 3, 5, 19,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0320 : BasePool := (.node gPool6p39_pool39_part_0318
    gPool6p39_pool39_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0321 : BasePool := (.leaf ⟨((5191, -4060, -4988), (-812,
    5945, -5684), (6380, 4060, 3335)), 3, 3,
    15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0322 : BasePool := (.leaf ⟨((2015, 3284, 7312), (-7540,
    3335, 580), (-2720, -6812, 3809)), 2, 5, 12,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0323 : BasePool := (.node gPool6p39_pool39_part_0321
    gPool6p39_pool39_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0324 : BasePool := (.node gPool6p39_pool39_part_0320
    gPool6p39_pool39_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0325 : BasePool := (.leaf ⟨((2015, -500, 8000), (6700,
    -4423, -1964), (4400, 6964, -673)), 3,
    5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0326 : BasePool := (.leaf ⟨((-1975, 8000, 640), (8000,
    2015,
    -500), (-640, 500, -8225)), 2, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0327 : BasePool := (.node gPool6p39_pool39_part_0325
    gPool6p39_pool39_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0328 : BasePool := (.leaf ⟨((-4865, -1460, -6520),
    (-6220,
    3935, 3760), (2440, 7120, -3415)), 2, 0, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0329 : BasePool := (.leaf ⟨((-4365, 3690, 5970), (6342,
    5085, 1494), (-3006, 5370, -5517)), 0, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0330 : BasePool := (.node gPool6p39_pool39_part_0328
    gPool6p39_pool39_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0331 : BasePool := (.node gPool6p39_pool39_part_0327
    gPool6p39_pool39_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0332 : BasePool := (.node gPool6p39_pool39_part_0324
    gPool6p39_pool39_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0333 : BasePool := (.leaf ⟨((7965, -1590, -1530), (-1530,
    -8109, 462), (-1590, -162,
    -8109)), 0, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0334 : BasePool := (.leaf ⟨((2465, 7760, 1420), (-4640,
    223,
    6836), (6380, -2836, 4423)),
    2, 6, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0335 : BasePool := (.node gPool6p39_pool39_part_0333
    gPool6p39_pool39_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0336 : BasePool := (.leaf ⟨((-1145, 8156, -692), (860,
    -575,
    -8200), (-8140, -1208, -769)),
    3, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0337 : BasePool := (.leaf ⟨((5113, 5684, -3140), (3916,
    -5887, -4280), (-5180, 1160, -6335)), 3, 1,
    15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0338 : BasePool := (.node gPool6p39_pool39_part_0336
    gPool6p39_pool39_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0339 : BasePool := (.node gPool6p39_pool39_part_0335
    gPool6p39_pool39_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0340 : BasePool := (.leaf ⟨((1375, 3788, 7216), (6700,
    3641,
    -3188), (-4640, 6380,
    -2465)), 3, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0341 : BasePool := (.leaf ⟨((-2695, -3740, 6860), (-7660,
    2695, -1540), (-1540, -6860,
    -4345)), 3, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0342 : BasePool := (.node gPool6p39_pool39_part_0340
    gPool6p39_pool39_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0343 : BasePool := (.leaf ⟨((6335, -5080, 1540), (1160,
    -1015, -8120), (5180, 6440,
    -65)), 2, 0, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0344 : BasePool := (.leaf ⟨((-2205, -7962, -234), (-7290,
    2115, -3270), (3210, -666,
    -7587)), 0, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0345 : BasePool := (.node gPool6p39_pool39_part_0343
    gPool6p39_pool39_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0346 : BasePool := (.node gPool6p39_pool39_part_0342
    gPool6p39_pool39_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0347 : BasePool := (.node gPool6p39_pool39_part_0339
    gPool6p39_pool39_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0348 : BasePool := (.node gPool6p39_pool39_part_0332
    gPool6p39_pool39_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0349 : BasePool := (.leaf ⟨((915, -5418, 6174), (4410,
    5565, 4230), (-6930, 2826, 3507)), 0, 6, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0350 : BasePool := (.leaf ⟨((-7615, 680, 3140), (-328,
    7871,
    -2500), (-3196, -2428, -7225)), 1, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0351 : BasePool := (.node gPool6p39_pool39_part_0349
    gPool6p39_pool39_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0352 : BasePool := (.leaf ⟨((4865, -2956, -5992), (5260,
    6265, 1180), (4120, -4508, 5569)), 1, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0353 : BasePool := (.leaf ⟨((-7481, -308, 3500), (-3500,
    1375,
    -7360), (-308, -8144, -1375)), 2, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0354 : BasePool := (.node gPool6p39_pool39_part_0352
    gPool6p39_pool39_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0355 : BasePool := (.node gPool6p39_pool39_part_0351
    gPool6p39_pool39_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0356 : BasePool := (.leaf ⟨((8159, -140, -1312),
    (812, -5945, 5684), (-1040, -5740, -5855)), 3, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0357 : BasePool := (.leaf ⟨((4735, 4760, -4820), (-680,
    6185, 5440), (6740, -2720, 3935)), 3, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0358 : BasePool := (.node gPool6p39_pool39_part_0356
    gPool6p39_pool39_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0359 : BasePool := (.leaf ⟨((3335, -4060, -6380),
    (-4780, -6535, 1660), (-5860, 3020, -4985)), 2, 0, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0360 : BasePool := (.leaf ⟨((185, 8140, -1420),
    (-220, -1415, -8140), (-8260, 220, 185)), 3, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0361 : BasePool := (.node gPool6p39_pool39_part_0359
    gPool6p39_pool39_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0362 : BasePool := (.node gPool6p39_pool39_part_0358
    gPool6p39_pool39_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0363 : BasePool := (.node gPool6p39_pool39_part_0355
    gPool6p39_pool39_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0364 : BasePool := (.leaf ⟨((-2717, -7790, 494), (-4750,
    1235, -6650), (6194, -2470, -4883)), 2, 2, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0365 : BasePool := (.leaf ⟨((1735, 7900, 1700), (-5300,
    2425, -5860), (-6100, 140, 5575)), 2, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0366 : BasePool := (.node gPool6p39_pool39_part_0364
    gPool6p39_pool39_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0367 : BasePool := (.leaf ⟨((-4535, -6880, 640), (-4640,
    2465, -6380), (5120, -3860, -5215)), 3, 0, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0368 : BasePool := (.leaf ⟨((7105, -1960, -3740), (-1160,
    -7945, 1960), (-4060, -1160, -7105)), 3, 0, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0369 : BasePool := (.node gPool6p39_pool39_part_0367
    gPool6p39_pool39_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0370 : BasePool := (.node gPool6p39_pool39_part_0366
    gPool6p39_pool39_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0371 : BasePool := (.leaf ⟨((5715, -4830, 3510), (5886,
    5373, -2190), (-1002, 4014, 7155)), 0, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0372 : BasePool := (.leaf ⟨((3233, 4544, -6100), (-5456,
    -3233, -5300), (-5300, 6100, 1735)), 1, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0373 : BasePool := (.node gPool6p39_pool39_part_0371
    gPool6p39_pool39_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0374 : BasePool := (.leaf ⟨((-7511, -3248, -1160), (80,
    2615, -7840), (3448, -7136, -2345)), 1, 1, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0375 : BasePool := (.leaf ⟨((-8225, -500, 640), (-212,
    7609,
    3220), (-784, 3188, -7585)), 1, 1, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0376 : BasePool := (.node gPool6p39_pool39_part_0374
    gPool6p39_pool39_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0377 : BasePool := (.node gPool6p39_pool39_part_0373
    gPool6p39_pool39_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0378 : BasePool := (.node gPool6p39_pool39_part_0370
    gPool6p39_pool39_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0379 : BasePool := (.node gPool6p39_pool39_part_0363
    gPool6p39_pool39_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0380 : BasePool := (.node gPool6p39_pool39_part_0348
    gPool6p39_pool39_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0381 : BasePool := (.node gPool6p39_pool39_part_0317
    gPool6p39_pool39_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0382 : BasePool := (.leaf ⟨((-6905, -140, 4540), (-4172,
    -3071, -6440), (1796, -7672, 2495)), 1, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0383 : BasePool := (.leaf ⟨((2785, 7120, -3140), (7648,
    -1889,
    2500), (1436, -3748, -7225)), 1, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0384 : BasePool := (.node gPool6p39_pool39_part_0382
    gPool6p39_pool39_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0385 : BasePool := (.leaf ⟨((-4703, -5996, -3200), (6796,
    -4103, -2300), (80, -3940, 7265)), 1, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0386 : BasePool := (.leaf ⟨((1985, 7400, -3100), (-7160,
    193,
    -4124), (-3620, 3676, 6457)), 1, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0387 : BasePool := (.node gPool6p39_pool39_part_0385
    gPool6p39_pool39_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0388 : BasePool := (.node gPool6p39_pool39_part_0384
    gPool6p39_pool39_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0389 : BasePool := (.leaf ⟨((2615, 5552, -5536),
    (-6320, -1961, -4952), (-4640, 5800, 3625)), 1, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0390 : BasePool := (.leaf ⟨((2785, -3140, 7120),
    (6940, 4423, -764), (-3520, 6236, 4127)), 1, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0391 : BasePool := (.node gPool6p39_pool39_part_0389
    gPool6p39_pool39_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0392 : BasePool := (.leaf ⟨((2135, 3152, -7336),
    (-2320, 7511, 2552), (7640, 1400, 2825)), 1, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0393 : BasePool := (.leaf ⟨((-2593, -7024, -3500),
    (-5824, 4193, -4100), (5260, 1180, -6265)), 2, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0394 : BasePool := (.node gPool6p39_pool39_part_0392
    gPool6p39_pool39_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0395 : BasePool := (.node gPool6p39_pool39_part_0391
    gPool6p39_pool39_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0396 : BasePool := (.node gPool6p39_pool39_part_0388
    gPool6p39_pool39_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0397 : BasePool := (.leaf ⟨((-7721, 2272, 1880), (1120,
    -2615, 7760), (2728, 7504, 2135)), 2, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0398 : BasePool := (.leaf ⟨((-7585, 140, 3280), (-1516,
    7175, -3812), (-2912, -4100, -6559)), 2, 3, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0399 : BasePool := (.node gPool6p39_pool39_part_0397
    gPool6p39_pool39_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0400 : BasePool := (.leaf ⟨((-3071, -3080, 7028), (6328,
    3265, 4196), (-4340, 6940, 1145)), 2, 3, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0401 : BasePool := (.leaf ⟨((7711, -860, -2848), (-2948,
    -1145, -7636), (400, 8140, -1375)), 2, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0402 : BasePool := (.node gPool6p39_pool39_part_0400
    gPool6p39_pool39_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0403 : BasePool := (.node gPool6p39_pool39_part_0399
    gPool6p39_pool39_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0404 : BasePool := (.leaf ⟨((-2345, -5576, -5632), (3640,
    -5975, 4400), (-7040, -1232, 4151)), 2, 6, 3,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0405 : BasePool := (.leaf ⟨((-7615, 2876, 1432), (-1340,
    505, -8140), (-2920, -7732, 1)), 2, 6, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0406 : BasePool := (.node gPool6p39_pool39_part_0404
    gPool6p39_pool39_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0407 : BasePool := (.leaf ⟨((5825, -200, -5860), (-4168,
    -5951, -3940), (-4124, 5732, -4295)), 3, 4, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0408 : BasePool := (.leaf ⟨((-4553, 2320, 6496), (-2320,
    6815, -4060), (-6496, -4060, -3103)), 1, 2, 10,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0409 : BasePool := (.node gPool6p39_pool39_part_0407
    gPool6p39_pool39_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0410 : BasePool := (.node gPool6p39_pool39_part_0406
    gPool6p39_pool39_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0411 : BasePool := (.node gPool6p39_pool39_part_0403
    gPool6p39_pool39_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0412 : BasePool := (.node gPool6p39_pool39_part_0396
    gPool6p39_pool39_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0413 : BasePool := (.leaf ⟨((2835, -1890, 7530), (7290,
    3405, -1890), (-2670,
    7290, 2835)), 0, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0414 : BasePool := (.leaf ⟨((2349, 6510, -4518), (-2610,
    5085, 5970), (7482, -270,
    3501)), 0, 2, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0415 : BasePool := (.node gPool6p39_pool39_part_0413
    gPool6p39_pool39_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0416 : BasePool := (.leaf ⟨((-8105, -1040, -1240), (1040,
    1505, -8060), (1240,
    -8060, -1345)), 2, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0417 : BasePool := (.leaf ⟨((3415, 3760, -6520), (-7120,
    3935, -1460), (2440, 6220,
    4865)), 2, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0418 : BasePool := (.node gPool6p39_pool39_part_0416
    gPool6p39_pool39_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0419 : BasePool := (.node gPool6p39_pool39_part_0415
    gPool6p39_pool39_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0420 : BasePool := (.leaf ⟨((-3123, 5886, -4890), (6990,
    45,
    -4410),
    (-3114, -5802, -4995)), 0, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0421 : BasePool := (.leaf ⟨((1975, 640, -8000), (6784,
    -4535, 1312),
    (-4288, -6880, -1609)), 1, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0422 : BasePool := (.node gPool6p39_pool39_part_0420
    gPool6p39_pool39_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0423 : BasePool := (.leaf ⟨((4423, -3140, -6236), (6940,
    2785,
    3520), (764, -7120, 4127)), 1, 2, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0424 : BasePool := (.leaf ⟨((-4985, -5660, 3380), (6500,
    -4927, 1336),
    (1100, 3464, 7423)), 2, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0425 : BasePool := (.node gPool6p39_pool39_part_0423
    gPool6p39_pool39_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0426 : BasePool := (.node gPool6p39_pool39_part_0422
    gPool6p39_pool39_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0427 : BasePool := (.node gPool6p39_pool39_part_0419
    gPool6p39_pool39_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0428 : BasePool := (.leaf ⟨((2465, 4640, 6380),
    (-2320, 6815, -4060), (-7540, -580, 3335)), 1, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0429 : BasePool := (.leaf ⟨((-7105, 2552, 3364), (1160,
    7511, -3248), (-4060, -2320, -6815)), 2, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0430 : BasePool := (.node gPool6p39_pool39_part_0428
    gPool6p39_pool39_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0431 : BasePool := (.leaf ⟨((-3265, -3080, -6940),
    (440, 7465, -3520), (7580, -1760, -2785)), 3, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0432 : BasePool := (.leaf ⟨((1343, -7976, 1700), (2024,
    -1343, -7900), (7900, 1700, 1735)), 3, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0433 : BasePool := (.node gPool6p39_pool39_part_0431
    gPool6p39_pool39_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0434 : BasePool := (.node gPool6p39_pool39_part_0430
    gPool6p39_pool39_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0435 : BasePool := (.leaf ⟨((1633, 7280,
    3556), (-7840, 2335, -1180), (-2044, -3140, 7367)), 3, 3, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0436 : BasePool := (.leaf ⟨((2465, 7540,
    -2320), (-116, 2465, 7888), (7888, -2320, 841)), 3, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0437 : BasePool := (.node gPool6p39_pool39_part_0435
    gPool6p39_pool39_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0438 : BasePool := (.leaf ⟨((7885, -1634,
    1862), (190, -5795, -5890), (2470, 5662, -5491)), 2, 6, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0439 : BasePool := (.leaf ⟨((4225, 6100, -3640),
    (-6700, 2015, -4400), (-2360, 5200, 5975)), 2, 0, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0440 : BasePool := (.node gPool6p39_pool39_part_0438
    gPool6p39_pool39_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0441 : BasePool := (.node gPool6p39_pool39_part_0437
    gPool6p39_pool39_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0442 : BasePool := (.node gPool6p39_pool39_part_0434
    gPool6p39_pool39_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0443 : BasePool := (.node gPool6p39_pool39_part_0427
    gPool6p39_pool39_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0444 : BasePool := (.node gPool6p39_pool39_part_0412
    gPool6p39_pool39_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0445 : BasePool := (.leaf ⟨((-1485, 8070, -990), (4806,
    1683, 6510), (6558, 594, -4995)), 0, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0446 : BasePool := (.leaf ⟨((-6751, 3760, -2932), (-4768,
    -5345, 4124), (-20, 5060, 6535)), 3, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0447 : BasePool := (.node gPool6p39_pool39_part_0445
    gPool6p39_pool39_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0448 : BasePool := (.leaf ⟨((2825, 5704, -5272), (-2360,
    5975, 5200), (7400, -272, 3671)), 3, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0449 : BasePool := (.leaf ⟨((1805, 2090, -7790), (-5890,
    5795, 190), (5510, 5510, 2755)), 2, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0450 : BasePool := (.node gPool6p39_pool39_part_0448
    gPool6p39_pool39_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0451 : BasePool := (.node gPool6p39_pool39_part_0447
    gPool6p39_pool39_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0452 : BasePool := (.leaf ⟨((-3625, -5800, 4640), (7192,
    -4031, 580), (1856, 4292, 6815)), 1, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0453 : BasePool := (.leaf ⟨((5491, 2470, -5662), (1862,
    -7885, -1634), (-5890, -190, -5795)), 2, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0454 : BasePool := (.node gPool6p39_pool39_part_0452
    gPool6p39_pool39_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0455 : BasePool := (.leaf ⟨((4541, 6650, -1862), (1862,
    -3325, -7334), (-6650, 3610, -3325)), 2, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0456 : BasePool := (.leaf ⟨((7465, 3520, -440), (-1760,
    2785, -7580), (-3080, 6940, 3265)), 1, 0, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0457 : BasePool := (.node gPool6p39_pool39_part_0455
    gPool6p39_pool39_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0458 : BasePool := (.node gPool6p39_pool39_part_0454
    gPool6p39_pool39_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0459 : BasePool := (.node gPool6p39_pool39_part_0451
    gPool6p39_pool39_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0460 : BasePool := (.leaf ⟨((-1827, 1914, 7830), (1530,
    7965, -1590), (-7914, 1098, -2115)),
    0, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0461 : BasePool := (.leaf ⟨((-4225, -2360, -6700), (3640,
    5975, -4400), (6100, -5200, -2015)), 3,
    0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0462 : BasePool := (.node gPool6p39_pool39_part_0460
    gPool6p39_pool39_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0463 : BasePool := (.leaf ⟨((-1865, -7120, 3760), (-3440,
    -2785, -6980), (7280, -3140,
    -2335)), 3, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0464 : BasePool := (.leaf ⟨((-3891, 162, -7290), (-162,
    8259, 270), (7290, 270, -3885)),
    0, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0465 : BasePool := (.node gPool6p39_pool39_part_0463
    gPool6p39_pool39_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0466 : BasePool := (.node gPool6p39_pool39_part_0462
    gPool6p39_pool39_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0467 : BasePool := (.leaf ⟨((1725, 4950, -6390), (-7686,
    3027, 270), (2502, 5886,
    5235)), 0, 1, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0468 : BasePool := (.leaf ⟨((-1535, 4760, 6580), (-8120,
    -1015, -1160), (140, -6680,
    4865)), 3, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0469 : BasePool := (.node gPool6p39_pool39_part_0467
    gPool6p39_pool39_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0470 : BasePool := (.leaf ⟨((-867, 7794, -2610), (-7650,
    -1725, -2610), (-3006,
    2142, 7395)), 0, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0471 : BasePool := (.leaf ⟨((45, 4410, 6990), (4026,
    6093,
    -3870), (-7218, 3426,
    -2115)), 0, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0472 : BasePool := (.node gPool6p39_pool39_part_0470
    gPool6p39_pool39_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0473 : BasePool := (.node gPool6p39_pool39_part_0469
    gPool6p39_pool39_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0474 : BasePool := (.node gPool6p39_pool39_part_0466
    gPool6p39_pool39_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0475 : BasePool := (.node gPool6p39_pool39_part_0459
    gPool6p39_pool39_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0476 : BasePool := (.leaf ⟨((-1485, -7830, 2190), (1914,
    1827, 7830), (-7902, 1914, 1485)), 0, 1, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0477 : BasePool := (.leaf ⟨((861, -8190, -702), (8190,
    915,
    -630), (702, -630, 8211)), 0, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0478 : BasePool := (.node gPool6p39_pool39_part_0476
    gPool6p39_pool39_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0479 : BasePool := (.leaf ⟨((-5613, 5310, 2934), (5634,
    6045,
    -162), (-2250, 1890, -7725)), 0, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0480 : BasePool := (.leaf ⟨((-8205, 90, 990), (-522,
    -7395,
    -3654),
    (846, -3690, 7347)), 0, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0481 : BasePool := (.node gPool6p39_pool39_part_0479
    gPool6p39_pool39_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0482 : BasePool := (.node gPool6p39_pool39_part_0478
    gPool6p39_pool39_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0483 : BasePool := (.leaf ⟨((1485, 2190, 7830), (4050,
    -7101,
    1218), (7050, 3618, -2349)), 0, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0484 : BasePool := (.leaf ⟨((-3885, 1782, 7074), (7290,
    1245, 3690),
    (-270, 7974, -2157)), 0, 6, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0485 : BasePool := (.node gPool6p39_pool39_part_0483
    gPool6p39_pool39_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0486 : BasePool := (.leaf ⟨((-8063, 1516, 1000), (-1684,
    -4537,
    -6700), (-680, -6740, 4735)), 1, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0487 : BasePool := (.leaf ⟨((-343, -2824, 7760), (6776,
    4343, 1880),
    (-4720, 6440, 2135)), 1, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0488 : BasePool := (.node gPool6p39_pool39_part_0486
    gPool6p39_pool39_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0489 : BasePool := (.node gPool6p39_pool39_part_0485
    gPool6p39_pool39_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0490 : BasePool := (.node gPool6p39_pool39_part_0482
    gPool6p39_pool39_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0491 : BasePool := (.leaf ⟨((5575, 6100, -140),
    (5708, -5281, -2800), (-2156, 1792, -7775)), 1, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0492 : BasePool := (.leaf ⟨((5545, 6040, -1040),
    (104, -1495, -8128), (-6128, 5440, -1079)), 1, 2, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0493 : BasePool := (.node gPool6p39_pool39_part_0491
    gPool6p39_pool39_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0494 : BasePool := (.leaf ⟨((575, -7900,
    2360), (-7972, 71, 2180), (-2104, -2428, -7615)), 1, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0495 : BasePool := (.leaf ⟨((4295, 5732, 4124),
    (-3940, 5951, -4168), (-5860, 200, 5825)), 1, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0496 : BasePool := (.node gPool6p39_pool39_part_0494
    gPool6p39_pool39_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0497 : BasePool := (.node gPool6p39_pool39_part_0493
    gPool6p39_pool39_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0498 : BasePool := (.leaf ⟨((-3905,
    1156, 7192), (1340, 8135, -580), (-7160, 892, -4031)), 1, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0499 : BasePool := (.leaf ⟨((1975, -5312,
    6016), (-8000, -809, 1912), (-640, -6280, -5335)), 1, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0500 : BasePool := (.node gPool6p39_pool39_part_0498
    gPool6p39_pool39_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0501 : BasePool := (.leaf ⟨((-4345,
    2156, 6692), (-5740, 3455, -4840), (-4060, -7192, -319)), 1, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0502 : BasePool := (.leaf ⟨((3335,
    -4060, 6380), (-1820, 6337, 4984), (-7340, -3416, 1663)), 1, 6, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0503 : BasePool := (.node gPool6p39_pool39_part_0501
    gPool6p39_pool39_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0504 : BasePool := (.node gPool6p39_pool39_part_0500
    gPool6p39_pool39_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0505 : BasePool := (.node gPool6p39_pool39_part_0497
    gPool6p39_pool39_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0506 : BasePool := (.node gPool6p39_pool39_part_0490
    gPool6p39_pool39_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0507 : BasePool := (.node gPool6p39_pool39_part_0475
    gPool6p39_pool39_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0508 : BasePool := (.node gPool6p39_pool39_part_0444
    gPool6p39_pool39_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0509 : BasePool := (.node gPool6p39_pool39_part_0381
    gPool6p39_pool39_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39_part_0510 : BasePool := (.node gPool6p39_pool39_part_0254
    gPool6p39_pool39_part_0509)

/-- Generated certificate root. -/
noncomputable def pool39 : BasePool := gPool6p39_pool39_part_0510

theorem pool39_ok : poolValid 19 29 dirs19 dirs29 pool39 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
