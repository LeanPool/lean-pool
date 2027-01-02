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
noncomputable abbrev gPool6p39_pool39Part0000 : BasePool := (.leaf ⟨((3455, -2260, 7160), (-7468,
    -1849, 3020), (776, -7732, -2815)), 1, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0001 : BasePool := (.leaf ⟨((-3961, 7052, 1700), (6380,
    2465,
    4640), (3452, 3536, -6625)), 1, 1, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0002 : BasePool := (.node gPool6p39_pool39Part0000
    gPool6p39_pool39Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0003 : BasePool := (.leaf ⟨((-3713, 3016, -6740), (7384,
    1537,
    -3380), (20, -7540, -3385)), 1, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0004 : BasePool := (.leaf ⟨((1609, 1312, -8000), (6880,
    -4535, 640),
    (-4288, -6784, -1975)), 1, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0005 : BasePool := (.node gPool6p39_pool39Part0003
    gPool6p39_pool39Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0006 : BasePool := (.node gPool6p39_pool39Part0002
    gPool6p39_pool39Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0007 : BasePool := (.leaf ⟨((4537, -6884, 580), (-5884,
    -3487, 4640), (-3620, -2960, -6815)), 1, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0008 : BasePool := (.leaf ⟨((-6943, 2876, 3440), (-4124,
    -1607, -6980), (-1760, -7580, 2785)), 1, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0009 : BasePool := (.node gPool6p39_pool39Part0007
    gPool6p39_pool39Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0010 : BasePool := (.leaf ⟨((-2815, -1420, 7640),
    (6028, 4729, 3100), (-4904, 6628, -575)), 1, 1, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0011 : BasePool := (.leaf ⟨((-3487, -7216, -2020), (5216,
    -3937, 5060), (-5380, 860, 6215)), 1, 1, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0012 : BasePool := (.node gPool6p39_pool39Part0010
    gPool6p39_pool39Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0013 : BasePool := (.node gPool6p39_pool39Part0009
    gPool6p39_pool39Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0014 : BasePool := (.node gPool6p39_pool39Part0006
    gPool6p39_pool39Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0015 : BasePool := (.leaf ⟨((-2465,
    -1040, -7820), (7424, 2465, -2668), (2668, -7820, 199)), 1, 2, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0016 : BasePool := (.leaf ⟨((505, -1340,
    8140), (2876, -7615, -1432), (7732, 2920, 1)), 1, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0017 : BasePool := (.node gPool6p39_pool39Part0015
    gPool6p39_pool39Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0018 : BasePool := (.leaf ⟨((4423, 1420,
    -6836), (6380, 2465, 4640), (2836, -7760, 223)), 1, 2, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0019 : BasePool := (.leaf ⟨((-4393, 1760, 6776),
    (1760, -7465, 3080), (6776, 3080, 3593)), 1, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0020 : BasePool := (.node gPool6p39_pool39Part0018
    gPool6p39_pool39Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0021 : BasePool := (.node gPool6p39_pool39Part0017
    gPool6p39_pool39Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0022 : BasePool := (.leaf ⟨((-4087,
    -6520, -3016), (-7160, 3415, 2320), (-584, 3760, -7337)), 1, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0023 : BasePool := (.leaf ⟨((3457, -4376,
    6100), (-1576, 6143, 5300), (-7340, -3380, 1735)), 1, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0024 : BasePool := (.node gPool6p39_pool39Part0022
    gPool6p39_pool39Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0025 : BasePool := (.leaf ⟨((-4873, 2264,
    -6280), (-4136, -7127, 640), (-5240, 3520, 5335)), 1, 4, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0026 : BasePool := (.leaf ⟨((-1985, -6920,
    4060), (-7192, -319, -4060), (3556, -4508, -5945)), 1, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0027 : BasePool := (.node gPool6p39_pool39Part0025
    gPool6p39_pool39Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0028 : BasePool := (.node gPool6p39_pool39Part0024
    gPool6p39_pool39Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0029 : BasePool := (.node gPool6p39_pool39Part0021
    gPool6p39_pool39Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0030 : BasePool := (.node gPool6p39_pool39Part0014
    gPool6p39_pool39Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0031 : BasePool := (.leaf ⟨((1415, -2068, -7876), (-6380,
    -5249, 232), (-5060, 6040, -2495)), 1, 6, 3,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0032 : BasePool := (.leaf ⟨((-1015, 200, -8200), (-1160,
    -8183, -56), (-8120, 1144, 1033)), 1, 6, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0033 : BasePool := (.node gPool6p39_pool39Part0031
    gPool6p39_pool39Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0034 : BasePool := (.leaf ⟨((-4985, -6500, -1100),
    (-1660,
    -97, 8096), (-6380, 5104, -1247)), 1, 6, 10,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0035 : BasePool := (.leaf ⟨((-7615, -1432, 2876), (2920,
    1,
    7732), (-1340, 8140, 505)), 1, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0036 : BasePool := (.node gPool6p39_pool39Part0034
    gPool6p39_pool39Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0037 : BasePool := (.node gPool6p39_pool39Part0033
    gPool6p39_pool39Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0038 : BasePool := (.leaf ⟨((-4295, 364, -7052), (-7060,
    -385, 4280), (-140, 8248, 511)), 1, 6, 11,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0039 : BasePool := (.leaf ⟨((-6335, -2180, 4840), (-1540,
    -6457, -4924), (5080, -4676, 4543)), 1, 6, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0040 : BasePool := (.node gPool6p39_pool39Part0038
    gPool6p39_pool39Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0041 : BasePool := (.leaf ⟨((3335, 1820, 7340), (4060,
    6337,
    -3416), (-6380, 4984, 1663)), 1, 6, 19,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0042 : BasePool := (.leaf ⟨((-2815, 1880, 7540), (-3448,
    -7489, 580), (6964, -2948, 3335)), 2, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0043 : BasePool := (.node gPool6p39_pool39Part0041
    gPool6p39_pool39Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0044 : BasePool := (.node gPool6p39_pool39Part0040
    gPool6p39_pool39Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0045 : BasePool := (.node gPool6p39_pool39Part0037
    gPool6p39_pool39Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0046 : BasePool := (.leaf ⟨((-3745, -7360, 340), (-5488,
    3041, 5380), (-4916, 2212, -6265)),
    2, 1, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0047 : BasePool := (.leaf ⟨((-841, 4112, 7120), (2320,
    6985,
    -3760), (-7888, 1616, -1865)), 2, 1,
    5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0048 : BasePool := (.node gPool6p39_pool39Part0046
    gPool6p39_pool39Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0049 : BasePool := (.leaf ⟨((-6751, -4768, -20), (-3760,
    5345, -5060), (2932, -4124, -6535)), 2,
    1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0050 : BasePool := (.leaf ⟨((1193, -976, -8120), (-8176,
    -343, -1160), (-200, 8200, -1015)), 2, 1,
    12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0051 : BasePool := (.node gPool6p39_pool39Part0049
    gPool6p39_pool39Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0052 : BasePool := (.node gPool6p39_pool39Part0048
    gPool6p39_pool39Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0053 : BasePool := (.leaf ⟨((2615, 80, 7840), (-3248,
    -7511,
    1160), (7136, -3448,
    -2345)), 2, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0054 : BasePool := (.leaf ⟨((5249, -232, -6380), (-2360,
    -7745, -1660), (-5932, 2876,
    -4985)), 2, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0055 : BasePool := (.node gPool6p39_pool39Part0053
    gPool6p39_pool39Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0056 : BasePool := (.leaf ⟨((-7801, -2332, 1420), (580,
    2785, 7760), (-2668,
    7424, -2465)), 2, 4, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0057 : BasePool := (.leaf ⟨((-7255, 3248, -2264), (-3440,
    -7511, 248), (-1960,
    1160, 7945)), 2, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0058 : BasePool := (.node gPool6p39_pool39Part0056
    gPool6p39_pool39Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0059 : BasePool := (.node gPool6p39_pool39Part0055
    gPool6p39_pool39Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0060 : BasePool := (.node gPool6p39_pool39Part0052
    gPool6p39_pool39Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0061 : BasePool := (.node gPool6p39_pool39Part0045
    gPool6p39_pool39Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0062 : BasePool := (.node gPool6p39_pool39Part0030
    gPool6p39_pool39Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0063 : BasePool := (.leaf ⟨((6815, -4672,
    196), (2320, 3679, 7028), (-4060, -5740, 4345)), 2, 6, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0064 : BasePool := (.leaf ⟨((8225, -500, -640),
    (812, 5191, 6380), (16, -6412, 5215)), 3, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0065 : BasePool := (.node gPool6p39_pool39Part0063
    gPool6p39_pool39Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0066 : BasePool := (.leaf ⟨((3679, -5740, 4672),
    (7028, 4345, -196), (-2320, 4060, 6815)), 3, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0067 : BasePool := (.leaf ⟨((-1, 2920, -7732), (-1432,
    7615, 2876), (8140, 1340, 505)), 3, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0068 : BasePool := (.node gPool6p39_pool39Part0066
    gPool6p39_pool39Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0069 : BasePool := (.node gPool6p39_pool39Part0065
    gPool6p39_pool39Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0070 : BasePool := (.leaf ⟨((-4345, 4060, -5740),
    (-196, -6815, -4672), (-7028, -2320, 3679)), 3, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0071 : BasePool := (.leaf ⟨((-193, -7160, 4124), (7400,
    -1985, -3100), (3676, 3620, 6457)), 3, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0072 : BasePool := (.node gPool6p39_pool39Part0070
    gPool6p39_pool39Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0073 : BasePool := (.leaf ⟨((-6943, -1760, 4124),
    (3440, 2785, 6980), (-2876, 7580, -1607)), 3, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0074 : BasePool := (.leaf ⟨((3647, 2440, 7004), (-5080,
    -4865, 4340), (5404, -6220, -647)), 3, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0075 : BasePool := (.node gPool6p39_pool39Part0073
    gPool6p39_pool39Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0076 : BasePool := (.node gPool6p39_pool39Part0072
    gPool6p39_pool39Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0077 : BasePool := (.node gPool6p39_pool39Part0069
    gPool6p39_pool39Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0078 : BasePool := (.leaf ⟨((3655,
    -4540, 5860), (-7004, -4255, 1072), (2428, -5440, -5729)), 3, 3, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0079 : BasePool := (.leaf ⟨((-2015,
    8000, -500), (4400, 673, -6964), (-6700, -1964, -4423)), 3, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0080 : BasePool := (.node gPool6p39_pool39Part0078
    gPool6p39_pool39Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0081 : BasePool := (.leaf ⟨((-2825, -6328, 4504), (-1400,
    5129, 6328), (-7640, 1400, -2825)), 3, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0082 : BasePool := (.leaf ⟨((-3385, -4508, 6044), (7420,
    -3169, 1792), (1340, 6160, 5345)), 3, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0083 : BasePool := (.node gPool6p39_pool39Part0081
    gPool6p39_pool39Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0084 : BasePool := (.node gPool6p39_pool39Part0080
    gPool6p39_pool39Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0085 : BasePool := (.leaf ⟨((-1805, 5510, 5890), (7790,
    2755, -190), (-2090, 5510, -5795)), 3, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0086 : BasePool := (.leaf ⟨((-6815, -1856, -4292), (4640,
    -3625, -5800), (-580, -7192, 4031)), 1, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0087 : BasePool := (.node gPool6p39_pool39Part0085
    gPool6p39_pool39Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0088 : BasePool := (.leaf ⟨((4995, -4890, -4410), (6510,
    2835, 4230), (-990, -6030, 5565)), 0, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0089 : BasePool := (.leaf ⟨((-5085, -3210, -5670), (6510,
    -2205, -4590), (270, -7290, 3885)), 0, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0090 : BasePool := (.node gPool6p39_pool39Part0088
    gPool6p39_pool39Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0091 : BasePool := (.node gPool6p39_pool39Part0087
    gPool6p39_pool39Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0092 : BasePool := (.node gPool6p39_pool39Part0084
    gPool6p39_pool39Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0093 : BasePool := (.node gPool6p39_pool39Part0077
    gPool6p39_pool39Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0094 : BasePool := (.leaf ⟨((-7885, -1330, 2090), (-2318,
    1501, -7790), (874, -8018,
    -1805)), 1, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0095 : BasePool := (.leaf ⟨((2205, 4590, -6510), (-7290,
    3885, 270), (3210, 5670, 5085)),
    0, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0096 : BasePool := (.node gPool6p39_pool39Part0094
    gPool6p39_pool39Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0097 : BasePool := (.leaf ⟨((-3625, -5800, 4640), (-7400,
    3265, -1700), (-640, -4900,
    -6625)), 1, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0098 : BasePool := (.leaf ⟨((-385, 3080, -7660), (1960,
    -7415, -3080), (-8020, -1960,
    -385)), 1, 0, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0099 : BasePool := (.node gPool6p39_pool39Part0097
    gPool6p39_pool39Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0100 : BasePool := (.node gPool6p39_pool39Part0096
    gPool6p39_pool39Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0101 : BasePool := (.leaf ⟨((-1485, -4050, -7050),
    (-4950,
    -5235, 4050),
    (-6450, 4950, -1485)), 0, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0102 : BasePool := (.leaf ⟨((-7585, 2960, -1420), (-3280,
    -6985, 2960),
    (-140, 3280, 7585)), 1, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0103 : BasePool := (.node gPool6p39_pool39Part0101
    gPool6p39_pool39Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0104 : BasePool := (.leaf ⟨((-4865, 5260, 4120), (3020,
    -2815, 7160),
    (5960, 5720, -265)), 1, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0105 : BasePool := (.leaf ⟨((1375, -4640, -6700), (7360,
    3625, -1000), (3500,
    -5800, 4735)), 2, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0106 : BasePool := (.node gPool6p39_pool39Part0104
    gPool6p39_pool39Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0107 : BasePool := (.node gPool6p39_pool39Part0103
    gPool6p39_pool39Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0108 : BasePool := (.node gPool6p39_pool39Part0100
    gPool6p39_pool39Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0109 : BasePool := (.leaf ⟨((6045, -1890, 5310), (162,
    -7725,
    -2934), (5634, 2250, -5613)), 0, 2, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0110 : BasePool := (.leaf ⟨((-915, -8190, -630), (-8190,
    861, 702),
    (-630, 702, -8211)), 0, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0111 : BasePool := (.node gPool6p39_pool39Part0109
    gPool6p39_pool39Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0112 : BasePool := (.leaf ⟨((-2835, 7158, 3006), (7290,
    3555, -1590),
    (-2670, 2106, -7533)), 0, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0113 : BasePool := (.leaf ⟨((-6435, 1890, 4830), (-4830,
    621, -6678),
    (-1890, -8022, 621)), 0, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0114 : BasePool := (.node gPool6p39_pool39Part0112
    gPool6p39_pool39Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0115 : BasePool := (.node gPool6p39_pool39Part0111
    gPool6p39_pool39Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0116 : BasePool := (.leaf ⟨((3905, 1340, 7160), (-7228,
    1721, 3620), (-904, -7972, 1985)), 1, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0117 : BasePool := (.leaf ⟨((-2785, -580, 7760), (2332,
    7801,
    1420), (-7424, 2668, -2465)), 1, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0118 : BasePool := (.node gPool6p39_pool39Part0116
    gPool6p39_pool39Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0119 : BasePool := (.leaf ⟨((-1375, 3500, -7360), (-7732,
    1799, 2300), (2576, 7268, 2975)), 1, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0120 : BasePool := (.leaf ⟨((-6647, 4504, 1960), (4904,
    5897,
    3080), (280, 3640, -7415)), 1, 1, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0121 : BasePool := (.node gPool6p39_pool39Part0119
    gPool6p39_pool39Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0122 : BasePool := (.node gPool6p39_pool39Part0118
    gPool6p39_pool39Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0123 : BasePool := (.node gPool6p39_pool39Part0115
    gPool6p39_pool39Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0124 : BasePool := (.node gPool6p39_pool39Part0108
    gPool6p39_pool39Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0125 : BasePool := (.node gPool6p39_pool39Part0093
    gPool6p39_pool39Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0126 : BasePool := (.node gPool6p39_pool39Part0062
    gPool6p39_pool39Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0127 : BasePool := (.leaf ⟨((4865, -1780, 6440), (6668,
    1799, -4540), (-424, 7868, 2495)), 1, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0128 : BasePool := (.leaf ⟨((4409, -388, 6980), (5860,
    4705,
    -3440), (-3812, 6784, 2785)), 1, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0129 : BasePool := (.node gPool6p39_pool39Part0127
    gPool6p39_pool39Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0130 : BasePool := (.leaf ⟨((6559, -2912, -4100), (-3280,
    -7585, 140), (-3812, 1516, -7175)), 1, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0131 : BasePool := (.leaf ⟨((-1849, -6268, 5060), (-5660,
    4705, 3760), (-5732, -2624, -5345)), 1, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0132 : BasePool := (.node gPool6p39_pool39Part0130
    gPool6p39_pool39Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0133 : BasePool := (.node gPool6p39_pool39Part0129
    gPool6p39_pool39Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0134 : BasePool := (.leaf ⟨((-71, 2428, 7900), (-2180,
    7615,
    -2360), (-7972, -2104, 575)), 1, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0135 : BasePool := (.leaf ⟨((4025, -3316, -6412), (-3860,
    5215, -5120), (6100, 5488, 991)), 1, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0136 : BasePool := (.node gPool6p39_pool39Part0134
    gPool6p39_pool39Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0137 : BasePool := (.leaf ⟨((-2495, 4540, 6440), (-1796,
    -6905, 4172), (7672, -140, 3071)), 2, 2, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0138 : BasePool := (.leaf ⟨((7225, -1012, -3884), (1100,
    8191, -88), (3860, -440, 7295)), 3, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0139 : BasePool := (.node gPool6p39_pool39Part0137
    gPool6p39_pool39Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0140 : BasePool := (.node gPool6p39_pool39Part0136
    gPool6p39_pool39Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0141 : BasePool := (.node gPool6p39_pool39Part0133
    gPool6p39_pool39Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0142 : BasePool := (.leaf ⟨((-1537, 116, 8120), (5684,
    -5887, 1160), (5800, 5800, 1015)), 1, 4, 1,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0143 : BasePool := (.leaf ⟨((-5235, -6210, -1530),
    (-6390,
    4995, 1590), (-270, 2190, -7965)), 0, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0144 : BasePool := (.node gPool6p39_pool39Part0142
    gPool6p39_pool39Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0145 : BasePool := (.leaf ⟨((-7965, -2190, 270), (-1590,
    4995, -6390), (1530, -6210, -5235)), 0, 0, 6,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0146 : BasePool := (.leaf ⟨((-385, -7060, 4280), (-6380,
    -2465, -4640), (5240, -3520, -5335)), 1, 0, 6,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0147 : BasePool := (.node gPool6p39_pool39Part0145
    gPool6p39_pool39Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0148 : BasePool := (.node gPool6p39_pool39Part0144
    gPool6p39_pool39Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0149 : BasePool := (.leaf ⟨((-2115, -5310, -5970),
    (-6990,
    4221, -1278), (3870, 4722,
    -5571)), 0, 6, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0150 : BasePool := (.leaf ⟨((7223, -3520, -1936), (3520,
    7465, -440), (1936, -440,
    8023)), 1, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0151 : BasePool := (.node gPool6p39_pool39Part0149
    gPool6p39_pool39Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0152 : BasePool := (.leaf ⟨((1495, 6040, 5440), (7832,
    -2551, 680), (2176, 5032,
    -6185)), 1, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0153 : BasePool := (.leaf ⟨((-3839, -5048, -5300),
    (-5480,
    -1985, 5860), (-4852, 6236,
    -2425)), 1, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0154 : BasePool := (.node gPool6p39_pool39Part0152
    gPool6p39_pool39Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0155 : BasePool := (.node gPool6p39_pool39Part0151
    gPool6p39_pool39Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0156 : BasePool := (.node gPool6p39_pool39Part0148
    gPool6p39_pool39Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0157 : BasePool := (.node gPool6p39_pool39Part0141
    gPool6p39_pool39Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0158 : BasePool := (.leaf ⟨((7945, 1160, 1960), (248,
    -7511, 3440), (2264, -3248, -7255)), 3, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0159 : BasePool := (.leaf ⟨((-6973, -3686, -2470),
    (-3914,
    7277, 190), (2090, 1330, -7885)), 3, 4, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0160 : BasePool := (.node gPool6p39_pool39Part0158
    gPool6p39_pool39Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0161 : BasePool := (.leaf ⟨((7255, 1240, 3760), (-1960,
    -5695, 5660), (3440, -5860, -4705)), 1, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0162 : BasePool := (.leaf ⟨((6335, 3140, 4280), (2180,
    -7615,
    2360), (4840, -680, -6665)), 1, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0163 : BasePool := (.node gPool6p39_pool39Part0161
    gPool6p39_pool39Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0164 : BasePool := (.node gPool6p39_pool39Part0160
    gPool6p39_pool39Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0165 : BasePool := (.leaf ⟨((7735, 2800, 800), (2800,
    -7775, 140), (800, 140, -8225)), 2, 0, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0166 : BasePool := (.leaf ⟨((959, 3512, -7420), (6520,
    -4865,
    -1460), (-4988, -5684, -3335)), 1, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0167 : BasePool := (.node gPool6p39_pool39Part0165
    gPool6p39_pool39Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0168 : BasePool := (.leaf ⟨((-5279, -6128, -1700), (5120,
    -2785, -5860), (3772, -4796, 5575)), 1, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0169 : BasePool := (.leaf ⟨((6905, 860, 4460), (1532,
    7199,
    -3760), (-4276, 3968, 5855)), 1, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0170 : BasePool := (.node gPool6p39_pool39Part0168
    gPool6p39_pool39Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0171 : BasePool := (.node gPool6p39_pool39Part0167
    gPool6p39_pool39Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0172 : BasePool := (.node gPool6p39_pool39Part0164
    gPool6p39_pool39Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0173 : BasePool := (.leaf ⟨((-5545, 1616,
    5912), (-1040, -8105, 1240), (6040, 88, 5641)), 1, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0174 : BasePool := (.leaf ⟨((1865, 3440, 7280),
    (-7280, 3913, 16), (-3440, -6416, 3913)), 1, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0175 : BasePool := (.node gPool6p39_pool39Part0173
    gPool6p39_pool39Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0176 : BasePool := (.leaf ⟨((-2551, 3640, 6968),
    (-6968, 2345, -3776), (-3640, -7040, 2345)), 3, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0177 : BasePool := (.leaf ⟨((127, -7636, 3160), (8236,
    377, 580), (-680, 3140, 7615)), 3, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0178 : BasePool := (.node gPool6p39_pool39Part0176
    gPool6p39_pool39Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0179 : BasePool := (.node gPool6p39_pool39Part0175
    gPool6p39_pool39Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0180 : BasePool := (.leaf ⟨((7277, 3914, 190),
    (3686, -6973, 2470), (1330, -2090, -7885)), 2, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0181 : BasePool := (.leaf ⟨((2785, -1760, -7580), (3520,
    7465, -440), (6940, -3080, 3265)), 1, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0182 : BasePool := (.node gPool6p39_pool39Part0180
    gPool6p39_pool39Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0183 : BasePool := (.leaf ⟨((5795, -4826, -3382),
    (-5510, -2755, -5510), (2090, 6118, -5149)), 3, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0184 : BasePool := (.leaf ⟨((-2815, 5720, -5260),
    (-7160, 265, 4120), (3020, 5960, 4865)), 1, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0185 : BasePool := (.node gPool6p39_pool39Part0183
    gPool6p39_pool39Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0186 : BasePool := (.node gPool6p39_pool39Part0182
    gPool6p39_pool39Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0187 : BasePool := (.node gPool6p39_pool39Part0179
    gPool6p39_pool39Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0188 : BasePool := (.node gPool6p39_pool39Part0172
    gPool6p39_pool39Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0189 : BasePool := (.node gPool6p39_pool39Part0157
    gPool6p39_pool39Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0190 : BasePool := (.leaf ⟨((3455, -4840, -5740), (6040,
    5545, -1040), (4460, -3760, 5855)), 1, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0191 : BasePool := (.leaf ⟨((3885, -5670, 4590), (-5994,
    483, 5670), (-4158, -5994, -3885)), 0, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0192 : BasePool := (.node gPool6p39_pool39Part0190
    gPool6p39_pool39Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0193 : BasePool := (.leaf ⟨((5373, -4014, -4830), (-2190,
    -7155, 3510), (-5886, -1002, -5715)), 0, 4, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0194 : BasePool := (.leaf ⟨((5085, -5370, -3690), (-5670,
    -1341, -5862), (3210, 6138, -4509)), 0, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0195 : BasePool := (.node gPool6p39_pool39Part0193
    gPool6p39_pool39Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0196 : BasePool := (.node gPool6p39_pool39Part0192
    gPool6p39_pool39Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0197 : BasePool := (.leaf ⟨((5831, 3740, 4508), (-1508,
    7105, -3944), (-5660, 1960, 5695)), 1, 2,
    15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0198 : BasePool := (.leaf ⟨((-8095, -160, -1660), (1616,
    -2785, -7612), (-412, -7780, 2759)), 1, 2, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0199 : BasePool := (.node gPool6p39_pool39Part0197
    gPool6p39_pool39Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0200 : BasePool := (.leaf ⟨((2815, -3020, -7160), (-7732,
    -1849, -2260), (-776, 7468, -3455)), 1, 4,
    3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0201 : BasePool := (.leaf ⟨((-2465, 2320, 7540), (5632,
    6049, -20), (-5524, 5132, -3385)), 1, 4, 18,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0202 : BasePool := (.node gPool6p39_pool39Part0200
    gPool6p39_pool39Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0203 : BasePool := (.node gPool6p39_pool39Part0199
    gPool6p39_pool39Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0204 : BasePool := (.node gPool6p39_pool39Part0196
    gPool6p39_pool39Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0205 : BasePool := (.leaf ⟨((185, -3748, 7364), (-220,
    7361,
    3752), (-8260, -280,
    65)), 1, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0206 : BasePool := (.leaf ⟨((-2135, -1880, -7760), (6440,
    4343, -2824), (4720, -6776, 343)),
    1, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0207 : BasePool := (.node gPool6p39_pool39Part0205
    gPool6p39_pool39Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0208 : BasePool := (.leaf ⟨((-2695, -3244, -7108), (7660,
    385, -3080), (1540, -7592,
    2881)), 1, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0209 : BasePool := (.leaf ⟨((7255, -3440, -1960), (-3248,
    -7511, 1160), (-2264, -248,
    -7945)), 2, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0210 : BasePool := (.node gPool6p39_pool39Part0208
    gPool6p39_pool39Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0211 : BasePool := (.node gPool6p39_pool39Part0207
    gPool6p39_pool39Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0212 : BasePool := (.leaf ⟨((3655, 2260, -7060), (-7412,
    991, -3520),
    (-116, 7888, 2465)), 2, 4, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0213 : BasePool := (.leaf ⟨((-6601, 368, 4960), (4720,
    -2135, 6440), (1568,
    7976, 1495)), 2, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0214 : BasePool := (.node gPool6p39_pool39Part0212
    gPool6p39_pool39Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0215 : BasePool := (.leaf ⟨((7735, 2800, 800), (-2320,
    4553,
    6496), (1760,
    -6304, 5047)), 2, 6, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0216 : BasePool := (.leaf ⟨((3385, 6740, -3380), (7244,
    -3935, -592), (-2092, -2720,
    -7519)), 3, 3, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0217 : BasePool := (.node gPool6p39_pool39Part0215
    gPool6p39_pool39Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0218 : BasePool := (.node gPool6p39_pool39Part0214
    gPool6p39_pool39Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0219 : BasePool := (.node gPool6p39_pool39Part0211
    gPool6p39_pool39Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0220 : BasePool := (.node gPool6p39_pool39Part0204
    gPool6p39_pool39Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0221 : BasePool := (.leaf ⟨((-5795, -190, 5890), (5510,
    2755, 5510), (-2090, 7790, -1805)), 3, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0222 : BasePool := (.leaf ⟨((-589, -2698, 7790), (8170,
    -1235,
    190), (1102, 7714, 2755)), 1, 4, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0223 : BasePool := (.node gPool6p39_pool39Part0221
    gPool6p39_pool39Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0224 : BasePool := (.leaf ⟨((-7735, -2720, 1040), (-1760,
    2015,
    -7820), (2320, -7540, -2465)), 3, 0, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0225 : BasePool := (.leaf ⟨((-6815, -2780, 3760), (4060,
    -6815,
    2320), (2320, 3760, 6985)), 1, 0, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0226 : BasePool := (.node gPool6p39_pool39Part0224
    gPool6p39_pool39Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0227 : BasePool := (.node gPool6p39_pool39Part0223
    gPool6p39_pool39Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0228 : BasePool := (.leaf ⟨((-1985, -3620, 7160),
    (4060, -6815, -2320), (6920, 2960, 3415)), 2, 0, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0229 : BasePool := (.leaf ⟨((-1345, -8060, -1240),
    (-8060, 1505, -1040), (1240, 1040, -8105)), 3, 0, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0230 : BasePool := (.node gPool6p39_pool39Part0228
    gPool6p39_pool39Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0231 : BasePool := (.leaf ⟨((-3385, -6740,
    3380), (-6020, 185, -5660), (4540, -4780, -4985)), 3, 0, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0232 : BasePool := (.leaf ⟨((-5373, -4014,
    4830), (2190, -7155, -3510), (5886, -1002, 5715)), 0, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0233 : BasePool := (.node gPool6p39_pool39Part0231
    gPool6p39_pool39Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0234 : BasePool := (.node gPool6p39_pool39Part0230
    gPool6p39_pool39Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0235 : BasePool := (.node gPool6p39_pool39Part0227
    gPool6p39_pool39Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0236 : BasePool := (.leaf ⟨((6525, -4950, -1110), (1914,
    4077, -6930), (4698, 5214, 4365)), 0, 1, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0237 : BasePool := (.leaf ⟨((4509, 3210, -6138), (3690,
    5085, 5370), (5862, -5670, 1341)), 0, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0238 : BasePool := (.node gPool6p39_pool39Part0236
    gPool6p39_pool39Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0239 : BasePool := (.leaf ⟨((-3555, -2610, 6990), (-3102,
    -6525, -4014), (6786, -4350, 1827)), 0, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0240 : BasePool := (.leaf ⟨((-1245, -522, 8154), (3690,
    -7395, 90), (7290, 3654, 1347)), 0, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0241 : BasePool := (.node gPool6p39_pool39Part0239
    gPool6p39_pool39Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0242 : BasePool := (.node gPool6p39_pool39Part0238
    gPool6p39_pool39Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0243 : BasePool := (.leaf ⟨((3905, 5240, 5060), (7160,
    -1705, -3760), (-1340, 6160, -5345)), 1, 0, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0244 : BasePool := (.leaf ⟨((-4563, 2190, -6534), (-6066,
    -4995, 2562), (-3270, 6210, 4365)), 0, 2, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0245 : BasePool := (.node gPool6p39_pool39Part0243
    gPool6p39_pool39Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0246 : BasePool := (.leaf ⟨((-5373, -5886, 2190), (-4830,
    5715, 3510), (-4014, 1002, -7155)), 0, 4, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0247 : BasePool := (.leaf ⟨((6867, 294, -4590), (4230,
    2835,
    6510), (1806, -7758, 2205)), 0, 4, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0248 : BasePool := (.node gPool6p39_pool39Part0246
    gPool6p39_pool39Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0249 : BasePool := (.node gPool6p39_pool39Part0245
    gPool6p39_pool39Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0250 : BasePool := (.node gPool6p39_pool39Part0242
    gPool6p39_pool39Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0251 : BasePool := (.node gPool6p39_pool39Part0235
    gPool6p39_pool39Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0252 : BasePool := (.node gPool6p39_pool39Part0220
    gPool6p39_pool39Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0253 : BasePool := (.node gPool6p39_pool39Part0189
    gPool6p39_pool39Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0254 : BasePool := (.node gPool6p39_pool39Part0126
    gPool6p39_pool39Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0255 : BasePool := (.leaf ⟨((3459, 738, -7470),
    (-7038, -2541, -3510), (-2610, 7830, -435)), 0, 4, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0256 : BasePool := (.leaf ⟨((7347, -846, -3690),
    (-990, -8205, -90), (-3654, 522, -7395)), 0, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0257 : BasePool := (.node gPool6p39_pool39Part0255
    gPool6p39_pool39Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0258 : BasePool := (.leaf ⟨((5715, -3510, -4830),
    (-5370, -99, -6282), (2610, 7482, -2349)), 0, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0259 : BasePool := (.leaf ⟨((3885, -5994, -4158),
    (-5670, 483, -5994), (4590, 5670, -3885)), 0, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0260 : BasePool := (.node gPool6p39_pool39Part0258
    gPool6p39_pool39Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0261 : BasePool := (.node gPool6p39_pool39Part0257
    gPool6p39_pool39Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0262 : BasePool := (.leaf ⟨((-575, 5800,
    5860), (-5608, 4031, -4540), (-6044, -4292, 3655)), 1, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0263 : BasePool := (.leaf ⟨((8225, 800, 140),
    (-368, 2401, 7900), (724, -7868, 2425)), 1, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0264 : BasePool := (.node gPool6p39_pool39Part0262
    gPool6p39_pool39Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0265 : BasePool := (.leaf ⟨((-1033, 56, -8200),
    (1144, -8183, -200), (-8120, -1160, 1015)), 1, 1, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0266 : BasePool := (.leaf ⟨((-2015, -7820, -1760),
    (2348, -2311, 7580), (-7664, 1348, 2785)), 1, 1, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0267 : BasePool := (.node gPool6p39_pool39Part0265
    gPool6p39_pool39Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0268 : BasePool := (.node gPool6p39_pool39Part0264
    gPool6p39_pool39Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0269 : BasePool := (.node gPool6p39_pool39Part0261
    gPool6p39_pool39Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0270 : BasePool := (.leaf ⟨((-3335, -6380, 4060), (308,
    4319, 7040), (-7556, 2992, -1505)), 1, 1, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0271 : BasePool := (.leaf ⟨((-2825, -7640, -1400), (7336,
    -2135, -3152), (2552, -2320, 7511)), 1, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0272 : BasePool := (.node gPool6p39_pool39Part0270
    gPool6p39_pool39Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0273 : BasePool := (.leaf ⟨((-2681, -7340, 2692), (6092,
    -3745, -4144), (4900, 640, 6625)), 1, 2, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0274 : BasePool := (.leaf ⟨((5033, -3160, 5744), (1960,
    -6185, -5120), (6256, 4480, -3017)), 1, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0275 : BasePool := (.node gPool6p39_pool39Part0273
    gPool6p39_pool39Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0276 : BasePool := (.node gPool6p39_pool39Part0272
    gPool6p39_pool39Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0277 : BasePool := (.leaf ⟨((3265, 6940, -3080), (-4196,
    -1145, -7028), (-6328, 4340, 3071)), 1, 2, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0278 : BasePool := (.leaf ⟨((2873, -5764, 5180), (2236,
    -4673, -6440), (7420, 3640, -65)), 1, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0279 : BasePool := (.node gPool6p39_pool39Part0277
    gPool6p39_pool39Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0280 : BasePool := (.leaf ⟨((3265, 6628, -3704), (-7580,
    3079, -1172), (440, 3860, 7295)), 1, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0281 : BasePool := (.leaf ⟨((3385, 3364, 6748), (-4540,
    6815, -1120), (-6020, -3248, 4639)), 1, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0282 : BasePool := (.node gPool6p39_pool39Part0280
    gPool6p39_pool39Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0283 : BasePool := (.node gPool6p39_pool39Part0279
    gPool6p39_pool39Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0284 : BasePool := (.node gPool6p39_pool39Part0276
    gPool6p39_pool39Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0285 : BasePool := (.node gPool6p39_pool39Part0269
    gPool6p39_pool39Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0286 : BasePool := (.leaf ⟨((1015, 5800, 5800), (-5080,
    5033, -4144), (-6440, -3056,
    4183)), 1, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0287 : BasePool := (.leaf ⟨((-3265, 7400, 1700), (-440,
    1663, -8084), (-7580, -3284,
    -263)), 1, 6, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0288 : BasePool := (.node gPool6p39_pool39Part0286
    gPool6p39_pool39Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0289 : BasePool := (.leaf ⟨((1985, -5860, 5480), (3100,
    5767, 5044), (-7400, 844,
    3583)), 1, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0290 : BasePool := (.leaf ⟨((-1985, 7900, -1400), (-7780,
    -1543, 2324), (1960, 1876,
    7807)), 1, 6, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0291 : BasePool := (.node gPool6p39_pool39Part0289
    gPool6p39_pool39Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0292 : BasePool := (.node gPool6p39_pool39Part0288
    gPool6p39_pool39Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0293 : BasePool := (.leaf ⟨((-3385, 6020, 4540), (-6748,
    -4639, 1120),
    (3364, -3248, 6815)), 2, 1, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0294 : BasePool := (.leaf ⟨((3935, -5440, -4820), (-7024,
    -4255, -932),
    (-1868, 4540, -6649)), 2, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0295 : BasePool := (.node gPool6p39_pool39Part0293
    gPool6p39_pool39Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0296 : BasePool := (.leaf ⟨((2335, 7840, -1180), (-976,
    1505,
    8068), (7868, -2140, 1351)), 2, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0297 : BasePool := (.leaf ⟨((3415, 7120, -2440), (-2960,
    -1193,
    -7624), (-6920, 4024, 2057)), 2, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0298 : BasePool := (.node gPool6p39_pool39Part0296
    gPool6p39_pool39Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0299 : BasePool := (.node gPool6p39_pool39Part0295
    gPool6p39_pool39Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0300 : BasePool := (.node gPool6p39_pool39Part0292
    gPool6p39_pool39Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0301 : BasePool := (.leaf ⟨((2015, -7540,
    -2720), (-6100, 377, -5564), (5200, 3364, -5473)), 2, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0302 : BasePool := (.leaf ⟨((5855, -5824, -332),
    (1040, 1505, -8060), (5740, 5668, 1799)), 2, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0303 : BasePool := (.node gPool6p39_pool39Part0301
    gPool6p39_pool39Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0304 : BasePool := (.leaf ⟨((4735, -6548, 1736),
    (3220, 4039, 6452), (-5960, -3020, 4865)), 2, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0305 : BasePool := (.leaf ⟨((-4831, -5708, -3520),
    (-4460, -505, 6940), (-5008, 5956, -2785)), 3, 1, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0306 : BasePool := (.node gPool6p39_pool39Part0304
    gPool6p39_pool39Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0307 : BasePool := (.node gPool6p39_pool39Part0303
    gPool6p39_pool39Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0308 : BasePool := (.leaf ⟨((-7105,
    -1160, -4060), (-3896, 4865, 5428), (1628, 6580, -4729)), 3, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0309 : BasePool := (.leaf ⟨((3415, -7120,
    2440), (7472, 3529, -160), (-904, 2272, 7895)), 3, 4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0310 : BasePool := (.node gPool6p39_pool39Part0308
    gPool6p39_pool39Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0311 : BasePool := (.leaf ⟨((-7775, -2800,
    -140), (-1792, 5281, -6100), (2156, -5708, -5575)), 3, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0312 : BasePool := (.leaf ⟨((2695, -3364,
    -7052), (3740, 7105, -1960), (6860, -2552, 3839)), 3, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0313 : BasePool := (.node gPool6p39_pool39Part0311
    gPool6p39_pool39Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0314 : BasePool := (.node gPool6p39_pool39Part0310
    gPool6p39_pool39Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0315 : BasePool := (.node gPool6p39_pool39Part0307
    gPool6p39_pool39Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0316 : BasePool := (.node gPool6p39_pool39Part0300
    gPool6p39_pool39Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0317 : BasePool := (.node gPool6p39_pool39Part0285
    gPool6p39_pool39Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0318 : BasePool := (.leaf ⟨((-4985, 3380, -5660), (1100,
    7423, 3464), (6500, 1336, -4927)), 3, 5,
    10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0319 : BasePool := (.leaf ⟨((1375, -7732, -2576), (3500,
    -1799, 7268), (-7360, -2300, 2975)), 3, 5, 19,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0320 : BasePool := (.node gPool6p39_pool39Part0318
    gPool6p39_pool39Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0321 : BasePool := (.leaf ⟨((5191, -4060, -4988), (-812,
    5945, -5684), (6380, 4060, 3335)), 3, 3,
    15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0322 : BasePool := (.leaf ⟨((2015, 3284, 7312), (-7540,
    3335, 580), (-2720, -6812, 3809)), 2, 5, 12,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0323 : BasePool := (.node gPool6p39_pool39Part0321
    gPool6p39_pool39Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0324 : BasePool := (.node gPool6p39_pool39Part0320
    gPool6p39_pool39Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0325 : BasePool := (.leaf ⟨((2015, -500, 8000), (6700,
    -4423, -1964), (4400, 6964, -673)), 3,
    5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0326 : BasePool := (.leaf ⟨((-1975, 8000, 640), (8000,
    2015,
    -500), (-640, 500, -8225)), 2, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0327 : BasePool := (.node gPool6p39_pool39Part0325
    gPool6p39_pool39Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0328 : BasePool := (.leaf ⟨((-4865, -1460, -6520),
    (-6220,
    3935, 3760), (2440, 7120, -3415)), 2, 0, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0329 : BasePool := (.leaf ⟨((-4365, 3690, 5970), (6342,
    5085, 1494), (-3006, 5370, -5517)), 0, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0330 : BasePool := (.node gPool6p39_pool39Part0328
    gPool6p39_pool39Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0331 : BasePool := (.node gPool6p39_pool39Part0327
    gPool6p39_pool39Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0332 : BasePool := (.node gPool6p39_pool39Part0324
    gPool6p39_pool39Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0333 : BasePool := (.leaf ⟨((7965, -1590, -1530), (-1530,
    -8109, 462), (-1590, -162,
    -8109)), 0, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0334 : BasePool := (.leaf ⟨((2465, 7760, 1420), (-4640,
    223,
    6836), (6380, -2836, 4423)),
    2, 6, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0335 : BasePool := (.node gPool6p39_pool39Part0333
    gPool6p39_pool39Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0336 : BasePool := (.leaf ⟨((-1145, 8156, -692), (860,
    -575,
    -8200), (-8140, -1208, -769)),
    3, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0337 : BasePool := (.leaf ⟨((5113, 5684, -3140), (3916,
    -5887, -4280), (-5180, 1160, -6335)), 3, 1,
    15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0338 : BasePool := (.node gPool6p39_pool39Part0336
    gPool6p39_pool39Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0339 : BasePool := (.node gPool6p39_pool39Part0335
    gPool6p39_pool39Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0340 : BasePool := (.leaf ⟨((1375, 3788, 7216), (6700,
    3641,
    -3188), (-4640, 6380,
    -2465)), 3, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0341 : BasePool := (.leaf ⟨((-2695, -3740, 6860), (-7660,
    2695, -1540), (-1540, -6860,
    -4345)), 3, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0342 : BasePool := (.node gPool6p39_pool39Part0340
    gPool6p39_pool39Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0343 : BasePool := (.leaf ⟨((6335, -5080, 1540), (1160,
    -1015, -8120), (5180, 6440,
    -65)), 2, 0, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0344 : BasePool := (.leaf ⟨((-2205, -7962, -234), (-7290,
    2115, -3270), (3210, -666,
    -7587)), 0, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0345 : BasePool := (.node gPool6p39_pool39Part0343
    gPool6p39_pool39Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0346 : BasePool := (.node gPool6p39_pool39Part0342
    gPool6p39_pool39Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0347 : BasePool := (.node gPool6p39_pool39Part0339
    gPool6p39_pool39Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0348 : BasePool := (.node gPool6p39_pool39Part0332
    gPool6p39_pool39Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0349 : BasePool := (.leaf ⟨((915, -5418, 6174), (4410,
    5565, 4230), (-6930, 2826, 3507)), 0, 6, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0350 : BasePool := (.leaf ⟨((-7615, 680, 3140), (-328,
    7871,
    -2500), (-3196, -2428, -7225)), 1, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0351 : BasePool := (.node gPool6p39_pool39Part0349
    gPool6p39_pool39Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0352 : BasePool := (.leaf ⟨((4865, -2956, -5992), (5260,
    6265, 1180), (4120, -4508, 5569)), 1, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0353 : BasePool := (.leaf ⟨((-7481, -308, 3500), (-3500,
    1375,
    -7360), (-308, -8144, -1375)), 2, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0354 : BasePool := (.node gPool6p39_pool39Part0352
    gPool6p39_pool39Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0355 : BasePool := (.node gPool6p39_pool39Part0351
    gPool6p39_pool39Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0356 : BasePool := (.leaf ⟨((8159, -140, -1312),
    (812, -5945, 5684), (-1040, -5740, -5855)), 3, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0357 : BasePool := (.leaf ⟨((4735, 4760, -4820), (-680,
    6185, 5440), (6740, -2720, 3935)), 3, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0358 : BasePool := (.node gPool6p39_pool39Part0356
    gPool6p39_pool39Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0359 : BasePool := (.leaf ⟨((3335, -4060, -6380),
    (-4780, -6535, 1660), (-5860, 3020, -4985)), 2, 0, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0360 : BasePool := (.leaf ⟨((185, 8140, -1420),
    (-220, -1415, -8140), (-8260, 220, 185)), 3, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0361 : BasePool := (.node gPool6p39_pool39Part0359
    gPool6p39_pool39Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0362 : BasePool := (.node gPool6p39_pool39Part0358
    gPool6p39_pool39Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0363 : BasePool := (.node gPool6p39_pool39Part0355
    gPool6p39_pool39Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0364 : BasePool := (.leaf ⟨((-2717, -7790, 494), (-4750,
    1235, -6650), (6194, -2470, -4883)), 2, 2, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0365 : BasePool := (.leaf ⟨((1735, 7900, 1700), (-5300,
    2425, -5860), (-6100, 140, 5575)), 2, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0366 : BasePool := (.node gPool6p39_pool39Part0364
    gPool6p39_pool39Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0367 : BasePool := (.leaf ⟨((-4535, -6880, 640), (-4640,
    2465, -6380), (5120, -3860, -5215)), 3, 0, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0368 : BasePool := (.leaf ⟨((7105, -1960, -3740), (-1160,
    -7945, 1960), (-4060, -1160, -7105)), 3, 0, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0369 : BasePool := (.node gPool6p39_pool39Part0367
    gPool6p39_pool39Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0370 : BasePool := (.node gPool6p39_pool39Part0366
    gPool6p39_pool39Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0371 : BasePool := (.leaf ⟨((5715, -4830, 3510), (5886,
    5373, -2190), (-1002, 4014, 7155)), 0, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0372 : BasePool := (.leaf ⟨((3233, 4544, -6100), (-5456,
    -3233, -5300), (-5300, 6100, 1735)), 1, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0373 : BasePool := (.node gPool6p39_pool39Part0371
    gPool6p39_pool39Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0374 : BasePool := (.leaf ⟨((-7511, -3248, -1160), (80,
    2615, -7840), (3448, -7136, -2345)), 1, 1, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0375 : BasePool := (.leaf ⟨((-8225, -500, 640), (-212,
    7609,
    3220), (-784, 3188, -7585)), 1, 1, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0376 : BasePool := (.node gPool6p39_pool39Part0374
    gPool6p39_pool39Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0377 : BasePool := (.node gPool6p39_pool39Part0373
    gPool6p39_pool39Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0378 : BasePool := (.node gPool6p39_pool39Part0370
    gPool6p39_pool39Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0379 : BasePool := (.node gPool6p39_pool39Part0363
    gPool6p39_pool39Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0380 : BasePool := (.node gPool6p39_pool39Part0348
    gPool6p39_pool39Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0381 : BasePool := (.node gPool6p39_pool39Part0317
    gPool6p39_pool39Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0382 : BasePool := (.leaf ⟨((-6905, -140, 4540), (-4172,
    -3071, -6440), (1796, -7672, 2495)), 1, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0383 : BasePool := (.leaf ⟨((2785, 7120, -3140), (7648,
    -1889,
    2500), (1436, -3748, -7225)), 1, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0384 : BasePool := (.node gPool6p39_pool39Part0382
    gPool6p39_pool39Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0385 : BasePool := (.leaf ⟨((-4703, -5996, -3200), (6796,
    -4103, -2300), (80, -3940, 7265)), 1, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0386 : BasePool := (.leaf ⟨((1985, 7400, -3100), (-7160,
    193,
    -4124), (-3620, 3676, 6457)), 1, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0387 : BasePool := (.node gPool6p39_pool39Part0385
    gPool6p39_pool39Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0388 : BasePool := (.node gPool6p39_pool39Part0384
    gPool6p39_pool39Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0389 : BasePool := (.leaf ⟨((2615, 5552, -5536),
    (-6320, -1961, -4952), (-4640, 5800, 3625)), 1, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0390 : BasePool := (.leaf ⟨((2785, -3140, 7120),
    (6940, 4423, -764), (-3520, 6236, 4127)), 1, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0391 : BasePool := (.node gPool6p39_pool39Part0389
    gPool6p39_pool39Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0392 : BasePool := (.leaf ⟨((2135, 3152, -7336),
    (-2320, 7511, 2552), (7640, 1400, 2825)), 1, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0393 : BasePool := (.leaf ⟨((-2593, -7024, -3500),
    (-5824, 4193, -4100), (5260, 1180, -6265)), 2, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0394 : BasePool := (.node gPool6p39_pool39Part0392
    gPool6p39_pool39Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0395 : BasePool := (.node gPool6p39_pool39Part0391
    gPool6p39_pool39Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0396 : BasePool := (.node gPool6p39_pool39Part0388
    gPool6p39_pool39Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0397 : BasePool := (.leaf ⟨((-7721, 2272, 1880), (1120,
    -2615, 7760), (2728, 7504, 2135)), 2, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0398 : BasePool := (.leaf ⟨((-7585, 140, 3280), (-1516,
    7175, -3812), (-2912, -4100, -6559)), 2, 3, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0399 : BasePool := (.node gPool6p39_pool39Part0397
    gPool6p39_pool39Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0400 : BasePool := (.leaf ⟨((-3071, -3080, 7028), (6328,
    3265, 4196), (-4340, 6940, 1145)), 2, 3, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0401 : BasePool := (.leaf ⟨((7711, -860, -2848), (-2948,
    -1145, -7636), (400, 8140, -1375)), 2, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0402 : BasePool := (.node gPool6p39_pool39Part0400
    gPool6p39_pool39Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0403 : BasePool := (.node gPool6p39_pool39Part0399
    gPool6p39_pool39Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0404 : BasePool := (.leaf ⟨((-2345, -5576, -5632), (3640,
    -5975, 4400), (-7040, -1232, 4151)), 2, 6, 3,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0405 : BasePool := (.leaf ⟨((-7615, 2876, 1432), (-1340,
    505, -8140), (-2920, -7732, 1)), 2, 6, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0406 : BasePool := (.node gPool6p39_pool39Part0404
    gPool6p39_pool39Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0407 : BasePool := (.leaf ⟨((5825, -200, -5860), (-4168,
    -5951, -3940), (-4124, 5732, -4295)), 3, 4, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0408 : BasePool := (.leaf ⟨((-4553, 2320, 6496), (-2320,
    6815, -4060), (-6496, -4060, -3103)), 1, 2, 10,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0409 : BasePool := (.node gPool6p39_pool39Part0407
    gPool6p39_pool39Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0410 : BasePool := (.node gPool6p39_pool39Part0406
    gPool6p39_pool39Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0411 : BasePool := (.node gPool6p39_pool39Part0403
    gPool6p39_pool39Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0412 : BasePool := (.node gPool6p39_pool39Part0396
    gPool6p39_pool39Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0413 : BasePool := (.leaf ⟨((2835, -1890, 7530), (7290,
    3405, -1890), (-2670,
    7290, 2835)), 0, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0414 : BasePool := (.leaf ⟨((2349, 6510, -4518), (-2610,
    5085, 5970), (7482, -270,
    3501)), 0, 2, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0415 : BasePool := (.node gPool6p39_pool39Part0413
    gPool6p39_pool39Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0416 : BasePool := (.leaf ⟨((-8105, -1040, -1240), (1040,
    1505, -8060), (1240,
    -8060, -1345)), 2, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0417 : BasePool := (.leaf ⟨((3415, 3760, -6520), (-7120,
    3935, -1460), (2440, 6220,
    4865)), 2, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0418 : BasePool := (.node gPool6p39_pool39Part0416
    gPool6p39_pool39Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0419 : BasePool := (.node gPool6p39_pool39Part0415
    gPool6p39_pool39Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0420 : BasePool := (.leaf ⟨((-3123, 5886, -4890), (6990,
    45,
    -4410),
    (-3114, -5802, -4995)), 0, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0421 : BasePool := (.leaf ⟨((1975, 640, -8000), (6784,
    -4535, 1312),
    (-4288, -6880, -1609)), 1, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0422 : BasePool := (.node gPool6p39_pool39Part0420
    gPool6p39_pool39Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0423 : BasePool := (.leaf ⟨((4423, -3140, -6236), (6940,
    2785,
    3520), (764, -7120, 4127)), 1, 2, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0424 : BasePool := (.leaf ⟨((-4985, -5660, 3380), (6500,
    -4927, 1336),
    (1100, 3464, 7423)), 2, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0425 : BasePool := (.node gPool6p39_pool39Part0423
    gPool6p39_pool39Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0426 : BasePool := (.node gPool6p39_pool39Part0422
    gPool6p39_pool39Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0427 : BasePool := (.node gPool6p39_pool39Part0419
    gPool6p39_pool39Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0428 : BasePool := (.leaf ⟨((2465, 4640, 6380),
    (-2320, 6815, -4060), (-7540, -580, 3335)), 1, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0429 : BasePool := (.leaf ⟨((-7105, 2552, 3364), (1160,
    7511, -3248), (-4060, -2320, -6815)), 2, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0430 : BasePool := (.node gPool6p39_pool39Part0428
    gPool6p39_pool39Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0431 : BasePool := (.leaf ⟨((-3265, -3080, -6940),
    (440, 7465, -3520), (7580, -1760, -2785)), 3, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0432 : BasePool := (.leaf ⟨((1343, -7976, 1700), (2024,
    -1343, -7900), (7900, 1700, 1735)), 3, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0433 : BasePool := (.node gPool6p39_pool39Part0431
    gPool6p39_pool39Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0434 : BasePool := (.node gPool6p39_pool39Part0430
    gPool6p39_pool39Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0435 : BasePool := (.leaf ⟨((1633, 7280,
    3556), (-7840, 2335, -1180), (-2044, -3140, 7367)), 3, 3, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0436 : BasePool := (.leaf ⟨((2465, 7540,
    -2320), (-116, 2465, 7888), (7888, -2320, 841)), 3, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0437 : BasePool := (.node gPool6p39_pool39Part0435
    gPool6p39_pool39Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0438 : BasePool := (.leaf ⟨((7885, -1634,
    1862), (190, -5795, -5890), (2470, 5662, -5491)), 2, 6, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0439 : BasePool := (.leaf ⟨((4225, 6100, -3640),
    (-6700, 2015, -4400), (-2360, 5200, 5975)), 2, 0, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0440 : BasePool := (.node gPool6p39_pool39Part0438
    gPool6p39_pool39Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0441 : BasePool := (.node gPool6p39_pool39Part0437
    gPool6p39_pool39Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0442 : BasePool := (.node gPool6p39_pool39Part0434
    gPool6p39_pool39Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0443 : BasePool := (.node gPool6p39_pool39Part0427
    gPool6p39_pool39Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0444 : BasePool := (.node gPool6p39_pool39Part0412
    gPool6p39_pool39Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0445 : BasePool := (.leaf ⟨((-1485, 8070, -990), (4806,
    1683, 6510), (6558, 594, -4995)), 0, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0446 : BasePool := (.leaf ⟨((-6751, 3760, -2932), (-4768,
    -5345, 4124), (-20, 5060, 6535)), 3, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0447 : BasePool := (.node gPool6p39_pool39Part0445
    gPool6p39_pool39Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0448 : BasePool := (.leaf ⟨((2825, 5704, -5272), (-2360,
    5975, 5200), (7400, -272, 3671)), 3, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0449 : BasePool := (.leaf ⟨((1805, 2090, -7790), (-5890,
    5795, 190), (5510, 5510, 2755)), 2, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0450 : BasePool := (.node gPool6p39_pool39Part0448
    gPool6p39_pool39Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0451 : BasePool := (.node gPool6p39_pool39Part0447
    gPool6p39_pool39Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0452 : BasePool := (.leaf ⟨((-3625, -5800, 4640), (7192,
    -4031, 580), (1856, 4292, 6815)), 1, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0453 : BasePool := (.leaf ⟨((5491, 2470, -5662), (1862,
    -7885, -1634), (-5890, -190, -5795)), 2, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0454 : BasePool := (.node gPool6p39_pool39Part0452
    gPool6p39_pool39Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0455 : BasePool := (.leaf ⟨((4541, 6650, -1862), (1862,
    -3325, -7334), (-6650, 3610, -3325)), 2, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0456 : BasePool := (.leaf ⟨((7465, 3520, -440), (-1760,
    2785, -7580), (-3080, 6940, 3265)), 1, 0, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0457 : BasePool := (.node gPool6p39_pool39Part0455
    gPool6p39_pool39Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0458 : BasePool := (.node gPool6p39_pool39Part0454
    gPool6p39_pool39Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0459 : BasePool := (.node gPool6p39_pool39Part0451
    gPool6p39_pool39Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0460 : BasePool := (.leaf ⟨((-1827, 1914, 7830), (1530,
    7965, -1590), (-7914, 1098, -2115)),
    0, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0461 : BasePool := (.leaf ⟨((-4225, -2360, -6700), (3640,
    5975, -4400), (6100, -5200, -2015)), 3,
    0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0462 : BasePool := (.node gPool6p39_pool39Part0460
    gPool6p39_pool39Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0463 : BasePool := (.leaf ⟨((-1865, -7120, 3760), (-3440,
    -2785, -6980), (7280, -3140,
    -2335)), 3, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0464 : BasePool := (.leaf ⟨((-3891, 162, -7290), (-162,
    8259, 270), (7290, 270, -3885)),
    0, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0465 : BasePool := (.node gPool6p39_pool39Part0463
    gPool6p39_pool39Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0466 : BasePool := (.node gPool6p39_pool39Part0462
    gPool6p39_pool39Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0467 : BasePool := (.leaf ⟨((1725, 4950, -6390), (-7686,
    3027, 270), (2502, 5886,
    5235)), 0, 1, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0468 : BasePool := (.leaf ⟨((-1535, 4760, 6580), (-8120,
    -1015, -1160), (140, -6680,
    4865)), 3, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0469 : BasePool := (.node gPool6p39_pool39Part0467
    gPool6p39_pool39Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0470 : BasePool := (.leaf ⟨((-867, 7794, -2610), (-7650,
    -1725, -2610), (-3006,
    2142, 7395)), 0, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0471 : BasePool := (.leaf ⟨((45, 4410, 6990), (4026,
    6093,
    -3870), (-7218, 3426,
    -2115)), 0, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0472 : BasePool := (.node gPool6p39_pool39Part0470
    gPool6p39_pool39Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0473 : BasePool := (.node gPool6p39_pool39Part0469
    gPool6p39_pool39Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0474 : BasePool := (.node gPool6p39_pool39Part0466
    gPool6p39_pool39Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0475 : BasePool := (.node gPool6p39_pool39Part0459
    gPool6p39_pool39Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0476 : BasePool := (.leaf ⟨((-1485, -7830, 2190), (1914,
    1827, 7830), (-7902, 1914, 1485)), 0, 1, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0477 : BasePool := (.leaf ⟨((861, -8190, -702), (8190,
    915,
    -630), (702, -630, 8211)), 0, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0478 : BasePool := (.node gPool6p39_pool39Part0476
    gPool6p39_pool39Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0479 : BasePool := (.leaf ⟨((-5613, 5310, 2934), (5634,
    6045,
    -162), (-2250, 1890, -7725)), 0, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0480 : BasePool := (.leaf ⟨((-8205, 90, 990), (-522,
    -7395,
    -3654),
    (846, -3690, 7347)), 0, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0481 : BasePool := (.node gPool6p39_pool39Part0479
    gPool6p39_pool39Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0482 : BasePool := (.node gPool6p39_pool39Part0478
    gPool6p39_pool39Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0483 : BasePool := (.leaf ⟨((1485, 2190, 7830), (4050,
    -7101,
    1218), (7050, 3618, -2349)), 0, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0484 : BasePool := (.leaf ⟨((-3885, 1782, 7074), (7290,
    1245, 3690),
    (-270, 7974, -2157)), 0, 6, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0485 : BasePool := (.node gPool6p39_pool39Part0483
    gPool6p39_pool39Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0486 : BasePool := (.leaf ⟨((-8063, 1516, 1000), (-1684,
    -4537,
    -6700), (-680, -6740, 4735)), 1, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0487 : BasePool := (.leaf ⟨((-343, -2824, 7760), (6776,
    4343, 1880),
    (-4720, 6440, 2135)), 1, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0488 : BasePool := (.node gPool6p39_pool39Part0486
    gPool6p39_pool39Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0489 : BasePool := (.node gPool6p39_pool39Part0485
    gPool6p39_pool39Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0490 : BasePool := (.node gPool6p39_pool39Part0482
    gPool6p39_pool39Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0491 : BasePool := (.leaf ⟨((5575, 6100, -140),
    (5708, -5281, -2800), (-2156, 1792, -7775)), 1, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0492 : BasePool := (.leaf ⟨((5545, 6040, -1040),
    (104, -1495, -8128), (-6128, 5440, -1079)), 1, 2, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0493 : BasePool := (.node gPool6p39_pool39Part0491
    gPool6p39_pool39Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0494 : BasePool := (.leaf ⟨((575, -7900,
    2360), (-7972, 71, 2180), (-2104, -2428, -7615)), 1, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0495 : BasePool := (.leaf ⟨((4295, 5732, 4124),
    (-3940, 5951, -4168), (-5860, 200, 5825)), 1, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0496 : BasePool := (.node gPool6p39_pool39Part0494
    gPool6p39_pool39Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0497 : BasePool := (.node gPool6p39_pool39Part0493
    gPool6p39_pool39Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0498 : BasePool := (.leaf ⟨((-3905,
    1156, 7192), (1340, 8135, -580), (-7160, 892, -4031)), 1, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0499 : BasePool := (.leaf ⟨((1975, -5312,
    6016), (-8000, -809, 1912), (-640, -6280, -5335)), 1, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0500 : BasePool := (.node gPool6p39_pool39Part0498
    gPool6p39_pool39Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0501 : BasePool := (.leaf ⟨((-4345,
    2156, 6692), (-5740, 3455, -4840), (-4060, -7192, -319)), 1, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0502 : BasePool := (.leaf ⟨((3335,
    -4060, 6380), (-1820, 6337, 4984), (-7340, -3416, 1663)), 1, 6, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0503 : BasePool := (.node gPool6p39_pool39Part0501
    gPool6p39_pool39Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0504 : BasePool := (.node gPool6p39_pool39Part0500
    gPool6p39_pool39Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0505 : BasePool := (.node gPool6p39_pool39Part0497
    gPool6p39_pool39Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0506 : BasePool := (.node gPool6p39_pool39Part0490
    gPool6p39_pool39Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0507 : BasePool := (.node gPool6p39_pool39Part0475
    gPool6p39_pool39Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0508 : BasePool := (.node gPool6p39_pool39Part0444
    gPool6p39_pool39Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0509 : BasePool := (.node gPool6p39_pool39Part0381
    gPool6p39_pool39Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p39_pool39Part0510 : BasePool := (.node gPool6p39_pool39Part0254
    gPool6p39_pool39Part0509)

/-- Generated certificate root. -/
noncomputable def pool39 : BasePool := gPool6p39_pool39Part0510

theorem pool39_ok : poolValid 19 29 dirs19 dirs29 pool39 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
