/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p62 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool62` for the quad geo pool6p62 case. -/
noncomputable abbrev gPool6p62_pool62Part0000 : BasePool := (.leaf ⟨((4105, 5992, -3944), (-3160,
    -2569, -7192), (-6440, 5080, 1015)), 1, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0001 : BasePool := (.leaf ⟨((2615, 7760, -1120), (80,
    -1207,
    -8176), (-7840, 2576, -457)), 1, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0002 : BasePool := (.node gPool6p62_pool62Part0000
    gPool6p62_pool62Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0003 : BasePool := (.leaf ⟨((3335, 7556, 308), (4060,
    -1505,
    -7040), (-6380, 2992, -4319)), 1, 5, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0004 : BasePool := (.leaf ⟨((3385, 7540, -20), (3380,
    -1537,
    -7384), (-6740, 3016, -3713)), 1, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0005 : BasePool := (.node gPool6p62_pool62Part0003
    gPool6p62_pool62Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0006 : BasePool := (.node gPool6p62_pool62Part0002
    gPool6p62_pool62Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0007 : BasePool := (.leaf ⟨((-5545, -4456, 4208),
    (4840, -6665, -680), (3760, 2008, 7081)), 1, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0008 : BasePool := (.leaf ⟨((-2495, -7496, 2428), (-6040,
    3455, 4460), (-5060, -428, -6521)), 1, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0009 : BasePool := (.node gPool6p62_pool62Part0007
    gPool6p62_pool62Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0010 : BasePool := (.leaf ⟨((4985, 3020, -5860),
    (-6100, -673, -5536), (-2500, 7664, 1823)), 1, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0011 : BasePool := (.leaf ⟨((-8135, -1268, 724), (20,
    4001, 7232), (-1460, 7120, -3935)), 1, 6, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0012 : BasePool := (.node gPool6p62_pool62Part0010
    gPool6p62_pool62Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0013 : BasePool := (.node gPool6p62_pool62Part0009
    gPool6p62_pool62Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0014 : BasePool := (.node gPool6p62_pool62Part0006
    gPool6p62_pool62Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0015 : BasePool := (.leaf ⟨((2495,
    5060, 6040), (-2428, 6521, -4460), (-7496, -428, 3455)), 2, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0016 : BasePool := (.leaf ⟨((7511, -1552,
    -3080), (-2320, -7735, -1760), (-2552, 2464, -7465)), 2, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0017 : BasePool := (.node gPool6p62_pool62Part0015
    gPool6p62_pool62Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0018 : BasePool := (.leaf ⟨((6625,
    4900, -640), (-4732, 6599, 1540), (1424, -868, 8095)), 2, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0019 : BasePool := (.leaf ⟨((1375, 6700,
    4640), (-7988, 2041, -580), (-1616, -4388, 6815)), 2, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0020 : BasePool := (.node gPool6p62_pool62Part0018
    gPool6p62_pool62Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0021 : BasePool := (.node gPool6p62_pool62Part0017
    gPool6p62_pool62Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0022 : BasePool := (.leaf ⟨((-7777, 2564, 1120), (-1564,
    -6727, 4540), (2320, 4060, 6815)), 2, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0023 : BasePool := (.leaf ⟨((-4729, -5572, -3860), (5180,
    65, -6440), (4372, -6104, 3455)), 2, 1, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0024 : BasePool := (.node gPool6p62_pool62Part0022
    gPool6p62_pool62Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0025 : BasePool := (.leaf ⟨((7225, -1100, 3860), (-1012,
    -8191, -440), (3884, -88, -7295)), 2, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0026 : BasePool := (.leaf ⟨((7105, 3640, -2140), (2552,
    -7039, -3500), (-3364, 2348, -7175)), 2, 1, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0027 : BasePool := (.node gPool6p62_pool62Part0025
    gPool6p62_pool62Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0028 : BasePool := (.node gPool6p62_pool62Part0024
    gPool6p62_pool62Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0029 : BasePool := (.node gPool6p62_pool62Part0021
    gPool6p62_pool62Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0030 : BasePool := (.node gPool6p62_pool62Part0014
    gPool6p62_pool62Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0031 : BasePool := (.leaf ⟨((3233, 7244, 2320), (3244,
    967,
    -7540), (-6880, 3860, -2465)),
    2, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0032 : BasePool := (.leaf ⟨((-5303, 3760, -5104), (-6320,
    -2615, 4640), (496, 6880, 4553)), 2, 2,
    2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0033 : BasePool := (.node gPool6p62_pool62Part0031
    gPool6p62_pool62Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0034 : BasePool := (.leaf ⟨((-1721, -3620, -7228),
    (-7972,
    1985, 904), (1340, 7160, -3905)), 2, 2,
    4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0035 : BasePool := (.leaf ⟨((-4439, -6920, 848), (6152,
    -3415, 4336), (-3280, 2960, 6985)), 2, 2, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0036 : BasePool := (.node gPool6p62_pool62Part0034
    gPool6p62_pool62Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0037 : BasePool := (.node gPool6p62_pool62Part0033
    gPool6p62_pool62Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0038 : BasePool := (.leaf ⟨((-4423, -6940, -764), (3140,
    -2785, 7120), (-6236, 3520, 4127)),
    2, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0039 : BasePool := (.leaf ⟨((1543, 7900, -1876), (7780,
    -1985, -1960), (-2324, -1400, -7807)), 2,
    2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0040 : BasePool := (.node gPool6p62_pool62Part0038
    gPool6p62_pool62Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0041 : BasePool := (.leaf ⟨((-7585, -640, 3220), (784,
    -8225, 212), (3188, 500, 7609)), 2, 2,
    14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0042 : BasePool := (.leaf ⟨((-6647, 1960, -4504), (-280,
    7415, 3640), (4904, 3080, -5897)), 2, 3, 2,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0043 : BasePool := (.node gPool6p62_pool62Part0041
    gPool6p62_pool62Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0044 : BasePool := (.node gPool6p62_pool62Part0040
    gPool6p62_pool62Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0045 : BasePool := (.node gPool6p62_pool62Part0037
    gPool6p62_pool62Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0046 : BasePool := (.leaf ⟨((-7615, 3140, -680), (3196,
    7225, -2428), (-328, -2500,
    -7871)), 2, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0047 : BasePool := (.leaf ⟨((-1145, -4340, -6940),
    (-7028,
    -3071, 3080), (-4196, 6328,
    -3265)), 2, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0048 : BasePool := (.node gPool6p62_pool62Part0046
    gPool6p62_pool62Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0049 : BasePool := (.leaf ⟨((-6815, 2320, -4060), (4672,
    3679, -5740), (196,
    -7028, -4345)), 2, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0050 : BasePool := (.leaf ⟨((-575, 7900, 2360), (-7972,
    71,
    -2180), (-2104, -2428,
    7615)), 2, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0051 : BasePool := (.node gPool6p62_pool62Part0049
    gPool6p62_pool62Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0052 : BasePool := (.node gPool6p62_pool62Part0048
    gPool6p62_pool62Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0053 : BasePool := (.leaf ⟨((-6497, 2596, 4400), (4796,
    647,
    6700), (1760,
    7820, -2015)), 2, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0054 : BasePool := (.leaf ⟨((-4535, -5120, 4640), (5888,
    41,
    5800), (-3616, 6488,
    3625)), 2, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0055 : BasePool := (.node gPool6p62_pool62Part0053
    gPool6p62_pool62Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0056 : BasePool := (.leaf ⟨((-6625, 1700, -4640), (-3452,
    3961, 6380), (3536, 7052,
    -2465)), 2, 4, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0057 : BasePool := (.leaf ⟨((-185, 3748, 7364), (-220,
    7361,
    -3752), (-8260, -280, -65)),
    2, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0058 : BasePool := (.node gPool6p62_pool62Part0056
    gPool6p62_pool62Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0059 : BasePool := (.node gPool6p62_pool62Part0055
    gPool6p62_pool62Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0060 : BasePool := (.node gPool6p62_pool62Part0052
    gPool6p62_pool62Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0061 : BasePool := (.node gPool6p62_pool62Part0045
    gPool6p62_pool62Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0062 : BasePool := (.node gPool6p62_pool62Part0030
    gPool6p62_pool62Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0063 : BasePool := (.leaf ⟨((-2465, 2320, -7540), (3520,
    7393, 1124), (7060, -2876, -3193)), 2, 5, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0064 : BasePool := (.leaf ⟨((-1985, -1400, -7900),
    (-6920,
    4417, 956), (4060, 6844, -2233)), 2, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0065 : BasePool := (.node gPool6p62_pool62Part0063
    gPool6p62_pool62Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0066 : BasePool := (.leaf ⟨((4025, 7196, -572), (-3140,
    2335, 7280), (6500, -3328, 3871)), 2, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0067 : BasePool := (.leaf ⟨((1705, 3472, 7304), (-6160,
    -4279,
    3472), (5240, -6160, 1705)), 2, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0068 : BasePool := (.node gPool6p62_pool62Part0066
    gPool6p62_pool62Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0069 : BasePool := (.node gPool6p62_pool62Part0065
    gPool6p62_pool62Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0070 : BasePool := (.leaf ⟨((7175, -1516, -3812),
    (-140, 7585, -3280), (4100, 2912, 6559)), 2, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0071 : BasePool := (.leaf ⟨((7865, 2540, -20), (-20, 127,
    8264), (2540, -7864, 127)), 2, 6, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0072 : BasePool := (.node gPool6p62_pool62Part0070
    gPool6p62_pool62Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0073 : BasePool := (.leaf ⟨((3905, -5368, 4924), (-5240,
    -5951,
    -2332), (5060, -2020, -6215)), 2, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0074 : BasePool := (.leaf ⟨((4865, 6452, -1736), (-3020,
    4039,
    6548), (5960, -3220, 4735)), 2, 6, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0075 : BasePool := (.node gPool6p62_pool62Part0073
    gPool6p62_pool62Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0076 : BasePool := (.node gPool6p62_pool62Part0072
    gPool6p62_pool62Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0077 : BasePool := (.node gPool6p62_pool62Part0069
    gPool6p62_pool62Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0078 : BasePool := (.leaf ⟨((5303, 5104,
    -3760), (496, 4553, 6880), (6320, -4640, 2615)), 3, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0079 : BasePool := (.leaf ⟨((1543, -1876, 7900),
    (-2324, -7807, -1400), (7780, -1960, -1985)), 3, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0080 : BasePool := (.node gPool6p62_pool62Part0078
    gPool6p62_pool62Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0081 : BasePool := (.leaf ⟨((4439, -848,
    6920), (3280, -6985, -2960), (6152, 4336, -3415)), 3, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0082 : BasePool := (.leaf ⟨((4423, 764, 6940),
    (6236, -4127, -3520), (3140, 7120, -2785)), 3, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0083 : BasePool := (.node gPool6p62_pool62Part0081
    gPool6p62_pool62Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0084 : BasePool := (.node gPool6p62_pool62Part0080
    gPool6p62_pool62Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0085 : BasePool := (.leaf ⟨((8183, -56,
    1160), (-1144, 1033, 8120), (-200, -8200, 1015)), 3, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0086 : BasePool := (.leaf ⟨((-2593, -6224, -4780),
    (2176, -5407, 5860), (-7540, 580, 3335)), 3, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0087 : BasePool := (.node gPool6p62_pool62Part0085
    gPool6p62_pool62Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0088 : BasePool := (.leaf ⟨((-7585, 3220, -640),
    (3188, 7609, 500), (784, 212, -8225)), 3, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0089 : BasePool := (.leaf ⟨((-7127, 2264, 3520), (4136,
    4873, 5240), (-640, 6280, -5335)), 3, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0090 : BasePool := (.node gPool6p62_pool62Part0088
    gPool6p62_pool62Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0091 : BasePool := (.node gPool6p62_pool62Part0087
    gPool6p62_pool62Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0092 : BasePool := (.node gPool6p62_pool62Part0084
    gPool6p62_pool62Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0093 : BasePool := (.node gPool6p62_pool62Part0077
    gPool6p62_pool62Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0094 : BasePool := (.leaf ⟨((-2495, -6040, -5060),
    (-7496,
    3455, -428), (2428, 4460, -6521)), 3, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0095 : BasePool := (.leaf ⟨((-7511, 3080, 1552), (-2552,
    -7465, 2464), (2320, 1760, 7735)), 3, 2, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0096 : BasePool := (.node gPool6p62_pool62Part0094
    gPool6p62_pool62Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0097 : BasePool := (.leaf ⟨((1375, 4640, 6700), (1616,
    -6815, 4388), (7988, 580, -2041)), 3, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0098 : BasePool := (.leaf ⟨((6625,
    -640, 4900), (-1424, -8095, 868), (4732, -1540, -6599)), 3, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0099 : BasePool := (.node gPool6p62_pool62Part0097
    gPool6p62_pool62Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0100 : BasePool := (.node gPool6p62_pool62Part0096
    gPool6p62_pool62Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0101 : BasePool := (.leaf ⟨((-5831, 5660, -1508), (-4508,
    -5695, -3944), (-3740, -1960, 7105)), 3, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0102 : BasePool := (.leaf ⟨((3233, 2320, 7244), (6880,
    2465,
    -3860), (-3244, 7540, -967)), 3, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0103 : BasePool := (.node gPool6p62_pool62Part0101
    gPool6p62_pool62Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0104 : BasePool := (.leaf ⟨((-6815, 1340, 4480), (-3364,
    -6905, -3052), (3248, -4340, 6239)), 3, 2, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0105 : BasePool := (.leaf ⟨((-4729, -3860, -5572),
    (-4372,
    -3455, 6104), (-5180, 6440, -65)), 3, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0106 : BasePool := (.node gPool6p62_pool62Part0104
    gPool6p62_pool62Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0107 : BasePool := (.node gPool6p62_pool62Part0103
    gPool6p62_pool62Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0108 : BasePool := (.node gPool6p62_pool62Part0100
    gPool6p62_pool62Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0109 : BasePool := (.leaf ⟨((7679, -1160, 2828), (472,
    -7105, -4196), (3020, 4060, -6535)), 3, 3,
    6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0110 : BasePool := (.leaf ⟨((-503, -8200, 904), (5960,
    265,
    5720), (-5704, 1000, 5897)), 3, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0111 : BasePool := (.node gPool6p62_pool62Part0109
    gPool6p62_pool62Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0112 : BasePool := (.leaf ⟨((-5575, -140, -6100), (4876,
    4865, -4568), (3668, -6680, -3199)), 3, 3, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0113 : BasePool := (.leaf ⟨((-6625, -4640, 1700), (3536,
    -2465, 7052), (-3452, 6380, 3961)), 3, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0114 : BasePool := (.node gPool6p62_pool62Part0112
    gPool6p62_pool62Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0115 : BasePool := (.node gPool6p62_pool62Part0111
    gPool6p62_pool62Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0116 : BasePool := (.leaf ⟨((6497, -4400, -2596), (1760,
    -2015, 7820), (-4796, -6700, -647)), 3, 3,
    19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0117 : BasePool := (.leaf ⟨((-6049, -368, -5620), (4960,
    -4255, -5060), (-2668, -7076, 3335)), 3, 4, 1,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0118 : BasePool := (.node gPool6p62_pool62Part0116
    gPool6p62_pool62Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0119 : BasePool := (.leaf ⟨((-6647, -4504, 1960), (-4904,
    5897, -3080), (280, -3640, -7415)), 3, 4,
    5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0120 : BasePool := (.leaf ⟨((7865, -20, 2540), (2540,
    127,
    -7864), (-20, 8264, 127)), 3, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0121 : BasePool := (.node gPool6p62_pool62Part0119
    gPool6p62_pool62Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0122 : BasePool := (.node gPool6p62_pool62Part0118
    gPool6p62_pool62Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0123 : BasePool := (.node gPool6p62_pool62Part0115
    gPool6p62_pool62Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0124 : BasePool := (.node gPool6p62_pool62Part0108
    gPool6p62_pool62Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0125 : BasePool := (.node gPool6p62_pool62Part0093
    gPool6p62_pool62Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0126 : BasePool := (.node gPool6p62_pool62Part0062
    gPool6p62_pool62Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0127 : BasePool := (.leaf ⟨((2465, 1420, 7760), (6380,
    4423,
    -2836),
    (-4640, 6836, 223)), 3, 5, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0128 : BasePool := (.leaf ⟨((1705, 7304, 3472), (5240,
    1705,
    -6160), (-6160,
    3472, -4279)), 3, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0129 : BasePool := (.node gPool6p62_pool62Part0127
    gPool6p62_pool62Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0130 : BasePool := (.leaf ⟨((7105, 1628, -3896), (4060,
    -4729, 5428),
    (-1160, -6580, -4865)), 3, 5, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0131 : BasePool := (.leaf ⟨((3905, 4924, -5368), (5060,
    -6215, -2020),
    (-5240, -2332, -5951)), 3, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0132 : BasePool := (.node gPool6p62_pool62Part0130
    gPool6p62_pool62Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0133 : BasePool := (.node gPool6p62_pool62Part0129
    gPool6p62_pool62Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0134 : BasePool := (.leaf ⟨((-7175, 3812, 1516), (4100,
    6559, 2912), (140, 3280, -7585)), 3, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0135 : BasePool := (.leaf ⟨((-7745, 1028, -2696), (1660,
    -4729,
    -6572), (-2360, -6700, 4225)), 3, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0136 : BasePool := (.node gPool6p62_pool62Part0134
    gPool6p62_pool62Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0137 : BasePool := (.leaf ⟨((385, -364, 8248), (7060,
    4295,
    -140), (-4280, 7052, 511)), 3, 5, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0138 : BasePool := (.leaf ⟨((4865, -1736, 6452), (5960,
    4735, -3220),
    (-3020, 6548, 4039)), 3, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0139 : BasePool := (.node gPool6p62_pool62Part0137
    gPool6p62_pool62Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0140 : BasePool := (.node gPool6p62_pool62Part0136
    gPool6p62_pool62Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0141 : BasePool := (.node gPool6p62_pool62Part0133
    gPool6p62_pool62Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0142 : BasePool := (.leaf ⟨((7735, 2720, -1040),
    (800, -4823, -6664), (-2800, 6136, -4777)), 3, 5, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0143 : BasePool := (.leaf ⟨((1145, 7636, 2948), (-8140,
    1375, -400), (-860, -2848, 7711)), 3, 5, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0144 : BasePool := (.node gPool6p62_pool62Part0142
    gPool6p62_pool62Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0145 : BasePool := (.leaf ⟨((185, -7364, -3748), (8260,
    65, 280), (-220, -3752, 7361)), 3, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0146 : BasePool := (.leaf ⟨((4295, -4124, 5732), (5860,
    5825,
    -200), (-3940, 4168, 5951)), 3, 6, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0147 : BasePool := (.node gPool6p62_pool62Part0145
    gPool6p62_pool62Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0148 : BasePool := (.node gPool6p62_pool62Part0144
    gPool6p62_pool62Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0149 : BasePool := (.leaf ⟨((-4025, 572, -7196),
    (6500, 3871, -3328), (3140, -7280, -2335)), 3, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0150 : BasePool := (.leaf ⟨((1985, 7900, 1400), (4060,
    -2233, 6844), (6920, -956, -4417)), 3, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0151 : BasePool := (.node gPool6p62_pool62Part0149
    gPool6p62_pool62Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0152 : BasePool := (.leaf ⟨((-6815, 1340, 4480),
    (4060, -2233, 6844), (2320, 7844, 1183)), 3, 6, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0153 : BasePool := (.leaf ⟨((7175, -3500, 2140), (-2348,
    -7039, -3640), (3364, 2552, -7105)), 4, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0154 : BasePool := (.node gPool6p62_pool62Part0152
    gPool6p62_pool62Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0155 : BasePool := (.node gPool6p62_pool62Part0151
    gPool6p62_pool62Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0156 : BasePool := (.node gPool6p62_pool62Part0148
    gPool6p62_pool62Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0157 : BasePool := (.node gPool6p62_pool62Part0141
    gPool6p62_pool62Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0158 : BasePool := (.leaf ⟨((-2807, -5176, -5800), (3976,
    4343, -5800), (6680, -4760, 1015)), 4, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0159 : BasePool := (.leaf ⟨((8105, 1240, -1040), (-88,
    5641,
    6040), (1616, -5912, 5545)), 4, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0160 : BasePool := (.node gPool6p62_pool62Part0158
    gPool6p62_pool62Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0161 : BasePool := (.leaf ⟨((-5191, -4988, 4060), (-4060,
    -1505, -7040), (4988, -6416, -1505)), 4, 1, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0162 : BasePool := (.leaf ⟨((-3487, 5884, -4640), (6884,
    4537, 580), (2960, -3620, -6815)), 4, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0163 : BasePool := (.node gPool6p62_pool62Part0161
    gPool6p62_pool62Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0164 : BasePool := (.node gPool6p62_pool62Part0160
    gPool6p62_pool62Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0165 : BasePool := (.leaf ⟨((2759, 412, 7780), (-1660,
    8095,
    160), (-7612, -1616, 2785)), 4, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0166 : BasePool := (.leaf ⟨((-4295, -7060, 140), (6668,
    -4001, 2800), (-2324, 1568, 7775)), 4, 1, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0167 : BasePool := (.node gPool6p62_pool62Part0165
    gPool6p62_pool62Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0168 : BasePool := (.leaf ⟨((7175, 2140, -3500), (3364,
    -7105, 2552), (-2348, -3640, -7039)), 4, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0169 : BasePool := (.leaf ⟨((-4159, 6040, -3812), (1688,
    -3455, -7316), (-6940, -4460, 505)), 4, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0170 : BasePool := (.node gPool6p62_pool62Part0168
    gPool6p62_pool62Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0171 : BasePool := (.node gPool6p62_pool62Part0167
    gPool6p62_pool62Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0172 : BasePool := (.node gPool6p62_pool62Part0164
    gPool6p62_pool62Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0173 : BasePool := (.leaf ⟨((-3487, -4640, 5884), (2960,
    -6815, -3620), (6884, 580, 4537)),
    4, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0174 : BasePool := (.leaf ⟨((4295, -140, 7060), (2324,
    -7775, -1568), (6668, 2800, -4001)), 4, 2,
    16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0175 : BasePool := (.node gPool6p62_pool62Part0173
    gPool6p62_pool62Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0176 : BasePool := (.leaf ⟨((6689, 160, 4852), (-848,
    -8095,
    1436), (4780, -1660, -6535)), 4, 2,
    18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0177 : BasePool := (.leaf ⟨((-5191, 4060, -4988), (-4988,
    1505, 6416), (4060, 7040, 1505)), 4, 2, 19,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0178 : BasePool := (.node gPool6p62_pool62Part0176
    gPool6p62_pool62Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0179 : BasePool := (.node gPool6p62_pool62Part0175
    gPool6p62_pool62Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0180 : BasePool := (.leaf ⟨((7511, -3080, 1552), (2552,
    7465, 2464), (-2320, -1760, 7735)),
    4, 3, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0181 : BasePool := (.leaf ⟨((1015, 4760, 6680), (-3944,
    6185, -3808), (-7192, -2720, 3031)), 4, 3,
    6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0182 : BasePool := (.node gPool6p62_pool62Part0180
    gPool6p62_pool62Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0183 : BasePool := (.leaf ⟨((6817, 4640, -556), (-1040,
    2465, 7820), (4556, -6380, 2617)), 4, 3,
    8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0184 : BasePool := (.leaf ⟨((-6457, -3620, 3676), (-3100,
    -1985, -7400), (4124, -7160, 193)), 4, 3, 9,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0185 : BasePool := (.node gPool6p62_pool62Part0183
    gPool6p62_pool62Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0186 : BasePool := (.node gPool6p62_pool62Part0182
    gPool6p62_pool62Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0187 : BasePool := (.node gPool6p62_pool62Part0179
    gPool6p62_pool62Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0188 : BasePool := (.node gPool6p62_pool62Part0172
    gPool6p62_pool62Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0189 : BasePool := (.node gPool6p62_pool62Part0157
    gPool6p62_pool62Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0190 : BasePool := (.leaf ⟨((7511, -3440, -248), (3248,
    7255, -2264),
    (1160, 1960, 7945)), 4, 3, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0191 : BasePool := (.leaf ⟨((5215, -640, 6380), (16,
    8225,
    812), (-6412, -500,
    5191)), 4, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0192 : BasePool := (.node gPool6p62_pool62Part0190
    gPool6p62_pool62Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0193 : BasePool := (.leaf ⟨((7801, -2260, 1532), (2668,
    7295, -2824), (-580, 3160,
    7615)), 4, 3, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0194 : BasePool := (.leaf ⟨((7417, 3644, 140), (-2044,
    4417,
    -6680), (-3020, 5960, 4865)),
    4, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0195 : BasePool := (.node gPool6p62_pool62Part0193
    gPool6p62_pool62Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0196 : BasePool := (.node gPool6p62_pool62Part0192
    gPool6p62_pool62Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0197 : BasePool := (.leaf ⟨((-7175, 3500, -2140), (2572,
    479, -7840), (-3196,
    -7472, -1505)), 4, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0198 : BasePool := (.leaf ⟨((6817, -556, 4640), (-4556,
    -2617, 6380), (1040, -7820,
    -2465)), 4, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0199 : BasePool := (.node gPool6p62_pool62Part0197
    gPool6p62_pool62Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0200 : BasePool := (.leaf ⟨((-1015, -6680, -4760), (7192,
    -3031, 2720), (-3944,
    -3808, 6185)), 4, 4, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0201 : BasePool := (.leaf ⟨((6457, -3676, 3620), (4124,
    193,
    -7160), (3100, 7400,
    1985)), 4, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0202 : BasePool := (.node gPool6p62_pool62Part0200
    gPool6p62_pool62Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0203 : BasePool := (.node gPool6p62_pool62Part0199
    gPool6p62_pool62Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0204 : BasePool := (.node gPool6p62_pool62Part0196
    gPool6p62_pool62Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0205 : BasePool := (.leaf ⟨((319, 1508, 8120), (-2020,
    -7865, 1540),
    (8008, -2044, 65)), 4, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0206 : BasePool := (.leaf ⟨((-7511, 248, 3440), (1160,
    7945,
    1960), (-3248,
    2264, -7255)), 4, 4, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0207 : BasePool := (.node gPool6p62_pool62Part0205
    gPool6p62_pool62Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0208 : BasePool := (.leaf ⟨((-4735, -4820, -4760), (4588,
    1991, -6580),
    (4984, -6412, 1535)), 4, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0209 : BasePool := (.leaf ⟨((5215, 6380, -640), (6412,
    -5191, 500), (-16,
    -812, -8225)), 4, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0210 : BasePool := (.node gPool6p62_pool62Part0208
    gPool6p62_pool62Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0211 : BasePool := (.node gPool6p62_pool62Part0207
    gPool6p62_pool62Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0212 : BasePool := (.leaf ⟨((-2783, -7756, -640), (4756,
    -2233,
    6380), (-6160, 1780, 5215)), 4, 4, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0213 : BasePool := (.leaf ⟨((6265, 4916, -2212), (340,
    -3745, -7360),
    (-5380, 5488, -3041)), 4, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0214 : BasePool := (.node gPool6p62_pool62Part0212
    gPool6p62_pool62Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0215 : BasePool := (.leaf ⟨((7745, 88, 2884), (-2440,
    4609,
    6412),
    (-1540, -6860, 4345)), 4, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0216 : BasePool := (.leaf ⟨((-2015, -5200, -6100), (8000,
    -1697, -1196),
    (-500, -6196, 5447)), 4, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0217 : BasePool := (.node gPool6p62_pool62Part0215
    gPool6p62_pool62Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0218 : BasePool := (.node gPool6p62_pool62Part0214
    gPool6p62_pool62Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0219 : BasePool := (.node gPool6p62_pool62Part0211
    gPool6p62_pool62Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0220 : BasePool := (.node gPool6p62_pool62Part0204
    gPool6p62_pool62Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0221 : BasePool := (.leaf ⟨((7465, -3256,
    -1408), (440, 4105, -7160), (3520, 6392, 3881)), 4, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0222 : BasePool := (.leaf ⟨((-4225, -7064, 748),
    (2360, -575, 7900), (-6700, 4252, 2311)), 4, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0223 : BasePool := (.node gPool6p62_pool62Part0221
    gPool6p62_pool62Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0224 : BasePool := (.leaf ⟨((4865, 5428, -3896),
    (-6580, 4729, -1628), (1160, 4060, 7105)), 4, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0225 : BasePool := (.leaf ⟨((7735, -2800, 800), (2320,
    4553, -6496), (1760, 6304, 5047)), 4, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0226 : BasePool := (.node gPool6p62_pool62Part0224
    gPool6p62_pool62Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0227 : BasePool := (.node gPool6p62_pool62Part0223
    gPool6p62_pool62Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0228 : BasePool := (.leaf ⟨((8135, 892, 1156),
    (580, 4031, -7192), (-1340, 7160, 3905)), 4, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0229 : BasePool := (.leaf ⟨((-2335, -7868, 976), (1180,
    -1351, -8068), (7840, -2140, 1505)), 4, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0230 : BasePool := (.node gPool6p62_pool62Part0228
    gPool6p62_pool62Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0231 : BasePool := (.leaf ⟨((5345, -4124, 4768),
    (5060, 6535, -20), (-3760, 2932, 6751)), 4, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0232 : BasePool := (.leaf ⟨((6985, -2320, -3760), (-400,
    -7337, 3784), (-4400, -3016, -6313)), 4, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0233 : BasePool := (.node gPool6p62_pool62Part0231
    gPool6p62_pool62Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0234 : BasePool := (.node gPool6p62_pool62Part0230
    gPool6p62_pool62Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0235 : BasePool := (.node gPool6p62_pool62Part0227
    gPool6p62_pool62Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0236 : BasePool := (.leaf ⟨((-5575,
    -3548, -4964), (-1700, 7361, -3352), (5860, -1240, -5695)), 4, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0237 : BasePool := (.leaf ⟨((6185,
    -3944, 3808), (4760, 1015, -6680), (2720, 7192, 3031)), 4, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0238 : BasePool := (.node gPool6p62_pool62Part0236
    gPool6p62_pool62Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0239 : BasePool := (.leaf ⟨((-7255,
    -3752, 1264), (-1960, 1111, -7952), (3440, -7280, -1865)), 4, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0240 : BasePool := (.leaf ⟨((3935, 7024,
    -1868), (-5440, 4255, 4540), (4820, -932, 6649)), 4, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0241 : BasePool := (.node gPool6p62_pool62Part0239
    gPool6p62_pool62Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0242 : BasePool := (.node gPool6p62_pool62Part0238
    gPool6p62_pool62Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0243 : BasePool := (.leaf ⟨((3265, 7400, 1700), (-7400,
    2687, 2516), (1700, -2516, 7687)), 4, 5, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0244 : BasePool := (.leaf ⟨((-7585, -140, 3280), (-3220,
    1927, -7364), (-640, -8036, -1823)), 4, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0245 : BasePool := (.node gPool6p62_pool62Part0243
    gPool6p62_pool62Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0246 : BasePool := (.leaf ⟨((6185, 4288, -3416), (-5120,
    6359, -1288), (1960, 3080, 7415)), 4, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0247 : BasePool := (.leaf ⟨((4705, -2272, 6404), (3440,
    -5921, -4628), (5860, 5300, -2425)), 4, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0248 : BasePool := (.node gPool6p62_pool62Part0246
    gPool6p62_pool62Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0249 : BasePool := (.node gPool6p62_pool62Part0245
    gPool6p62_pool62Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0250 : BasePool := (.node gPool6p62_pool62Part0242
    gPool6p62_pool62Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0251 : BasePool := (.node gPool6p62_pool62Part0235
    gPool6p62_pool62Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0252 : BasePool := (.node gPool6p62_pool62Part0220
    gPool6p62_pool62Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0253 : BasePool := (.node gPool6p62_pool62Part0189
    gPool6p62_pool62Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0254 : BasePool := (.node gPool6p62_pool62Part0126
    gPool6p62_pool62Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0255 : BasePool := (.leaf ⟨((3385, 4508, 6044), (7420,
    -3169,
    -1792), (1340, 6160, -5345)), 4, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0256 : BasePool := (.leaf ⟨((7465, -1408, -3256), (3520,
    3881,
    6392), (440, -7160, 4105)), 4, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0257 : BasePool := (.node gPool6p62_pool62Part0255
    gPool6p62_pool62Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0258 : BasePool := (.leaf ⟨((7735, 800, -2800), (1760,
    5047,
    6304), (2320, -6496, 4553)), 4, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0259 : BasePool := (.leaf ⟨((6265, -2212, 4916), (-5380,
    -3041, 5488),
    (340, -7360, -3745)), 4, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0260 : BasePool := (.node gPool6p62_pool62Part0258
    gPool6p62_pool62Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0261 : BasePool := (.node gPool6p62_pool62Part0257
    gPool6p62_pool62Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0262 : BasePool := (.leaf ⟨((4225, -748, 7064), (-6700,
    2311,
    4252), (-2360, -7900, 575)), 4, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0263 : BasePool := (.leaf ⟨((-4865, 3896, -5428), (1160,
    7105, 4060),
    (6580, 1628, -4729)), 4, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0264 : BasePool := (.node gPool6p62_pool62Part0262
    gPool6p62_pool62Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0265 : BasePool := (.leaf ⟨((7255, -1264, 3752), (-3440,
    1865, 7280),
    (-1960, -7952, 1111)), 4, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0266 : BasePool := (.leaf ⟨((-3265, -1700, -7400),
    (-1700,
    -7687, 2516),
    (-7400, 2516, 2687)), 4, 6, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0267 : BasePool := (.node gPool6p62_pool62Part0265
    gPool6p62_pool62Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0268 : BasePool := (.node gPool6p62_pool62Part0264
    gPool6p62_pool62Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0269 : BasePool := (.node gPool6p62_pool62Part0261
    gPool6p62_pool62Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0270 : BasePool := (.leaf ⟨((-3385, -6044, -4508),
    (-1340, 5345, -6160), (7420, -1792, -3169)), 4, 6, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0271 : BasePool := (.leaf ⟨((-6185, 3416, -4288),
    (1960, 7415, 3080), (5120, 1288, -6359)), 4, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0272 : BasePool := (.node gPool6p62_pool62Part0270
    gPool6p62_pool62Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0273 : BasePool := (.leaf ⟨((-4705, -6404, 2272),
    (5860, -2425, 5300), (-3440, 4628, 5921)), 4, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0274 : BasePool := (.leaf ⟨((6265, -1180, -5260),
    (-4100, 4193, -5824), (3500, 7024, 2593)), 4, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0275 : BasePool := (.node gPool6p62_pool62Part0273
    gPool6p62_pool62Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0276 : BasePool := (.node gPool6p62_pool62Part0272
    gPool6p62_pool62Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0277 : BasePool := (.leaf ⟨((7775,
    -2324, -1568), (-140, 4295, -7060), (2800, 6668, 4001)), 4, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0278 : BasePool := (.leaf ⟨((-5975, 5552,
    -1336), (5200, 6089, 2048), (2360, 640, -7895)), 4, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0279 : BasePool := (.node gPool6p62_pool62Part0277
    gPool6p62_pool62Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0280 : BasePool := (.leaf ⟨((-7105,
    -1160, -4060), (-2552, 7511, 2320), (3364, 3248, -6815)), 3, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0281 : BasePool := (.leaf ⟨((-2785, -7780,
    160), (-5860, 1985, -5480), (5120, -1960, -6185)), 2, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0282 : BasePool := (.node gPool6p62_pool62Part0280
    gPool6p62_pool62Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0283 : BasePool := (.node gPool6p62_pool62Part0279
    gPool6p62_pool62Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0284 : BasePool := (.node gPool6p62_pool62Part0276
    gPool6p62_pool62Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0285 : BasePool := (.node gPool6p62_pool62Part0269
    gPool6p62_pool62Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0286 : BasePool := (.leaf ⟨((-3935, -4820, -5440),
    (-6740,
    4735, 680), (2720, 4760, -6185)), 2, 0, 11,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0287 : BasePool := (.leaf ⟨((-7415, -3080, -1960),
    (-1960,
    -385, 8020), (-3080, 7660, -385)), 2, 0, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0288 : BasePool := (.node gPool6p62_pool62Part0286
    gPool6p62_pool62Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0289 : BasePool := (.leaf ⟨((7395, 2610, 2610), (3006,
    -867,
    -7650), (-2142, 7794, -1725)), 0, 1,
    12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0290 : BasePool := (.leaf ⟨((6861, -2610, 3798), (-3870,
    435, 7290), (-2502, -7830, -861)), 0, 2, 6,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0291 : BasePool := (.node gPool6p62_pool62Part0289
    gPool6p62_pool62Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0292 : BasePool := (.node gPool6p62_pool62Part0288
    gPool6p62_pool62Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0293 : BasePool := (.leaf ⟨((7533, 1590, -3006), (-2106,
    -3555, -7158), (-2670, 7290,
    -2835)), 0, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0294 : BasePool := (.leaf ⟨((5139, -5310, -3702), (-5970,
    -5715, -90), (-2502, 2730,
    -7389)), 0, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0295 : BasePool := (.node gPool6p62_pool62Part0293
    gPool6p62_pool62Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0296 : BasePool := (.leaf ⟨((2835, -7530, 1890), (-7434,
    -3213, -1650), (2238,
    -1134, -7875)), 0, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0297 : BasePool := (.leaf ⟨((6435, 1386, 4998), (2730,
    -7677, -1386), (4410, 2730,
    -6435)), 0, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0298 : BasePool := (.node gPool6p62_pool62Part0296
    gPool6p62_pool62Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0299 : BasePool := (.node gPool6p62_pool62Part0295
    gPool6p62_pool62Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0300 : BasePool := (.node gPool6p62_pool62Part0292
    gPool6p62_pool62Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0301 : BasePool := (.leaf ⟨((5249, -2668, -5800), (-4460,
    -6905,
    -860), (-4568, 3676, -5825)), 1, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0302 : BasePool := (.leaf ⟨((4553, 4640, -5104), (-160,
    6185, 5480),
    (6896, -2920, 3497)), 1, 3, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0303 : BasePool := (.node gPool6p62_pool62Part0301
    gPool6p62_pool62Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0304 : BasePool := (.leaf ⟨((4729, 1660, -6572), (1028,
    7745, 2696),
    (6700, -2360, 4225)), 1, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0305 : BasePool := (.leaf ⟨((1537, -3380, 7384), (-7540,
    -3385, 20), (3016,
    -6740, -3713)), 1, 3, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0306 : BasePool := (.node gPool6p62_pool62Part0304
    gPool6p62_pool62Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0307 : BasePool := (.node gPool6p62_pool62Part0303
    gPool6p62_pool62Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0308 : BasePool := (.leaf ⟨((3647, -2440, 7004), (5080,
    -4865,
    -4340), (5404, 6220, -647)), 1, 3, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0309 : BasePool := (.leaf ⟨((1537, 7384, -3380), (3016,
    -3713,
    -6740), (-7540, 20, -3385)), 1, 4, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0310 : BasePool := (.node gPool6p62_pool62Part0308
    gPool6p62_pool62Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0311 : BasePool := (.leaf ⟨((4729, -6572, 1660), (6700,
    4225,
    -2360), (1028, 2696, 7745)), 1, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0312 : BasePool := (.leaf ⟨((-3455, -7496, -428), (-6040,
    2495, 5060),
    (-4460, 2428, -6521)), 1, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0313 : BasePool := (.node gPool6p62_pool62Part0311
    gPool6p62_pool62Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0314 : BasePool := (.node gPool6p62_pool62Part0310
    gPool6p62_pool62Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0315 : BasePool := (.node gPool6p62_pool62Part0307
    gPool6p62_pool62Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0316 : BasePool := (.node gPool6p62_pool62Part0300
    gPool6p62_pool62Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0317 : BasePool := (.node gPool6p62_pool62Part0285
    gPool6p62_pool62Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0318 : BasePool := (.leaf ⟨((3455,
    428, 7496), (4460, 6521, -2428), (-6040, 5060, 2495)), 1, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0319 : BasePool := (.leaf ⟨((-3385, 6740,
    3380), (20, 3713, -7384), (-7540, -3016, -1537)), 1, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0320 : BasePool := (.node gPool6p62_pool62Part0318
    gPool6p62_pool62Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0321 : BasePool := (.leaf ⟨((5215,
    -6380, 640), (-1780, -2233, -7756), (6160, 4756, -2783)), 1, 6, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0322 : BasePool := (.leaf ⟨((-3103,
    -7504, 1540), (-6496, 1697, -4820), (4060, -3020, -6535)), 2, 1, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0323 : BasePool := (.node gPool6p62_pool62Part0321
    gPool6p62_pool62Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0324 : BasePool := (.node gPool6p62_pool62Part0320
    gPool6p62_pool62Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0325 : BasePool := (.leaf ⟨((1849, 7732, -2260), (3020,
    -2815, -7160), (-7468, 776, -3455)), 2, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0326 : BasePool := (.leaf ⟨((-7127, -4136, -640), (2264,
    -4873, 6280), (-3520, 5240, 5335)), 2, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0327 : BasePool := (.node gPool6p62_pool62Part0325
    gPool6p62_pool62Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0328 : BasePool := (.leaf ⟨((-3881, 3520, 6392), (-1408,
    -7465, 3256), (7160, 440, 4105)), 2, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0329 : BasePool := (.leaf ⟨((7873, -1820, 1736), (1820,
    185,
    -8060), (1736, 8060, 577)), 2, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0330 : BasePool := (.node gPool6p62_pool62Part0328
    gPool6p62_pool62Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0331 : BasePool := (.node gPool6p62_pool62Part0327
    gPool6p62_pool62Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0332 : BasePool := (.node gPool6p62_pool62Part0324
    gPool6p62_pool62Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0333 : BasePool := (.leaf ⟨((6583, -4640, 1856), (4640,
    4535, -5120), (1856, 5120, 6217)), 2, 3, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0334 : BasePool := (.leaf ⟨((-5345, -6044, -1792), (1340,
    -3385, 7420), (-6160, 4508, 3169)), 2, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0335 : BasePool := (.node gPool6p62_pool62Part0333
    gPool6p62_pool62Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0336 : BasePool := (.leaf ⟨((-5855, -5216, 2612), (-3760,
    545, -7340), (4460, -6388, -2759)), 2, 5, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0337 : BasePool := (.leaf ⟨((3335, 308, -7556), (-6380,
    -4319, -2992), (-4060, 7040, -1505)), 2, 5, 14,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0338 : BasePool := (.node gPool6p62_pool62Part0336
    gPool6p62_pool62Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0339 : BasePool := (.node gPool6p62_pool62Part0335
    gPool6p62_pool62Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0340 : BasePool := (.leaf ⟨((-3881, 6392, 3520), (7160,
    4105, 440), (-1408, 3256, -7465)),
    3, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0341 : BasePool := (.leaf ⟨((-3103, 1540, -7504), (-4060,
    6535, 3020), (6496, 4820, -1697)), 3, 2,
    9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0342 : BasePool := (.node gPool6p62_pool62Part0340
    gPool6p62_pool62Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0343 : BasePool := (.leaf ⟨((-1849, 2260, -7732), (7468,
    3455, -776), (3020, -7160, -2815)), 3,
    2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0344 : BasePool := (.leaf ⟨((-7127, -640, -4136), (3520,
    -5335, -5240), (-2264, -6280, 4873)), 3, 2,
    12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0345 : BasePool := (.node gPool6p62_pool62Part0343
    gPool6p62_pool62Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0346 : BasePool := (.node gPool6p62_pool62Part0342
    gPool6p62_pool62Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0347 : BasePool := (.node gPool6p62_pool62Part0339
    gPool6p62_pool62Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0348 : BasePool := (.node gPool6p62_pool62Part0332
    gPool6p62_pool62Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0349 : BasePool := (.leaf ⟨((-6583, -1856, 4640), (1856,
    6217, 5120),
    (-4640, 5120, -4535)), 3, 4, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0350 : BasePool := (.leaf ⟨((-5345, -1792, -6044),
    (-6160,
    3169, 4508),
    (1340, 7420, -3385)), 3, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0351 : BasePool := (.node gPool6p62_pool62Part0349
    gPool6p62_pool62Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0352 : BasePool := (.leaf ⟨((-4225, -2132, 6776), (-6100,
    -2951,
    -4732), (3640, -7420, -65)), 3, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0353 : BasePool := (.leaf ⟨((-5855, 2612, -5216), (4460,
    -2759, -6388),
    (-3760, -7340, 545)), 3, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0354 : BasePool := (.node gPool6p62_pool62Part0352
    gPool6p62_pool62Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0355 : BasePool := (.node gPool6p62_pool62Part0351
    gPool6p62_pool62Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0356 : BasePool := (.leaf ⟨((5215, -4720, -4340), (5120,
    6433, -844), (3860, -2156, 6983)), 3, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0357 : BasePool := (.leaf ⟨((6815, -3364, 3248), (-4060,
    -7105,
    1160), (2320, -2552, -7511)), 1, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0358 : BasePool := (.node gPool6p62_pool62Part0356
    gPool6p62_pool62Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0359 : BasePool := (.leaf ⟨((2755, -190, -7790), (1102,
    8189,
    190), (7714, -1102, 2755)), 3, 4, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0360 : BasePool := (.leaf ⟨((-377, 7540, -3364), (-580,
    3335, 7540),
    (8236, 580, 377)), 2, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0361 : BasePool := (.node gPool6p62_pool62Part0359
    gPool6p62_pool62Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0362 : BasePool := (.node gPool6p62_pool62Part0358
    gPool6p62_pool62Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0363 : BasePool := (.node gPool6p62_pool62Part0355
    gPool6p62_pool62Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0364 : BasePool := (.leaf ⟨((-6815, 3760, 2780), (2320,
    6985, -3760), (-4060, -2320, -6815)), 2, 0, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0365 : BasePool := (.leaf ⟨((-4865, 5260, -4120), (3020,
    -2815, -7160), (-5960, -5720, -265)), 2, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0366 : BasePool := (.node gPool6p62_pool62Part0364
    gPool6p62_pool62Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0367 : BasePool := (.leaf ⟨((-5715, 90, 5970), (2730,
    7389, 2502), (-5310, 3702, -5139)), 0, 5, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0368 : BasePool := (.leaf ⟨((-2205, -2454, 7578), (7290,
    2547,
    2946), (-3210, 7470, 1485)), 0, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0369 : BasePool := (.node gPool6p62_pool62Part0367
    gPool6p62_pool62Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0370 : BasePool := (.node gPool6p62_pool62Part0366
    gPool6p62_pool62Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0371 : BasePool := (.leaf ⟨((-1375, -6700, 4640),
    (-3788, -3641, -6380), (7216, -3188, -2465)), 1, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0372 : BasePool := (.leaf ⟨((-4705, -6268, -2624),
    (-5660, 1849, 5732), (-3760, 5060, -5345)), 2, 5, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0373 : BasePool := (.node gPool6p62_pool62Part0371
    gPool6p62_pool62Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0374 : BasePool := (.leaf ⟨((8095, 1616, 412),
    (-160, 2785, -7780), (-1660, 7612, 2759)), 3, 6, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0375 : BasePool := (.leaf ⟨((-6525, -2610, -4350),
    (4350, -6525, -2610), (-2610, -4350, 6525)), 0, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0376 : BasePool := (.node gPool6p62_pool62Part0374
    gPool6p62_pool62Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0377 : BasePool := (.node gPool6p62_pool62Part0373
    gPool6p62_pool62Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0378 : BasePool := (.node gPool6p62_pool62Part0370
    gPool6p62_pool62Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0379 : BasePool := (.node gPool6p62_pool62Part0363
    gPool6p62_pool62Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0380 : BasePool := (.node gPool6p62_pool62Part0348
    gPool6p62_pool62Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0381 : BasePool := (.node gPool6p62_pool62Part0317
    gPool6p62_pool62Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0382 : BasePool := (.leaf ⟨((1247, -5104, 6380), (5104,
    -4553, -4640), (6380, 4640, 2465)), 1, 1,
    8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0383 : BasePool := (.leaf ⟨((1247, 6380, -5104), (-6380,
    -2465, -4640), (-5104, 4640, 4553)), 1, 2, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0384 : BasePool := (.node gPool6p62_pool62Part0382
    gPool6p62_pool62Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0385 : BasePool := (.leaf ⟨((1485, 8130, 90), (-8070,
    1485,
    -990), (-990, 90, 8205)), 0, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0386 : BasePool := (.leaf ⟨((1015, 8200, 200), (-5800,
    575,
    5860), (5800, -860, 5825)), 2, 0, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0387 : BasePool := (.node gPool6p62_pool62Part0385
    gPool6p62_pool62Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0388 : BasePool := (.node gPool6p62_pool62Part0384
    gPool6p62_pool62Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0389 : BasePool := (.leaf ⟨((3169, -4508, 6160), (7420,
    3385, -1340), (-1792, 6044, 5345)), 1, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0390 : BasePool := (.leaf ⟨((3169, 6160, -4508), (1792,
    -5345, -6044), (-7420, 1340, -3385)), 1, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0391 : BasePool := (.node gPool6p62_pool62Part0389
    gPool6p62_pool62Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0392 : BasePool := (.leaf ⟨((-8225, -140, -800), (556,
    -6905, -4508), (-592, -4540, 6881)), 1, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0393 : BasePool := (.leaf ⟨((-3335, -7340, -1820),
    (-5684,
    3745, -4688), (4988, -640, -6559)), 1, 3, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0394 : BasePool := (.node gPool6p62_pool62Part0392
    gPool6p62_pool62Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0395 : BasePool := (.node gPool6p62_pool62Part0391
    gPool6p62_pool62Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0396 : BasePool := (.node gPool6p62_pool62Part0388
    gPool6p62_pool62Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0397 : BasePool := (.leaf ⟨((-6647, 280, -4904), (-1960,
    7415, 3080), (4504, 3640, -5897)),
    1, 3, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0398 : BasePool := (.leaf ⟨((3335, 1820, 7340), (-4988,
    6559, 640), (-5684, -4688, 3745)), 1, 4,
    19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0399 : BasePool := (.node gPool6p62_pool62Part0397
    gPool6p62_pool62Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0400 : BasePool := (.leaf ⟨((4025, 3860, 6100), (3316,
    5215,
    -5488), (-6412, 5120, 991)), 2, 3,
    8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0401 : BasePool := (.leaf ⟨((2755, -7790, 190), (-7714,
    -2755, -1102), (1102, 190, -8189)), 1, 2, 0,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0402 : BasePool := (.node gPool6p62_pool62Part0400
    gPool6p62_pool62Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0403 : BasePool := (.node gPool6p62_pool62Part0399
    gPool6p62_pool62Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0404 : BasePool := (.leaf ⟨((-5695, -5860, -1240),
    (-1828,
    71, 8060), (-5704, 5828, -1345)),
    1, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0405 : BasePool := (.leaf ⟨((-1495, -6040, -5440), (-104,
    5545, -6128), (8128, -1040, -1079)), 1,
    3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0406 : BasePool := (.node gPool6p62_pool62Part0404
    gPool6p62_pool62Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0407 : BasePool := (.leaf ⟨((-1, -2920, -7732), (1432,
    7615,
    -2876), (8140, -1340, 505)), 1, 3,
    4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0408 : BasePool := (.leaf ⟨((-3871, -6940, -2272),
    (-5572,
    1145, 5996), (-4720, 4340, -5215)), 1, 3, 7,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0409 : BasePool := (.node gPool6p62_pool62Part0407
    gPool6p62_pool62Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0410 : BasePool := (.node gPool6p62_pool62Part0406
    gPool6p62_pool62Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0411 : BasePool := (.node gPool6p62_pool62Part0403
    gPool6p62_pool62Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0412 : BasePool := (.node gPool6p62_pool62Part0396
    gPool6p62_pool62Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0413 : BasePool := (.leaf ⟨((-3839, -5300, -5048),
    (-4852,
    -2425, 6236),
    (-5480, 5860, -1985)), 1, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0414 : BasePool := (.leaf ⟨((-6815, 1120, 4540), (-2320,
    -7777, -1564),
    (4060, -2564, 6727)), 1, 6, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0415 : BasePool := (.node gPool6p62_pool62Part0413
    gPool6p62_pool62Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0416 : BasePool := (.leaf ⟨((-5191, -6380, 812), (812,
    385,
    8216),
    (-6380, 5240, 385)), 3, 2, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0417 : BasePool := (.leaf ⟨((319, -7192, 4060), (8120,
    1015,
    1160), (-1508,
    3944, 7105)), 3, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0418 : BasePool := (.node gPool6p62_pool62Part0416
    gPool6p62_pool62Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0419 : BasePool := (.node gPool6p62_pool62Part0415
    gPool6p62_pool62Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0420 : BasePool := (.leaf ⟨((2785, 4540, -6320), (-580,
    6815, 4640),
    (7760, -1120, 2615)), 1, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0421 : BasePool := (.leaf ⟨((-265, -5960, 5720), (-4120,
    -4865, -5260),
    (7160, -3020, -2815)), 3, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0422 : BasePool := (.node gPool6p62_pool62Part0420
    gPool6p62_pool62Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0423 : BasePool := (.leaf ⟨((-6045, -1674, -5382),
    (-3510,
    7293,
    1674), (4410, 3510, -6045)), 0, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0424 : BasePool := (.leaf ⟨((-435, 4698, -6786), (-7290,
    -3405,
    -1890), (-3870, 5886, 4323)), 0, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0425 : BasePool := (.node gPool6p62_pool62Part0423
    gPool6p62_pool62Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0426 : BasePool := (.node gPool6p62_pool62Part0422
    gPool6p62_pool62Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0427 : BasePool := (.node gPool6p62_pool62Part0419
    gPool6p62_pool62Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0428 : BasePool := (.leaf ⟨((-3871, -2272,
    -6940), (-4720, -5215, 4340), (-5572, 5996, 1145)), 1, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0429 : BasePool := (.leaf ⟨((-1495, -5440,
    -6040), (8128, -1079, -1040), (-104, -6128, 5545)), 1, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0430 : BasePool := (.node gPool6p62_pool62Part0428
    gPool6p62_pool62Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0431 : BasePool := (.leaf ⟨((-1, -7732,
    -2920), (8140, 505, -1340), (1432, -2876, 7615)), 1, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0432 : BasePool := (.leaf ⟨((377, -7636, 3140),
    (-8236, -127, 680), (-580, -3160, -7615)), 1, 4, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0433 : BasePool := (.node gPool6p62_pool62Part0431
    gPool6p62_pool62Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0434 : BasePool := (.node gPool6p62_pool62Part0430
    gPool6p62_pool62Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0435 : BasePool := (.leaf ⟨((6815,
    -4540, -1120), (4060, 6727, -2564), (2320, 1564, 7777)), 1, 5, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0436 : BasePool := (.leaf ⟨((5191, -812,
    6380), (6380, -385, -5240), (812, 8216, 385)), 2, 1, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0437 : BasePool := (.node gPool6p62_pool62Part0435
    gPool6p62_pool62Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0438 : BasePool := (.leaf ⟨((185, -8140,
    1420), (6476, 1025, 5032), (-5132, 1000, 6401)), 2, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0439 : BasePool := (.leaf ⟨((3935, 7120, 1460),
    (-7232, 4001, -20), (-724, -1268, 8135)), 3, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0440 : BasePool := (.node gPool6p62_pool62Part0438
    gPool6p62_pool62Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0441 : BasePool := (.node gPool6p62_pool62Part0437
    gPool6p62_pool62Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0442 : BasePool := (.node gPool6p62_pool62Part0434
    gPool6p62_pool62Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0443 : BasePool := (.node gPool6p62_pool62Part0427
    gPool6p62_pool62Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0444 : BasePool := (.node gPool6p62_pool62Part0412
    gPool6p62_pool62Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0445 : BasePool := (.leaf ⟨((-5149, 6118, 2090), (-5510,
    -2755, -5510), (-3382, -4826, 5795)), 3, 1, 0,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0446 : BasePool := (.leaf ⟨((2755, -7790, -190), (-5510,
    -1805, -5890), (5510, 2090, -5795)), 2, 0, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0447 : BasePool := (.node gPool6p62_pool62Part0445
    gPool6p62_pool62Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0448 : BasePool := (.leaf ⟨((-575, 8200, 860), (5800,
    1015,
    -5800), (-5860, 200, -5825)), 2, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0449 : BasePool := (.leaf ⟨((65, 7420, -3640), (-8260,
    -65,
    -280), (-280, 3640, 7415)), 3, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0450 : BasePool := (.node gPool6p62_pool62Part0448
    gPool6p62_pool62Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0451 : BasePool := (.node gPool6p62_pool62Part0447
    gPool6p62_pool62Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0452 : BasePool := (.leaf ⟨((6909, 4230, -1638), (4410,
    -5565, 4230), (1062, -4410, -6909)), 0, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0453 : BasePool := (.leaf ⟨((-2547, 1350, 7746), (5046,
    6525, 522), (-6030, 4890, -2835)), 0, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0454 : BasePool := (.node gPool6p62_pool62Part0452
    gPool6p62_pool62Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0455 : BasePool := (.leaf ⟨((2547, -7746, -1350), (-6030,
    -2835, 4890), (-5046, -522, -6525)), 0, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0456 : BasePool := (.leaf ⟨((-1053, -2946, -7650), (8190,
    -45, -1110), (354, -7722, 2925)), 0, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0457 : BasePool := (.node gPool6p62_pool62Part0455
    gPool6p62_pool62Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0458 : BasePool := (.node gPool6p62_pool62Part0454
    gPool6p62_pool62Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0459 : BasePool := (.node gPool6p62_pool62Part0451
    gPool6p62_pool62Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0460 : BasePool := (.leaf ⟨((3655, 4540, 5860), (-4292,
    -4031, 5800), (6044, -5608, 575)),
    1, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0461 : BasePool := (.leaf ⟨((3655, 5860, 4540), (-6044,
    -575, 5608), (4292, -5800, 4031)), 1, 2,
    17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0462 : BasePool := (.node gPool6p62_pool62Part0460
    gPool6p62_pool62Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0463 : BasePool := (.leaf ⟨((-4295, 3940, 5860), (5564,
    -2335, 5648), (4348, 6880, -1439)), 1,
    3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0464 : BasePool := (.leaf ⟨((-4553, 160, -6896), (-4640,
    -6185, 2920), (-5104, 5480, 3497)), 1, 3,
    16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0465 : BasePool := (.node gPool6p62_pool62Part0463
    gPool6p62_pool62Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0466 : BasePool := (.node gPool6p62_pool62Part0462
    gPool6p62_pool62Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0467 : BasePool := (.leaf ⟨((-3335, 580, 7540), (2948,
    -7489, 1880), (6964, 3448,
    2815)), 1, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0468 : BasePool := (.leaf ⟨((1849, -5660, 5732), (-6268,
    -4705, -2624), (5060, -3760,
    -5345)), 2, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0469 : BasePool := (.node gPool6p62_pool62Part0467
    gPool6p62_pool62Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0470 : BasePool := (.leaf ⟨((3385, -1340, -7420), (6044,
    5345, 1792), (4508,
    -6160, 3169)), 2, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0471 : BasePool := (.leaf ⟨((-2311, -7900, 748), (4252,
    -575, 7064), (-6700, 2360,
    4225)), 2, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0472 : BasePool := (.node gPool6p62_pool62Part0470
    gPool6p62_pool62Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0473 : BasePool := (.node gPool6p62_pool62Part0469
    gPool6p62_pool62Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0474 : BasePool := (.node gPool6p62_pool62Part0466
    gPool6p62_pool62Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0475 : BasePool := (.node gPool6p62_pool62Part0459
    gPool6p62_pool62Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0476 : BasePool := (.leaf ⟨((3385, -7420, -1340), (4508,
    3169, -6160), (6044, 1792, 5345)), 3, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0477 : BasePool := (.leaf ⟨((3583, -844, -7400), (5044,
    -5767,
    3100), (-5480, -5860, -1985)), 3, 4, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0478 : BasePool := (.node gPool6p62_pool62Part0476
    gPool6p62_pool62Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0479 : BasePool := (.leaf ⟨((1015, 8120, -1160), (5800,
    -1537, -5684), (-5800, -116, -5887)), 3, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0480 : BasePool := (.leaf ⟨((5795, 2090, -5510), (3686,
    -7315, 1102), (-4598, -3230, -6061)), 2, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0481 : BasePool := (.node gPool6p62_pool62Part0479
    gPool6p62_pool62Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0482 : BasePool := (.node gPool6p62_pool62Part0478
    gPool6p62_pool62Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0483 : BasePool := (.leaf ⟨((-1485, -8130,
    90), (-5634, 963, -5970), (5862, -1134, -5715)), 0, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0484 : BasePool := (.leaf ⟨((2349, 2610, 7482),
    (6510, -5085, -270), (4518, 5970, -3501)), 0, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0485 : BasePool := (.node gPool6p62_pool62Part0483
    gPool6p62_pool62Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0486 : BasePool := (.leaf ⟨((3789, 6510, 3402),
    (-1890, -2835, 7530), (7098, -4230, 189)), 0, 2, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0487 : BasePool := (.leaf ⟨((2547, -6030, -5046),
    (-7746, -2835, -522), (-1350, 4890, -6525)), 0, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0488 : BasePool := (.node gPool6p62_pool62Part0486
    gPool6p62_pool62Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0489 : BasePool := (.node gPool6p62_pool62Part0485
    gPool6p62_pool62Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0490 : BasePool := (.node gPool6p62_pool62Part0482
    gPool6p62_pool62Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0491 : BasePool := (.leaf ⟨((-819, 1242, 8130), (-7158,
    -4131, -90), (4050, -7050, 1485)), 0, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0492 : BasePool := (.leaf ⟨((-65,
    280, 8260), (3752, 7361, -220), (-7364, 3748, -185)), 1, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0493 : BasePool := (.node gPool6p62_pool62Part0491
    gPool6p62_pool62Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0494 : BasePool := (.leaf ⟨((7937,
    1460, 1784), (-1420, 8135, -340), (-1816, 20, 8063)), 1, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0495 : BasePool := (.leaf ⟨((-4831, -6292,
    -2320), (3380, 185, -7540), (5792, -5356, 2465)), 1, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0496 : BasePool := (.node gPool6p62_pool62Part0494
    gPool6p62_pool62Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0497 : BasePool := (.node gPool6p62_pool62Part0493
    gPool6p62_pool62Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0498 : BasePool := (.leaf ⟨((-1505, 2992, -7556), (7040,
    4319, 308), (4060, -6380, -3335)), 1, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0499 : BasePool := (.leaf ⟨((-6559, -3280, -3812), (2912,
    -7585, 1516), (-4100, -140, 7175)), 2, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0500 : BasePool := (.node gPool6p62_pool62Part0498
    gPool6p62_pool62Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0501 : BasePool := (.leaf ⟨((5953, -4760, -3196), (4760,
    1535, 6580), (-3196, -6580, 3847)), 2, 2, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0502 : BasePool := (.leaf ⟨((-479, 1420, -8128), (-428,
    -8135, -1396), (-8240, 340, 545)), 2, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0503 : BasePool := (.node gPool6p62_pool62Part0501
    gPool6p62_pool62Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0504 : BasePool := (.node gPool6p62_pool62Part0500
    gPool6p62_pool62Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0505 : BasePool := (.node gPool6p62_pool62Part0497
    gPool6p62_pool62Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0506 : BasePool := (.node gPool6p62_pool62Part0490
    gPool6p62_pool62Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0507 : BasePool := (.node gPool6p62_pool62Part0475
    gPool6p62_pool62Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0508 : BasePool := (.node gPool6p62_pool62Part0444
    gPool6p62_pool62Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0509 : BasePool := (.node gPool6p62_pool62Part0381
    gPool6p62_pool62Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p62_pool62Part0510 : BasePool := (.node gPool6p62_pool62Part0254
    gPool6p62_pool62Part0509)

/-- Generated certificate root. -/
noncomputable def pool62 : BasePool := gPool6p62_pool62Part0510

theorem pool62_ok : poolValid 19 29 dirs19 dirs29 pool62 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
