/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p2 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool2` for the quad geo pool6p2 case. -/
noncomputable abbrev gPool6p2_pool2_part_0000 : BasePool := (.leaf ⟨((-7175, 140, -4100), (-4084,
    -1025, 7112), (-388, 8200, 959)), 3, 3, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0001 : BasePool := (.leaf ⟨((7777, -2320, 1564), (1120,
    6815,
    4540), (-2564, -4060, 6727)), 3, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0002 : BasePool := (.node gPool6p2_pool2_part_0000
    gPool6p2_pool2_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0003 : BasePool := (.leaf ⟨((-6569, 4400, -2408), (-5008,
    -5975, 2744), (-280, 3640, 7415)), 3, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0004 : BasePool := (.leaf ⟨((-5879, 5480, -1928), (-5272,
    -6185,
    -1504), (-2440, 160, 7895)), 3, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0005 : BasePool := (.node gPool6p2_pool2_part_0003
    gPool6p2_pool2_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0006 : BasePool := (.node gPool6p2_pool2_part_0002
    gPool6p2_pool2_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0007 : BasePool := (.leaf ⟨((-5335, -4640, 4280),
    (6304, -3625, 3928), (-328, 5800, 5879)), 3, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0008 : BasePool := (.leaf ⟨((5945, 4060, -4060), (-3556,
    -1985, -7192), (-4508, 6920, 319)), 3, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0009 : BasePool := (.node gPool6p2_pool2_part_0007
    gPool6p2_pool2_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0010 : BasePool := (.leaf ⟨((3641, 340, 7412), (7412,
    -545, -3616), (340, 8240, -545)), 3, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0011 : BasePool := (.leaf ⟨((7895, 2440, -160), (-904,
    3415,
    7472), (2272, -7120, 3529)), 3, 3, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0012 : BasePool := (.node gPool6p2_pool2_part_0010
    gPool6p2_pool2_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0013 : BasePool := (.node gPool6p2_pool2_part_0009
    gPool6p2_pool2_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0014 : BasePool := (.node gPool6p2_pool2_part_0006
    gPool6p2_pool2_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0015 : BasePool := (.leaf ⟨((-7801, 1420,
    -2332), (-2668, -2465, 7424), (580, 7760, 2785)), 3, 3, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0016 : BasePool := (.leaf ⟨((4729, -3100, 6028),
    (-6628, -575, 4904), (-1420, -7640, -2815)), 3, 3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0017 : BasePool := (.node gPool6p2_pool2_part_0015
    gPool6p2_pool2_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0018 : BasePool := (.leaf ⟨((5855, 3760,
    4460), (5216, -545, -6388), (-2612, 7340, -2759)), 3, 3, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0019 : BasePool := (.leaf ⟨((7337, 3760, 584),
    (2320, -3415, -7160), (-3016, 6520, -4087)), 3, 3, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0020 : BasePool := (.node gPool6p2_pool2_part_0018
    gPool6p2_pool2_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0021 : BasePool := (.node gPool6p2_pool2_part_0017
    gPool6p2_pool2_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0022 : BasePool := (.leaf ⟨((7225,
    3860, -1100), (116, -2465, -7888), (-4012, 6880, -2209)), 3, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0023 : BasePool := (.leaf ⟨((1705, 7160,
    3760), (1784, 3415, -7312), (-7888, 2320, -841)), 3, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0024 : BasePool := (.node gPool6p2_pool2_part_0022
    gPool6p2_pool2_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0025 : BasePool := (.leaf ⟨((6847, -2500,
    -3896), (-4540, -4985, -4780), (-904, 6100, -5503)), 3, 3, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0026 : BasePool := (.leaf ⟨((4729, -1420,
    6628), (6028, -2815, -4904), (3100, 7640, -575)), 3, 3, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0027 : BasePool := (.node gPool6p2_pool2_part_0025
    gPool6p2_pool2_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0028 : BasePool := (.node gPool6p2_pool2_part_0024
    gPool6p2_pool2_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0029 : BasePool := (.node gPool6p2_pool2_part_0021
    gPool6p2_pool2_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0030 : BasePool := (.node gPool6p2_pool2_part_0014
    gPool6p2_pool2_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0031 : BasePool := (.leaf ⟨((4865, -3020, 5960), (-6452,
    -4039, 3220), (1736, -6548, -4735)), 3, 4, 1,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0032 : BasePool := (.leaf ⟨((2495, 6040, 5060), (232, 5249,
    -6380), (-7876, 2068, 1415)), 3, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0033 : BasePool := (.node gPool6p2_pool2_part_0031
    gPool6p2_pool2_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0034 : BasePool := (.leaf ⟨((-7745, 2360, 1660), (232,
    5249,
    -6380), (-2876, -5932, -4985)), 3, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0035 : BasePool := (.leaf ⟨((-4103, -6796, -2300), (5996,
    -4703, 3200), (-3940, -80, 7265)), 3, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0036 : BasePool := (.node gPool6p2_pool2_part_0034
    gPool6p2_pool2_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0037 : BasePool := (.node gPool6p2_pool2_part_0033
    gPool6p2_pool2_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0038 : BasePool := (.leaf ⟨((-4031, -892, -7160), (-580,
    -8135, 1340), (-7192, 1156, 3905)), 3, 4,
    6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0039 : BasePool := (.leaf ⟨((4255, -4540, 5440), (-932,
    -6649,
    -4820), (7024, 1868, -3935)), 3, 4, 7,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0040 : BasePool := (.node gPool6p2_pool2_part_0038
    gPool6p2_pool2_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0041 : BasePool := (.leaf ⟨((7945, -1960, -1160), (872,
    -1271,
    8120), (-2104, -7928, -1015)), 3, 4,
    8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0042 : BasePool := (.leaf ⟨((-6905, 4340, -1340), (-3052,
    -6239, -4480), (-3364, -3248, 6815)), 3, 4, 8,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0043 : BasePool := (.node gPool6p2_pool2_part_0041
    gPool6p2_pool2_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0044 : BasePool := (.node gPool6p2_pool2_part_0040
    gPool6p2_pool2_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0045 : BasePool := (.node gPool6p2_pool2_part_0037
    gPool6p2_pool2_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0046 : BasePool := (.leaf ⟨((5945, 5740, 140), (812, -641,
    -8200), (-5684, 5912,
    -1025)), 3, 4, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0047 : BasePool := (.leaf ⟨((5417, -1856, 5960), (-4544,
    -6583, 2080), (4280, -4640,
    -5335)), 3, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0048 : BasePool := (.node gPool6p2_pool2_part_0046
    gPool6p2_pool2_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0049 : BasePool := (.leaf ⟨((2057, 4024, 6920), (7624,
    1193,
    -2960), (-2440, 7120,
    -3415)), 3, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0050 : BasePool := (.leaf ⟨((4151, 5632, 4400), (7040,
    -2345,
    -3640), (-1232, 5576,
    -5975)), 3, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0051 : BasePool := (.node gPool6p2_pool2_part_0049
    gPool6p2_pool2_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0052 : BasePool := (.node gPool6p2_pool2_part_0048
    gPool6p2_pool2_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0053 : BasePool := (.leaf ⟨((-7295, 3860, -440), (-1172,
    -3079, -7580),
    (-3704, -6628, 3265)), 3, 4, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0054 : BasePool := (.leaf ⟨((-3713, -3016, -6740), (-7384,
    1537, 3380),
    (20, 7540, -3385)), 3, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0055 : BasePool := (.node gPool6p2_pool2_part_0053
    gPool6p2_pool2_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0056 : BasePool := (.leaf ⟨((1289, 3448, 7400), (4280,
    -6665,
    2360),
    (6952, 3464, -2825)), 3, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0057 : BasePool := (.leaf ⟨((4865, 5080, 4340), (-5288,
    6209,
    -1340),
    (-4084, -1988, 6905)), 3, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0058 : BasePool := (.node gPool6p2_pool2_part_0056
    gPool6p2_pool2_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0059 : BasePool := (.node gPool6p2_pool2_part_0055
    gPool6p2_pool2_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0060 : BasePool := (.node gPool6p2_pool2_part_0052
    gPool6p2_pool2_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0061 : BasePool := (.node gPool6p2_pool2_part_0045
    gPool6p2_pool2_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0062 : BasePool := (.node gPool6p2_pool2_part_0030
    gPool6p2_pool2_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0063 : BasePool := (.leaf ⟨((1705,
    7160, 3760), (8072, -1271, -1240), (-496, 3928, -7255)), 3, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0064 : BasePool := (.leaf ⟨((-6815, -580,
    -4640), (-4388, -2041, 6700), (-1616, 7988, 1375)), 3, 4, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0065 : BasePool := (.node gPool6p2_pool2_part_0063
    gPool6p2_pool2_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0066 : BasePool := (.leaf ⟨((6905,
    2260, -3940), (2612, -7841, 80), (-3716, -1312, -7265)), 3, 4, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0067 : BasePool := (.leaf ⟨((-1537, 3016,
    -7540), (-3016, 6913, 3380), (7540, 3380, -185)), 3, 4, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0068 : BasePool := (.node gPool6p2_pool2_part_0066
    gPool6p2_pool2_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0069 : BasePool := (.node gPool6p2_pool2_part_0065
    gPool6p2_pool2_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0070 : BasePool := (.leaf ⟨((7585, -1516, -2912), (-140,
    7175,
    -4100), (3280, 3812, 6559)), 3, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0071 : BasePool := (.leaf ⟨((-2785, 160, -7780), (7760,
    673,
    -2764), (580, -8236, -377)), 3, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0072 : BasePool := (.node gPool6p2_pool2_part_0070
    gPool6p2_pool2_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0073 : BasePool := (.leaf ⟨((-5215, -5120, 3860), (4720,
    -6433, -2156), (4340, 844, 6983)), 3, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0074 : BasePool := (.leaf ⟨((-6335, -4036, 3448), (1540,
    -6535, -4820), (5080, -3052, 5761)), 3, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0075 : BasePool := (.node gPool6p2_pool2_part_0073
    gPool6p2_pool2_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0076 : BasePool := (.node gPool6p2_pool2_part_0072
    gPool6p2_pool2_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0077 : BasePool := (.node gPool6p2_pool2_part_0069
    gPool6p2_pool2_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0078 : BasePool := (.leaf ⟨((3455, 7468, 776), (-2260,
    1849,
    -7732), (-7160, 3020, 2815)), 3, 6, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0079 : BasePool := (.leaf ⟨((-8135, 20, -1460), (340, 8063,
    -1784), (1420, -1816, -7937)), 3, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0080 : BasePool := (.node gPool6p2_pool2_part_0078
    gPool6p2_pool2_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0081 : BasePool := (.leaf ⟨((8135, -1124, 932), (860, -575,
    -8200), (1180, 8168, -449)), 3, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0082 : BasePool := (.leaf ⟨((-6215, 2540, -4820), (-5260,
    -4703, 4304), (-1420, 6304, 5153)), 3, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0083 : BasePool := (.node gPool6p2_pool2_part_0081
    gPool6p2_pool2_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0084 : BasePool := (.node gPool6p2_pool2_part_0080
    gPool6p2_pool2_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0085 : BasePool := (.leaf ⟨((3335, 676, 7532), (-4060,
    7105,
    1160), (-6380, -4168, 3199)), 3, 6,
    10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0086 : BasePool := (.leaf ⟨((-5545, -4208, -4456), (-3760,
    7081, -2008), (4840, 680, -6665)), 3, 6, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0087 : BasePool := (.node gPool6p2_pool2_part_0085
    gPool6p2_pool2_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0088 : BasePool := (.leaf ⟨((-3455, -6952, 2836), (7160,
    -2111, 3548), (-2260, 3940, 6905)), 3, 6,
    13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0089 : BasePool := (.leaf ⟨((6535, -3052, 4036), (4820,
    5761,
    -3448), (-1540, 5080, 6335)), 3, 6, 16,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0090 : BasePool := (.node gPool6p2_pool2_part_0088
    gPool6p2_pool2_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0091 : BasePool := (.node gPool6p2_pool2_part_0087
    gPool6p2_pool2_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0092 : BasePool := (.node gPool6p2_pool2_part_0084
    gPool6p2_pool2_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0093 : BasePool := (.node gPool6p2_pool2_part_0077
    gPool6p2_pool2_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0094 : BasePool := (.leaf ⟨((-1495, -104, -8128), (-6040,
    5545, 1040), (5440,
    6128, -1079)), 3, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0095 : BasePool := (.leaf ⟨((8105, -368, -1576), (1040,
    7351,
    3632), (1240, -3760,
    7255)), 3, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0096 : BasePool := (.node gPool6p2_pool2_part_0094
    gPool6p2_pool2_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0097 : BasePool := (.leaf ⟨((-6335, -5080, 1540), (4840,
    -4543, 4924), (-2180,
    4676, 6457)), 3, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0098 : BasePool := (.leaf ⟨((-1735, -1700, -7900), (-7900,
    -1343, 2024), (-1700,
    7976, -1343)), 3, 6, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0099 : BasePool := (.node gPool6p2_pool2_part_0097
    gPool6p2_pool2_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0100 : BasePool := (.node gPool6p2_pool2_part_0096
    gPool6p2_pool2_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0101 : BasePool := (.leaf ⟨((-2785, -6980, 3440), (7580,
    -1607,
    2876), (-1760, 4124, 6943)), 3, 6, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0102 : BasePool := (.leaf ⟨((4985, 6100, -2500), (-4780,
    5503,
    3896),
    (4540, -904, 6847)), 3, 6, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0103 : BasePool := (.node gPool6p2_pool2_part_0101
    gPool6p2_pool2_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0104 : BasePool := (.leaf ⟨((8265, 0, 0), (0, 8265, 0), (0,
    0,
    8265)), 0, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0105 : BasePool := (.leaf ⟨((-435, 7830, 2610), (7830,
    -435,
    2610), (2610, 2610, -7395)), 0,
    0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0106 : BasePool := (.node gPool6p2_pool2_part_0104
    gPool6p2_pool2_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0107 : BasePool := (.node gPool6p2_pool2_part_0103
    gPool6p2_pool2_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0108 : BasePool := (.node gPool6p2_pool2_part_0100
    gPool6p2_pool2_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0109 : BasePool := (.leaf ⟨((-7395, -2610, 2610), (-2610,
    -435, -7830), (2610,
    -7830, -435)), 0, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0110 : BasePool := (.leaf ⟨((-6061, 5510, 1102), (-1102,
    -2755, 7714), (5510, 5510,
    2755)), 2, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0111 : BasePool := (.node gPool6p2_pool2_part_0109
    gPool6p2_pool2_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0112 : BasePool := (.leaf ⟨((5985, 0, 5700), (0, -8265, 0),
    (5700, 0, -5985)), 0, 0,
    0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0113 : BasePool := (.leaf ⟨((855, -4560, -6840), (-4560,
    -5985, 3420), (-6840, 3420, -3135)), 0, 0, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0114 : BasePool := (.node gPool6p2_pool2_part_0112
    gPool6p2_pool2_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0115 : BasePool := (.node gPool6p2_pool2_part_0111
    gPool6p2_pool2_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0116 : BasePool := (.leaf ⟨((2465, -7540, -2320), (-6380,
    -3335, 4060), (-4640, 580,
    -6815)), 1, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0117 : BasePool := (.leaf ⟨((-6815, -4640, 580), (-2320,
    2465,
    -7540), (4060, -6380,
    -3335)), 1, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0118 : BasePool := (.node gPool6p2_pool2_part_0116
    gPool6p2_pool2_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0119 : BasePool := (.leaf ⟨((6815, -4060, 2320), (580,
    -3335,
    -7540), (4640, 6380,
    -2465)), 2, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0120 : BasePool := (.leaf ⟨((-6525, 2610, -4350), (522,
    7395,
    3654), (5046, 2610, -6003)),
    0, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0121 : BasePool := (.node gPool6p2_pool2_part_0119
    gPool6p2_pool2_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0122 : BasePool := (.node gPool6p2_pool2_part_0118
    gPool6p2_pool2_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0123 : BasePool := (.node gPool6p2_pool2_part_0115
    gPool6p2_pool2_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0124 : BasePool := (.node gPool6p2_pool2_part_0108
    gPool6p2_pool2_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0125 : BasePool := (.node gPool6p2_pool2_part_0093
    gPool6p2_pool2_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0126 : BasePool := (.node gPool6p2_pool2_part_0062
    gPool6p2_pool2_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0127 : BasePool := (.leaf ⟨((-6525, -1914, 4698),
    (-4350, -1827, -6786), (2610, -7830, 435)), 0, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0128 : BasePool := (.leaf ⟨((435, 6786, 4698), (-7830,
    1827, -1914), (-2610, -4350, 6525)), 0, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0129 : BasePool := (.node gPool6p2_pool2_part_0127
    gPool6p2_pool2_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0130 : BasePool := (.leaf ⟨((1235, -6650, -4750),
    (4750, -3325, 5890), (-6650, -3610, 3325)), 3, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0131 : BasePool := (.leaf ⟨((7315, 3230, -2090), (-3610,
    7315, -1330), (1330, 2090, 7885)), 3, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0132 : BasePool := (.node gPool6p2_pool2_part_0130
    gPool6p2_pool2_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0133 : BasePool := (.node gPool6p2_pool2_part_0129
    gPool6p2_pool2_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0134 : BasePool := (.leaf ⟨((7315, 2090, -3230),
    (-1330, 7885, 2090), (3610, -1330, 7315)), 3, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0135 : BasePool := (.leaf ⟨((-6525, 4350, -2610), (1914,
    -1827, -7830), (-4698, -6786, 435)), 0, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0136 : BasePool := (.node gPool6p2_pool2_part_0134
    gPool6p2_pool2_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0137 : BasePool := (.leaf ⟨((7315, 3610, 1330),
    (-3230, 7315, -2090), (-2090, 1330, 7885)), 1, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0138 : BasePool := (.leaf ⟨((2755, -5510, -5510), (190,
    -5795, 5890), (-7790, -2090, -1805)), 1, 0, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0139 : BasePool := (.node gPool6p2_pool2_part_0137
    gPool6p2_pool2_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0140 : BasePool := (.node gPool6p2_pool2_part_0136
    gPool6p2_pool2_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0141 : BasePool := (.node gPool6p2_pool2_part_0133
    gPool6p2_pool2_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0142 : BasePool := (.leaf ⟨((7885,
    -2090, -1330), (1330, 7315, -3610), (2090, 3230, 7315)), 2, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0143 : BasePool := (.leaf ⟨((7315, 3610,
    -1330), (-3230, 7315, 2090), (2090, -1330, 7885)), 2, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0144 : BasePool := (.node gPool6p2_pool2_part_0142
    gPool6p2_pool2_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0145 : BasePool := (.leaf ⟨((3325,
    -6650, -3610), (-4750, 1235, -6650), (5890, 4750, -3325)), 2, 0, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0146 : BasePool := (.leaf ⟨((3591, 4788,
    -5700), (-6612, 4959, 0), (3420, 4560, 5985)), 0, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0147 : BasePool := (.node gPool6p2_pool2_part_0145
    gPool6p2_pool2_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0148 : BasePool := (.node gPool6p2_pool2_part_0144
    gPool6p2_pool2_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0149 : BasePool := (.leaf ⟨((-4959,
    4788, 4560), (-6612, -3591, -3420), (0, -5700, 5985)), 0, 1, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0150 : BasePool := (.leaf ⟨((-855, -456,
    8208), (6840, -4617, 456), (4560, 6840, 855)), 0, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0151 : BasePool := (.node gPool6p2_pool2_part_0149
    gPool6p2_pool2_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0152 : BasePool := (.leaf ⟨((-3135, -3420,
    6840), (7524, -57, 3420), (-1368, 7524, 3135)), 0, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0153 : BasePool := (.leaf ⟨((-4959, 4560, -4788),
    (0, 5985, 5700), (6612, 3420, -3591)), 0, 3, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0154 : BasePool := (.node gPool6p2_pool2_part_0152
    gPool6p2_pool2_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0155 : BasePool := (.node gPool6p2_pool2_part_0151
    gPool6p2_pool2_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0156 : BasePool := (.node gPool6p2_pool2_part_0148
    gPool6p2_pool2_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0157 : BasePool := (.node gPool6p2_pool2_part_0141
    gPool6p2_pool2_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0158 : BasePool := (.leaf ⟨((3135, -1368, -7524), (6840,
    -3135, 3420), (-3420, -7524, -57)), 0, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0159 : BasePool := (.leaf ⟨((-5985, -3420, -4560), (5700,
    -3591, -4788), (0, -6612, 4959)), 0, 5, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0160 : BasePool := (.node gPool6p2_pool2_part_0158
    gPool6p2_pool2_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0161 : BasePool := (.leaf ⟨((-7239, 2052, -3420), (2052,
    -4161, -6840), (-3420, -6840, 3135)), 0, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0162 : BasePool := (.leaf ⟨((-855, 456, 8208), (-6840,
    -4617,
    -456), (4560, -6840, 855)), 0, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0163 : BasePool := (.node gPool6p2_pool2_part_0161
    gPool6p2_pool2_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0164 : BasePool := (.node gPool6p2_pool2_part_0160
    gPool6p2_pool2_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0165 : BasePool := (.leaf ⟨((5985, 1596, -5472), (3420,
    -7353,
    1596), (-4560, -3420, -5985)), 0, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0166 : BasePool := (.leaf ⟨((5191, -4060, 4988), (-812,
    5945,
    5684), (-6380, -4060, 3335)), 4, 2, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0167 : BasePool := (.node gPool6p2_pool2_part_0165
    gPool6p2_pool2_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0168 : BasePool := (.leaf ⟨((3335, 4060, -6380), (5684,
    -5945,
    -812), (-4988, -4060, -5191)), 4, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0169 : BasePool := (.leaf ⟨((1537, -7540, -3016), (-7540,
    -2465, 2320), (-3016, 2320, -7337)), 4, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0170 : BasePool := (.node gPool6p2_pool2_part_0168
    gPool6p2_pool2_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0171 : BasePool := (.node gPool6p2_pool2_part_0167
    gPool6p2_pool2_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0172 : BasePool := (.node gPool6p2_pool2_part_0164
    gPool6p2_pool2_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0173 : BasePool := (.leaf ⟨((6815, 2320, 4060), (-3248,
    7511,
    1160), (-3364, -2552, 7105)), 4, 1,
    5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0174 : BasePool := (.leaf ⟨((7511, -2552, 2320), (-1160,
    -7105, -4060), (3248, 3364, -6815)), 4, 1, 7,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0175 : BasePool := (.node gPool6p2_pool2_part_0173
    gPool6p2_pool2_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0176 : BasePool := (.leaf ⟨((-8033, 1856, -580), (-1856,
    -6583, 4640), (580, 4640, 6815)), 4, 1, 18,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0177 : BasePool := (.leaf ⟨((6815, 580, -4640), (-4292,
    4031,
    -5800), (1856, 7192, 3625)), 4, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0178 : BasePool := (.node gPool6p2_pool2_part_0176
    gPool6p2_pool2_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0179 : BasePool := (.node gPool6p2_pool2_part_0175
    gPool6p2_pool2_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0180 : BasePool := (.leaf ⟨((-4553, -4640, 5104), (4640,
    2465,
    6380), (-5104, 6380, 1247)), 1, 3,
    4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0181 : BasePool := (.leaf ⟨((1015, -1160, -8120), (-3944,
    7105, -1508), (7192, 4060, 319)), 1, 3, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0182 : BasePool := (.node gPool6p2_pool2_part_0180
    gPool6p2_pool2_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0183 : BasePool := (.leaf ⟨((3335, -580, -7540), (-2668,
    -7801, -580), (-7076, 2668, -3335)), 1, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0184 : BasePool := (.leaf ⟨((-5249, -5800, 2668), (232,
    -3625,
    -7424), (6380, -4640, 2465)), 3, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0185 : BasePool := (.node gPool6p2_pool2_part_0183
    gPool6p2_pool2_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0186 : BasePool := (.node gPool6p2_pool2_part_0182
    gPool6p2_pool2_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0187 : BasePool := (.node gPool6p2_pool2_part_0179
    gPool6p2_pool2_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0188 : BasePool := (.node gPool6p2_pool2_part_0172
    gPool6p2_pool2_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0189 : BasePool := (.node gPool6p2_pool2_part_0157
    gPool6p2_pool2_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0190 : BasePool := (.leaf ⟨((1247, -6380, -5104), (6380,
    -2465, 4640), (-5104,
    -4640, 4553)), 3, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0191 : BasePool := (.leaf ⟨((6815, -4640, -580), (-1856,
    -3625, 7192), (-4292, -5800,
    -4031)), 3, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0192 : BasePool := (.node gPool6p2_pool2_part_0190
    gPool6p2_pool2_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0193 : BasePool := (.leaf ⟨((-377, 3364, 7540), (8236,
    -377,
    580), (580, 7540,
    -3335)), 1, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0194 : BasePool := (.leaf ⟨((-7801, -2668, -580), (-580,
    3335,
    -7540), (2668, -7076,
    -3335)), 1, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0195 : BasePool := (.node gPool6p2_pool2_part_0193
    gPool6p2_pool2_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0196 : BasePool := (.node gPool6p2_pool2_part_0192
    gPool6p2_pool2_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0197 : BasePool := (.leaf ⟨((-4031, 7192, 580), (-5800,
    -3625,
    4640),
    (4292, 1856, 6815)), 1, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0198 : BasePool := (.leaf ⟨((7511, 3248, 1160), (-2320,
    6815,
    -4060), (-2552,
    3364, 7105)), 1, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0199 : BasePool := (.node gPool6p2_pool2_part_0197
    gPool6p2_pool2_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0200 : BasePool := (.leaf ⟨((6815, 4640, 580), (1856,
    -3625,
    7192), (4292,
    -5800, -4031)), 2, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0201 : BasePool := (.leaf ⟨((3335, -4060, -6380), (-5684,
    -5945, 812), (-4988,
    4060, -5191)), 2, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0202 : BasePool := (.node gPool6p2_pool2_part_0200
    gPool6p2_pool2_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0203 : BasePool := (.node gPool6p2_pool2_part_0199
    gPool6p2_pool2_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0204 : BasePool := (.node gPool6p2_pool2_part_0196
    gPool6p2_pool2_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0205 : BasePool := (.leaf ⟨((6815, -2320, 4060), (2320,
    -4553, -6496), (4060, 6496, -3103)), 2, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0206 : BasePool := (.leaf ⟨((-6815, -4292, 1856), (-580,
    4031,
    7192), (-4640, 5800, -3625)), 2, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0207 : BasePool := (.node gPool6p2_pool2_part_0205
    gPool6p2_pool2_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0208 : BasePool := (.leaf ⟨((1015, 7192, 3944), (8120,
    -319,
    -1508), (-1160, 4060, -7105)), 2, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0209 : BasePool := (.leaf ⟨((6815, 4640, 580), (4640,
    -6583,
    -1856),
    (-580, 1856, -8033)), 2, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0210 : BasePool := (.node gPool6p2_pool2_part_0208
    gPool6p2_pool2_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0211 : BasePool := (.node gPool6p2_pool2_part_0207
    gPool6p2_pool2_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0212 : BasePool := (.leaf ⟨((-6815, 4292, -1856), (580,
    4031,
    7192), (4640, 5800, -3625)), 3, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0213 : BasePool := (.leaf ⟨((6815, 2320, -4060), (-2320,
    -4553, -6496),
    (-4060, 6496, -3103)), 3, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0214 : BasePool := (.node gPool6p2_pool2_part_0212
    gPool6p2_pool2_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0215 : BasePool := (.leaf ⟨((-3625, -232, 7424), (5800,
    -5249,
    2668),
    (4640, 6380, 2465)), 1, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0216 : BasePool := (.leaf ⟨((-4553, 6496, -2320), (6496,
    3103,
    -4060), (-2320,
    -4060, -6815)), 2, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0217 : BasePool := (.node gPool6p2_pool2_part_0215
    gPool6p2_pool2_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0218 : BasePool := (.node gPool6p2_pool2_part_0214
    gPool6p2_pool2_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0219 : BasePool := (.node gPool6p2_pool2_part_0211
    gPool6p2_pool2_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0220 : BasePool := (.node gPool6p2_pool2_part_0204
    gPool6p2_pool2_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0221 : BasePool := (.leaf ⟨((-3335, 5684, -4988),
    (-4060, -5945, -4060), (-6380, 812, 5191)), 3, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0222 : BasePool := (.leaf ⟨((5085, 5370, -3690), (-5970,
    5715, 90), (2610, 2610, 7395)), 0, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0223 : BasePool := (.node gPool6p2_pool2_part_0221
    gPool6p2_pool2_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0224 : BasePool := (.leaf ⟨((5715, -5370, -2610), (-5970,
    -5085, -2610), (90, 3690, -7395)), 0, 0, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0225 : BasePool := (.leaf ⟨((-7725, -2610, 1350), (-1350,
    6525,
    4890), (-2610, 4350, -6525)), 0, 0, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0226 : BasePool := (.node gPool6p2_pool2_part_0224
    gPool6p2_pool2_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0227 : BasePool := (.node gPool6p2_pool2_part_0223
    gPool6p2_pool2_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0228 : BasePool := (.leaf ⟨((-1725, 6390, 4950),
    (7650, 2925, -1110), (-2610, 4350, -6525)), 0, 0, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0229 : BasePool := (.leaf ⟨((3885, -7290, 270), (4590,
    2205, -6510), (5670, 3210, 5085)), 0, 0, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0230 : BasePool := (.node gPool6p2_pool2_part_0228
    gPool6p2_pool2_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0231 : BasePool := (.leaf ⟨((3405, 1890, -7290), (7290,
    -2835, 2670), (-1890, -7530, -2835)), 0, 0, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0232 : BasePool := (.leaf ⟨((-2465, -4640, 6380), (4640,
    4553, 5104), (-6380, 5104, 1247)), 2, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0233 : BasePool := (.node gPool6p2_pool2_part_0231
    gPool6p2_pool2_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0234 : BasePool := (.node gPool6p2_pool2_part_0230
    gPool6p2_pool2_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0235 : BasePool := (.node gPool6p2_pool2_part_0227
    gPool6p2_pool2_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0236 : BasePool := (.leaf ⟨((435, 2610,
    7830), (-7290, -3555, 1590), (3870, -6990, 2115)), 0, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0237 : BasePool := (.leaf ⟨((6815, 1856, -4292),
    (4640, -3625, 5800), (-580, -7192, -4031)), 2, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0238 : BasePool := (.node gPool6p2_pool2_part_0236
    gPool6p2_pool2_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0239 : BasePool := (.leaf ⟨((5565, 4230, -4410),
    (-6030, 2835, -4890), (-990, 6510, 4995)), 0, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0240 : BasePool := (.leaf ⟨((7875, 1110, 2250), (-1650,
    7875, 1890), (-1890, -2250, 7725)), 0, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0241 : BasePool := (.node gPool6p2_pool2_part_0239
    gPool6p2_pool2_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0242 : BasePool := (.node gPool6p2_pool2_part_0238
    gPool6p2_pool2_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0243 : BasePool := (.leaf ⟨((-7395, -90, 3690),
    (2610, 5715, 5370), (-2610, 5970, -5085)), 0, 0, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0244 : BasePool := (.leaf ⟨((-3555, 7290, -1590),
    (-2610, 435, 7830), (6990, 3870, 2115)), 0, 0, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0245 : BasePool := (.node gPool6p2_pool2_part_0243
    gPool6p2_pool2_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0246 : BasePool := (.leaf ⟨((6525, -4890, -1350),
    (4350, 6525, -2610), (2610, 1350, 7725)), 0, 0, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0247 : BasePool := (.leaf ⟨((-4995, 2190, -6210), (1590,
    7965, 1530), (6390, -270, -5235)), 0, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0248 : BasePool := (.node gPool6p2_pool2_part_0246
    gPool6p2_pool2_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0249 : BasePool := (.node gPool6p2_pool2_part_0245
    gPool6p2_pool2_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0250 : BasePool := (.node gPool6p2_pool2_part_0242
    gPool6p2_pool2_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0251 : BasePool := (.node gPool6p2_pool2_part_0235
    gPool6p2_pool2_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0252 : BasePool := (.node gPool6p2_pool2_part_0220
    gPool6p2_pool2_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0253 : BasePool := (.node gPool6p2_pool2_part_0189
    gPool6p2_pool2_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0254 : BasePool := (.node gPool6p2_pool2_part_0126
    gPool6p2_pool2_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0255 : BasePool := (.leaf ⟨((7725, 2250, 1890), (-1890,
    7875,
    -1650), (-2250, 1110, 7875)), 0, 0,
    8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0256 : BasePool := (.leaf ⟨((2835, -6030, -4890), (4230,
    5565,
    -4410), (6510, -990, 4995)), 0, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0257 : BasePool := (.node gPool6p2_pool2_part_0255
    gPool6p2_pool2_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0258 : BasePool := (.leaf ⟨((7965, 1590, -1530), (-2190,
    4995,
    -6210), (-270, 6390, 5235)), 0, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0259 : BasePool := (.leaf ⟨((7315, -1330, 3610), (-3838,
    -3059, 6650), (266, -7562, -3325)), 3, 1, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0260 : BasePool := (.node gPool6p2_pool2_part_0258
    gPool6p2_pool2_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0261 : BasePool := (.node gPool6p2_pool2_part_0257
    gPool6p2_pool2_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0262 : BasePool := (.leaf ⟨((5795, 3154, 4978), (5890,
    -3325,
    -4750), (190, 6878, -4579)), 4, 6, 0,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0263 : BasePool := (.leaf ⟨((-5795, 2090, -5510), (3382,
    -5149, -5510), (-4826, -6118, 2755)), 3, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0264 : BasePool := (.node gPool6p2_pool2_part_0262
    gPool6p2_pool2_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0265 : BasePool := (.leaf ⟨((5491, -5662, 2470), (-5890,
    -5795, -190), (1862, -1634, -7885)), 3, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0266 : BasePool := (.leaf ⟨((-4579, 2470, 6422), (-6422,
    1235,
    -5054), (-2470, -7790, 1235)), 3, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0267 : BasePool := (.node gPool6p2_pool2_part_0265
    gPool6p2_pool2_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0268 : BasePool := (.node gPool6p2_pool2_part_0264
    gPool6p2_pool2_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0269 : BasePool := (.node gPool6p2_pool2_part_0261
    gPool6p2_pool2_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0270 : BasePool := (.leaf ⟨((1501, -1330, -8018), (2318,
    7885,
    -874), (7790, -2090, 1805)),
    3, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0271 : BasePool := (.leaf ⟨((-2755, 1102, 7714), (7790,
    589,
    2698), (-190, 8170, -1235)), 4, 6, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0272 : BasePool := (.node gPool6p2_pool2_part_0270
    gPool6p2_pool2_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0273 : BasePool := (.leaf ⟨((7885, 1862, 1634), (2470,
    -5491,
    -5662), (-190, 5890, -5795)), 4, 6, 0,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0274 : BasePool := (.leaf ⟨((-5235, 4050, 4950), (4950,
    -1485,
    6450), (4050, 7050, -1485)), 0, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0275 : BasePool := (.node gPool6p2_pool2_part_0273
    gPool6p2_pool2_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0276 : BasePool := (.node gPool6p2_pool2_part_0272
    gPool6p2_pool2_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0277 : BasePool := (.leaf ⟨((-6435, 4830, -1890), (-2730,
    -5715, -5310), (-4410, -3510, 6045)), 0,
    0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0278 : BasePool := (.leaf ⟨((5235, -6390, 270), (6210,
    4995,
    -2190), (1530, 1590, 7965)), 0, 0, 13,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0279 : BasePool := (.node gPool6p2_pool2_part_0277
    gPool6p2_pool2_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0280 : BasePool := (.leaf ⟨((-6045, -4410, 3510), (-1890,
    6435, 4830), (-5310, 2730, -5715)), 0, 0,
    13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0281 : BasePool := (.leaf ⟨((5795, -5510, 2090), (4598,
    6061,
    3230), (-3686, -1102, 7315)), 3, 4, 0,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0282 : BasePool := (.node gPool6p2_pool2_part_0280
    gPool6p2_pool2_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0283 : BasePool := (.node gPool6p2_pool2_part_0279
    gPool6p2_pool2_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0284 : BasePool := (.node gPool6p2_pool2_part_0276
    gPool6p2_pool2_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0285 : BasePool := (.node gPool6p2_pool2_part_0269
    gPool6p2_pool2_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0286 : BasePool := (.leaf ⟨((7885, 2090, 1330), (2470,
    -6973,
    -3686), (190,
    3914, -7277)), 3, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0287 : BasePool := (.leaf ⟨((-7315, 3838, -266), (1330,
    3059,
    7562), (3610, 6650,
    -3325)), 4, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0288 : BasePool := (.node gPool6p2_pool2_part_0286
    gPool6p2_pool2_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0289 : BasePool := (.leaf ⟨((-1235, -2470, 7790), (-6650,
    4883, 494), (-4750,
    -6194, -2717)), 4, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0290 : BasePool := (.leaf ⟨((-915, 8190, -630), (4410, -45,
    -6990), (-6930, -1110,
    -4365)), 0, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0291 : BasePool := (.node gPool6p2_pool2_part_0289
    gPool6p2_pool2_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0292 : BasePool := (.node gPool6p2_pool2_part_0288
    gPool6p2_pool2_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0293 : BasePool := (.leaf ⟨((-7885, 2318, -874), (-1330,
    -1501, 8018),
    (2090, 7790, 1805)), 1, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0294 : BasePool := (.leaf ⟨((5795, -3154, -4978), (-5890,
    -3325, -4750),
    (-190, 6878, -4579)), 1, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0295 : BasePool := (.node gPool6p2_pool2_part_0293
    gPool6p2_pool2_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0296 : BasePool := (.leaf ⟨((3667, 2090, -7106), (2090,
    7315,
    3230),
    (7106, -3230, 2717)), 3, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0297 : BasePool := (.leaf ⟨((7277, 1330, -3686), (190,
    -7885,
    -2470), (-3914,
    2090, -6973)), 4, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0298 : BasePool := (.node gPool6p2_pool2_part_0296
    gPool6p2_pool2_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0299 : BasePool := (.node gPool6p2_pool2_part_0295
    gPool6p2_pool2_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0300 : BasePool := (.node gPool6p2_pool2_part_0292
    gPool6p2_pool2_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0301 : BasePool := (.leaf ⟨((-2755, 7714, 1102), (7790,
    2755, 190), (-190, 1102, -8189)), 4, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0302 : BasePool := (.leaf ⟨((-7885, 190, 2470), (1330,
    7277,
    3686), (-2090, 3914, -6973)), 4, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0303 : BasePool := (.node gPool6p2_pool2_part_0301
    gPool6p2_pool2_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0304 : BasePool := (.leaf ⟨((-2755, 5510, 5510), (4826,
    5795,
    -3382), (-6118, 2090, -5149)), 1, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0305 : BasePool := (.leaf ⟨((7885, 2470, 190), (1862,
    -5491,
    -5890),
    (-1634, 5662, -5795)), 1, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0306 : BasePool := (.node gPool6p2_pool2_part_0304
    gPool6p2_pool2_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0307 : BasePool := (.node gPool6p2_pool2_part_0303
    gPool6p2_pool2_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0308 : BasePool := (.leaf ⟨((-893, -4826, -6650), (874,
    -6707, 4750), (-8170, -190, 1235)), 1, 4, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0309 : BasePool := (.leaf ⟨((7885, 2470, -190), (1862,
    -5491,
    5890), (1634, -5662, -5795)), 2, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0310 : BasePool := (.node gPool6p2_pool2_part_0308
    gPool6p2_pool2_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0311 : BasePool := (.leaf ⟨((-5795, -190, 5890), (1634,
    7885,
    1862), (-5662, 2470, -5491)), 3, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0312 : BasePool := (.leaf ⟨((-3059, 6650, 3838), (7562,
    3325,
    266),
    (-1330, 3610, -7315)), 3, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0313 : BasePool := (.node gPool6p2_pool2_part_0311
    gPool6p2_pool2_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0314 : BasePool := (.node gPool6p2_pool2_part_0310
    gPool6p2_pool2_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0315 : BasePool := (.node gPool6p2_pool2_part_0307
    gPool6p2_pool2_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0316 : BasePool := (.node gPool6p2_pool2_part_0300
    gPool6p2_pool2_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0317 : BasePool := (.node gPool6p2_pool2_part_0285
    gPool6p2_pool2_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0318 : BasePool := (.leaf ⟨((1235,
    190, -8170), (7714, -2755, 1102), (-2698, -7790, -589)), 3, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0319 : BasePool := (.leaf ⟨((-3325, 7486,
    -1102), (-5890, -1805, 5510), (4750, 3002, 6061)), 3, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0320 : BasePool := (.node gPool6p2_pool2_part_0318
    gPool6p2_pool2_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0321 : BasePool := (.leaf ⟨((-2755, 6118,
    4826), (-5510, -5149, 3382), (5510, -2090, 5795)), 3, 6, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0322 : BasePool := (.leaf ⟨((5795, -2090,
    -5510), (-3686, -7315, -1102), (-4598, 3230, -6061)), 4, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0323 : BasePool := (.node gPool6p2_pool2_part_0321
    gPool6p2_pool2_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0324 : BasePool := (.node gPool6p2_pool2_part_0320
    gPool6p2_pool2_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0325 : BasePool := (.leaf ⟨((4883, -6650, -494), (-2470,
    -1235, -7790), (6194, 4750, -2717)), 4, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0326 : BasePool := (.leaf ⟨((2835, 4230, -6510), (-6030,
    5565,
    990), (4890, 4410, 4995)), 0, 0, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0327 : BasePool := (.node gPool6p2_pool2_part_0325
    gPool6p2_pool2_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0328 : BasePool := (.leaf ⟨((5715, -5310, -2730), (3510,
    6045,
    -4410), (4830, 1890, 6435)), 0, 0, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0329 : BasePool := (.leaf ⟨((-2205, 4590, 6510), (7290,
    3885,
    -270), (-3210, 5670, -5085)), 0, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0330 : BasePool := (.node gPool6p2_pool2_part_0328
    gPool6p2_pool2_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0331 : BasePool := (.node gPool6p2_pool2_part_0327
    gPool6p2_pool2_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0332 : BasePool := (.node gPool6p2_pool2_part_0324
    gPool6p2_pool2_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0333 : BasePool := (.leaf ⟨((5453, -3610, 5054), (-3610,
    -7315, -1330), (5054, -1330, -6403)), 1,
    2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0334 : BasePool := (.leaf ⟨((3325, -6650, 3610), (7562,
    3059,
    -1330), (-266, 3838, 7315)), 1, 4, 0,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0335 : BasePool := (.node gPool6p2_pool2_part_0333
    gPool6p2_pool2_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0336 : BasePool := (.leaf ⟨((-2755, 7790, 190), (1102, 589,
    -8170), (-7714, -2698, -1235)), 2, 4, 0,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0337 : BasePool := (.leaf ⟨((-6707, -4750, 874), (-190,
    -1235,
    -8170), (4826, -6650, 893)), 3, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0338 : BasePool := (.node gPool6p2_pool2_part_0336
    gPool6p2_pool2_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0339 : BasePool := (.node gPool6p2_pool2_part_0335
    gPool6p2_pool2_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0340 : BasePool := (.leaf ⟨((7277, 1330, 3686), (190,
    -7885,
    2470), (3914, -2090, -6973)), 3, 2, 0,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0341 : BasePool := (.leaf ⟨((-7885, 190, -2470), (1330,
    7277,
    -3686), (2090, -3914, -6973)), 3, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0342 : BasePool := (.node gPool6p2_pool2_part_0340
    gPool6p2_pool2_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0343 : BasePool := (.leaf ⟨((-2835, -2670, 7290), (7530,
    -2835, 1890), (1890, 7290, 3405)), 0, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0344 : BasePool := (.leaf ⟨((7885, 190, 2470), (-1634,
    -5795,
    5662), (1862, -5890, -5491)), 1, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0345 : BasePool := (.node gPool6p2_pool2_part_0343
    gPool6p2_pool2_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0346 : BasePool := (.node gPool6p2_pool2_part_0342
    gPool6p2_pool2_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0347 : BasePool := (.node gPool6p2_pool2_part_0339
    gPool6p2_pool2_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0348 : BasePool := (.node gPool6p2_pool2_part_0332
    gPool6p2_pool2_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0349 : BasePool := (.leaf ⟨((-7315, -1102, -3686), (3230,
    -6061, -4598), (-2090,
    -5510, 5795)), 2, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0350 : BasePool := (.leaf ⟨((5795, 1634, 5662), (-190,
    -7885,
    2470), (5890, -1862,
    -5491)), 2, 5, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0351 : BasePool := (.node gPool6p2_pool2_part_0349
    gPool6p2_pool2_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0352 : BasePool := (.leaf ⟨((-5715, 5970, -90), (-5370,
    -5085,
    3690), (2610, 2610,
    7395)), 0, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0353 : BasePool := (.leaf ⟨((-5795, 5890, 190), (5662,
    5491,
    2470), (1634, 1862, -7885)),
    1, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0354 : BasePool := (.node gPool6p2_pool2_part_0352
    gPool6p2_pool2_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0355 : BasePool := (.node gPool6p2_pool2_part_0351
    gPool6p2_pool2_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0356 : BasePool := (.leaf ⟨((-6707, -4826, 190), (-874,
    893,
    -8170), (4750, -6650,
    -1235)), 1, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0357 : BasePool := (.leaf ⟨((-2755, 5510, 5510), (4522,
    -3629,
    5890), (6346, 4978,
    -1805)), 1, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0358 : BasePool := (.node gPool6p2_pool2_part_0356
    gPool6p2_pool2_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0359 : BasePool := (.leaf ⟨((7965, 1530, 1590), (270, 5235,
    -6390), (-2190, 6210,
    4995)), 0, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0360 : BasePool := (.leaf ⟨((-5335, 4640, 4280), (3520,
    -2465,
    7060), (5240, 6380, -385)),
    1, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0361 : BasePool := (.node gPool6p2_pool2_part_0359
    gPool6p2_pool2_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0362 : BasePool := (.node gPool6p2_pool2_part_0358
    gPool6p2_pool2_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0363 : BasePool := (.node gPool6p2_pool2_part_0355
    gPool6p2_pool2_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0364 : BasePool := (.leaf ⟨((-265, 5960, 5720), (4120,
    -4865,
    5260), (7160,
    3020, -2815)), 1, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0365 : BasePool := (.leaf ⟨((-7615, 3140, 680), (2180,
    6335,
    -4840), (-2360, -4280,
    -6665)), 1, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0366 : BasePool := (.node gPool6p2_pool2_part_0364
    gPool6p2_pool2_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0367 : BasePool := (.leaf ⟨((-2015, 5200, 6100), (-4400,
    -5975, 3640), (6700,
    -2360, 4225)), 1, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0368 : BasePool := (.leaf ⟨((2495, -5060, -6040), (4540,
    -4255, 5440), (-6440,
    -4960, 1495)), 3, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0369 : BasePool := (.node gPool6p2_pool2_part_0367
    gPool6p2_pool2_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0370 : BasePool := (.node gPool6p2_pool2_part_0366
    gPool6p2_pool2_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0371 : BasePool := (.leaf ⟨((-7615, -2360, 2180), (680,
    -6665,
    -4840), (3140, -4280, 6335)), 3, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0372 : BasePool := (.leaf ⟨((4985, 1660, -6380), (-3020,
    -6535,
    -4060), (-5860, 4780, -3335)), 4, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0373 : BasePool := (.node gPool6p2_pool2_part_0371
    gPool6p2_pool2_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0374 : BasePool := (.leaf ⟨((-7465, -1760, -3080), (-3520,
    2785, 6940), (-440, 7580, -3265)), 4, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0375 : BasePool := (.leaf ⟨((-6985, -2960, 3280), (-3280,
    7585,
    -140), (-2960, -1420, -7585)), 4, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0376 : BasePool := (.node gPool6p2_pool2_part_0374
    gPool6p2_pool2_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0377 : BasePool := (.node gPool6p2_pool2_part_0373
    gPool6p2_pool2_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0378 : BasePool := (.node gPool6p2_pool2_part_0370
    gPool6p2_pool2_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0379 : BasePool := (.node gPool6p2_pool2_part_0363
    gPool6p2_pool2_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0380 : BasePool := (.node gPool6p2_pool2_part_0348
    gPool6p2_pool2_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0381 : BasePool := (.node gPool6p2_pool2_part_0317
    gPool6p2_pool2_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0382 : BasePool := (.leaf ⟨((-6665, -4840, 680), (-4280,
    6335,
    3140), (-2360, 2180, -7615)), 4, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0383 : BasePool := (.leaf ⟨((1505, -1040, -8060), (1040,
    -8105, 1240), (-8060, -1240, -1345)), 4, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0384 : BasePool := (.node gPool6p2_pool2_part_0382
    gPool6p2_pool2_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0385 : BasePool := (.leaf ⟨((7415, 280, 3640), (3640, 65,
    -7420), (-280, 8260, -65)), 4, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0386 : BasePool := (.leaf ⟨((-6665, 680, -4840), (-2360,
    -7615, 2180), (-4280, 3140, 6335)), 4, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0387 : BasePool := (.node gPool6p2_pool2_part_0385
    gPool6p2_pool2_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0388 : BasePool := (.node gPool6p2_pool2_part_0384
    gPool6p2_pool2_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0389 : BasePool := (.leaf ⟨((-3905, 1340, 7160), (-5060,
    5345,
    -3760), (-5240, -6160, -1705)), 4, 0, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0390 : BasePool := (.leaf ⟨((4705, 5660, -3760), (-5860,
    5695,
    1240), (3440, 1960, 7255)), 4, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0391 : BasePool := (.node gPool6p2_pool2_part_0389
    gPool6p2_pool2_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0392 : BasePool := (.leaf ⟨((6905, -4460, -860), (1340,
    505,
    8140), (-4340, -6940, 1145)), 4, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0393 : BasePool := (.leaf ⟨((3415, -6520, -3760), (2440,
    4865,
    -6220), (7120, 1460, 3935)), 4, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0394 : BasePool := (.node gPool6p2_pool2_part_0392
    gPool6p2_pool2_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0395 : BasePool := (.node gPool6p2_pool2_part_0391
    gPool6p2_pool2_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0396 : BasePool := (.node gPool6p2_pool2_part_0388
    gPool6p2_pool2_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0397 : BasePool := (.leaf ⟨((-7585, 3220, 640), (-2540,
    -4735,
    -6280), (-2080, -5960,
    5335)), 4, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0398 : BasePool := (.leaf ⟨((-1975, 8000, -640), (8000,
    2015,
    500), (640, -500, -8225)),
    1, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0399 : BasePool := (.node gPool6p2_pool2_part_0397
    gPool6p2_pool2_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0400 : BasePool := (.leaf ⟨((-6905, -4340, -1340), (860,
    1145,
    -8140), (4460, -6940,
    -505)), 1, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0401 : BasePool := (.leaf ⟨((-7585, -1420, 2960), (-140,
    7585,
    3280), (-3280, 2960,
    -6985)), 1, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0402 : BasePool := (.node gPool6p2_pool2_part_0400
    gPool6p2_pool2_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0403 : BasePool := (.node gPool6p2_pool2_part_0399
    gPool6p2_pool2_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0404 : BasePool := (.leaf ⟨((6535, -3020, 4060), (1660,
    -4985,
    -6380),
    (4780, 5860, -3335)), 1, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0405 : BasePool := (.leaf ⟨((1985, -7780, -1960), (5860,
    2785,
    -5120), (5480,
    -160, 6185)), 1, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0406 : BasePool := (.node gPool6p2_pool2_part_0404
    gPool6p2_pool2_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0407 : BasePool := (.leaf ⟨((-3415, 2960, 6920), (2320,
    -6815,
    4060), (7160,
    3620, 1985)), 1, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0408 : BasePool := (.leaf ⟨((-3745, -640, 7340), (-7360,
    -55,
    -3760), (340, -8240,
    -545)), 1, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0409 : BasePool := (.node gPool6p2_pool2_part_0407
    gPool6p2_pool2_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0410 : BasePool := (.node gPool6p2_pool2_part_0406
    gPool6p2_pool2_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0411 : BasePool := (.node gPool6p2_pool2_part_0403
    gPool6p2_pool2_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0412 : BasePool := (.node gPool6p2_pool2_part_0396
    gPool6p2_pool2_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0413 : BasePool := (.leaf ⟨((1015, -8120, -1160), (4760,
    1535, -6580), (6680, 140, 4865)), 1, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0414 : BasePool := (.leaf ⟨((4985, 3020, -5860), (1660,
    6535,
    4780), (6380, -4060, 3335)), 1, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0415 : BasePool := (.node gPool6p2_pool2_part_0413
    gPool6p2_pool2_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0416 : BasePool := (.leaf ⟨((-2465, 2320, 7540), (-7760,
    -2135, -1880), (1420, -7640, 2815)), 1, 0, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0417 : BasePool := (.leaf ⟨((7265, 80, 3940), (3760, -2615,
    -6880), (1180, 7840, -2335)), 2, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0418 : BasePool := (.node gPool6p2_pool2_part_0416
    gPool6p2_pool2_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0419 : BasePool := (.node gPool6p2_pool2_part_0415
    gPool6p2_pool2_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0420 : BasePool := (.leaf ⟨((2785, 160, -7780),
    (-5120, -6185, -1960), (-5860, 5480, -1985)), 2, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0421 : BasePool := (.leaf ⟨((-8105, 1240, 1040),
    (-1240, -1345, -8060), (-1040, -8060, 1505)), 2, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0422 : BasePool := (.node gPool6p2_pool2_part_0420
    gPool6p2_pool2_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0423 : BasePool := (.leaf ⟨((-65, 1540,
    8120), (5180, 6335, -1160), (-6440, 5080, -1015)), 2, 0, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0424 : BasePool := (.leaf ⟨((7615, 3140, -680),
    (2180, -6335, -4840), (-2360, 4280, -6665)), 3, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0425 : BasePool := (.node gPool6p2_pool2_part_0423
    gPool6p2_pool2_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0426 : BasePool := (.node gPool6p2_pool2_part_0422
    gPool6p2_pool2_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0427 : BasePool := (.node gPool6p2_pool2_part_0419
    gPool6p2_pool2_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0428 : BasePool := (.leaf ⟨((8225, -140, 800), (140, -7775,
    -2800), (800, 2800, -7735)), 3, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0429 : BasePool := (.leaf ⟨((-3745,
    7360, -340), (640, -55, -8240), (-7340, -3760, -545)), 3, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0430 : BasePool := (.node gPool6p2_pool2_part_0428
    gPool6p2_pool2_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0431 : BasePool := (.leaf ⟨((2335,
    -3760, -6980), (7280, -1865, 3440), (-3140, -7120, 2785)), 3, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0432 : BasePool := (.leaf ⟨((-545, 8240,
    340), (3760, -55, 7360), (7340, 640, -3745)), 3, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0433 : BasePool := (.node gPool6p2_pool2_part_0431
    gPool6p2_pool2_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0434 : BasePool := (.node gPool6p2_pool2_part_0430
    gPool6p2_pool2_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0435 : BasePool := (.leaf ⟨((4985,
    -6500, 1100), (6100, 4025, -3860), (2500, 3140, 7225)), 3, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0436 : BasePool := (.leaf ⟨((7265, 3760,
    -1180), (-80, 2615, 7840), (3940, -6880, 2335)), 3, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0437 : BasePool := (.node gPool6p2_pool2_part_0435
    gPool6p2_pool2_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0438 : BasePool := (.leaf ⟨((7465, 440,
    3520), (3080, 3265, -6940), (-1760, 7580, 2785)), 3, 0, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0439 : BasePool := (.leaf ⟨((-1985, 1400, 7900),
    (-7400, 2825, -2360), (-3100, -7640, 575)), 3, 0, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0440 : BasePool := (.node gPool6p2_pool2_part_0438
    gPool6p2_pool2_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0441 : BasePool := (.node gPool6p2_pool2_part_0437
    gPool6p2_pool2_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0442 : BasePool := (.node gPool6p2_pool2_part_0434
    gPool6p2_pool2_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0443 : BasePool := (.node gPool6p2_pool2_part_0427
    gPool6p2_pool2_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0444 : BasePool := (.node gPool6p2_pool2_part_0412
    gPool6p2_pool2_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0445 : BasePool := (.leaf ⟨((4295, 3940, -5860), (-140,
    6905,
    4540), (7060, -2260, 3655)), 3, 0, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0446 : BasePool := (.leaf ⟨((-4865, 3020, 5960), (5260,
    -2815,
    5720), (4120, 7160, -265)), 4, 0, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0447 : BasePool := (.node gPool6p2_pool2_part_0445
    gPool6p2_pool2_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0448 : BasePool := (.leaf ⟨((-7865, -2020, -1540), (-2540,
    6215, 4820), (-20, 5060, -6535)), 4, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0449 : BasePool := (.leaf ⟨((1495, -6040, -5440), (6440,
    -2495, 4540), (-4960, -5060, 4255)), 4, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0450 : BasePool := (.node gPool6p2_pool2_part_0448
    gPool6p2_pool2_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0451 : BasePool := (.node gPool6p2_pool2_part_0447
    gPool6p2_pool2_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0452 : BasePool := (.leaf ⟨((8135, -20, -1460), (1340,
    3385,
    7420), (580, -7540, 3335)), 4, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0453 : BasePool := (.leaf ⟨((-6985, 3280, -2960), (-2960,
    -7585, -1420), (-3280, -140, 7585)), 4, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0454 : BasePool := (.node gPool6p2_pool2_part_0452
    gPool6p2_pool2_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0455 : BasePool := (.leaf ⟨((-7615, -2360, -2180), (680,
    -6665, 4840), (-3140, 4280, 6335)), 4, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0456 : BasePool := (.leaf ⟨((-7295, 3860, 440), (2260,
    3455,
    7160), (3160, 6440, -4105)), 4, 0, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0457 : BasePool := (.node gPool6p2_pool2_part_0455
    gPool6p2_pool2_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0458 : BasePool := (.node gPool6p2_pool2_part_0454
    gPool6p2_pool2_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0459 : BasePool := (.node gPool6p2_pool2_part_0451
    gPool6p2_pool2_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0460 : BasePool := (.leaf ⟨((2465, -6380, -4640), (3860,
    5215,
    -5120), (6880, -640, 4535)), 4, 0,
    10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0461 : BasePool := (.leaf ⟨((-65, -8260, -280), (7420, 65,
    -3640), (3640, -280, 7415)), 4, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0462 : BasePool := (.node gPool6p2_pool2_part_0460
    gPool6p2_pool2_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0463 : BasePool := (.leaf ⟨((-4735, 1000, 6700), (5800,
    -3625,
    4640), (3500, 7360, 1375)), 4, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0464 : BasePool := (.leaf ⟨((-1415, 5060, 6380), (-6380,
    3335,
    -4060), (-5060, -5620, 3335)), 4, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0465 : BasePool := (.node gPool6p2_pool2_part_0463
    gPool6p2_pool2_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0466 : BasePool := (.node gPool6p2_pool2_part_0462
    gPool6p2_pool2_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0467 : BasePool := (.leaf ⟨((3655, -7060, -2260), (5860,
    4295,
    -3940), (4540, 140, 6905)), 4, 0,
    16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0468 : BasePool := (.leaf ⟨((3265, 3080, -6940), (-440,
    -7465,
    -3520), (-7580, 1760, -2785)), 4, 0, 17,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0469 : BasePool := (.node gPool6p2_pool2_part_0467
    gPool6p2_pool2_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0470 : BasePool := (.leaf ⟨((4225, -3640, -6100), (-2360,
    5975, -5200), (6700, 4400, 2015)), 4, 0,
    17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0471 : BasePool := (.leaf ⟨((5545, -6040, 1040), (4840,
    3455,
    -5740), (3760, 4460, 5855)), 4, 0, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0472 : BasePool := (.node gPool6p2_pool2_part_0470
    gPool6p2_pool2_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0473 : BasePool := (.node gPool6p2_pool2_part_0469
    gPool6p2_pool2_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0474 : BasePool := (.node gPool6p2_pool2_part_0466
    gPool6p2_pool2_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0475 : BasePool := (.node gPool6p2_pool2_part_0459
    gPool6p2_pool2_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0476 : BasePool := (.leaf ⟨((6815, -4640, 580), (4480,
    6185,
    -3160), (1340,
    2920, 7615)), 4, 0, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0477 : BasePool := (.leaf ⟨((-8135, -1460, -20), (580,
    -3335,
    7540), (-1340, 7420,
    3385)), 1, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0478 : BasePool := (.node gPool6p2_pool2_part_0476
    gPool6p2_pool2_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0479 : BasePool := (.leaf ⟨((5975, 2360, -5200), (3640,
    4225,
    6100), (4400, -6700,
    2015)), 1, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0480 : BasePool := (.leaf ⟨((5855, -3760, 4460), (1040,
    -5545,
    -6040), (5740, 4840,
    -3455)), 1, 0, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0481 : BasePool := (.node gPool6p2_pool2_part_0479
    gPool6p2_pool2_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0482 : BasePool := (.node gPool6p2_pool2_part_0478
    gPool6p2_pool2_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0483 : BasePool := (.leaf ⟨((-2785, 7760, 580), (6320,
    2615,
    -4640),
    (-4540, -1120, -6815)), 2, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0484 : BasePool := (.leaf ⟨((-8095, -1540, 640), (1660,
    -7745,
    2360), (160,
    2440, 7895)), 2, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0485 : BasePool := (.node gPool6p2_pool2_part_0483
    gPool6p2_pool2_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0486 : BasePool := (.leaf ⟨((4865, -6580, -1160), (140,
    1535,
    -8120), (6680,
    4760, 1015)), 2, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0487 : BasePool := (.leaf ⟨((2815, -5720, -5260), (7160,
    -265,
    4120), (-3020, -5960,
    4865)), 2, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0488 : BasePool := (.node gPool6p2_pool2_part_0486
    gPool6p2_pool2_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0489 : BasePool := (.node gPool6p2_pool2_part_0485
    gPool6p2_pool2_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0490 : BasePool := (.node gPool6p2_pool2_part_0482
    gPool6p2_pool2_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0491 : BasePool := (.leaf ⟨((-7865, -2540, 20), (-2020,
    6215,
    -5060), (1540, -4820, -6535)), 2, 0, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0492 : BasePool := (.leaf ⟨((2015, 500, -8000), (-500,
    -8225,
    -640),
    (-8000, 640, -1975)), 2, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0493 : BasePool := (.node gPool6p2_pool2_part_0491
    gPool6p2_pool2_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0494 : BasePool := (.leaf ⟨((-7265, 3940, 80), (-1180,
    -2335,
    7840),
    (3760, 6880, 2615)), 2, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0495 : BasePool := (.leaf ⟨((5215, -5120, 3860), (640,
    -4535,
    -6880), (6380,
    4640, -2465)), 2, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0496 : BasePool := (.node gPool6p2_pool2_part_0494
    gPool6p2_pool2_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0497 : BasePool := (.node gPool6p2_pool2_part_0493
    gPool6p2_pool2_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0498 : BasePool := (.leaf ⟨((-385, 4280, 7060), (5240,
    -5335,
    3520),
    (6380, 4640, -2465)), 2, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0499 : BasePool := (.leaf ⟨((2465, 4640, -6380), (-3520,
    -5335, -5240),
    (-7060, 4280, 385)), 2, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0500 : BasePool := (.node gPool6p2_pool2_part_0498
    gPool6p2_pool2_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0501 : BasePool := (.leaf ⟨((7265, -3760, 1180), (80, 2615,
    7840),
    (-3940, -6880, 2335)), 2, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0502 : BasePool := (.leaf ⟨((-4225, -3640, 6100), (-2360,
    -5975, -5200),
    (6700, -4400, 2015)), 2, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0503 : BasePool := (.node gPool6p2_pool2_part_0501
    gPool6p2_pool2_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0504 : BasePool := (.node gPool6p2_pool2_part_0500
    gPool6p2_pool2_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0505 : BasePool := (.node gPool6p2_pool2_part_0497
    gPool6p2_pool2_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0506 : BasePool := (.node gPool6p2_pool2_part_0490
    gPool6p2_pool2_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0507 : BasePool := (.node gPool6p2_pool2_part_0475
    gPool6p2_pool2_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0508 : BasePool := (.node gPool6p2_pool2_part_0444
    gPool6p2_pool2_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0509 : BasePool := (.node gPool6p2_pool2_part_0381
    gPool6p2_pool2_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p2_pool2_part_0510 : BasePool := (.node gPool6p2_pool2_part_0254
    gPool6p2_pool2_part_0509)

/-- Generated certificate root. -/
noncomputable def pool2 : BasePool := gPool6p2_pool2_part_0510

theorem pool2_ok : poolValid 19 29 dirs19 dirs29 pool2 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
