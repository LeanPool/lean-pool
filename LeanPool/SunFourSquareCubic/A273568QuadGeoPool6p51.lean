/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p51 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool51` for the quad geo pool6p51 case. -/
noncomputable abbrev gPool6p51_pool51_part_0000 : BasePool := (.leaf ⟨((4553, 2320, 6496), (-2800,
    7735, -800), (-6304, -1760, 5047)), 4, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0001 : BasePool := (.leaf ⟨((-2825, 2360, 7400), (-3464,
    6665,
    -3448), (-6952, -4280, -1289)), 4, 3, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0002 : BasePool := (.node gPool6p51_pool51_part_0000
    gPool6p51_pool51_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0003 : BasePool := (.leaf ⟨((-6815, 2780, -3760), (580,
    7097, 4196), (4640, 3196, -6047)), 4, 5, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0004 : BasePool := (.leaf ⟨((-7615, -2360, -2180),
    (-2920,
    7423,
    2164), (1340, 2764, -7673)), 4, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0005 : BasePool := (.node gPool6p51_pool51_part_0003
    gPool6p51_pool51_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0006 : BasePool := (.node gPool6p51_pool51_part_0002
    gPool6p51_pool51_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0007 : BasePool := (.leaf ⟨((4865, -1460, 6520),
    (1780, 8057, 476), (-6440, 1124, 5057)), 4, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0008 : BasePool := (.leaf ⟨((-575, -4252, 7064), (7900,
    -2311, -748), (2360, 6700, 4225)), 4, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0009 : BasePool := (.node gPool6p51_pool51_part_0007
    gPool6p51_pool51_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0010 : BasePool := (.leaf ⟨((-8095, -1124, -1232),
    (-1540, 2695, 7660), (-640, 7732, -2849)), 4, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0011 : BasePool := (.leaf ⟨((-1015, -3944, 7192),
    (4760, -6185, -2720), (6680, 3808, 3031)), 4, 6, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0012 : BasePool := (.node gPool6p51_pool51_part_0010
    gPool6p51_pool51_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0013 : BasePool := (.node gPool6p51_pool51_part_0009
    gPool6p51_pool51_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0014 : BasePool := (.node gPool6p51_pool51_part_0006
    gPool6p51_pool51_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0015 : BasePool := (.leaf ⟨((-1735, 6100, -5300), (-5300,
    3233, 5456), (6100, 4544, 3233)), 4, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0016 : BasePool := (.leaf ⟨((7295, -1964, 3352), (-2260,
    3655, 7060), (-3160, -7148, 2689)), 4, 6, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0017 : BasePool := (.node gPool6p51_pool51_part_0015
    gPool6p51_pool51_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0018 : BasePool := (.leaf ⟨((385, -1960, -8020), (4280,
    6913, -1484), (7060, -4084, 1337)), 4, 6, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0019 : BasePool := (.leaf ⟨((-5795, -5510, 2090), (190,
    2755, 7790), (-5890, 5510, -1805)), 2, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0020 : BasePool := (.node gPool6p51_pool51_part_0018
    gPool6p51_pool51_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0021 : BasePool := (.node gPool6p51_pool51_part_0017
    gPool6p51_pool51_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0022 : BasePool := (.leaf ⟨((-5795, -2090, 5510), (5890,
    -1805, 5510), (-190, 7790, 2755)), 2, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0023 : BasePool := (.leaf ⟨((5945, -4060, 4060), (812,
    -5191, -6380), (5684, 4988, -3335)), 2, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0024 : BasePool := (.node gPool6p51_pool51_part_0022
    gPool6p51_pool51_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0025 : BasePool := (.leaf ⟨((-3629, 5890, -4522), (4978,
    -1805, -6346), (-5510, -5510, -2755)), 2, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0026 : BasePool := (.leaf ⟨((-3501, -5970, 4518), (-270,
    5085, 6510), (-7482, 2610, -2349)), 0, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0027 : BasePool := (.node gPool6p51_pool51_part_0025
    gPool6p51_pool51_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0028 : BasePool := (.node gPool6p51_pool51_part_0024
    gPool6p51_pool51_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0029 : BasePool := (.node gPool6p51_pool51_part_0021
    gPool6p51_pool51_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0030 : BasePool := (.node gPool6p51_pool51_part_0014
    gPool6p51_pool51_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0031 : BasePool := (.leaf ⟨((5695, 1240, -5860), (-1960,
    -7255, -3440), (-5660, 3760,
    -4705)), 2, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0032 : BasePool := (.leaf ⟨((3655, 5860, -4540), (7060,
    -4295, 140), (-2260, -3940,
    -6905)), 2, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0033 : BasePool := (.node gPool6p51_pool51_part_0031
    gPool6p51_pool51_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0034 : BasePool := (.leaf ⟨((-4865, -6680, 140), (1160,
    -1015, -8120), (6580,
    -4760, 1535)), 2, 0, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0035 : BasePool := (.leaf ⟨((4995, 2190, 6210), (-6066,
    4563, 3270), (-2562, -6534,
    4365)), 0, 4, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0036 : BasePool := (.node gPool6p51_pool51_part_0034
    gPool6p51_pool51_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0037 : BasePool := (.node gPool6p51_pool51_part_0033
    gPool6p51_pool51_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0038 : BasePool := (.leaf ⟨((2785, 7120, -3140), (-3440,
    -1865, -7280),
    (-6980, 3760, 2335)), 1, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0039 : BasePool := (.leaf ⟨((-6185, -2720, 4760), (5440,
    -3935, 4820), (680,
    6740, 4735)), 2, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0040 : BasePool := (.node gPool6p51_pool51_part_0038
    gPool6p51_pool51_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0041 : BasePool := (.leaf ⟨((-7255, -1240, 3760), (-1960,
    -5695, -5660),
    (3440, -5860, 4705)), 2, 0, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0042 : BasePool := (.leaf ⟨((7725, 2250, -1890), (2934,
    -5613, 5310), (162,
    -5634, -6045)), 0, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0043 : BasePool := (.node gPool6p51_pool51_part_0041
    gPool6p51_pool51_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0044 : BasePool := (.node gPool6p51_pool51_part_0040
    gPool6p51_pool51_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0045 : BasePool := (.node gPool6p51_pool51_part_0037
    gPool6p51_pool51_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0046 : BasePool := (.leaf ⟨((-6525, 1110, 4950), (-4698,
    -4365, -5214), (1914, -6930, 4077)), 0, 2, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0047 : BasePool := (.leaf ⟨((2349, 7830, -1218), (7050,
    -1485,
    4050), (3618, -2190, -7101)), 0, 2, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0048 : BasePool := (.node gPool6p51_pool51_part_0046
    gPool6p51_pool51_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0049 : BasePool := (.leaf ⟨((-6579, 3690, -3378), (1110,
    -4365, -6930), (-4878, -5970, 2979)), 0, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0050 : BasePool := (.leaf ⟨((-7875, 1110, -2250), (522,
    -6525, -5046), (-2454, -4950, 6147)), 0, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0051 : BasePool := (.node gPool6p51_pool51_part_0049
    gPool6p51_pool51_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0052 : BasePool := (.node gPool6p51_pool51_part_0048
    gPool6p51_pool51_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0053 : BasePool := (.leaf ⟨((7875, -1650,
    1890), (-2466, -6237, 4830), (462, -5166, -6435)), 0, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0054 : BasePool := (.leaf ⟨((-3, 5454, -6210),
    (1890, -6045, -5310), (-8046, -1422, -1245)), 0, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0055 : BasePool := (.node gPool6p51_pool51_part_0053
    gPool6p51_pool51_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0056 : BasePool := (.leaf ⟨((-3885, -7074,
    1782), (-270, 2157, 7974), (-7290, 3690, -1245)), 0, 6, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0057 : BasePool := (.leaf ⟨((-6535, -1540,
    4820), (4036, -6335, 3448), (3052, 5080, 5761)), 1, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0058 : BasePool := (.node gPool6p51_pool51_part_0056
    gPool6p51_pool51_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0059 : BasePool := (.node gPool6p51_pool51_part_0055
    gPool6p51_pool51_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0060 : BasePool := (.node gPool6p51_pool51_part_0052
    gPool6p51_pool51_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0061 : BasePool := (.node gPool6p51_pool51_part_0045
    gPool6p51_pool51_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0062 : BasePool := (.node gPool6p51_pool51_part_0030
    gPool6p51_pool51_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0063 : BasePool := (.leaf ⟨((6919, -3620, -2708), (4292,
    6815, 1856), (1420, -2960, 7585)), 1, 2,
    9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0064 : BasePool := (.leaf ⟨((-319, 8120, 1508), (-8008,
    65,
    -2044), (-2020, -1540, 7865)), 1, 2, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0065 : BasePool := (.node gPool6p51_pool51_part_0063
    gPool6p51_pool51_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0066 : BasePool := (.leaf ⟨((-6623, 1420, -4736), (4780,
    -185, -6740), (-1264, -8140, -673)), 1, 3,
    12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0067 : BasePool := (.leaf ⟨((4423, 6700, -1964), (500,
    2015,
    8000), (6964, -4400, 673)), 1, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0068 : BasePool := (.node gPool6p51_pool51_part_0066
    gPool6p51_pool51_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0069 : BasePool := (.node gPool6p51_pool51_part_0065
    gPool6p51_pool51_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0070 : BasePool := (.leaf ⟨((287, -8260, -16), (-5660,
    -185,
    -6020), (6016, 220, -5663)), 1, 3, 16,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0071 : BasePool := (.leaf ⟨((-1015, 1160, 8120), (-7816,
    2345, -1312), (-2488, -7840, 809)), 1, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0072 : BasePool := (.node gPool6p51_pool51_part_0070
    gPool6p51_pool51_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0073 : BasePool := (.leaf ⟨((1375, -3788, 7216), (-6700,
    3641, 3188), (-4640, -6380, -2465)), 1, 5, 7,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0074 : BasePool := (.leaf ⟨((-5335, 5408, -3256), (2080,
    -2519, -7592), (-5960, -5720, 265)), 1, 5, 9,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0075 : BasePool := (.node gPool6p51_pool51_part_0073
    gPool6p51_pool51_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0076 : BasePool := (.node gPool6p51_pool51_part_0072
    gPool6p51_pool51_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0077 : BasePool := (.node gPool6p51_pool51_part_0069
    gPool6p51_pool51_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0078 : BasePool := (.leaf ⟨((-4535, 6784, 1312), (640,
    1975,
    -8000), (-6880, -4288,
    -1609)), 1, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0079 : BasePool := (.leaf ⟨((3385, -3380, -6740), (-7540,
    -1537, -3016), (-20, 7384,
    -3713)), 1, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0080 : BasePool := (.node gPool6p51_pool51_part_0078
    gPool6p51_pool51_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0081 : BasePool := (.leaf ⟨((4735, -2540, 6280), (6700,
    2887, -3884), (-1000,
    7316, 3713)), 1, 5, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0082 : BasePool := (.leaf ⟨((-3625, -7360, 1000), (7424,
    -3625, 232), (232, 1000,
    8201)), 2, 2, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0083 : BasePool := (.node gPool6p51_pool51_part_0081
    gPool6p51_pool51_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0084 : BasePool := (.node gPool6p51_pool51_part_0080
    gPool6p51_pool51_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0085 : BasePool := (.leaf ⟨((-4705, 5660, 3760), (-764,
    -4985, 6548),
    (6752, 3380, 3361)), 2, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0086 : BasePool := (.leaf ⟨((-2689, 4820, -6152), (4652,
    6215, 2836), (6280,
    -2540, -4735)), 2, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0087 : BasePool := (.node gPool6p51_pool51_part_0085
    gPool6p51_pool51_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0088 : BasePool := (.leaf ⟨((2785, -1760, 7580), (-7664,
    -2015, 2348),
    (1348, -7820, -2311)), 2, 2, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0089 : BasePool := (.leaf ⟨((4553, -2320, 6496), (2800,
    7735, 800), (-6304,
    1760, 5047)), 2, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0090 : BasePool := (.node gPool6p51_pool51_part_0088
    gPool6p51_pool51_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0091 : BasePool := (.node gPool6p51_pool51_part_0087
    gPool6p51_pool51_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0092 : BasePool := (.node gPool6p51_pool51_part_0084
    gPool6p51_pool51_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0093 : BasePool := (.node gPool6p51_pool51_part_0077
    gPool6p51_pool51_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0094 : BasePool := (.leaf ⟨((-1025, 8140, -1000),
    (6644, 1415, 4708), (4808, -220, -6719)), 2, 3, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0095 : BasePool := (.leaf ⟨((8135, -340, 1420), (1396,
    -545, -8128), (428, 8240, -479)), 2, 3, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0096 : BasePool := (.node gPool6p51_pool51_part_0094
    gPool6p51_pool51_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0097 : BasePool := (.leaf ⟨((5945, 140, 5740), (812,
    8159, -1040), (-5684, 1312, 5855)), 2, 4, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0098 : BasePool := (.leaf ⟨((2041, -7988, -580), (6700,
    1375,
    4640), (-4388, -1616, 6815)), 2, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0099 : BasePool := (.node gPool6p51_pool51_part_0097
    gPool6p51_pool51_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0100 : BasePool := (.node gPool6p51_pool51_part_0096
    gPool6p51_pool51_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0101 : BasePool := (.leaf ⟨((6905, 860, -4460), (1532,
    7199, 3760), (4276, -3968, 5855)), 2, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0102 : BasePool := (.leaf ⟨((-6905, -4460, 860), (-2668,
    5249,
    5800), (-3676, 4568, -5825)), 2, 4, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0103 : BasePool := (.node gPool6p51_pool51_part_0101
    gPool6p51_pool51_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0104 : BasePool := (.leaf ⟨((-959, -6520, 4988), (-3512,
    4865, 5684), (-7420, -1460, -3335)), 4, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0105 : BasePool := (.leaf ⟨((2015, -2720, 7540), (5200,
    -5473,
    -3364), (6100, 5564, 377)), 4, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0106 : BasePool := (.node gPool6p51_pool51_part_0104
    gPool6p51_pool51_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0107 : BasePool := (.node gPool6p51_pool51_part_0103
    gPool6p51_pool51_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0108 : BasePool := (.node gPool6p51_pool51_part_0100
    gPool6p51_pool51_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0109 : BasePool := (.leaf ⟨((4735, -2540,
    6280), (-2836, 6215, 4652), (-6152, -4820, 2689)), 1, 2, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0110 : BasePool := (.leaf ⟨((1501, 1330,
    -8018), (-2318, 7885, 874), (7790, 2090, 1805)), 1, 3, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0111 : BasePool := (.node gPool6p51_pool51_part_0109
    gPool6p51_pool51_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0112 : BasePool := (.leaf ⟨((-1485, 6558,
    4806), (990, 4995, -6510), (-8070, -594, -1683)), 0, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0113 : BasePool := (.leaf ⟨((7295, 440, 3860),
    (88, 8191, -1100), (-3884, 1012, 7225)), 1, 4, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0114 : BasePool := (.node gPool6p51_pool51_part_0112
    gPool6p51_pool51_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0115 : BasePool := (.node gPool6p51_pool51_part_0111
    gPool6p51_pool51_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0116 : BasePool := (.leaf ⟨((-2111, 6748,
    -4280), (6500, 4025, 3140), (4648, -2564, -6335)), 1, 4, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0117 : BasePool := (.leaf ⟨((4319, 7040, -308),
    (2992, -1505, 7556), (6380, -4060, -3335)), 2, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0118 : BasePool := (.node gPool6p51_pool51_part_0116
    gPool6p51_pool51_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0119 : BasePool := (.leaf ⟨((-1375, 6860,
    -4400), (5204, -2695, -5828), (-6272, -3740, -3871)), 2, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0120 : BasePool := (.leaf ⟨((-2425, 5300,
    5860), (-4628, -5921, 3440), (6404, -2272, 4705)), 2, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0121 : BasePool := (.node gPool6p51_pool51_part_0119
    gPool6p51_pool51_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0122 : BasePool := (.node gPool6p51_pool51_part_0118
    gPool6p51_pool51_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0123 : BasePool := (.node gPool6p51_pool51_part_0115
    gPool6p51_pool51_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0124 : BasePool := (.node gPool6p51_pool51_part_0108
    gPool6p51_pool51_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0125 : BasePool := (.node gPool6p51_pool51_part_0093
    gPool6p51_pool51_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0126 : BasePool := (.node gPool6p51_pool51_part_0062
    gPool6p51_pool51_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0127 : BasePool := (.leaf ⟨((-3071, 6328, 4340), (-3080,
    3265, -6940), (-7028, -4196,
    1145)), 2, 4, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0128 : BasePool := (.leaf ⟨((-2345, 3776, 6968), (-7040,
    2345, -3640), (-3640, -6968,
    2551)), 4, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0129 : BasePool := (.node gPool6p51_pool51_part_0127
    gPool6p51_pool51_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0130 : BasePool := (.leaf ⟨((-2887, 5260, -5684), (-6580,
    -4865, -1160), (-4084,
    4120, 5887)), 4, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0131 : BasePool := (.leaf ⟨((5545, 4208, -4456), (-3760,
    7081, 2008), (4840, 680,
    6665)), 4, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0132 : BasePool := (.node gPool6p51_pool51_part_0130
    gPool6p51_pool51_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0133 : BasePool := (.node gPool6p51_pool51_part_0129
    gPool6p51_pool51_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0134 : BasePool := (.leaf ⟨((-3745, -340, -7360), (-7340,
    -545, 3760),
    (-640, 8240, -55)), 1, 0, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0135 : BasePool := (.leaf ⟨((531, -3858, 7290), (6642,
    -4131, -2670), (4890,
    6030, 2835)), 0, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0136 : BasePool := (.node gPool6p51_pool51_part_0134
    gPool6p51_pool51_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0137 : BasePool := (.leaf ⟨((3583, -7400, -844), (5480,
    1985, 5860), (-5044,
    -3100, 5767)), 2, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0138 : BasePool := (.leaf ⟨((4735, 4820, 4760), (-6740,
    3935, 2720), (-680, -5440,
    6185)), 4, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0139 : BasePool := (.node gPool6p51_pool51_part_0137
    gPool6p51_pool51_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0140 : BasePool := (.node gPool6p51_pool51_part_0136
    gPool6p51_pool51_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0141 : BasePool := (.node gPool6p51_pool51_part_0133
    gPool6p51_pool51_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0142 : BasePool := (.leaf ⟨((6335, -1540, -5080), (-5180,
    -65,
    -6440), (1160, 8120, -1015)), 1, 0, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0143 : BasePool := (.leaf ⟨((-6985, -3760, 2320), (-2320,
    6815,
    4060), (-3760, 2780, -6815)), 2, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0144 : BasePool := (.node gPool6p51_pool51_part_0142
    gPool6p51_pool51_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0145 : BasePool := (.leaf ⟨((-1827, -7830, 1914), (-1914,
    -1485, -7902), (7830, -2190, -1485)), 0, 2, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0146 : BasePool := (.leaf ⟨((-1735, 3380, -7340), (8060,
    185, -1820), (-580, -7540, -3335)), 2, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0147 : BasePool := (.node gPool6p51_pool51_part_0145
    gPool6p51_pool51_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0148 : BasePool := (.node gPool6p51_pool51_part_0144
    gPool6p51_pool51_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0149 : BasePool := (.leaf ⟨((861, 702, -8190),
    (-702, 8211, 630), (8190, 630, 915)), 0, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0150 : BasePool := (.leaf ⟨((-4995, -5478, 3654), (6390,
    -2925, 4350), (-1590, 5454, 6003)), 0, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0151 : BasePool := (.node gPool6p51_pool51_part_0149
    gPool6p51_pool51_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0152 : BasePool := (.leaf ⟨((-5715, 1758, 5706),
    (-5310, 2115, -5970), (-2730, -7794, -333)), 0, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0153 : BasePool := (.leaf ⟨((6003, 354, -5670),
    (2610, 7155, 3210), (5046, -4122, 5085)), 0, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0154 : BasePool := (.node gPool6p51_pool51_part_0152
    gPool6p51_pool51_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0155 : BasePool := (.node gPool6p51_pool51_part_0151
    gPool6p51_pool51_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0156 : BasePool := (.node gPool6p51_pool51_part_0148
    gPool6p51_pool51_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0157 : BasePool := (.node gPool6p51_pool51_part_0141
    gPool6p51_pool51_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0158 : BasePool := (.leaf ⟨((7347, -990, -3654), (846,
    8205,
    -522), (3690, 90, 7395)), 0, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0159 : BasePool := (.leaf ⟨((7725, -2610, 1350), (2898,
    7395, -2286), (-486, 2610, 7827)), 0, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0160 : BasePool := (.node gPool6p51_pool51_part_0158
    gPool6p51_pool51_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0161 : BasePool := (.leaf ⟨((6525, 2610, -4350), (-4722,
    5715, -3654), (1854, 5370, 6003)), 0, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0162 : BasePool := (.leaf ⟨((-861, -2502, -7830), (-3798,
    -6861, 2610), (-7290, 3870, -435)), 0, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0163 : BasePool := (.node gPool6p51_pool51_part_0161
    gPool6p51_pool51_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0164 : BasePool := (.node gPool6p51_pool51_part_0160
    gPool6p51_pool51_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0165 : BasePool := (.leaf ⟨((-2115, 5970, -5310), (3870,
    5571, 4722), (6990, -1278, -4221)), 0, 6, 16,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0166 : BasePool := (.leaf ⟨((-4897, 1460, -6496), (6380,
    3335, -4060), (1904, -7420, -3103)), 1, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0167 : BasePool := (.node gPool6p51_pool51_part_0165
    gPool6p51_pool51_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0168 : BasePool := (.leaf ⟨((1345, -8060, 1240), (3844,
    1735, 7108), (-7192, -580, 4031)), 1, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0169 : BasePool := (.leaf ⟨((-8119, -640, -1408), (-1408,
    -55, 8144), (-640, 8240, -55)), 1, 3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0170 : BasePool := (.node gPool6p51_pool51_part_0168
    gPool6p51_pool51_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0171 : BasePool := (.node gPool6p51_pool51_part_0167
    gPool6p51_pool51_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0172 : BasePool := (.node gPool6p51_pool51_part_0164
    gPool6p51_pool51_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0173 : BasePool := (.leaf ⟨((-385, -7660, 3080), (-3244,
    -2695, -7108), (7592, -1540, -2881)), 1,
    3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0174 : BasePool := (.leaf ⟨((3385, -3380, -6740), (-2092,
    -7519, 2720), (-7244, 592, -3935)), 1, 4,
    13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0175 : BasePool := (.node gPool6p51_pool51_part_0173
    gPool6p51_pool51_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0176 : BasePool := (.leaf ⟨((-7105, 1160, 4060), (1816,
    -6335, 4988), (3812, 5180, 5191)), 2, 2,
    1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0177 : BasePool := (.leaf ⟨((-1145, 6940, 4340), (4196,
    -3265, 6328), (7028, 3080, -3071)), 2, 2, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0178 : BasePool := (.node gPool6p51_pool51_part_0176
    gPool6p51_pool51_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0179 : BasePool := (.node gPool6p51_pool51_part_0175
    gPool6p51_pool51_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0180 : BasePool := (.leaf ⟨((4417, -1400, -6844), (-6920,
    -1985, -4060), (-956, 7900,
    -2233)), 2, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0181 : BasePool := (.leaf ⟨((-6335, 1540, -5080), (-4036,
    -6535, 3052), (-3448, 4820,
    5761)), 2, 2, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0182 : BasePool := (.node gPool6p51_pool51_part_0180
    gPool6p51_pool51_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0183 : BasePool := (.leaf ⟨((-1567, 2960, -7556), (2080,
    7585, 2540), (7844,
    -1420, -2183)), 2, 2, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0184 : BasePool := (.leaf ⟨((727, -7160, 4064), (8200,
    265,
    -1000), (736, 4120,
    7127)), 2, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0185 : BasePool := (.node gPool6p51_pool51_part_0183
    gPool6p51_pool51_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0186 : BasePool := (.node gPool6p51_pool51_part_0182
    gPool6p51_pool51_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0187 : BasePool := (.node gPool6p51_pool51_part_0179
    gPool6p51_pool51_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0188 : BasePool := (.node gPool6p51_pool51_part_0172
    gPool6p51_pool51_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0189 : BasePool := (.node gPool6p51_pool51_part_0157
    gPool6p51_pool51_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0190 : BasePool := (.leaf ⟨((-2233, -4060, 6844),
    (1340, 6815, 4480), (-7844, 2320, -1183)), 2, 3, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0191 : BasePool := (.leaf ⟨((-4423, -2836, -6380),
    (-6836, 223, 4640), (-1420, 7760, -2465)), 2, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0192 : BasePool := (.node gPool6p51_pool51_part_0190
    gPool6p51_pool51_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0193 : BasePool := (.leaf ⟨((5281, 1792, -6100),
    (2800, -7775, 140), (-5708, -2156, -5575)), 2, 4, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0194 : BasePool := (.leaf ⟨((-1375, -6700, -4640),
    (-3788, -3641, 6380), (-7216, 3188, -2465)), 2, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0195 : BasePool := (.node gPool6p51_pool51_part_0193
    gPool6p51_pool51_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0196 : BasePool := (.node gPool6p51_pool51_part_0192
    gPool6p51_pool51_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0197 : BasePool := (.leaf ⟨((-6497,
    -704, 5060), (5104, -1247, 6380), (220, 8140, 1415)), 2, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0198 : BasePool := (.leaf ⟨((4031, -5608,
    4540), (5800, -575, -5860), (4292, 6044, 3655)), 2, 4, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0199 : BasePool := (.node gPool6p51_pool51_part_0197
    gPool6p51_pool51_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0200 : BasePool := (.leaf ⟨((97, -5104,
    6500), (8096, -1247, -1100), (1660, 6380, 4985)), 4, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0201 : BasePool := (.leaf ⟨((2465, -4640, -6380),
    (3536, 6625, -3452), (7052, -1700, 3961)), 4, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0202 : BasePool := (.node gPool6p51_pool51_part_0200
    gPool6p51_pool51_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0203 : BasePool := (.node gPool6p51_pool51_part_0199
    gPool6p51_pool51_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0204 : BasePool := (.node gPool6p51_pool51_part_0196
    gPool6p51_pool51_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0205 : BasePool := (.leaf ⟨((-6335, 3140, 4280), (-2564,
    4025, -6748), (-4648, -6500, -2111)), 4, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0206 : BasePool := (.leaf ⟨((-4865, -1780, 6440), (1460,
    -8057, -1124), (6520, 476, 5057)), 4, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0207 : BasePool := (.node gPool6p51_pool51_part_0205
    gPool6p51_pool51_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0208 : BasePool := (.leaf ⟨((-185, 3380, -7540), (3380,
    6913, 3016), (7540, -3016, -1537)), 4, 6, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0209 : BasePool := (.leaf ⟨((-505, -6940, 4460), (-8140,
    1145, 860), (-1340, -4340, -6905)), 1, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0210 : BasePool := (.node gPool6p51_pool51_part_0208
    gPool6p51_pool51_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0211 : BasePool := (.node gPool6p51_pool51_part_0207
    gPool6p51_pool51_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0212 : BasePool := (.leaf ⟨((-6045, 5310, 1890), (1422,
    -1245, 8046), (5454, 6210, -3)), 0, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0213 : BasePool := (.leaf ⟨((-6723, -1350, 4614), (1914,
    6525, 4698), (-4410, 4890, -4995)), 0, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0214 : BasePool := (.node gPool6p51_pool51_part_0212
    gPool6p51_pool51_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0215 : BasePool := (.leaf ⟨((7265, 3104, -2428), (3760,
    -3935, 6220), (1180, -6572, -4871)), 1, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0216 : BasePool := (.leaf ⟨((-3871, 5828, -4400), (3740,
    -2695, -6860), (-6272, -5204, -1375)), 2, 4, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0217 : BasePool := (.node gPool6p51_pool51_part_0215
    gPool6p51_pool51_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0218 : BasePool := (.node gPool6p51_pool51_part_0214
    gPool6p51_pool51_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0219 : BasePool := (.node gPool6p51_pool51_part_0211
    gPool6p51_pool51_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0220 : BasePool := (.node gPool6p51_pool51_part_0204
    gPool6p51_pool51_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0221 : BasePool := (.leaf ⟨((-1341, 5670, 5862), (5370,
    5085, -3690), (-6138, 3210,
    -4509)), 0, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0222 : BasePool := (.leaf ⟨((99, -5370, -6282), (-3510,
    -5715, 4830), (-7482, 2610,
    -2349)), 0, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0223 : BasePool := (.node gPool6p51_pool51_part_0221
    gPool6p51_pool51_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0224 : BasePool := (.leaf ⟨((-2975, 2576, 7268), (7360,
    -1375, 3500), (2300,
    7732, -1799)), 4, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0225 : BasePool := (.leaf ⟨((5825, 4168, -4124), (-200,
    5951, 5732), (5860, -3940,
    4295)), 4, 6, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0226 : BasePool := (.node gPool6p51_pool51_part_0224
    gPool6p51_pool51_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0227 : BasePool := (.node gPool6p51_pool51_part_0223
    gPool6p51_pool51_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0228 : BasePool := (.leaf ⟨((531, 7290, 3858), (4890,
    2835,
    -6030),
    (-6642, 2670, -4131)), 0, 2, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0229 : BasePool := (.leaf ⟨((4345, -6860, 1540), (-4564,
    -1375, 6752),
    (-5348, -4400, -4511)), 1, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0230 : BasePool := (.node gPool6p51_pool51_part_0228
    gPool6p51_pool51_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0231 : BasePool := (.leaf ⟨((-6215, 5260, 1420), (-3916,
    -2815,
    -6712), (-3788, -5720, 4609)), 1, 3, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0232 : BasePool := (.leaf ⟨((-7895, -1928, 1504), (2440,
    -5879,
    5272), (-160, 5480, 6185)), 1, 6, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0233 : BasePool := (.node gPool6p51_pool51_part_0231
    gPool6p51_pool51_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0234 : BasePool := (.node gPool6p51_pool51_part_0230
    gPool6p51_pool51_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0235 : BasePool := (.node gPool6p51_pool51_part_0227
    gPool6p51_pool51_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0236 : BasePool := (.leaf ⟨((-7241, 2720,
    2912), (2912, 7735, 16), (-2720, 1040, -7735)), 4, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0237 : BasePool := (.leaf ⟨((-2465, -7424, 2668),
    (4640, -3625, -5800), (6380, -232, 5249)), 1, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0238 : BasePool := (.node gPool6p51_pool51_part_0236
    gPool6p51_pool51_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0239 : BasePool := (.leaf ⟨((6525, 4890, 1350),
    (4698, -4995, -4614), (-1914, 4410, -6723)), 0, 3, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0240 : BasePool := (.leaf ⟨((-1485, 990, -8070),
    (-6558, -4995, 594), (-4806, 6510, 1683)), 0, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0241 : BasePool := (.node gPool6p51_pool51_part_0239
    gPool6p51_pool51_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0242 : BasePool := (.node gPool6p51_pool51_part_0238
    gPool6p51_pool51_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0243 : BasePool := (.leaf ⟨((3507,
    5274, -5310), (-1530, -5235, -6210), (-7326, 3618, -1245)), 0, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0244 : BasePool := (.leaf ⟨((915,
    -6930, -4410), (6930, -1731, 4158), (-4410, -4158, 5619)), 0, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0245 : BasePool := (.node gPool6p51_pool51_part_0243
    gPool6p51_pool51_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0246 : BasePool := (.leaf ⟨((-2593, 3500, -7024), (5260,
    6265, 1180), (5824, -4100, -4193)), 1, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0247 : BasePool := (.leaf ⟨((6359, 5120, -1288), (4288,
    -6185, -3416), (-3080, 1960, -7415)), 1, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0248 : BasePool := (.node gPool6p51_pool51_part_0246
    gPool6p51_pool51_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0249 : BasePool := (.node gPool6p51_pool51_part_0245
    gPool6p51_pool51_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0250 : BasePool := (.node gPool6p51_pool51_part_0242
    gPool6p51_pool51_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0251 : BasePool := (.node gPool6p51_pool51_part_0235
    gPool6p51_pool51_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0252 : BasePool := (.node gPool6p51_pool51_part_0220
    gPool6p51_pool51_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0253 : BasePool := (.node gPool6p51_pool51_part_0189
    gPool6p51_pool51_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0254 : BasePool := (.node gPool6p51_pool51_part_0126
    gPool6p51_pool51_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0255 : BasePool := (.leaf ⟨((-3103, -4060, -6496), (7420,
    -3335,
    -1460), (-1904, -6380, 4897)), 1, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0256 : BasePool := (.leaf ⟨((-8063, -1684, 680), (-1516,
    4537,
    -6740), (1000, -6700, -4735)), 4, 1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0257 : BasePool := (.node gPool6p51_pool51_part_0255
    gPool6p51_pool51_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0258 : BasePool := (.leaf ⟨((5945, 5740, -140), (-5684,
    5855, -1312), (-812, 1040, 8159)), 4, 2, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0259 : BasePool := (.leaf ⟨((-7745, -1540, -2440), (2884,
    -4345,
    -6412), (-88, -6860, 4609)), 4, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0260 : BasePool := (.node gPool6p51_pool51_part_0258
    gPool6p51_pool51_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0261 : BasePool := (.node gPool6p51_pool51_part_0257
    gPool6p51_pool51_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0262 : BasePool := (.leaf ⟨((-1537, -5800, 5684),
    (-8120, 1015, -1160), (116, -5800, -5887)), 1, 2, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0263 : BasePool := (.leaf ⟨((5085, 3690, -5370), (6342,
    -4365, 3006), (-1494, -5970, -5517)), 0, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0264 : BasePool := (.node gPool6p51_pool51_part_0262
    gPool6p51_pool51_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0265 : BasePool := (.leaf ⟨((-1865, -3440, 7280),
    (7120, 2785, 3140), (-3760, 6980, 2335)), 2, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0266 : BasePool := (.leaf ⟨((-6579, 4878, 1110), (-3378,
    -2979, -6930), (-3690, -5970, 4365)), 0, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0267 : BasePool := (.node gPool6p51_pool51_part_0265
    gPool6p51_pool51_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0268 : BasePool := (.node gPool6p51_pool51_part_0264
    gPool6p51_pool51_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0269 : BasePool := (.node gPool6p51_pool51_part_0261
    gPool6p51_pool51_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0270 : BasePool := (.leaf ⟨((-4995,
    -2190, -6210), (-4158, -4995, 5106), (-5106, 6210, 1917)), 0, 2, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0271 : BasePool := (.leaf ⟨((-7725,
    -2862, -666), (-1890, 3405, 7290), (-2250, 6966, -3837)), 0, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0272 : BasePool := (.node gPool6p51_pool51_part_0270
    gPool6p51_pool51_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0273 : BasePool := (.leaf ⟨((8095, 1660, 160), (412,
    -2759,
    7780), (1616, -7612, -2785)), 1, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0274 : BasePool := (.leaf ⟨((-7519, -592, 3380), (2720,
    3935, 6740), (-2092, 7244, -3385)), 1, 1, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0275 : BasePool := (.node gPool6p51_pool51_part_0273
    gPool6p51_pool51_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0276 : BasePool := (.node gPool6p51_pool51_part_0272
    gPool6p51_pool51_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0277 : BasePool := (.leaf ⟨((-8023, 440, -1936), (440,
    -7465, -3520), (-1936, -3520, 7223)), 1, 3, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0278 : BasePool := (.leaf ⟨((2825, 1400, 7640), (-6328,
    5129, 1400), (-4504, -6328, 2825)), 1, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0279 : BasePool := (.node gPool6p51_pool51_part_0277
    gPool6p51_pool51_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0280 : BasePool := (.leaf ⟨((-6665, -4280, -2360),
    (-3448,
    1289, 7400), (-3464, 6952, -2825)), 1, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0281 : BasePool := (.leaf ⟨((3625, -4640, -5800), (-3616,
    4535, -5888), (6488, 5120, -41)), 2, 2, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0282 : BasePool := (.node gPool6p51_pool51_part_0280
    gPool6p51_pool51_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0283 : BasePool := (.node gPool6p51_pool51_part_0279
    gPool6p51_pool51_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0284 : BasePool := (.node gPool6p51_pool51_part_0276
    gPool6p51_pool51_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0285 : BasePool := (.node gPool6p51_pool51_part_0269
    gPool6p51_pool51_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0286 : BasePool := (.leaf ⟨((-7225, 3140, 2500), (1436,
    -2785, 7648), (3748, 7120,
    1889)), 2, 2, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0287 : BasePool := (.leaf ⟨((4255, 4540, -5440), (7004,
    -3655, 2428), (-1072, -5860,
    -5729)), 2, 3, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0288 : BasePool := (.node gPool6p51_pool51_part_0286
    gPool6p51_pool51_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0289 : BasePool := (.leaf ⟨((8063, -1684, -680), (-1516,
    -4537, -6740), (1000,
    6700, -4735)), 2, 4, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0290 : BasePool := (.leaf ⟨((3487, -5216, -5380), (7216,
    3937, 860), (2020, -5060,
    6215)), 2, 4, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0291 : BasePool := (.node gPool6p51_pool51_part_0289
    gPool6p51_pool51_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0292 : BasePool := (.node gPool6p51_pool51_part_0288
    gPool6p51_pool51_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0293 : BasePool := (.leaf ⟨((7361, -3748, 280), (-220,
    185,
    8260), (-3752,
    -7364, 65)), 2, 4, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0294 : BasePool := (.leaf ⟨((-6215, -2020, 5060), (5380,
    -3487, 5216), (860, 7216,
    3937)), 4, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0295 : BasePool := (.node gPool6p51_pool51_part_0293
    gPool6p51_pool51_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0296 : BasePool := (.leaf ⟨((6215, -5380, 860), (-5260,
    -6265, -1180), (1420, 340,
    -8135)), 1, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0297 : BasePool := (.leaf ⟨((-3357, -4626, -5970), (4350,
    -6525, 2610), (-6174, -2082,
    5085)), 0, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0298 : BasePool := (.node gPool6p51_pool51_part_0296
    gPool6p51_pool51_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0299 : BasePool := (.node gPool6p51_pool51_part_0295
    gPool6p51_pool51_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0300 : BasePool := (.node gPool6p51_pool51_part_0292
    gPool6p51_pool51_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0301 : BasePool := (.leaf ⟨((-1485, 3210, -7470), (-7578,
    2205,
    2454), (2946, 7290, 2547)), 0, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0302 : BasePool := (.leaf ⟨((-8225, 640, 500), (-640,
    -1975,
    -8000),
    (-500, -8000, 2015)), 2, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0303 : BasePool := (.node gPool6p51_pool51_part_0301
    gPool6p51_pool51_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0304 : BasePool := (.leaf ⟨((-2835, 4230, -6510), (294,
    -6867,
    -4590), (-7758, -1806, 2205)), 0, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0305 : BasePool := (.leaf ⟨((-4995, 6210, -2190), (5106,
    1917,
    -6210), (-4158, -5106, -4995)), 0, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0306 : BasePool := (.node gPool6p51_pool51_part_0304
    gPool6p51_pool51_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0307 : BasePool := (.node gPool6p51_pool51_part_0303
    gPool6p51_pool51_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0308 : BasePool := (.leaf ⟨((8205, -846, 522),
    (990, 7347, -3654), (-90, 3690, 7395)), 0, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0309 : BasePool := (.leaf ⟨((5085, 5670, 3210), (-5370,
    1341, 6138), (3690, -5862, 4509)), 0, 5, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0310 : BasePool := (.node gPool6p51_pool51_part_0308
    gPool6p51_pool51_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0311 : BasePool := (.leaf ⟨((-5715, 5970, 90), (5310,
    5139, -3702), (-2730, -2502, -7389)), 0, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0312 : BasePool := (.leaf ⟨((7155, -4134, 162), (-3510,
    -6237, -4134), (2190, 3510, -7155)), 0, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0313 : BasePool := (.node gPool6p51_pool51_part_0311
    gPool6p51_pool51_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0314 : BasePool := (.node gPool6p51_pool51_part_0310
    gPool6p51_pool51_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0315 : BasePool := (.node gPool6p51_pool51_part_0307
    gPool6p51_pool51_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0316 : BasePool := (.node gPool6p51_pool51_part_0300
    gPool6p51_pool51_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0317 : BasePool := (.node gPool6p51_pool51_part_0285
    gPool6p51_pool51_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0318 : BasePool := (.leaf ⟨((-3641, -3788, -6380),
    (-6700,
    -1375, 4640), (-3188, 7216, -2465)), 1, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0319 : BasePool := (.leaf ⟨((-4897, 1904, 6380), (-6496,
    -3103, -4060), (1460, -7420, 3335)), 1, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0320 : BasePool := (.node gPool6p51_pool51_part_0318
    gPool6p51_pool51_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0321 : BasePool := (.leaf ⟨((-5887, -4120, -4084),
    (-1160,
    -4865, 6580), (-5684, 5260, 2887)), 1, 3, 1,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0322 : BasePool := (.leaf ⟨((7073, -3760, 2036), (-3200,
    -7265, -2300), (2836, 1180, -7673)), 1, 3, 14,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0323 : BasePool := (.node gPool6p51_pool51_part_0321
    gPool6p51_pool51_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0324 : BasePool := (.node gPool6p51_pool51_part_0320
    gPool6p51_pool51_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0325 : BasePool := (.leaf ⟨((7735, 2320, -1760), (-1552,
    7511, 3080), (2464, -2552, 7465)),
    1, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0326 : BasePool := (.leaf ⟨((2887, 4084, 6580), (-5684,
    5887, -1160), (-5260, -4120, 4865)), 1, 4,
    1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0327 : BasePool := (.node gPool6p51_pool51_part_0325
    gPool6p51_pool51_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0328 : BasePool := (.leaf ⟨((2425, -5300, 5860), (-4628,
    -5921, -3440), (6404, -2272, -4705)), 1,
    4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0329 : BasePool := (.leaf ⟨((2785, 4192, 6556), (-6320,
    5281, -692), (-4540, -4780, 4985)), 1, 5, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0330 : BasePool := (.node gPool6p51_pool51_part_0328
    gPool6p51_pool51_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0331 : BasePool := (.node gPool6p51_pool51_part_0327
    gPool6p51_pool51_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0332 : BasePool := (.node gPool6p51_pool51_part_0324
    gPool6p51_pool51_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0333 : BasePool := (.leaf ⟨((5215, 5488, 3316), (-5120,
    991,
    6412), (3860, -6100,
    4025)), 1, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0334 : BasePool := (.leaf ⟨((-5897, 5720, -904), (1000,
    -265, -8200), (-5704, -5960,
    -503)), 4, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0335 : BasePool := (.node gPool6p51_pool51_part_0333
    gPool6p51_pool51_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0336 : BasePool := (.leaf ⟨((-7875, -2238, -1134),
    (-1890,
    2835, 7530), (-1650,
    7434, -3213)), 0, 5, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0337 : BasePool := (.leaf ⟨((-1985, 5860, -5480), (-6236,
    2425, 4852), (5048, 5300,
    3839)), 1, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0338 : BasePool := (.node gPool6p51_pool51_part_0336
    gPool6p51_pool51_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0339 : BasePool := (.node gPool6p51_pool51_part_0335
    gPool6p51_pool51_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0340 : BasePool := (.leaf ⟨((673, 8140, -1264), (-6740,
    -185, -4780),
    (-4736, 1420, 6623)), 2, 3, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0341 : BasePool := (.leaf ⟨((-6881, -800, 4508), (592,
    -8225, -556), (4540,
    -140, 6905)), 2, 3, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0342 : BasePool := (.node gPool6p51_pool51_part_0340
    gPool6p51_pool51_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0343 : BasePool := (.leaf ⟨((-435, -2610, -7830), (-3870,
    -6861, 2502),
    (-7290, 3798, -861)), 0, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0344 : BasePool := (.leaf ⟨((2465, 7760, -1420), (-4640,
    223, -6836), (-6380,
    2836, 4423)), 1, 5, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0345 : BasePool := (.node gPool6p51_pool51_part_0343
    gPool6p51_pool51_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0346 : BasePool := (.node gPool6p51_pool51_part_0342
    gPool6p51_pool51_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0347 : BasePool := (.node gPool6p51_pool51_part_0339
    gPool6p51_pool51_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0348 : BasePool := (.node gPool6p51_pool51_part_0332
    gPool6p51_pool51_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0349 : BasePool := (.leaf ⟨((-6583, 4640, 1856),
    (-4640, -4535, -5120), (-1856, -5120, 6217)), 1, 2, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0350 : BasePool := (.leaf ⟨((6973, 3914, 2090),
    (-3686, 7277, -1330), (-2470, 190, 7885)), 4, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0351 : BasePool := (.node gPool6p51_pool51_part_0349
    gPool6p51_pool51_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0352 : BasePool := (.leaf ⟨((589, -1102, -8170),
    (-7790, -2755, -190), (-2698, 7714, -1235)), 4, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0353 : BasePool := (.leaf ⟨((7315, -2090, 3230),
    (-3686, -5795, 4598), (1102, -5510, -6061)), 2, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0354 : BasePool := (.node gPool6p51_pool51_part_0352
    gPool6p51_pool51_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0355 : BasePool := (.node gPool6p51_pool51_part_0351
    gPool6p51_pool51_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0356 : BasePool := (.leaf ⟨((5855,
    5740, 1040), (-4460, 3455, 6040), (3760, -4840, 5545)), 3, 0, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0357 : BasePool := (.leaf ⟨((-2495, -6440,
    -4540), (-6040, -1495, 5440), (-5060, 4960, -4255)), 2, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0358 : BasePool := (.node gPool6p51_pool51_part_0356
    gPool6p51_pool51_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0359 : BasePool := (.leaf ⟨((185,
    -6020, -5660), (-6740, -3385, 3380), (-4780, 4540, -4985)), 4, 0, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0360 : BasePool := (.leaf ⟨((-4995,
    -6462, -1266), (-6510, 5085, -270), (990, 834, -8163)), 0, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0361 : BasePool := (.node gPool6p51_pool51_part_0359
    gPool6p51_pool51_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0362 : BasePool := (.node gPool6p51_pool51_part_0358
    gPool6p51_pool51_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0363 : BasePool := (.node gPool6p51_pool51_part_0355
    gPool6p51_pool51_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0364 : BasePool := (.leaf ⟨((-3555, -2106, 7158), (1590,
    7533, 3006), (-7290, 2670, -2835)), 0, 6, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0365 : BasePool := (.leaf ⟨((1341, 5370, -6138), (-5670,
    5085, 3210), (5862, 3690, 4509)), 0, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0366 : BasePool := (.node gPool6p51_pool51_part_0364
    gPool6p51_pool51_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0367 : BasePool := (.leaf ⟨((-915, -4410, -6930), (5418,
    -5565, 2826), (-6174, -4230, 3507)), 0, 3, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0368 : BasePool := (.leaf ⟨((-915, -630, 8190), (7686,
    -2973, 630), (2898, 7686, 915)), 0, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0369 : BasePool := (.node gPool6p51_pool51_part_0367
    gPool6p51_pool51_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0370 : BasePool := (.node gPool6p51_pool51_part_0366
    gPool6p51_pool51_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0371 : BasePool := (.leaf ⟨((-963, 1134, -8130), (-5970,
    -5715, -90), (-5634, 5862, 1485)), 0, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0372 : BasePool := (.leaf ⟨((7725, -1350, 2610), (486,
    7827,
    2610), (-2898, -2286, 7395)), 0, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0373 : BasePool := (.node gPool6p51_pool51_part_0371
    gPool6p51_pool51_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0374 : BasePool := (.leaf ⟨((5085, 1494, 6342), (-5370,
    5517, 3006), (-3690, -5970, 4365)), 0, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0375 : BasePool := (.leaf ⟨((-5565, 738, 6066), (990,
    8205,
    -90), (-6030, 666, -5613)), 0, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0376 : BasePool := (.node gPool6p51_pool51_part_0374
    gPool6p51_pool51_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0377 : BasePool := (.node gPool6p51_pool51_part_0373
    gPool6p51_pool51_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0378 : BasePool := (.node gPool6p51_pool51_part_0370
    gPool6p51_pool51_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0379 : BasePool := (.node gPool6p51_pool51_part_0363
    gPool6p51_pool51_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0380 : BasePool := (.node gPool6p51_pool51_part_0348
    gPool6p51_pool51_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0381 : BasePool := (.node gPool6p51_pool51_part_0317
    gPool6p51_pool51_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0382 : BasePool := (.leaf ⟨((-7105, -4060, -1160),
    (-3740,
    7105, -1960),
    (1960, -1160, -7945)), 2, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0383 : BasePool := (.leaf ⟨((6237, -2466, 4830), (-1650,
    -7875, -1890),
    (5166, 462, -6435)), 0, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0384 : BasePool := (.node gPool6p51_pool51_part_0382
    gPool6p51_pool51_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0385 : BasePool := (.leaf ⟨((-6391, -5080, -1288), (-88,
    2135, -7984),
    (5240, -6160, -1705)), 1, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0386 : BasePool := (.leaf ⟨((-5921, -3440, -4628),
    (-2272,
    -4705, 6404),
    (-5300, 5860, 2425)), 1, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0387 : BasePool := (.node gPool6p51_pool51_part_0385
    gPool6p51_pool51_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0388 : BasePool := (.node gPool6p51_pool51_part_0384
    gPool6p51_pool51_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0389 : BasePool := (.leaf ⟨((-4831, 3380, 5792), (6292,
    -185, 5356), (2320, 7540, -2465)), 1, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0390 : BasePool := (.leaf ⟨((-5663, 220, 6016), (6020,
    185,
    5660), (16, 8260, -287)), 1, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0391 : BasePool := (.node gPool6p51_pool51_part_0389
    gPool6p51_pool51_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0392 : BasePool := (.leaf ⟨((-6625, -640, -4900), (-4144,
    -3745,
    6092), (-2692, 7340, 2681)), 1, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0393 : BasePool := (.leaf ⟨((-545, 3760, -7340), (5216,
    5855, 2612),
    (6388, -4460, -2759)), 1, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0394 : BasePool := (.node gPool6p51_pool51_part_0392
    gPool6p51_pool51_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0395 : BasePool := (.node gPool6p51_pool51_part_0391
    gPool6p51_pool51_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0396 : BasePool := (.node gPool6p51_pool51_part_0388
    gPool6p51_pool51_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0397 : BasePool := (.leaf ⟨((4871, -1180, 6572),
    (-2428, 7265, 3104), (-6220, -3760, 3935)), 1, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0398 : BasePool := (.leaf ⟨((-3137, -7160, -2684),
    (7640, -2815, -1420), (316, -3020, 7687)), 1, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0399 : BasePool := (.node gPool6p51_pool51_part_0397
    gPool6p51_pool51_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0400 : BasePool := (.leaf ⟨((-673, 3020, 7664),
    (6100, -4985, 2500), (5536, 5860, -1823)), 1, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0401 : BasePool := (.leaf ⟨((-1, -8140, -1432), (-7732,
    -505, 2876), (-2920, 1340, -7615)), 1, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0402 : BasePool := (.node gPool6p51_pool51_part_0400
    gPool6p51_pool51_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0403 : BasePool := (.node gPool6p51_pool51_part_0399
    gPool6p51_pool51_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0404 : BasePool := (.leaf ⟨((-8095, -1540,
    -640), (-868, 6599, -4900), (1424, -4732, -6625)), 1, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0405 : BasePool := (.leaf ⟨((-6143, -4376,
    -3380), (1576, 3457, -7340), (5300, -6100, -1735)), 1, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0406 : BasePool := (.node gPool6p51_pool51_part_0404
    gPool6p51_pool51_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0407 : BasePool := (.leaf ⟨((-577,
    1736, 8060), (-1736, 7873, -1820), (-8060, -1820, -185)), 1, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0408 : BasePool := (.leaf ⟨((5249, -232,
    6380), (-6040, 2495, 5060), (-2068, -7876, 1415)), 1, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0409 : BasePool := (.node gPool6p51_pool51_part_0407
    gPool6p51_pool51_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0410 : BasePool := (.node gPool6p51_pool51_part_0406
    gPool6p51_pool51_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0411 : BasePool := (.node gPool6p51_pool51_part_0403
    gPool6p51_pool51_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0412 : BasePool := (.node gPool6p51_pool51_part_0396
    gPool6p51_pool51_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0413 : BasePool := (.leaf ⟨((-6905, -4460, -860), (-2668,
    5249, -5800), (3676, -4568, -5825)), 1, 4, 11,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0414 : BasePool := (.leaf ⟨((-647, 2596, -7820), (4796,
    6497, 1760), (6700, -4400, -2015)), 1, 4, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0415 : BasePool := (.node gPool6p51_pool51_part_0413
    gPool6p51_pool51_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0416 : BasePool := (.leaf ⟨((3385, -20, 7540), (-6740,
    -3713, 3016), (3380, -7384, -1537)), 1, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0417 : BasePool := (.leaf ⟨((-3455, -2156, 7192), (5740,
    4345, 4060), (-4840, 6692, -319)), 1, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0418 : BasePool := (.node gPool6p51_pool51_part_0416
    gPool6p51_pool51_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0419 : BasePool := (.node gPool6p51_pool51_part_0415
    gPool6p51_pool51_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0420 : BasePool := (.leaf ⟨((1375, -1616, -7988), (-4640,
    -6815, 580), (-6700, 4388, -2041)), 1, 5,
    18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0421 : BasePool := (.leaf ⟨((-3935, -1868, 7024), (4820,
    -6649, 932), (5440, 4540, 4255)), 1, 6, 9,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0422 : BasePool := (.node gPool6p51_pool51_part_0420
    gPool6p51_pool51_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0423 : BasePool := (.leaf ⟨((1025, 5912, 5684), (-8200,
    641,
    812), (140, -5740, 5945)), 1, 6, 12,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0424 : BasePool := (.leaf ⟨((-6815, 580, -4640), (-2780,
    -7097, 3196), (-3760, 4196, 6047)), 1, 6, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0425 : BasePool := (.node gPool6p51_pool51_part_0423
    gPool6p51_pool51_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0426 : BasePool := (.node gPool6p51_pool51_part_0422
    gPool6p51_pool51_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0427 : BasePool := (.node gPool6p51_pool51_part_0419
    gPool6p51_pool51_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0428 : BasePool := (.leaf ⟨((575, 1124, 8168), (860,
    8135,
    -1180), (-8200, 932,
    449)), 1, 6, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0429 : BasePool := (.leaf ⟨((-1985, -5480, -5860),
    (-5048,
    -3839, 5300), (-6236, 4852,
    -2425)), 2, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0430 : BasePool := (.node gPool6p51_pool51_part_0428
    gPool6p51_pool51_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0431 : BasePool := (.leaf ⟨((-505, -6940, -4460), (-3812,
    4159, -6040), (7316,
    1688, -3455)), 2, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0432 : BasePool := (.leaf ⟨((-2135, 2320, 7640), (-3152,
    -7511, 1400), (7336, -2552,
    2825)), 2, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0433 : BasePool := (.node gPool6p51_pool51_part_0431
    gPool6p51_pool51_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0434 : BasePool := (.node gPool6p51_pool51_part_0430
    gPool6p51_pool51_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0435 : BasePool := (.leaf ⟨((-991, 7412, 3520), (-2260,
    -3655, 7060),
    (7888, -116, 2465)), 2, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0436 : BasePool := (.leaf ⟨((-5503, -904, 6100), (3896,
    -6847, 2500), (4780,
    4540, 4985)), 2, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0437 : BasePool := (.node gPool6p51_pool51_part_0435
    gPool6p51_pool51_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0438 : BasePool := (.leaf ⟨((-1799, -332, 8060), (5740,
    -5855, 1040), (5668,
    5824, 1505)), 2, 1, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0439 : BasePool := (.leaf ⟨((5129, 6440, -728), (-728,
    1495,
    8096), (6440, -4960,
    1495)), 2, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0440 : BasePool := (.node gPool6p51_pool51_part_0438
    gPool6p51_pool51_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0441 : BasePool := (.node gPool6p51_pool51_part_0437
    gPool6p51_pool51_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0442 : BasePool := (.node gPool6p51_pool51_part_0434
    gPool6p51_pool51_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0443 : BasePool := (.node gPool6p51_pool51_part_0427
    gPool6p51_pool51_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0444 : BasePool := (.node gPool6p51_pool51_part_0412
    gPool6p51_pool51_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0445 : BasePool := (.leaf ⟨((55, 640, 8240), (7424,
    -3625, 232), (3632, 7400, -599)), 2, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0446 : BasePool := (.leaf ⟨((3199, -1160, 7532), (-4168,
    -7105,
    676), (6380, -4060, -3335)), 2, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0447 : BasePool := (.node gPool6p51_pool51_part_0445
    gPool6p51_pool51_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0448 : BasePool := (.leaf ⟨((-4001, -20, 7232), (-1268,
    -8135,
    -724), (7120, -1460, 3935)), 2, 2, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0449 : BasePool := (.leaf ⟨((-3961, 1700, -7052), (-3452,
    6625,
    3536), (6380, 4640, -2465)), 2, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0450 : BasePool := (.node gPool6p51_pool51_part_0448
    gPool6p51_pool51_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0451 : BasePool := (.node gPool6p51_pool51_part_0447
    gPool6p51_pool51_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0452 : BasePool := (.leaf ⟨((-5921, 3760, -4372),
    (-4672, 545, 6796), (3380, 7340, 1735)), 2, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0453 : BasePool := (.leaf ⟨((5953, 580, -5704), (-5060,
    -3335, -5620), (-2696, 7540, -2047)), 2, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0454 : BasePool := (.node gPool6p51_pool51_part_0452
    gPool6p51_pool51_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0455 : BasePool := (.leaf ⟨((1663, -6380, -4984),
    (7340, 3335, -1820), (3416, -4060, 6337)), 2, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0456 : BasePool := (.leaf ⟨((-2783, 640, -7756), (-6160,
    -5215, 1780), (-4756, 6380, 2233)), 2, 3, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0457 : BasePool := (.node gPool6p51_pool51_part_0455
    gPool6p51_pool51_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0458 : BasePool := (.node gPool6p51_pool51_part_0454
    gPool6p51_pool51_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0459 : BasePool := (.node gPool6p51_pool51_part_0451
    gPool6p51_pool51_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0460 : BasePool := (.leaf ⟨((-4423,
    164, -6980), (-5764, 4577, 3760), (3940, 6880, -2335)), 2, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0461 : BasePool := (.leaf ⟨((-3137, -2684,
    7160), (316, 7687, 3020), (-7640, 1420, -2815)), 2, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0462 : BasePool := (.node gPool6p51_pool51_part_0460
    gPool6p51_pool51_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0463 : BasePool := (.leaf ⟨((-6913,
    -3016, -3380), (-3016, -1537, 7540), (-3380, 7540, 185)), 2, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0464 : BasePool := (.leaf ⟨((7337, -3016,
    2320), (3784, 6313, -3760), (-400, 4400, 6985)), 2, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0465 : BasePool := (.node gPool6p51_pool51_part_0463
    gPool6p51_pool51_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0466 : BasePool := (.node gPool6p51_pool51_part_0462
    gPool6p51_pool51_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0467 : BasePool := (.leaf ⟨((7255, -2264, 3248), (1960,
    7945, 1160), (-3440, -248, 7511)), 2, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0468 : BasePool := (.leaf ⟨((-2135,
    -368, 7976), (4720, 6601, 1568), (-6440, 4960, -1495)), 2, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0469 : BasePool := (.node gPool6p51_pool51_part_0467
    gPool6p51_pool51_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0470 : BasePool := (.leaf ⟨((5335,
    1144, -6208), (-5240, 5335, -3520), (3520, 6208, 4169)), 2, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0471 : BasePool := (.leaf ⟨((6535, -2828,
    4196), (3020, 7679, 472), (-4060, 1160, 7105)), 2, 5, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0472 : BasePool := (.node gPool6p51_pool51_part_0470
    gPool6p51_pool51_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0473 : BasePool := (.node gPool6p51_pool51_part_0469
    gPool6p51_pool51_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0474 : BasePool := (.node gPool6p51_pool51_part_0466
    gPool6p51_pool51_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0475 : BasePool := (.node gPool6p51_pool51_part_0459
    gPool6p51_pool51_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0476 : BasePool := (.leaf ⟨((4255, -368, 7076), (-4960,
    -6049, 2668), (5060, -5620, -3335)), 2, 5, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0477 : BasePool := (.leaf ⟨((-1015, -2488, 7816), (-8120,
    -809, -1312), (1160, -7840, -2345)), 2, 5, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0478 : BasePool := (.node gPool6p51_pool51_part_0476
    gPool6p51_pool51_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0479 : BasePool := (.leaf ⟨((3265, -3704, -6628), (440,
    7295, -3860), (7580, 1172, 3079)), 2, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0480 : BasePool := (.leaf ⟨((-3935, -4820, -5440), (6220,
    967, -5356), (3760, -6644, 3167)), 2, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0481 : BasePool := (.node gPool6p51_pool51_part_0479
    gPool6p51_pool51_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0482 : BasePool := (.node gPool6p51_pool51_part_0478
    gPool6p51_pool51_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0483 : BasePool := (.leaf ⟨((-1735, -580, -8060), (-1700,
    -8033, 944), (-7900, 1856, 1567)), 2, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0484 : BasePool := (.leaf ⟨((575, 4904, 6628), (7640,
    -2815,
    1420), (3100, 6028, -4729)), 2, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0485 : BasePool := (.node gPool6p51_pool51_part_0483
    gPool6p51_pool51_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0486 : BasePool := (.leaf ⟨((-7585, 1856, -2708), (-2960,
    -6815, 3620), (-1420, 4292, 6919)), 2, 6, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0487 : BasePool := (.leaf ⟨((-1751, 4232, 6880), (6520,
    -3415, 3760), (4768, 6224, -2615)), 3, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0488 : BasePool := (.node gPool6p51_pool51_part_0486
    gPool6p51_pool51_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0489 : BasePool := (.node gPool6p51_pool51_part_0485
    gPool6p51_pool51_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0490 : BasePool := (.node gPool6p51_pool51_part_0482
    gPool6p51_pool51_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0491 : BasePool := (.leaf ⟨((809, 1312, 8120), (-7840,
    -2345, 1160), (2488, -7816, 1015)),
    3, 1, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0492 : BasePool := (.leaf ⟨((-4031, 4292, 5800), (-4540,
    3655, -5860), (-5608, -6044, 575)), 3, 1,
    20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0493 : BasePool := (.node gPool6p51_pool51_part_0491
    gPool6p51_pool51_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0494 : BasePool := (.leaf ⟨((-7175, -2140, -3500), (3196,
    1505, -7472), (2572, -7840, -479)), 3,
    2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0495 : BasePool := (.leaf ⟨((-3745, 340, -7360), (4916,
    6265, -2212), (5488, -5380, -3041)), 3, 2, 1,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0496 : BasePool := (.node gPool6p51_pool51_part_0494
    gPool6p51_pool51_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0497 : BasePool := (.node gPool6p51_pool51_part_0493
    gPool6p51_pool51_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0498 : BasePool := (.leaf ⟨((6433, 5120, 844), (-4720,
    5215,
    4340), (2156, -3860, 6983)), 3,
    2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0499 : BasePool := (.leaf ⟨((-1889, -2500, 7648), (-3748,
    7225, 1436), (-7120, -3140, -2785)), 3, 2,
    7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0500 : BasePool := (.node gPool6p51_pool51_part_0498
    gPool6p51_pool51_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0501 : BasePool := (.leaf ⟨((-1985, -5860, -5480), (6236,
    2425, -4852), (5048, -5300, 3839)), 3,
    2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0502 : BasePool := (.leaf ⟨((-5215, -4340, -4720), (5996,
    -1145, -5572), (2272, -6940, 3871)), 3, 2,
    9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0503 : BasePool := (.node gPool6p51_pool51_part_0501
    gPool6p51_pool51_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0504 : BasePool := (.node gPool6p51_pool51_part_0500
    gPool6p51_pool51_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0505 : BasePool := (.node gPool6p51_pool51_part_0497
    gPool6p51_pool51_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0506 : BasePool := (.node gPool6p51_pool51_part_0490
    gPool6p51_pool51_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0507 : BasePool := (.node gPool6p51_pool51_part_0475
    gPool6p51_pool51_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0508 : BasePool := (.node gPool6p51_pool51_part_0444
    gPool6p51_pool51_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0509 : BasePool := (.node gPool6p51_pool51_part_0381
    gPool6p51_pool51_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51_part_0510 : BasePool := (.node gPool6p51_pool51_part_0254
    gPool6p51_pool51_part_0509)

/-- Generated certificate root. -/
noncomputable def pool51 : BasePool := gPool6p51_pool51_part_0510

theorem pool51_ok : poolValid 19 29 dirs19 dirs29 pool51 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
