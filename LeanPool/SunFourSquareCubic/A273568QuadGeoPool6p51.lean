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
noncomputable abbrev gPool6p51_pool51Part0000 : BasePool := (.leaf ⟨((4553, 2320, 6496), (-2800,
    7735, -800), (-6304, -1760, 5047)), 4, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0001 : BasePool := (.leaf ⟨((-2825, 2360, 7400), (-3464,
    6665,
    -3448), (-6952, -4280, -1289)), 4, 3, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0002 : BasePool := (.node gPool6p51_pool51Part0000
    gPool6p51_pool51Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0003 : BasePool := (.leaf ⟨((-6815, 2780, -3760), (580,
    7097, 4196), (4640, 3196, -6047)), 4, 5, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0004 : BasePool := (.leaf ⟨((-7615, -2360, -2180),
    (-2920,
    7423,
    2164), (1340, 2764, -7673)), 4, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0005 : BasePool := (.node gPool6p51_pool51Part0003
    gPool6p51_pool51Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0006 : BasePool := (.node gPool6p51_pool51Part0002
    gPool6p51_pool51Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0007 : BasePool := (.leaf ⟨((4865, -1460, 6520),
    (1780, 8057, 476), (-6440, 1124, 5057)), 4, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0008 : BasePool := (.leaf ⟨((-575, -4252, 7064), (7900,
    -2311, -748), (2360, 6700, 4225)), 4, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0009 : BasePool := (.node gPool6p51_pool51Part0007
    gPool6p51_pool51Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0010 : BasePool := (.leaf ⟨((-8095, -1124, -1232),
    (-1540, 2695, 7660), (-640, 7732, -2849)), 4, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0011 : BasePool := (.leaf ⟨((-1015, -3944, 7192),
    (4760, -6185, -2720), (6680, 3808, 3031)), 4, 6, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0012 : BasePool := (.node gPool6p51_pool51Part0010
    gPool6p51_pool51Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0013 : BasePool := (.node gPool6p51_pool51Part0009
    gPool6p51_pool51Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0014 : BasePool := (.node gPool6p51_pool51Part0006
    gPool6p51_pool51Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0015 : BasePool := (.leaf ⟨((-1735, 6100, -5300), (-5300,
    3233, 5456), (6100, 4544, 3233)), 4, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0016 : BasePool := (.leaf ⟨((7295, -1964, 3352), (-2260,
    3655, 7060), (-3160, -7148, 2689)), 4, 6, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0017 : BasePool := (.node gPool6p51_pool51Part0015
    gPool6p51_pool51Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0018 : BasePool := (.leaf ⟨((385, -1960, -8020), (4280,
    6913, -1484), (7060, -4084, 1337)), 4, 6, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0019 : BasePool := (.leaf ⟨((-5795, -5510, 2090), (190,
    2755, 7790), (-5890, 5510, -1805)), 2, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0020 : BasePool := (.node gPool6p51_pool51Part0018
    gPool6p51_pool51Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0021 : BasePool := (.node gPool6p51_pool51Part0017
    gPool6p51_pool51Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0022 : BasePool := (.leaf ⟨((-5795, -2090, 5510), (5890,
    -1805, 5510), (-190, 7790, 2755)), 2, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0023 : BasePool := (.leaf ⟨((5945, -4060, 4060), (812,
    -5191, -6380), (5684, 4988, -3335)), 2, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0024 : BasePool := (.node gPool6p51_pool51Part0022
    gPool6p51_pool51Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0025 : BasePool := (.leaf ⟨((-3629, 5890, -4522), (4978,
    -1805, -6346), (-5510, -5510, -2755)), 2, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0026 : BasePool := (.leaf ⟨((-3501, -5970, 4518), (-270,
    5085, 6510), (-7482, 2610, -2349)), 0, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0027 : BasePool := (.node gPool6p51_pool51Part0025
    gPool6p51_pool51Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0028 : BasePool := (.node gPool6p51_pool51Part0024
    gPool6p51_pool51Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0029 : BasePool := (.node gPool6p51_pool51Part0021
    gPool6p51_pool51Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0030 : BasePool := (.node gPool6p51_pool51Part0014
    gPool6p51_pool51Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0031 : BasePool := (.leaf ⟨((5695, 1240, -5860), (-1960,
    -7255, -3440), (-5660, 3760,
    -4705)), 2, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0032 : BasePool := (.leaf ⟨((3655, 5860, -4540), (7060,
    -4295, 140), (-2260, -3940,
    -6905)), 2, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0033 : BasePool := (.node gPool6p51_pool51Part0031
    gPool6p51_pool51Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0034 : BasePool := (.leaf ⟨((-4865, -6680, 140), (1160,
    -1015, -8120), (6580,
    -4760, 1535)), 2, 0, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0035 : BasePool := (.leaf ⟨((4995, 2190, 6210), (-6066,
    4563, 3270), (-2562, -6534,
    4365)), 0, 4, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0036 : BasePool := (.node gPool6p51_pool51Part0034
    gPool6p51_pool51Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0037 : BasePool := (.node gPool6p51_pool51Part0033
    gPool6p51_pool51Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0038 : BasePool := (.leaf ⟨((2785, 7120, -3140), (-3440,
    -1865, -7280),
    (-6980, 3760, 2335)), 1, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0039 : BasePool := (.leaf ⟨((-6185, -2720, 4760), (5440,
    -3935, 4820), (680,
    6740, 4735)), 2, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0040 : BasePool := (.node gPool6p51_pool51Part0038
    gPool6p51_pool51Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0041 : BasePool := (.leaf ⟨((-7255, -1240, 3760), (-1960,
    -5695, -5660),
    (3440, -5860, 4705)), 2, 0, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0042 : BasePool := (.leaf ⟨((7725, 2250, -1890), (2934,
    -5613, 5310), (162,
    -5634, -6045)), 0, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0043 : BasePool := (.node gPool6p51_pool51Part0041
    gPool6p51_pool51Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0044 : BasePool := (.node gPool6p51_pool51Part0040
    gPool6p51_pool51Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0045 : BasePool := (.node gPool6p51_pool51Part0037
    gPool6p51_pool51Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0046 : BasePool := (.leaf ⟨((-6525, 1110, 4950), (-4698,
    -4365, -5214), (1914, -6930, 4077)), 0, 2, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0047 : BasePool := (.leaf ⟨((2349, 7830, -1218), (7050,
    -1485,
    4050), (3618, -2190, -7101)), 0, 2, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0048 : BasePool := (.node gPool6p51_pool51Part0046
    gPool6p51_pool51Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0049 : BasePool := (.leaf ⟨((-6579, 3690, -3378), (1110,
    -4365, -6930), (-4878, -5970, 2979)), 0, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0050 : BasePool := (.leaf ⟨((-7875, 1110, -2250), (522,
    -6525, -5046), (-2454, -4950, 6147)), 0, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0051 : BasePool := (.node gPool6p51_pool51Part0049
    gPool6p51_pool51Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0052 : BasePool := (.node gPool6p51_pool51Part0048
    gPool6p51_pool51Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0053 : BasePool := (.leaf ⟨((7875, -1650,
    1890), (-2466, -6237, 4830), (462, -5166, -6435)), 0, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0054 : BasePool := (.leaf ⟨((-3, 5454, -6210),
    (1890, -6045, -5310), (-8046, -1422, -1245)), 0, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0055 : BasePool := (.node gPool6p51_pool51Part0053
    gPool6p51_pool51Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0056 : BasePool := (.leaf ⟨((-3885, -7074,
    1782), (-270, 2157, 7974), (-7290, 3690, -1245)), 0, 6, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0057 : BasePool := (.leaf ⟨((-6535, -1540,
    4820), (4036, -6335, 3448), (3052, 5080, 5761)), 1, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0058 : BasePool := (.node gPool6p51_pool51Part0056
    gPool6p51_pool51Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0059 : BasePool := (.node gPool6p51_pool51Part0055
    gPool6p51_pool51Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0060 : BasePool := (.node gPool6p51_pool51Part0052
    gPool6p51_pool51Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0061 : BasePool := (.node gPool6p51_pool51Part0045
    gPool6p51_pool51Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0062 : BasePool := (.node gPool6p51_pool51Part0030
    gPool6p51_pool51Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0063 : BasePool := (.leaf ⟨((6919, -3620, -2708), (4292,
    6815, 1856), (1420, -2960, 7585)), 1, 2,
    9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0064 : BasePool := (.leaf ⟨((-319, 8120, 1508), (-8008,
    65,
    -2044), (-2020, -1540, 7865)), 1, 2, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0065 : BasePool := (.node gPool6p51_pool51Part0063
    gPool6p51_pool51Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0066 : BasePool := (.leaf ⟨((-6623, 1420, -4736), (4780,
    -185, -6740), (-1264, -8140, -673)), 1, 3,
    12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0067 : BasePool := (.leaf ⟨((4423, 6700, -1964), (500,
    2015,
    8000), (6964, -4400, 673)), 1, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0068 : BasePool := (.node gPool6p51_pool51Part0066
    gPool6p51_pool51Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0069 : BasePool := (.node gPool6p51_pool51Part0065
    gPool6p51_pool51Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0070 : BasePool := (.leaf ⟨((287, -8260, -16), (-5660,
    -185,
    -6020), (6016, 220, -5663)), 1, 3, 16,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0071 : BasePool := (.leaf ⟨((-1015, 1160, 8120), (-7816,
    2345, -1312), (-2488, -7840, 809)), 1, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0072 : BasePool := (.node gPool6p51_pool51Part0070
    gPool6p51_pool51Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0073 : BasePool := (.leaf ⟨((1375, -3788, 7216), (-6700,
    3641, 3188), (-4640, -6380, -2465)), 1, 5, 7,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0074 : BasePool := (.leaf ⟨((-5335, 5408, -3256), (2080,
    -2519, -7592), (-5960, -5720, 265)), 1, 5, 9,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0075 : BasePool := (.node gPool6p51_pool51Part0073
    gPool6p51_pool51Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0076 : BasePool := (.node gPool6p51_pool51Part0072
    gPool6p51_pool51Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0077 : BasePool := (.node gPool6p51_pool51Part0069
    gPool6p51_pool51Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0078 : BasePool := (.leaf ⟨((-4535, 6784, 1312), (640,
    1975,
    -8000), (-6880, -4288,
    -1609)), 1, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0079 : BasePool := (.leaf ⟨((3385, -3380, -6740), (-7540,
    -1537, -3016), (-20, 7384,
    -3713)), 1, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0080 : BasePool := (.node gPool6p51_pool51Part0078
    gPool6p51_pool51Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0081 : BasePool := (.leaf ⟨((4735, -2540, 6280), (6700,
    2887, -3884), (-1000,
    7316, 3713)), 1, 5, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0082 : BasePool := (.leaf ⟨((-3625, -7360, 1000), (7424,
    -3625, 232), (232, 1000,
    8201)), 2, 2, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0083 : BasePool := (.node gPool6p51_pool51Part0081
    gPool6p51_pool51Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0084 : BasePool := (.node gPool6p51_pool51Part0080
    gPool6p51_pool51Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0085 : BasePool := (.leaf ⟨((-4705, 5660, 3760), (-764,
    -4985, 6548),
    (6752, 3380, 3361)), 2, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0086 : BasePool := (.leaf ⟨((-2689, 4820, -6152), (4652,
    6215, 2836), (6280,
    -2540, -4735)), 2, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0087 : BasePool := (.node gPool6p51_pool51Part0085
    gPool6p51_pool51Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0088 : BasePool := (.leaf ⟨((2785, -1760, 7580), (-7664,
    -2015, 2348),
    (1348, -7820, -2311)), 2, 2, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0089 : BasePool := (.leaf ⟨((4553, -2320, 6496), (2800,
    7735, 800), (-6304,
    1760, 5047)), 2, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0090 : BasePool := (.node gPool6p51_pool51Part0088
    gPool6p51_pool51Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0091 : BasePool := (.node gPool6p51_pool51Part0087
    gPool6p51_pool51Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0092 : BasePool := (.node gPool6p51_pool51Part0084
    gPool6p51_pool51Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0093 : BasePool := (.node gPool6p51_pool51Part0077
    gPool6p51_pool51Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0094 : BasePool := (.leaf ⟨((-1025, 8140, -1000),
    (6644, 1415, 4708), (4808, -220, -6719)), 2, 3, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0095 : BasePool := (.leaf ⟨((8135, -340, 1420), (1396,
    -545, -8128), (428, 8240, -479)), 2, 3, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0096 : BasePool := (.node gPool6p51_pool51Part0094
    gPool6p51_pool51Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0097 : BasePool := (.leaf ⟨((5945, 140, 5740), (812,
    8159, -1040), (-5684, 1312, 5855)), 2, 4, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0098 : BasePool := (.leaf ⟨((2041, -7988, -580), (6700,
    1375,
    4640), (-4388, -1616, 6815)), 2, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0099 : BasePool := (.node gPool6p51_pool51Part0097
    gPool6p51_pool51Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0100 : BasePool := (.node gPool6p51_pool51Part0096
    gPool6p51_pool51Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0101 : BasePool := (.leaf ⟨((6905, 860, -4460), (1532,
    7199, 3760), (4276, -3968, 5855)), 2, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0102 : BasePool := (.leaf ⟨((-6905, -4460, 860), (-2668,
    5249,
    5800), (-3676, 4568, -5825)), 2, 4, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0103 : BasePool := (.node gPool6p51_pool51Part0101
    gPool6p51_pool51Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0104 : BasePool := (.leaf ⟨((-959, -6520, 4988), (-3512,
    4865, 5684), (-7420, -1460, -3335)), 4, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0105 : BasePool := (.leaf ⟨((2015, -2720, 7540), (5200,
    -5473,
    -3364), (6100, 5564, 377)), 4, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0106 : BasePool := (.node gPool6p51_pool51Part0104
    gPool6p51_pool51Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0107 : BasePool := (.node gPool6p51_pool51Part0103
    gPool6p51_pool51Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0108 : BasePool := (.node gPool6p51_pool51Part0100
    gPool6p51_pool51Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0109 : BasePool := (.leaf ⟨((4735, -2540,
    6280), (-2836, 6215, 4652), (-6152, -4820, 2689)), 1, 2, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0110 : BasePool := (.leaf ⟨((1501, 1330,
    -8018), (-2318, 7885, 874), (7790, 2090, 1805)), 1, 3, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0111 : BasePool := (.node gPool6p51_pool51Part0109
    gPool6p51_pool51Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0112 : BasePool := (.leaf ⟨((-1485, 6558,
    4806), (990, 4995, -6510), (-8070, -594, -1683)), 0, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0113 : BasePool := (.leaf ⟨((7295, 440, 3860),
    (88, 8191, -1100), (-3884, 1012, 7225)), 1, 4, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0114 : BasePool := (.node gPool6p51_pool51Part0112
    gPool6p51_pool51Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0115 : BasePool := (.node gPool6p51_pool51Part0111
    gPool6p51_pool51Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0116 : BasePool := (.leaf ⟨((-2111, 6748,
    -4280), (6500, 4025, 3140), (4648, -2564, -6335)), 1, 4, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0117 : BasePool := (.leaf ⟨((4319, 7040, -308),
    (2992, -1505, 7556), (6380, -4060, -3335)), 2, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0118 : BasePool := (.node gPool6p51_pool51Part0116
    gPool6p51_pool51Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0119 : BasePool := (.leaf ⟨((-1375, 6860,
    -4400), (5204, -2695, -5828), (-6272, -3740, -3871)), 2, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0120 : BasePool := (.leaf ⟨((-2425, 5300,
    5860), (-4628, -5921, 3440), (6404, -2272, 4705)), 2, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0121 : BasePool := (.node gPool6p51_pool51Part0119
    gPool6p51_pool51Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0122 : BasePool := (.node gPool6p51_pool51Part0118
    gPool6p51_pool51Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0123 : BasePool := (.node gPool6p51_pool51Part0115
    gPool6p51_pool51Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0124 : BasePool := (.node gPool6p51_pool51Part0108
    gPool6p51_pool51Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0125 : BasePool := (.node gPool6p51_pool51Part0093
    gPool6p51_pool51Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0126 : BasePool := (.node gPool6p51_pool51Part0062
    gPool6p51_pool51Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0127 : BasePool := (.leaf ⟨((-3071, 6328, 4340), (-3080,
    3265, -6940), (-7028, -4196,
    1145)), 2, 4, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0128 : BasePool := (.leaf ⟨((-2345, 3776, 6968), (-7040,
    2345, -3640), (-3640, -6968,
    2551)), 4, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0129 : BasePool := (.node gPool6p51_pool51Part0127
    gPool6p51_pool51Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0130 : BasePool := (.leaf ⟨((-2887, 5260, -5684), (-6580,
    -4865, -1160), (-4084,
    4120, 5887)), 4, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0131 : BasePool := (.leaf ⟨((5545, 4208, -4456), (-3760,
    7081, 2008), (4840, 680,
    6665)), 4, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0132 : BasePool := (.node gPool6p51_pool51Part0130
    gPool6p51_pool51Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0133 : BasePool := (.node gPool6p51_pool51Part0129
    gPool6p51_pool51Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0134 : BasePool := (.leaf ⟨((-3745, -340, -7360), (-7340,
    -545, 3760),
    (-640, 8240, -55)), 1, 0, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0135 : BasePool := (.leaf ⟨((531, -3858, 7290), (6642,
    -4131, -2670), (4890,
    6030, 2835)), 0, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0136 : BasePool := (.node gPool6p51_pool51Part0134
    gPool6p51_pool51Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0137 : BasePool := (.leaf ⟨((3583, -7400, -844), (5480,
    1985, 5860), (-5044,
    -3100, 5767)), 2, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0138 : BasePool := (.leaf ⟨((4735, 4820, 4760), (-6740,
    3935, 2720), (-680, -5440,
    6185)), 4, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0139 : BasePool := (.node gPool6p51_pool51Part0137
    gPool6p51_pool51Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0140 : BasePool := (.node gPool6p51_pool51Part0136
    gPool6p51_pool51Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0141 : BasePool := (.node gPool6p51_pool51Part0133
    gPool6p51_pool51Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0142 : BasePool := (.leaf ⟨((6335, -1540, -5080), (-5180,
    -65,
    -6440), (1160, 8120, -1015)), 1, 0, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0143 : BasePool := (.leaf ⟨((-6985, -3760, 2320), (-2320,
    6815,
    4060), (-3760, 2780, -6815)), 2, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0144 : BasePool := (.node gPool6p51_pool51Part0142
    gPool6p51_pool51Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0145 : BasePool := (.leaf ⟨((-1827, -7830, 1914), (-1914,
    -1485, -7902), (7830, -2190, -1485)), 0, 2, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0146 : BasePool := (.leaf ⟨((-1735, 3380, -7340), (8060,
    185, -1820), (-580, -7540, -3335)), 2, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0147 : BasePool := (.node gPool6p51_pool51Part0145
    gPool6p51_pool51Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0148 : BasePool := (.node gPool6p51_pool51Part0144
    gPool6p51_pool51Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0149 : BasePool := (.leaf ⟨((861, 702, -8190),
    (-702, 8211, 630), (8190, 630, 915)), 0, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0150 : BasePool := (.leaf ⟨((-4995, -5478, 3654), (6390,
    -2925, 4350), (-1590, 5454, 6003)), 0, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0151 : BasePool := (.node gPool6p51_pool51Part0149
    gPool6p51_pool51Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0152 : BasePool := (.leaf ⟨((-5715, 1758, 5706),
    (-5310, 2115, -5970), (-2730, -7794, -333)), 0, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0153 : BasePool := (.leaf ⟨((6003, 354, -5670),
    (2610, 7155, 3210), (5046, -4122, 5085)), 0, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0154 : BasePool := (.node gPool6p51_pool51Part0152
    gPool6p51_pool51Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0155 : BasePool := (.node gPool6p51_pool51Part0151
    gPool6p51_pool51Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0156 : BasePool := (.node gPool6p51_pool51Part0148
    gPool6p51_pool51Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0157 : BasePool := (.node gPool6p51_pool51Part0141
    gPool6p51_pool51Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0158 : BasePool := (.leaf ⟨((7347, -990, -3654), (846,
    8205,
    -522), (3690, 90, 7395)), 0, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0159 : BasePool := (.leaf ⟨((7725, -2610, 1350), (2898,
    7395, -2286), (-486, 2610, 7827)), 0, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0160 : BasePool := (.node gPool6p51_pool51Part0158
    gPool6p51_pool51Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0161 : BasePool := (.leaf ⟨((6525, 2610, -4350), (-4722,
    5715, -3654), (1854, 5370, 6003)), 0, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0162 : BasePool := (.leaf ⟨((-861, -2502, -7830), (-3798,
    -6861, 2610), (-7290, 3870, -435)), 0, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0163 : BasePool := (.node gPool6p51_pool51Part0161
    gPool6p51_pool51Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0164 : BasePool := (.node gPool6p51_pool51Part0160
    gPool6p51_pool51Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0165 : BasePool := (.leaf ⟨((-2115, 5970, -5310), (3870,
    5571, 4722), (6990, -1278, -4221)), 0, 6, 16,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0166 : BasePool := (.leaf ⟨((-4897, 1460, -6496), (6380,
    3335, -4060), (1904, -7420, -3103)), 1, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0167 : BasePool := (.node gPool6p51_pool51Part0165
    gPool6p51_pool51Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0168 : BasePool := (.leaf ⟨((1345, -8060, 1240), (3844,
    1735, 7108), (-7192, -580, 4031)), 1, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0169 : BasePool := (.leaf ⟨((-8119, -640, -1408), (-1408,
    -55, 8144), (-640, 8240, -55)), 1, 3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0170 : BasePool := (.node gPool6p51_pool51Part0168
    gPool6p51_pool51Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0171 : BasePool := (.node gPool6p51_pool51Part0167
    gPool6p51_pool51Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0172 : BasePool := (.node gPool6p51_pool51Part0164
    gPool6p51_pool51Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0173 : BasePool := (.leaf ⟨((-385, -7660, 3080), (-3244,
    -2695, -7108), (7592, -1540, -2881)), 1,
    3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0174 : BasePool := (.leaf ⟨((3385, -3380, -6740), (-2092,
    -7519, 2720), (-7244, 592, -3935)), 1, 4,
    13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0175 : BasePool := (.node gPool6p51_pool51Part0173
    gPool6p51_pool51Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0176 : BasePool := (.leaf ⟨((-7105, 1160, 4060), (1816,
    -6335, 4988), (3812, 5180, 5191)), 2, 2,
    1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0177 : BasePool := (.leaf ⟨((-1145, 6940, 4340), (4196,
    -3265, 6328), (7028, 3080, -3071)), 2, 2, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0178 : BasePool := (.node gPool6p51_pool51Part0176
    gPool6p51_pool51Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0179 : BasePool := (.node gPool6p51_pool51Part0175
    gPool6p51_pool51Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0180 : BasePool := (.leaf ⟨((4417, -1400, -6844), (-6920,
    -1985, -4060), (-956, 7900,
    -2233)), 2, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0181 : BasePool := (.leaf ⟨((-6335, 1540, -5080), (-4036,
    -6535, 3052), (-3448, 4820,
    5761)), 2, 2, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0182 : BasePool := (.node gPool6p51_pool51Part0180
    gPool6p51_pool51Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0183 : BasePool := (.leaf ⟨((-1567, 2960, -7556), (2080,
    7585, 2540), (7844,
    -1420, -2183)), 2, 2, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0184 : BasePool := (.leaf ⟨((727, -7160, 4064), (8200,
    265,
    -1000), (736, 4120,
    7127)), 2, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0185 : BasePool := (.node gPool6p51_pool51Part0183
    gPool6p51_pool51Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0186 : BasePool := (.node gPool6p51_pool51Part0182
    gPool6p51_pool51Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0187 : BasePool := (.node gPool6p51_pool51Part0179
    gPool6p51_pool51Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0188 : BasePool := (.node gPool6p51_pool51Part0172
    gPool6p51_pool51Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0189 : BasePool := (.node gPool6p51_pool51Part0157
    gPool6p51_pool51Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0190 : BasePool := (.leaf ⟨((-2233, -4060, 6844),
    (1340, 6815, 4480), (-7844, 2320, -1183)), 2, 3, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0191 : BasePool := (.leaf ⟨((-4423, -2836, -6380),
    (-6836, 223, 4640), (-1420, 7760, -2465)), 2, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0192 : BasePool := (.node gPool6p51_pool51Part0190
    gPool6p51_pool51Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0193 : BasePool := (.leaf ⟨((5281, 1792, -6100),
    (2800, -7775, 140), (-5708, -2156, -5575)), 2, 4, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0194 : BasePool := (.leaf ⟨((-1375, -6700, -4640),
    (-3788, -3641, 6380), (-7216, 3188, -2465)), 2, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0195 : BasePool := (.node gPool6p51_pool51Part0193
    gPool6p51_pool51Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0196 : BasePool := (.node gPool6p51_pool51Part0192
    gPool6p51_pool51Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0197 : BasePool := (.leaf ⟨((-6497,
    -704, 5060), (5104, -1247, 6380), (220, 8140, 1415)), 2, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0198 : BasePool := (.leaf ⟨((4031, -5608,
    4540), (5800, -575, -5860), (4292, 6044, 3655)), 2, 4, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0199 : BasePool := (.node gPool6p51_pool51Part0197
    gPool6p51_pool51Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0200 : BasePool := (.leaf ⟨((97, -5104,
    6500), (8096, -1247, -1100), (1660, 6380, 4985)), 4, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0201 : BasePool := (.leaf ⟨((2465, -4640, -6380),
    (3536, 6625, -3452), (7052, -1700, 3961)), 4, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0202 : BasePool := (.node gPool6p51_pool51Part0200
    gPool6p51_pool51Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0203 : BasePool := (.node gPool6p51_pool51Part0199
    gPool6p51_pool51Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0204 : BasePool := (.node gPool6p51_pool51Part0196
    gPool6p51_pool51Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0205 : BasePool := (.leaf ⟨((-6335, 3140, 4280), (-2564,
    4025, -6748), (-4648, -6500, -2111)), 4, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0206 : BasePool := (.leaf ⟨((-4865, -1780, 6440), (1460,
    -8057, -1124), (6520, 476, 5057)), 4, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0207 : BasePool := (.node gPool6p51_pool51Part0205
    gPool6p51_pool51Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0208 : BasePool := (.leaf ⟨((-185, 3380, -7540), (3380,
    6913, 3016), (7540, -3016, -1537)), 4, 6, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0209 : BasePool := (.leaf ⟨((-505, -6940, 4460), (-8140,
    1145, 860), (-1340, -4340, -6905)), 1, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0210 : BasePool := (.node gPool6p51_pool51Part0208
    gPool6p51_pool51Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0211 : BasePool := (.node gPool6p51_pool51Part0207
    gPool6p51_pool51Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0212 : BasePool := (.leaf ⟨((-6045, 5310, 1890), (1422,
    -1245, 8046), (5454, 6210, -3)), 0, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0213 : BasePool := (.leaf ⟨((-6723, -1350, 4614), (1914,
    6525, 4698), (-4410, 4890, -4995)), 0, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0214 : BasePool := (.node gPool6p51_pool51Part0212
    gPool6p51_pool51Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0215 : BasePool := (.leaf ⟨((7265, 3104, -2428), (3760,
    -3935, 6220), (1180, -6572, -4871)), 1, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0216 : BasePool := (.leaf ⟨((-3871, 5828, -4400), (3740,
    -2695, -6860), (-6272, -5204, -1375)), 2, 4, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0217 : BasePool := (.node gPool6p51_pool51Part0215
    gPool6p51_pool51Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0218 : BasePool := (.node gPool6p51_pool51Part0214
    gPool6p51_pool51Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0219 : BasePool := (.node gPool6p51_pool51Part0211
    gPool6p51_pool51Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0220 : BasePool := (.node gPool6p51_pool51Part0204
    gPool6p51_pool51Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0221 : BasePool := (.leaf ⟨((-1341, 5670, 5862), (5370,
    5085, -3690), (-6138, 3210,
    -4509)), 0, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0222 : BasePool := (.leaf ⟨((99, -5370, -6282), (-3510,
    -5715, 4830), (-7482, 2610,
    -2349)), 0, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0223 : BasePool := (.node gPool6p51_pool51Part0221
    gPool6p51_pool51Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0224 : BasePool := (.leaf ⟨((-2975, 2576, 7268), (7360,
    -1375, 3500), (2300,
    7732, -1799)), 4, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0225 : BasePool := (.leaf ⟨((5825, 4168, -4124), (-200,
    5951, 5732), (5860, -3940,
    4295)), 4, 6, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0226 : BasePool := (.node gPool6p51_pool51Part0224
    gPool6p51_pool51Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0227 : BasePool := (.node gPool6p51_pool51Part0223
    gPool6p51_pool51Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0228 : BasePool := (.leaf ⟨((531, 7290, 3858), (4890,
    2835,
    -6030),
    (-6642, 2670, -4131)), 0, 2, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0229 : BasePool := (.leaf ⟨((4345, -6860, 1540), (-4564,
    -1375, 6752),
    (-5348, -4400, -4511)), 1, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0230 : BasePool := (.node gPool6p51_pool51Part0228
    gPool6p51_pool51Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0231 : BasePool := (.leaf ⟨((-6215, 5260, 1420), (-3916,
    -2815,
    -6712), (-3788, -5720, 4609)), 1, 3, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0232 : BasePool := (.leaf ⟨((-7895, -1928, 1504), (2440,
    -5879,
    5272), (-160, 5480, 6185)), 1, 6, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0233 : BasePool := (.node gPool6p51_pool51Part0231
    gPool6p51_pool51Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0234 : BasePool := (.node gPool6p51_pool51Part0230
    gPool6p51_pool51Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0235 : BasePool := (.node gPool6p51_pool51Part0227
    gPool6p51_pool51Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0236 : BasePool := (.leaf ⟨((-7241, 2720,
    2912), (2912, 7735, 16), (-2720, 1040, -7735)), 4, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0237 : BasePool := (.leaf ⟨((-2465, -7424, 2668),
    (4640, -3625, -5800), (6380, -232, 5249)), 1, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0238 : BasePool := (.node gPool6p51_pool51Part0236
    gPool6p51_pool51Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0239 : BasePool := (.leaf ⟨((6525, 4890, 1350),
    (4698, -4995, -4614), (-1914, 4410, -6723)), 0, 3, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0240 : BasePool := (.leaf ⟨((-1485, 990, -8070),
    (-6558, -4995, 594), (-4806, 6510, 1683)), 0, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0241 : BasePool := (.node gPool6p51_pool51Part0239
    gPool6p51_pool51Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0242 : BasePool := (.node gPool6p51_pool51Part0238
    gPool6p51_pool51Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0243 : BasePool := (.leaf ⟨((3507,
    5274, -5310), (-1530, -5235, -6210), (-7326, 3618, -1245)), 0, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0244 : BasePool := (.leaf ⟨((915,
    -6930, -4410), (6930, -1731, 4158), (-4410, -4158, 5619)), 0, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0245 : BasePool := (.node gPool6p51_pool51Part0243
    gPool6p51_pool51Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0246 : BasePool := (.leaf ⟨((-2593, 3500, -7024), (5260,
    6265, 1180), (5824, -4100, -4193)), 1, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0247 : BasePool := (.leaf ⟨((6359, 5120, -1288), (4288,
    -6185, -3416), (-3080, 1960, -7415)), 1, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0248 : BasePool := (.node gPool6p51_pool51Part0246
    gPool6p51_pool51Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0249 : BasePool := (.node gPool6p51_pool51Part0245
    gPool6p51_pool51Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0250 : BasePool := (.node gPool6p51_pool51Part0242
    gPool6p51_pool51Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0251 : BasePool := (.node gPool6p51_pool51Part0235
    gPool6p51_pool51Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0252 : BasePool := (.node gPool6p51_pool51Part0220
    gPool6p51_pool51Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0253 : BasePool := (.node gPool6p51_pool51Part0189
    gPool6p51_pool51Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0254 : BasePool := (.node gPool6p51_pool51Part0126
    gPool6p51_pool51Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0255 : BasePool := (.leaf ⟨((-3103, -4060, -6496), (7420,
    -3335,
    -1460), (-1904, -6380, 4897)), 1, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0256 : BasePool := (.leaf ⟨((-8063, -1684, 680), (-1516,
    4537,
    -6740), (1000, -6700, -4735)), 4, 1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0257 : BasePool := (.node gPool6p51_pool51Part0255
    gPool6p51_pool51Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0258 : BasePool := (.leaf ⟨((5945, 5740, -140), (-5684,
    5855, -1312), (-812, 1040, 8159)), 4, 2, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0259 : BasePool := (.leaf ⟨((-7745, -1540, -2440), (2884,
    -4345,
    -6412), (-88, -6860, 4609)), 4, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0260 : BasePool := (.node gPool6p51_pool51Part0258
    gPool6p51_pool51Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0261 : BasePool := (.node gPool6p51_pool51Part0257
    gPool6p51_pool51Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0262 : BasePool := (.leaf ⟨((-1537, -5800, 5684),
    (-8120, 1015, -1160), (116, -5800, -5887)), 1, 2, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0263 : BasePool := (.leaf ⟨((5085, 3690, -5370), (6342,
    -4365, 3006), (-1494, -5970, -5517)), 0, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0264 : BasePool := (.node gPool6p51_pool51Part0262
    gPool6p51_pool51Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0265 : BasePool := (.leaf ⟨((-1865, -3440, 7280),
    (7120, 2785, 3140), (-3760, 6980, 2335)), 2, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0266 : BasePool := (.leaf ⟨((-6579, 4878, 1110), (-3378,
    -2979, -6930), (-3690, -5970, 4365)), 0, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0267 : BasePool := (.node gPool6p51_pool51Part0265
    gPool6p51_pool51Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0268 : BasePool := (.node gPool6p51_pool51Part0264
    gPool6p51_pool51Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0269 : BasePool := (.node gPool6p51_pool51Part0261
    gPool6p51_pool51Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0270 : BasePool := (.leaf ⟨((-4995,
    -2190, -6210), (-4158, -4995, 5106), (-5106, 6210, 1917)), 0, 2, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0271 : BasePool := (.leaf ⟨((-7725,
    -2862, -666), (-1890, 3405, 7290), (-2250, 6966, -3837)), 0, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0272 : BasePool := (.node gPool6p51_pool51Part0270
    gPool6p51_pool51Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0273 : BasePool := (.leaf ⟨((8095, 1660, 160), (412,
    -2759,
    7780), (1616, -7612, -2785)), 1, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0274 : BasePool := (.leaf ⟨((-7519, -592, 3380), (2720,
    3935, 6740), (-2092, 7244, -3385)), 1, 1, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0275 : BasePool := (.node gPool6p51_pool51Part0273
    gPool6p51_pool51Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0276 : BasePool := (.node gPool6p51_pool51Part0272
    gPool6p51_pool51Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0277 : BasePool := (.leaf ⟨((-8023, 440, -1936), (440,
    -7465, -3520), (-1936, -3520, 7223)), 1, 3, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0278 : BasePool := (.leaf ⟨((2825, 1400, 7640), (-6328,
    5129, 1400), (-4504, -6328, 2825)), 1, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0279 : BasePool := (.node gPool6p51_pool51Part0277
    gPool6p51_pool51Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0280 : BasePool := (.leaf ⟨((-6665, -4280, -2360),
    (-3448,
    1289, 7400), (-3464, 6952, -2825)), 1, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0281 : BasePool := (.leaf ⟨((3625, -4640, -5800), (-3616,
    4535, -5888), (6488, 5120, -41)), 2, 2, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0282 : BasePool := (.node gPool6p51_pool51Part0280
    gPool6p51_pool51Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0283 : BasePool := (.node gPool6p51_pool51Part0279
    gPool6p51_pool51Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0284 : BasePool := (.node gPool6p51_pool51Part0276
    gPool6p51_pool51Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0285 : BasePool := (.node gPool6p51_pool51Part0269
    gPool6p51_pool51Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0286 : BasePool := (.leaf ⟨((-7225, 3140, 2500), (1436,
    -2785, 7648), (3748, 7120,
    1889)), 2, 2, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0287 : BasePool := (.leaf ⟨((4255, 4540, -5440), (7004,
    -3655, 2428), (-1072, -5860,
    -5729)), 2, 3, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0288 : BasePool := (.node gPool6p51_pool51Part0286
    gPool6p51_pool51Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0289 : BasePool := (.leaf ⟨((8063, -1684, -680), (-1516,
    -4537, -6740), (1000,
    6700, -4735)), 2, 4, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0290 : BasePool := (.leaf ⟨((3487, -5216, -5380), (7216,
    3937, 860), (2020, -5060,
    6215)), 2, 4, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0291 : BasePool := (.node gPool6p51_pool51Part0289
    gPool6p51_pool51Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0292 : BasePool := (.node gPool6p51_pool51Part0288
    gPool6p51_pool51Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0293 : BasePool := (.leaf ⟨((7361, -3748, 280), (-220,
    185,
    8260), (-3752,
    -7364, 65)), 2, 4, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0294 : BasePool := (.leaf ⟨((-6215, -2020, 5060), (5380,
    -3487, 5216), (860, 7216,
    3937)), 4, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0295 : BasePool := (.node gPool6p51_pool51Part0293
    gPool6p51_pool51Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0296 : BasePool := (.leaf ⟨((6215, -5380, 860), (-5260,
    -6265, -1180), (1420, 340,
    -8135)), 1, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0297 : BasePool := (.leaf ⟨((-3357, -4626, -5970), (4350,
    -6525, 2610), (-6174, -2082,
    5085)), 0, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0298 : BasePool := (.node gPool6p51_pool51Part0296
    gPool6p51_pool51Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0299 : BasePool := (.node gPool6p51_pool51Part0295
    gPool6p51_pool51Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0300 : BasePool := (.node gPool6p51_pool51Part0292
    gPool6p51_pool51Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0301 : BasePool := (.leaf ⟨((-1485, 3210, -7470), (-7578,
    2205,
    2454), (2946, 7290, 2547)), 0, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0302 : BasePool := (.leaf ⟨((-8225, 640, 500), (-640,
    -1975,
    -8000),
    (-500, -8000, 2015)), 2, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0303 : BasePool := (.node gPool6p51_pool51Part0301
    gPool6p51_pool51Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0304 : BasePool := (.leaf ⟨((-2835, 4230, -6510), (294,
    -6867,
    -4590), (-7758, -1806, 2205)), 0, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0305 : BasePool := (.leaf ⟨((-4995, 6210, -2190), (5106,
    1917,
    -6210), (-4158, -5106, -4995)), 0, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0306 : BasePool := (.node gPool6p51_pool51Part0304
    gPool6p51_pool51Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0307 : BasePool := (.node gPool6p51_pool51Part0303
    gPool6p51_pool51Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0308 : BasePool := (.leaf ⟨((8205, -846, 522),
    (990, 7347, -3654), (-90, 3690, 7395)), 0, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0309 : BasePool := (.leaf ⟨((5085, 5670, 3210), (-5370,
    1341, 6138), (3690, -5862, 4509)), 0, 5, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0310 : BasePool := (.node gPool6p51_pool51Part0308
    gPool6p51_pool51Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0311 : BasePool := (.leaf ⟨((-5715, 5970, 90), (5310,
    5139, -3702), (-2730, -2502, -7389)), 0, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0312 : BasePool := (.leaf ⟨((7155, -4134, 162), (-3510,
    -6237, -4134), (2190, 3510, -7155)), 0, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0313 : BasePool := (.node gPool6p51_pool51Part0311
    gPool6p51_pool51Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0314 : BasePool := (.node gPool6p51_pool51Part0310
    gPool6p51_pool51Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0315 : BasePool := (.node gPool6p51_pool51Part0307
    gPool6p51_pool51Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0316 : BasePool := (.node gPool6p51_pool51Part0300
    gPool6p51_pool51Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0317 : BasePool := (.node gPool6p51_pool51Part0285
    gPool6p51_pool51Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0318 : BasePool := (.leaf ⟨((-3641, -3788, -6380),
    (-6700,
    -1375, 4640), (-3188, 7216, -2465)), 1, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0319 : BasePool := (.leaf ⟨((-4897, 1904, 6380), (-6496,
    -3103, -4060), (1460, -7420, 3335)), 1, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0320 : BasePool := (.node gPool6p51_pool51Part0318
    gPool6p51_pool51Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0321 : BasePool := (.leaf ⟨((-5887, -4120, -4084),
    (-1160,
    -4865, 6580), (-5684, 5260, 2887)), 1, 3, 1,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0322 : BasePool := (.leaf ⟨((7073, -3760, 2036), (-3200,
    -7265, -2300), (2836, 1180, -7673)), 1, 3, 14,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0323 : BasePool := (.node gPool6p51_pool51Part0321
    gPool6p51_pool51Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0324 : BasePool := (.node gPool6p51_pool51Part0320
    gPool6p51_pool51Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0325 : BasePool := (.leaf ⟨((7735, 2320, -1760), (-1552,
    7511, 3080), (2464, -2552, 7465)),
    1, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0326 : BasePool := (.leaf ⟨((2887, 4084, 6580), (-5684,
    5887, -1160), (-5260, -4120, 4865)), 1, 4,
    1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0327 : BasePool := (.node gPool6p51_pool51Part0325
    gPool6p51_pool51Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0328 : BasePool := (.leaf ⟨((2425, -5300, 5860), (-4628,
    -5921, -3440), (6404, -2272, -4705)), 1,
    4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0329 : BasePool := (.leaf ⟨((2785, 4192, 6556), (-6320,
    5281, -692), (-4540, -4780, 4985)), 1, 5, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0330 : BasePool := (.node gPool6p51_pool51Part0328
    gPool6p51_pool51Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0331 : BasePool := (.node gPool6p51_pool51Part0327
    gPool6p51_pool51Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0332 : BasePool := (.node gPool6p51_pool51Part0324
    gPool6p51_pool51Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0333 : BasePool := (.leaf ⟨((5215, 5488, 3316), (-5120,
    991,
    6412), (3860, -6100,
    4025)), 1, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0334 : BasePool := (.leaf ⟨((-5897, 5720, -904), (1000,
    -265, -8200), (-5704, -5960,
    -503)), 4, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0335 : BasePool := (.node gPool6p51_pool51Part0333
    gPool6p51_pool51Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0336 : BasePool := (.leaf ⟨((-7875, -2238, -1134),
    (-1890,
    2835, 7530), (-1650,
    7434, -3213)), 0, 5, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0337 : BasePool := (.leaf ⟨((-1985, 5860, -5480), (-6236,
    2425, 4852), (5048, 5300,
    3839)), 1, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0338 : BasePool := (.node gPool6p51_pool51Part0336
    gPool6p51_pool51Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0339 : BasePool := (.node gPool6p51_pool51Part0335
    gPool6p51_pool51Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0340 : BasePool := (.leaf ⟨((673, 8140, -1264), (-6740,
    -185, -4780),
    (-4736, 1420, 6623)), 2, 3, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0341 : BasePool := (.leaf ⟨((-6881, -800, 4508), (592,
    -8225, -556), (4540,
    -140, 6905)), 2, 3, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0342 : BasePool := (.node gPool6p51_pool51Part0340
    gPool6p51_pool51Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0343 : BasePool := (.leaf ⟨((-435, -2610, -7830), (-3870,
    -6861, 2502),
    (-7290, 3798, -861)), 0, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0344 : BasePool := (.leaf ⟨((2465, 7760, -1420), (-4640,
    223, -6836), (-6380,
    2836, 4423)), 1, 5, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0345 : BasePool := (.node gPool6p51_pool51Part0343
    gPool6p51_pool51Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0346 : BasePool := (.node gPool6p51_pool51Part0342
    gPool6p51_pool51Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0347 : BasePool := (.node gPool6p51_pool51Part0339
    gPool6p51_pool51Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0348 : BasePool := (.node gPool6p51_pool51Part0332
    gPool6p51_pool51Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0349 : BasePool := (.leaf ⟨((-6583, 4640, 1856),
    (-4640, -4535, -5120), (-1856, -5120, 6217)), 1, 2, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0350 : BasePool := (.leaf ⟨((6973, 3914, 2090),
    (-3686, 7277, -1330), (-2470, 190, 7885)), 4, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0351 : BasePool := (.node gPool6p51_pool51Part0349
    gPool6p51_pool51Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0352 : BasePool := (.leaf ⟨((589, -1102, -8170),
    (-7790, -2755, -190), (-2698, 7714, -1235)), 4, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0353 : BasePool := (.leaf ⟨((7315, -2090, 3230),
    (-3686, -5795, 4598), (1102, -5510, -6061)), 2, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0354 : BasePool := (.node gPool6p51_pool51Part0352
    gPool6p51_pool51Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0355 : BasePool := (.node gPool6p51_pool51Part0351
    gPool6p51_pool51Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0356 : BasePool := (.leaf ⟨((5855,
    5740, 1040), (-4460, 3455, 6040), (3760, -4840, 5545)), 3, 0, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0357 : BasePool := (.leaf ⟨((-2495, -6440,
    -4540), (-6040, -1495, 5440), (-5060, 4960, -4255)), 2, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0358 : BasePool := (.node gPool6p51_pool51Part0356
    gPool6p51_pool51Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0359 : BasePool := (.leaf ⟨((185,
    -6020, -5660), (-6740, -3385, 3380), (-4780, 4540, -4985)), 4, 0, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0360 : BasePool := (.leaf ⟨((-4995,
    -6462, -1266), (-6510, 5085, -270), (990, 834, -8163)), 0, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0361 : BasePool := (.node gPool6p51_pool51Part0359
    gPool6p51_pool51Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0362 : BasePool := (.node gPool6p51_pool51Part0358
    gPool6p51_pool51Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0363 : BasePool := (.node gPool6p51_pool51Part0355
    gPool6p51_pool51Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0364 : BasePool := (.leaf ⟨((-3555, -2106, 7158), (1590,
    7533, 3006), (-7290, 2670, -2835)), 0, 6, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0365 : BasePool := (.leaf ⟨((1341, 5370, -6138), (-5670,
    5085, 3210), (5862, 3690, 4509)), 0, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0366 : BasePool := (.node gPool6p51_pool51Part0364
    gPool6p51_pool51Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0367 : BasePool := (.leaf ⟨((-915, -4410, -6930), (5418,
    -5565, 2826), (-6174, -4230, 3507)), 0, 3, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0368 : BasePool := (.leaf ⟨((-915, -630, 8190), (7686,
    -2973, 630), (2898, 7686, 915)), 0, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0369 : BasePool := (.node gPool6p51_pool51Part0367
    gPool6p51_pool51Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0370 : BasePool := (.node gPool6p51_pool51Part0366
    gPool6p51_pool51Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0371 : BasePool := (.leaf ⟨((-963, 1134, -8130), (-5970,
    -5715, -90), (-5634, 5862, 1485)), 0, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0372 : BasePool := (.leaf ⟨((7725, -1350, 2610), (486,
    7827,
    2610), (-2898, -2286, 7395)), 0, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0373 : BasePool := (.node gPool6p51_pool51Part0371
    gPool6p51_pool51Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0374 : BasePool := (.leaf ⟨((5085, 1494, 6342), (-5370,
    5517, 3006), (-3690, -5970, 4365)), 0, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0375 : BasePool := (.leaf ⟨((-5565, 738, 6066), (990,
    8205,
    -90), (-6030, 666, -5613)), 0, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0376 : BasePool := (.node gPool6p51_pool51Part0374
    gPool6p51_pool51Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0377 : BasePool := (.node gPool6p51_pool51Part0373
    gPool6p51_pool51Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0378 : BasePool := (.node gPool6p51_pool51Part0370
    gPool6p51_pool51Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0379 : BasePool := (.node gPool6p51_pool51Part0363
    gPool6p51_pool51Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0380 : BasePool := (.node gPool6p51_pool51Part0348
    gPool6p51_pool51Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0381 : BasePool := (.node gPool6p51_pool51Part0317
    gPool6p51_pool51Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0382 : BasePool := (.leaf ⟨((-7105, -4060, -1160),
    (-3740,
    7105, -1960),
    (1960, -1160, -7945)), 2, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0383 : BasePool := (.leaf ⟨((6237, -2466, 4830), (-1650,
    -7875, -1890),
    (5166, 462, -6435)), 0, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0384 : BasePool := (.node gPool6p51_pool51Part0382
    gPool6p51_pool51Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0385 : BasePool := (.leaf ⟨((-6391, -5080, -1288), (-88,
    2135, -7984),
    (5240, -6160, -1705)), 1, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0386 : BasePool := (.leaf ⟨((-5921, -3440, -4628),
    (-2272,
    -4705, 6404),
    (-5300, 5860, 2425)), 1, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0387 : BasePool := (.node gPool6p51_pool51Part0385
    gPool6p51_pool51Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0388 : BasePool := (.node gPool6p51_pool51Part0384
    gPool6p51_pool51Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0389 : BasePool := (.leaf ⟨((-4831, 3380, 5792), (6292,
    -185, 5356), (2320, 7540, -2465)), 1, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0390 : BasePool := (.leaf ⟨((-5663, 220, 6016), (6020,
    185,
    5660), (16, 8260, -287)), 1, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0391 : BasePool := (.node gPool6p51_pool51Part0389
    gPool6p51_pool51Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0392 : BasePool := (.leaf ⟨((-6625, -640, -4900), (-4144,
    -3745,
    6092), (-2692, 7340, 2681)), 1, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0393 : BasePool := (.leaf ⟨((-545, 3760, -7340), (5216,
    5855, 2612),
    (6388, -4460, -2759)), 1, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0394 : BasePool := (.node gPool6p51_pool51Part0392
    gPool6p51_pool51Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0395 : BasePool := (.node gPool6p51_pool51Part0391
    gPool6p51_pool51Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0396 : BasePool := (.node gPool6p51_pool51Part0388
    gPool6p51_pool51Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0397 : BasePool := (.leaf ⟨((4871, -1180, 6572),
    (-2428, 7265, 3104), (-6220, -3760, 3935)), 1, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0398 : BasePool := (.leaf ⟨((-3137, -7160, -2684),
    (7640, -2815, -1420), (316, -3020, 7687)), 1, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0399 : BasePool := (.node gPool6p51_pool51Part0397
    gPool6p51_pool51Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0400 : BasePool := (.leaf ⟨((-673, 3020, 7664),
    (6100, -4985, 2500), (5536, 5860, -1823)), 1, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0401 : BasePool := (.leaf ⟨((-1, -8140, -1432), (-7732,
    -505, 2876), (-2920, 1340, -7615)), 1, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0402 : BasePool := (.node gPool6p51_pool51Part0400
    gPool6p51_pool51Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0403 : BasePool := (.node gPool6p51_pool51Part0399
    gPool6p51_pool51Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0404 : BasePool := (.leaf ⟨((-8095, -1540,
    -640), (-868, 6599, -4900), (1424, -4732, -6625)), 1, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0405 : BasePool := (.leaf ⟨((-6143, -4376,
    -3380), (1576, 3457, -7340), (5300, -6100, -1735)), 1, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0406 : BasePool := (.node gPool6p51_pool51Part0404
    gPool6p51_pool51Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0407 : BasePool := (.leaf ⟨((-577,
    1736, 8060), (-1736, 7873, -1820), (-8060, -1820, -185)), 1, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0408 : BasePool := (.leaf ⟨((5249, -232,
    6380), (-6040, 2495, 5060), (-2068, -7876, 1415)), 1, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0409 : BasePool := (.node gPool6p51_pool51Part0407
    gPool6p51_pool51Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0410 : BasePool := (.node gPool6p51_pool51Part0406
    gPool6p51_pool51Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0411 : BasePool := (.node gPool6p51_pool51Part0403
    gPool6p51_pool51Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0412 : BasePool := (.node gPool6p51_pool51Part0396
    gPool6p51_pool51Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0413 : BasePool := (.leaf ⟨((-6905, -4460, -860), (-2668,
    5249, -5800), (3676, -4568, -5825)), 1, 4, 11,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0414 : BasePool := (.leaf ⟨((-647, 2596, -7820), (4796,
    6497, 1760), (6700, -4400, -2015)), 1, 4, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0415 : BasePool := (.node gPool6p51_pool51Part0413
    gPool6p51_pool51Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0416 : BasePool := (.leaf ⟨((3385, -20, 7540), (-6740,
    -3713, 3016), (3380, -7384, -1537)), 1, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0417 : BasePool := (.leaf ⟨((-3455, -2156, 7192), (5740,
    4345, 4060), (-4840, 6692, -319)), 1, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0418 : BasePool := (.node gPool6p51_pool51Part0416
    gPool6p51_pool51Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0419 : BasePool := (.node gPool6p51_pool51Part0415
    gPool6p51_pool51Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0420 : BasePool := (.leaf ⟨((1375, -1616, -7988), (-4640,
    -6815, 580), (-6700, 4388, -2041)), 1, 5,
    18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0421 : BasePool := (.leaf ⟨((-3935, -1868, 7024), (4820,
    -6649, 932), (5440, 4540, 4255)), 1, 6, 9,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0422 : BasePool := (.node gPool6p51_pool51Part0420
    gPool6p51_pool51Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0423 : BasePool := (.leaf ⟨((1025, 5912, 5684), (-8200,
    641,
    812), (140, -5740, 5945)), 1, 6, 12,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0424 : BasePool := (.leaf ⟨((-6815, 580, -4640), (-2780,
    -7097, 3196), (-3760, 4196, 6047)), 1, 6, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0425 : BasePool := (.node gPool6p51_pool51Part0423
    gPool6p51_pool51Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0426 : BasePool := (.node gPool6p51_pool51Part0422
    gPool6p51_pool51Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0427 : BasePool := (.node gPool6p51_pool51Part0419
    gPool6p51_pool51Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0428 : BasePool := (.leaf ⟨((575, 1124, 8168), (860,
    8135,
    -1180), (-8200, 932,
    449)), 1, 6, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0429 : BasePool := (.leaf ⟨((-1985, -5480, -5860),
    (-5048,
    -3839, 5300), (-6236, 4852,
    -2425)), 2, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0430 : BasePool := (.node gPool6p51_pool51Part0428
    gPool6p51_pool51Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0431 : BasePool := (.leaf ⟨((-505, -6940, -4460), (-3812,
    4159, -6040), (7316,
    1688, -3455)), 2, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0432 : BasePool := (.leaf ⟨((-2135, 2320, 7640), (-3152,
    -7511, 1400), (7336, -2552,
    2825)), 2, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0433 : BasePool := (.node gPool6p51_pool51Part0431
    gPool6p51_pool51Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0434 : BasePool := (.node gPool6p51_pool51Part0430
    gPool6p51_pool51Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0435 : BasePool := (.leaf ⟨((-991, 7412, 3520), (-2260,
    -3655, 7060),
    (7888, -116, 2465)), 2, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0436 : BasePool := (.leaf ⟨((-5503, -904, 6100), (3896,
    -6847, 2500), (4780,
    4540, 4985)), 2, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0437 : BasePool := (.node gPool6p51_pool51Part0435
    gPool6p51_pool51Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0438 : BasePool := (.leaf ⟨((-1799, -332, 8060), (5740,
    -5855, 1040), (5668,
    5824, 1505)), 2, 1, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0439 : BasePool := (.leaf ⟨((5129, 6440, -728), (-728,
    1495,
    8096), (6440, -4960,
    1495)), 2, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0440 : BasePool := (.node gPool6p51_pool51Part0438
    gPool6p51_pool51Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0441 : BasePool := (.node gPool6p51_pool51Part0437
    gPool6p51_pool51Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0442 : BasePool := (.node gPool6p51_pool51Part0434
    gPool6p51_pool51Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0443 : BasePool := (.node gPool6p51_pool51Part0427
    gPool6p51_pool51Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0444 : BasePool := (.node gPool6p51_pool51Part0412
    gPool6p51_pool51Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0445 : BasePool := (.leaf ⟨((55, 640, 8240), (7424,
    -3625, 232), (3632, 7400, -599)), 2, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0446 : BasePool := (.leaf ⟨((3199, -1160, 7532), (-4168,
    -7105,
    676), (6380, -4060, -3335)), 2, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0447 : BasePool := (.node gPool6p51_pool51Part0445
    gPool6p51_pool51Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0448 : BasePool := (.leaf ⟨((-4001, -20, 7232), (-1268,
    -8135,
    -724), (7120, -1460, 3935)), 2, 2, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0449 : BasePool := (.leaf ⟨((-3961, 1700, -7052), (-3452,
    6625,
    3536), (6380, 4640, -2465)), 2, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0450 : BasePool := (.node gPool6p51_pool51Part0448
    gPool6p51_pool51Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0451 : BasePool := (.node gPool6p51_pool51Part0447
    gPool6p51_pool51Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0452 : BasePool := (.leaf ⟨((-5921, 3760, -4372),
    (-4672, 545, 6796), (3380, 7340, 1735)), 2, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0453 : BasePool := (.leaf ⟨((5953, 580, -5704), (-5060,
    -3335, -5620), (-2696, 7540, -2047)), 2, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0454 : BasePool := (.node gPool6p51_pool51Part0452
    gPool6p51_pool51Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0455 : BasePool := (.leaf ⟨((1663, -6380, -4984),
    (7340, 3335, -1820), (3416, -4060, 6337)), 2, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0456 : BasePool := (.leaf ⟨((-2783, 640, -7756), (-6160,
    -5215, 1780), (-4756, 6380, 2233)), 2, 3, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0457 : BasePool := (.node gPool6p51_pool51Part0455
    gPool6p51_pool51Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0458 : BasePool := (.node gPool6p51_pool51Part0454
    gPool6p51_pool51Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0459 : BasePool := (.node gPool6p51_pool51Part0451
    gPool6p51_pool51Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0460 : BasePool := (.leaf ⟨((-4423,
    164, -6980), (-5764, 4577, 3760), (3940, 6880, -2335)), 2, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0461 : BasePool := (.leaf ⟨((-3137, -2684,
    7160), (316, 7687, 3020), (-7640, 1420, -2815)), 2, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0462 : BasePool := (.node gPool6p51_pool51Part0460
    gPool6p51_pool51Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0463 : BasePool := (.leaf ⟨((-6913,
    -3016, -3380), (-3016, -1537, 7540), (-3380, 7540, 185)), 2, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0464 : BasePool := (.leaf ⟨((7337, -3016,
    2320), (3784, 6313, -3760), (-400, 4400, 6985)), 2, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0465 : BasePool := (.node gPool6p51_pool51Part0463
    gPool6p51_pool51Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0466 : BasePool := (.node gPool6p51_pool51Part0462
    gPool6p51_pool51Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0467 : BasePool := (.leaf ⟨((7255, -2264, 3248), (1960,
    7945, 1160), (-3440, -248, 7511)), 2, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0468 : BasePool := (.leaf ⟨((-2135,
    -368, 7976), (4720, 6601, 1568), (-6440, 4960, -1495)), 2, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0469 : BasePool := (.node gPool6p51_pool51Part0467
    gPool6p51_pool51Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0470 : BasePool := (.leaf ⟨((5335,
    1144, -6208), (-5240, 5335, -3520), (3520, 6208, 4169)), 2, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0471 : BasePool := (.leaf ⟨((6535, -2828,
    4196), (3020, 7679, 472), (-4060, 1160, 7105)), 2, 5, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0472 : BasePool := (.node gPool6p51_pool51Part0470
    gPool6p51_pool51Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0473 : BasePool := (.node gPool6p51_pool51Part0469
    gPool6p51_pool51Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0474 : BasePool := (.node gPool6p51_pool51Part0466
    gPool6p51_pool51Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0475 : BasePool := (.node gPool6p51_pool51Part0459
    gPool6p51_pool51Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0476 : BasePool := (.leaf ⟨((4255, -368, 7076), (-4960,
    -6049, 2668), (5060, -5620, -3335)), 2, 5, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0477 : BasePool := (.leaf ⟨((-1015, -2488, 7816), (-8120,
    -809, -1312), (1160, -7840, -2345)), 2, 5, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0478 : BasePool := (.node gPool6p51_pool51Part0476
    gPool6p51_pool51Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0479 : BasePool := (.leaf ⟨((3265, -3704, -6628), (440,
    7295, -3860), (7580, 1172, 3079)), 2, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0480 : BasePool := (.leaf ⟨((-3935, -4820, -5440), (6220,
    967, -5356), (3760, -6644, 3167)), 2, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0481 : BasePool := (.node gPool6p51_pool51Part0479
    gPool6p51_pool51Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0482 : BasePool := (.node gPool6p51_pool51Part0478
    gPool6p51_pool51Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0483 : BasePool := (.leaf ⟨((-1735, -580, -8060), (-1700,
    -8033, 944), (-7900, 1856, 1567)), 2, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0484 : BasePool := (.leaf ⟨((575, 4904, 6628), (7640,
    -2815,
    1420), (3100, 6028, -4729)), 2, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0485 : BasePool := (.node gPool6p51_pool51Part0483
    gPool6p51_pool51Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0486 : BasePool := (.leaf ⟨((-7585, 1856, -2708), (-2960,
    -6815, 3620), (-1420, 4292, 6919)), 2, 6, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0487 : BasePool := (.leaf ⟨((-1751, 4232, 6880), (6520,
    -3415, 3760), (4768, 6224, -2615)), 3, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0488 : BasePool := (.node gPool6p51_pool51Part0486
    gPool6p51_pool51Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0489 : BasePool := (.node gPool6p51_pool51Part0485
    gPool6p51_pool51Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0490 : BasePool := (.node gPool6p51_pool51Part0482
    gPool6p51_pool51Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0491 : BasePool := (.leaf ⟨((809, 1312, 8120), (-7840,
    -2345, 1160), (2488, -7816, 1015)),
    3, 1, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0492 : BasePool := (.leaf ⟨((-4031, 4292, 5800), (-4540,
    3655, -5860), (-5608, -6044, 575)), 3, 1,
    20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0493 : BasePool := (.node gPool6p51_pool51Part0491
    gPool6p51_pool51Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0494 : BasePool := (.leaf ⟨((-7175, -2140, -3500), (3196,
    1505, -7472), (2572, -7840, -479)), 3,
    2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0495 : BasePool := (.leaf ⟨((-3745, 340, -7360), (4916,
    6265, -2212), (5488, -5380, -3041)), 3, 2, 1,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0496 : BasePool := (.node gPool6p51_pool51Part0494
    gPool6p51_pool51Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0497 : BasePool := (.node gPool6p51_pool51Part0493
    gPool6p51_pool51Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0498 : BasePool := (.leaf ⟨((6433, 5120, 844), (-4720,
    5215,
    4340), (2156, -3860, 6983)), 3,
    2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0499 : BasePool := (.leaf ⟨((-1889, -2500, 7648), (-3748,
    7225, 1436), (-7120, -3140, -2785)), 3, 2,
    7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0500 : BasePool := (.node gPool6p51_pool51Part0498
    gPool6p51_pool51Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0501 : BasePool := (.leaf ⟨((-1985, -5860, -5480), (6236,
    2425, -4852), (5048, -5300, 3839)), 3,
    2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0502 : BasePool := (.leaf ⟨((-5215, -4340, -4720), (5996,
    -1145, -5572), (2272, -6940, 3871)), 3, 2,
    9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0503 : BasePool := (.node gPool6p51_pool51Part0501
    gPool6p51_pool51Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0504 : BasePool := (.node gPool6p51_pool51Part0500
    gPool6p51_pool51Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0505 : BasePool := (.node gPool6p51_pool51Part0497
    gPool6p51_pool51Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0506 : BasePool := (.node gPool6p51_pool51Part0490
    gPool6p51_pool51Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0507 : BasePool := (.node gPool6p51_pool51Part0475
    gPool6p51_pool51Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0508 : BasePool := (.node gPool6p51_pool51Part0444
    gPool6p51_pool51Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0509 : BasePool := (.node gPool6p51_pool51Part0381
    gPool6p51_pool51Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p51_pool51Part0510 : BasePool := (.node gPool6p51_pool51Part0254
    gPool6p51_pool51Part0509)

/-- Generated certificate root. -/
noncomputable def pool51 : BasePool := gPool6p51_pool51Part0510

theorem pool51_ok : poolValid 19 29 dirs19 dirs29 pool51 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
