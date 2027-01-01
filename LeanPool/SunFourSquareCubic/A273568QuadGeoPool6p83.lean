/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p83 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool83` for the quad geo pool6p83 case. -/
noncomputable abbrev gPool6p83_pool83Part0000 : BasePool := (.leaf ⟨((-7945, -1960, -1160),
    (-2264,
    7255, 3248), (248, 3440, -7511)), 2, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0001 : BasePool := (.leaf ⟨((-1375, -596, -8128), (-8140,
    505,
    1340), (400, 8228, -671)), 3, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0002 : BasePool := (.node gPool6p83_pool83Part0000
    gPool6p83_pool83Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0003 : BasePool := (.leaf ⟨((-1025, 140, -8200), (-5684,
    5945,
    812), (5912, 5740, -641)), 4, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0004 : BasePool := (.leaf ⟨((7155, 4122, 354), (-3210,
    5085,
    5670),
    (2610, -5046, 6003)), 0, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0005 : BasePool := (.node gPool6p83_pool83Part0003
    gPool6p83_pool83Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0006 : BasePool := (.node gPool6p83_pool83Part0002
    gPool6p83_pool83Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0007 : BasePool := (.leaf ⟨((-5887, -3316, -4760), (-116,
    -6713, 4820), (-5800, 3500, 4735)), 2, 1, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0008 : BasePool := (.leaf ⟨((-2135, -7760, 1880), (7504,
    -2615,
    -2272), (2728, 1120, 7721)), 2, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0009 : BasePool := (.node gPool6p83_pool83Part0007
    gPool6p83_pool83Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0010 : BasePool := (.leaf ⟨((7967, 1744, 1340), (1856,
    -8033,
    -580), (1180, 860, -8135)), 3, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0011 : BasePool := (.leaf ⟨((-4865, 3512, -5684), (6520,
    959, -4988),
    (-1460, -7420, -3335)), 3, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0012 : BasePool := (.node gPool6p83_pool83Part0010
    gPool6p83_pool83Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0013 : BasePool := (.node gPool6p83_pool83Part0009
    gPool6p83_pool83Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0014 : BasePool := (.node gPool6p83_pool83Part0006
    gPool6p83_pool83Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0015 : BasePool := (.leaf ⟨((-5663, -6016, 220),
    (16, 287, 8260), (-6020, 5660, -185)), 3, 4, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0016 : BasePool := (.leaf ⟨((-6045, 4410, 3510), (3114,
    -1677, 7470), (4698, 6786, -435)), 0, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0017 : BasePool := (.node gPool6p83_pool83Part0015
    gPool6p83_pool83Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0018 : BasePool := (.leaf ⟨((4703, -2540, -6304),
    (-5260, -6215, -1420), (-4304, 4820, -5153)), 3, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0019 : BasePool := (.leaf ⟨((1535, -140, -8120),
    (6580, 4865, 1160), (4760, -6680, 1015)), 4, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0020 : BasePool := (.node gPool6p83_pool83Part0018
    gPool6p83_pool83Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0021 : BasePool := (.node gPool6p83_pool83Part0017
    gPool6p83_pool83Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0022 : BasePool := (.leaf ⟨((1375, -6272,
    5204), (-4400, 3871, 5828), (-6860, -3740, -2695)), 2, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0023 : BasePool := (.leaf ⟨((6535, -20, 5060),
    (-2932, -6751, 3760), (4124, -4768, -5345)), 2, 1, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0024 : BasePool := (.node gPool6p83_pool83Part0022
    gPool6p83_pool83Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0025 : BasePool := (.leaf ⟨((8263, -140, 116),
    (140, 1535, -8120), (116, 8120, 1537)), 2, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0026 : BasePool := (.leaf ⟨((3839, -1960, -7052), (-2552,
    7105, -3364), (6860, 3740, 2695)), 2, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0027 : BasePool := (.node gPool6p83_pool83Part0025
    gPool6p83_pool83Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0028 : BasePool := (.node gPool6p83_pool83Part0024
    gPool6p83_pool83Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0029 : BasePool := (.node gPool6p83_pool83Part0021
    gPool6p83_pool83Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0030 : BasePool := (.node gPool6p83_pool83Part0014
    gPool6p83_pool83Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0031 : BasePool := (.leaf ⟨((3,
    8046, -1890), (6210, 1245, 5310), (5454, -1422, -6045)), 0, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0032 : BasePool := (.leaf ⟨((-1799, 8020,
    868), (-2132, 385, -7976), (-7780, -1960, 1985)), 1, 2, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0033 : BasePool := (.node gPool6p83_pool83Part0031
    gPool6p83_pool83Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0034 : BasePool := (.leaf ⟨((1663, -7340,
    -3416), (6380, 3335, -4060), (4984, -1820, 6337)), 1, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0035 : BasePool := (.leaf ⟨((-8135, 340, 1420),
    (-1396, 545, -8128), (-428, -8240, -479)), 1, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0036 : BasePool := (.node gPool6p83_pool83Part0034
    gPool6p83_pool83Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0037 : BasePool := (.node gPool6p83_pool83Part0033
    gPool6p83_pool83Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0038 : BasePool := (.leaf ⟨((-1537,
    8120, 116), (8120, 1535, 140), (116, 140, -8263)), 1, 3, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0039 : BasePool := (.leaf ⟨((-6143, -3380,
    -4376), (5300, -1735, -6100), (1576, -7340, 3457)), 1, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0040 : BasePool := (.node gPool6p83_pool83Part0038
    gPool6p83_pool83Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0041 : BasePool := (.leaf ⟨((-5447,
    6196, -500), (-1196, -1697, -8000), (-6100, -5200, 2015)), 1, 4, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0042 : BasePool := (.leaf ⟨((-7519,
    -2092, -2720), (-3380, 3385, 6740), (-592, 7244, -3935)), 2, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0043 : BasePool := (.node gPool6p83_pool83Part0041
    gPool6p83_pool83Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0044 : BasePool := (.node gPool6p83_pool83Part0040
    gPool6p83_pool83Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0045 : BasePool := (.node gPool6p83_pool83Part0037
    gPool6p83_pool83Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0046 : BasePool := (.leaf ⟨((377, -7780, 2764), (-580,
    -2785, -7760), (8236, 160, -673)), 2, 3, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0047 : BasePool := (.leaf ⟨((3455, -5740, 4840), (2156,
    -4345, -6692), (7192, 4060, -319)), 2, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0048 : BasePool := (.node gPool6p83_pool83Part0046
    gPool6p83_pool83Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0049 : BasePool := (.leaf ⟨((5825, 860, 5800), (3356,
    6215,
    -4292), (-4808, 5380, 4031)), 2, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0050 : BasePool := (.leaf ⟨((-6625, 4640, 1700), (-640,
    -3625, 7400), (4900, 5800, 3265)), 1, 0, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0051 : BasePool := (.node gPool6p83_pool83Part0049
    gPool6p83_pool83Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0052 : BasePool := (.node gPool6p83_pool83Part0048
    gPool6p83_pool83Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0053 : BasePool := (.leaf ⟨((-3809, -6812, -2720), (580,
    -3335, 7540), (-7312, 3284, 2015)), 1, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0054 : BasePool := (.leaf ⟨((-7775, 2800, -140), (1792,
    5281, 6100), (2156, 5708, -5575)), 1, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0055 : BasePool := (.node gPool6p83_pool83Part0053
    gPool6p83_pool83Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0056 : BasePool := (.leaf ⟨((-3871, 572, 7280), (-6500,
    -4025, -3140), (3328, -7196, 2335)), 1, 1, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0057 : BasePool := (.leaf ⟨((6985, -2960, 3280), (-4336,
    -3415, 6152), (-848, -6920, -4439)), 1, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0058 : BasePool := (.node gPool6p83_pool83Part0056
    gPool6p83_pool83Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0059 : BasePool := (.node gPool6p83_pool83Part0055
    gPool6p83_pool83Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0060 : BasePool := (.node gPool6p83_pool83Part0052
    gPool6p83_pool83Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0061 : BasePool := (.node gPool6p83_pool83Part0045
    gPool6p83_pool83Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0062 : BasePool := (.node gPool6p83_pool83Part0030
    gPool6p83_pool83Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0063 : BasePool := (.leaf ⟨((3935, 1460, -7120), (724,
    -8135, -1268), (-7232, -20,
    -4001)), 1, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0064 : BasePool := (.leaf ⟨((-3335, -5060, 5620), (-7076,
    4255, -368), (-2668, -4960,
    -6049)), 1, 2, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0065 : BasePool := (.node gPool6p83_pool83Part0063
    gPool6p83_pool83Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0066 : BasePool := (.leaf ⟨((8225, 500, 640), (212,
    -7609,
    3220), (784, -3188,
    -7585)), 2, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0067 : BasePool := (.leaf ⟨((-7615, -2920, -1340),
    (-1432,
    -1, 8140), (-2876, 7732,
    -505)), 2, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0068 : BasePool := (.node gPool6p83_pool83Part0066
    gPool6p83_pool83Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0069 : BasePool := (.node gPool6p83_pool83Part0065
    gPool6p83_pool83Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0070 : BasePool := (.leaf ⟨((5767, 844, -5860), (5044,
    3583,
    5480), (3100,
    -7400, 1985)), 2, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0071 : BasePool := (.leaf ⟨((-5855, 5740, 1040), (-332,
    -1799, 8060), (5824, 5668,
    1505)), 2, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0072 : BasePool := (.node gPool6p83_pool83Part0070
    gPool6p83_pool83Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0073 : BasePool := (.leaf ⟨((-2759, -7612, 1660), (-7780,
    2785, -160), (-412,
    -1616, -8095)), 3, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0074 : BasePool := (.leaf ⟨((-4865, -5260, 4120), (6580,
    -2887, 4084), (-1160,
    5684, 5887)), 3, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0075 : BasePool := (.node gPool6p83_pool83Part0073
    gPool6p83_pool83Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0076 : BasePool := (.node gPool6p83_pool83Part0072
    gPool6p83_pool83Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0077 : BasePool := (.node gPool6p83_pool83Part0069
    gPool6p83_pool83Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0078 : BasePool := (.leaf ⟨((3199, 7532, 1160), (6380,
    -3335,
    4060), (4168, -676, -7105)), 4, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0079 : BasePool := (.leaf ⟨((-809, 6280, -5312), (-1912,
    -5335,
    -6016), (-8000, 640, 1975)), 1, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0080 : BasePool := (.node gPool6p83_pool83Part0078
    gPool6p83_pool83Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0081 : BasePool := (.leaf ⟨((5767, -844, 5860), (-5044,
    3583,
    5480), (-3100, -7400, 1985)), 3, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0082 : BasePool := (.leaf ⟨((5047, -6304, 1760), (6496,
    4553, -2320),
    (800, 2800, 7735)), 4, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0083 : BasePool := (.node gPool6p83_pool83Part0081
    gPool6p83_pool83Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0084 : BasePool := (.node gPool6p83_pool83Part0080
    gPool6p83_pool83Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0085 : BasePool := (.leaf ⟨((-5945, 140, -5740), (-812,
    8159,
    1040), (5684, 1312, -5855)), 4, 1, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0086 : BasePool := (.leaf ⟨((-7175, -1516, 3812), (-140,
    -7585,
    -3280), (4100, -2912, 6559)), 4, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0087 : BasePool := (.node gPool6p83_pool83Part0085
    gPool6p83_pool83Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0088 : BasePool := (.leaf ⟨((-8201, 232, 1000), (1000,
    3625,
    7360), (-232, 7424, -3625)), 1, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0089 : BasePool := (.leaf ⟨((-185, 5356, -6292), (-7540,
    2465, 2320),
    (3380, 5792, 4831)), 2, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0090 : BasePool := (.node gPool6p83_pool83Part0088
    gPool6p83_pool83Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0091 : BasePool := (.node gPool6p83_pool83Part0087
    gPool6p83_pool83Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0092 : BasePool := (.node gPool6p83_pool83Part0084
    gPool6p83_pool83Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0093 : BasePool := (.node gPool6p83_pool83Part0077
    gPool6p83_pool83Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0094 : BasePool := (.leaf ⟨((-8071, 1340,
    1172), (28, -5345, 6304), (1780, 6160, 5215)), 1, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0095 : BasePool := (.leaf ⟨((-3935, 6220, 3760),
    (6572, 4871, -1180), (-3104, 2428, -7265)), 1, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0096 : BasePool := (.node gPool6p83_pool83Part0094
    gPool6p83_pool83Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0097 : BasePool := (.leaf ⟨((7361, -3352, 1700),
    (1240, 5695, 5860), (-3548, -4964, 5575)), 1, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0098 : BasePool := (.leaf ⟨((7585, 2080, -2540), (2192,
    -7969, 20), (-2444, -692, -7865)), 1, 1, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0099 : BasePool := (.node gPool6p83_pool83Part0097
    gPool6p83_pool83Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0100 : BasePool := (.node gPool6p83_pool83Part0096
    gPool6p83_pool83Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0101 : BasePool := (.leaf ⟨((4609, -5720,
    -3788), (6712, 2815, 3916), (-1420, -5260, 6215)), 1, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0102 : BasePool := (.leaf ⟨((-5855, -5740,
    -1040), (332, -1799, 8060), (-5824, 5668, 1505)), 3, 1, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0103 : BasePool := (.node gPool6p83_pool83Part0101
    gPool6p83_pool83Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0104 : BasePool := (.leaf ⟨((-6815,
    3760, 2780), (1856, -2335, 7708), (4292, 6980, 1081)), 2, 2, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0105 : BasePool := (.leaf ⟨((6185, -4640,
    -2920), (-160, -4553, 6896), (-5480, -5104, -3497)), 3, 5, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0106 : BasePool := (.node gPool6p83_pool83Part0104
    gPool6p83_pool83Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0107 : BasePool := (.node gPool6p83_pool83Part0103
    gPool6p83_pool83Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0108 : BasePool := (.node gPool6p83_pool83Part0100
    gPool6p83_pool83Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0109 : BasePool := (.leaf ⟨((2783, -7756, 640), (-4756,
    -2233, -6380), (6160, 1780, -5215)), 2, 1, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0110 : BasePool := (.leaf ⟨((5161, 6440, 448), (-4648,
    4105,
    -5464), (-4480, 3160, 6185)), 3, 2, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0111 : BasePool := (.node gPool6p83_pool83Part0109
    gPool6p83_pool83Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0112 : BasePool := (.leaf ⟨((-2349, 4518, -6510), (7482,
    3501, -270), (2610, -5970, -5085)), 0, 1, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0113 : BasePool := (.leaf ⟨((-263, -8084, -1700), (3284,
    -1663, 7400), (-7580, -440, 3265)), 1, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0114 : BasePool := (.node gPool6p83_pool83Part0112
    gPool6p83_pool83Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0115 : BasePool := (.node gPool6p83_pool83Part0111
    gPool6p83_pool83Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0116 : BasePool := (.leaf ⟨((-3961, 7052, -1700), (6380,
    2465, -4640), (-3452, -3536, -6625)), 2, 1, 5,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0117 : BasePool := (.leaf ⟨((-4031, 7108, -1240), (580,
    1735, 8060), (7192, 3844, -1345)), 2, 4, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0118 : BasePool := (.node gPool6p83_pool83Part0116
    gPool6p83_pool83Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0119 : BasePool := (.leaf ⟨((3629, 5510, 4978), (-4522,
    -2755, 6346), (5890, -5510, 1805)), 2, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0120 : BasePool := (.leaf ⟨((-1495, 5440, 6040), (4960,
    -4255, 5060), (6440, 4540, -2495)), 4, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0121 : BasePool := (.node gPool6p83_pool83Part0119
    gPool6p83_pool83Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0122 : BasePool := (.node gPool6p83_pool83Part0118
    gPool6p83_pool83Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0123 : BasePool := (.node gPool6p83_pool83Part0115
    gPool6p83_pool83Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0124 : BasePool := (.node gPool6p83_pool83Part0108
    gPool6p83_pool83Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0125 : BasePool := (.node gPool6p83_pool83Part0093
    gPool6p83_pool83Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0126 : BasePool := (.node gPool6p83_pool83Part0062
    gPool6p83_pool83Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0127 : BasePool := (.leaf ⟨((673, 1264, 8140), (-4736,
    -6623, 1420),
    (6740, -4780, 185)), 1, 1, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0128 : BasePool := (.leaf ⟨((377, -2764, -7780), (8236,
    673,
    160), (580,
    -7760, 2785)), 1, 1, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0129 : BasePool := (.node gPool6p83_pool83Part0127
    gPool6p83_pool83Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0130 : BasePool := (.leaf ⟨((2881, -7592, 1540), (3080,
    -385, -7660), (7108,
    3244, 2695)), 1, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0131 : BasePool := (.leaf ⟨((-6535, -4780, -1660),
    (-4852,
    6689, -160), (1436, 848,
    -8095)), 1, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0132 : BasePool := (.node gPool6p83_pool83Part0130
    gPool6p83_pool83Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0133 : BasePool := (.node gPool6p83_pool83Part0129
    gPool6p83_pool83Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0134 : BasePool := (.leaf ⟨((5761, 3448, -4820), (5080,
    -6335, 1540),
    (-3052, -4036, -6535)), 1, 1, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0135 : BasePool := (.leaf ⟨((-7105, -3640, -2140), (3944,
    -4225, -5908),
    (1508, -6100, 5369)), 1, 2, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0136 : BasePool := (.node gPool6p83_pool83Part0134
    gPool6p83_pool83Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0137 : BasePool := (.leaf ⟨((1345, 5704, -5828), (-1240,
    -5695,
    -5860), (-8060, 1828, -71)), 1, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0138 : BasePool := (.leaf ⟨((-4865, -3020, -5960), (-140,
    7417, -3644),
    (6680, -2044, -4417)), 1, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0139 : BasePool := (.node gPool6p83_pool83Part0137
    gPool6p83_pool83Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0140 : BasePool := (.node gPool6p83_pool83Part0136
    gPool6p83_pool83Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0141 : BasePool := (.node gPool6p83_pool83Part0133
    gPool6p83_pool83Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0142 : BasePool := (.leaf ⟨((6815, 1856, 4292),
    (3760, 2335, -6980), (-2780, 7708, 1081)), 1, 6, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0143 : BasePool := (.leaf ⟨((-4735, -916, -6712),
    (-6740, -185, 4780), (-680, 8212, -641)), 1, 6, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0144 : BasePool := (.node gPool6p83_pool83Part0142
    gPool6p83_pool83Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0145 : BasePool := (.leaf ⟨((-5945, -4676,
    -3332), (-4060, 6815, -2320), (4060, -32, -7199)), 1, 6, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0146 : BasePool := (.leaf ⟨((6335, 5180, 1160),
    (-3140, 5113, -5684), (-4280, 3916, 5887)), 1, 6, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0147 : BasePool := (.node gPool6p83_pool83Part0145
    gPool6p83_pool83Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0148 : BasePool := (.node gPool6p83_pool83Part0144
    gPool6p83_pool83Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0149 : BasePool := (.leaf ⟨((2345,
    -3640, -7040), (6968, -2551, 3640), (-3776, -6968, 2345)), 2, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0150 : BasePool := (.leaf ⟨((4553,
    -6496, 2320), (6304, 5047, 1760), (-2800, 800, 7735)), 2, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0151 : BasePool := (.node gPool6p83_pool83Part0149
    gPool6p83_pool83Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0152 : BasePool := (.leaf ⟨((-2815,
    -1420, -7640), (6028, 4729, -3100), (4904, -6628, -575)), 2, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0153 : BasePool := (.leaf ⟨((-6983,
    -3860, 2156), (4340, -5215, 4720), (-844, 5120, 6433)), 2, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0154 : BasePool := (.node gPool6p83_pool83Part0152
    gPool6p83_pool83Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0155 : BasePool := (.node gPool6p83_pool83Part0151
    gPool6p83_pool83Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0156 : BasePool := (.node gPool6p83_pool83Part0148
    gPool6p83_pool83Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0157 : BasePool := (.node gPool6p83_pool83Part0141
    gPool6p83_pool83Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0158 : BasePool := (.leaf ⟨((967, 6220, -5356), (-4820,
    -3935, -5440), (-6644, 3760, 3167)), 2, 3, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0159 : BasePool := (.leaf ⟨((-1567, 8060, -944), (-7900,
    -1735, -1700), (-1856, 580, 8033)), 2, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0160 : BasePool := (.node gPool6p83_pool83Part0158
    gPool6p83_pool83Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0161 : BasePool := (.leaf ⟨((-1633, -7840, 2044), (-7280,
    2335, 3140), (-3556, -1180, -7367)), 2, 3, 20,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0162 : BasePool := (.leaf ⟨((457, -2576, -7840), (-8176,
    -1207, -80), (-1120, 7760, -2615)), 2, 4, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0163 : BasePool := (.node gPool6p83_pool83Part0161
    gPool6p83_pool83Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0164 : BasePool := (.node gPool6p83_pool83Part0160
    gPool6p83_pool83Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0165 : BasePool := (.leaf ⟨((505, -8228, 596), (1340,
    671,
    8128), (-8140, -400, 1375)), 2,
    5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0166 : BasePool := (.leaf ⟨((6815, 4292, -1856), (2780,
    -1081, 7708), (3760, -6980, -2335)), 2, 6, 4,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0167 : BasePool := (.node gPool6p83_pool83Part0165
    gPool6p83_pool83Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0168 : BasePool := (.leaf ⟨((1025, 6476, 5032), (-8140,
    185,
    1420), (1000, -5132, 6401)), 2, 6, 9,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0169 : BasePool := (.leaf ⟨((1025, 5684, -5912), (140,
    5945,
    5740), (8200, -812, 641)), 2, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0170 : BasePool := (.node gPool6p83_pool83Part0168
    gPool6p83_pool83Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0171 : BasePool := (.node gPool6p83_pool83Part0167
    gPool6p83_pool83Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0172 : BasePool := (.node gPool6p83_pool83Part0164
    gPool6p83_pool83Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0173 : BasePool := (.leaf ⟨((3031, -7192, 2720), (6680,
    1015, -4760), (3808, 3944, 6185)),
    4, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0174 : BasePool := (.leaf ⟨((-6209, 5288, 1340), (5080,
    4865, 4340), (1988, 4084, -6905)), 4, 1, 19,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0175 : BasePool := (.node gPool6p83_pool83Part0173
    gPool6p83_pool83Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0176 : BasePool := (.leaf ⟨((-2209, 7888, -1100), (-6880,
    -2465, -3860), (-4012, -116, 7225)), 4, 1,
    20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0177 : BasePool := (.leaf ⟨((6625, 1700, 4640), (2428,
    -7879, -580), (4304, 1828, -6815)), 4, 4, 14,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0178 : BasePool := (.node gPool6p83_pool83Part0176
    gPool6p83_pool83Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0179 : BasePool := (.node gPool6p83_pool83Part0175
    gPool6p83_pool83Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0180 : BasePool := (.leaf ⟨((2465, 6880, -3860), (7888,
    -2209, 1100), (-116, -4012, -7225)),
    4, 4, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0181 : BasePool := (.leaf ⟨((2815, -6712, -3916), (5720,
    4609, -3788), (5260, -1420, 6215)), 4, 5,
    19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0182 : BasePool := (.node gPool6p83_pool83Part0180
    gPool6p83_pool83Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0183 : BasePool := (.leaf ⟨((4735, 6740, 680), (-6700,
    4537,
    1684), (1000, -1516, 8063)), 4, 6,
    4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0184 : BasePool := (.leaf ⟨((6815, 4640, -580), (3760,
    -6047, -4196), (-2780, 3196, -7097)), 1, 5, 17,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0185 : BasePool := (.node gPool6p83_pool83Part0183
    gPool6p83_pool83Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0186 : BasePool := (.node gPool6p83_pool83Part0182
    gPool6p83_pool83Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0187 : BasePool := (.node gPool6p83_pool83Part0179
    gPool6p83_pool83Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0188 : BasePool := (.node gPool6p83_pool83Part0172
    gPool6p83_pool83Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0189 : BasePool := (.node gPool6p83_pool83Part0157
    gPool6p83_pool83Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0190 : BasePool := (.leaf ⟨((65, -280, 8260), (-3752,
    -7361,
    -220),
    (7364, -3748, -185)), 2, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0191 : BasePool := (.leaf ⟨((-7745, 2440, -1540), (-88,
    -4609, -6860),
    (-2884, -6412, 4345)), 2, 1, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0192 : BasePool := (.node gPool6p83_pool83Part0190
    gPool6p83_pool83Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0193 : BasePool := (.leaf ⟨((-5887, -5800, -116), (-3080,
    3265,
    -6940), (4916, -4900, -4487)), 2, 2, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0194 : BasePool := (.leaf ⟨((-55, 8240, 640), (-8144, 55,
    -1408),
    (-1408, -640, 8119)), 2, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0195 : BasePool := (.node gPool6p83_pool83Part0193
    gPool6p83_pool83Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0196 : BasePool := (.node gPool6p83_pool83Part0192
    gPool6p83_pool83Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0197 : BasePool := (.leaf ⟨((-263, -116, -8260), (8116,
    1537, -280), (1540, -8120, 65)), 2, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0198 : BasePool := (.leaf ⟨((-6215, -1420, -5260), (3788,
    4609,
    -5720), (3916, -6712, -2815)), 4, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0199 : BasePool := (.node gPool6p83_pool83Part0197
    gPool6p83_pool83Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0200 : BasePool := (.leaf ⟨((1697, -4820, 6496), (-3020,
    -6535, -4060), (7504, -1540, -3103)), 4, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0201 : BasePool := (.leaf ⟨((-5249, 2068, 6040), (6380,
    1415,
    5060), (232, 7876, -2495)), 1, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0202 : BasePool := (.node gPool6p83_pool83Part0200
    gPool6p83_pool83Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0203 : BasePool := (.node gPool6p83_pool83Part0199
    gPool6p83_pool83Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0204 : BasePool := (.node gPool6p83_pool83Part0196
    gPool6p83_pool83Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0205 : BasePool := (.leaf ⟨((-5447, -500,
    6196), (-6100, 2015, -5200), (-1196, -8000, -1697)), 1, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0206 : BasePool := (.leaf ⟨((-3655, 2260,
    7060), (7412, 991, 3520), (116, 7888, -2465)), 4, 1, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0207 : BasePool := (.node gPool6p83_pool83Part0205
    gPool6p83_pool83Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0208 : BasePool := (.leaf ⟨((-319, 7192,
    4060), (4840, 3455, -5740), (-6692, 2156, -4345)), 4, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0209 : BasePool := (.leaf ⟨((1485, 4806, 6558),
    (8070, -1683, -594), (990, 6510, -4995)), 0, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0210 : BasePool := (.node gPool6p83_pool83Part0208
    gPool6p83_pool83Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0211 : BasePool := (.node gPool6p83_pool83Part0207
    gPool6p83_pool83Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0212 : BasePool := (.leaf ⟨((-1607,
    -7580, -2876), (6980, -2785, 3440), (-4124, -1760, 6943)), 1, 2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0213 : BasePool := (.leaf ⟨((-6815,
    -4640, 580), (-1616, 1375, -7988), (4388, -6700, -2041)), 1, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0214 : BasePool := (.node gPool6p83_pool83Part0212
    gPool6p83_pool83Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0215 : BasePool := (.leaf ⟨((-8135, 1180, -860), (1340,
    7967, -1744), (580, -1856, -8033)), 1, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0216 : BasePool := (.leaf ⟨((-2617, 7820, 556), (6380,
    2465,
    -4640), (-4556, -1040, -6817)), 2, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0217 : BasePool := (.node gPool6p83_pool83Part0215
    gPool6p83_pool83Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0218 : BasePool := (.node gPool6p83_pool83Part0214
    gPool6p83_pool83Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0219 : BasePool := (.node gPool6p83_pool83Part0211
    gPool6p83_pool83Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0220 : BasePool := (.node gPool6p83_pool83Part0204
    gPool6p83_pool83Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0221 : BasePool := (.leaf ⟨((6143, 5300, 1576), (3380,
    -1735, -7340), (-4376, 6100, -3457)),
    2, 3, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0222 : BasePool := (.leaf ⟨((-3455, 6440, 3860), (2488,
    4991, -6100), (-7084, -1388, -4025)), 4, 4,
    5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0223 : BasePool := (.node gPool6p83_pool83Part0221
    gPool6p83_pool83Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0224 : BasePool := (.leaf ⟨((-3415, -7160, 2320), (6920,
    -1985, 4060), (-2960, 3620, 6815)), 4,
    0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0225 : BasePool := (.leaf ⟨((7807, 1876, 1960), (-2324,
    1543, 7780), (1400, -7900, 1985)), 1, 1, 17,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0226 : BasePool := (.node gPool6p83_pool83Part0224
    gPool6p83_pool83Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0227 : BasePool := (.node gPool6p83_pool83Part0223
    gPool6p83_pool83Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0228 : BasePool := (.leaf ⟨((-6143, 3380, 4376), (-5300,
    -1735, -6100), (-1576, -7340,
    3457)), 4, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0229 : BasePool := (.leaf ⟨((-3335, 4060, 6380), (1820,
    -6337, 4984), (7340, 3416, 1663)),
    2, 5, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0230 : BasePool := (.node gPool6p83_pool83Part0228
    gPool6p83_pool83Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0231 : BasePool := (.leaf ⟨((-5945, 4508, -3556), (4060,
    -319, -7192), (-4060, -6920,
    -1985)), 4, 5, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0232 : BasePool := (.leaf ⟨((2835, 6510, 4230), (-1890,
    -3789, 7098), (7530, -3402,
    189)), 0, 5, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0233 : BasePool := (.node gPool6p83_pool83Part0231
    gPool6p83_pool83Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0234 : BasePool := (.node gPool6p83_pool83Part0230
    gPool6p83_pool83Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0235 : BasePool := (.node gPool6p83_pool83Part0227
    gPool6p83_pool83Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0236 : BasePool := (.leaf ⟨((-1823, 5860, 5536), (-2500,
    4985,
    -6100), (-7664, -3020, 673)), 1, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0237 : BasePool := (.leaf ⟨((343, -7760, 2824), (-4720,
    2135, 6440),
    (-6776, -1880, -4343)), 1, 2, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0238 : BasePool := (.node gPool6p83_pool83Part0236
    gPool6p83_pool83Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0239 : BasePool := (.leaf ⟨((5687, 5984, -400), (5216,
    -4663,
    4400), (2960, -3280, -6985)), 1, 4, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0240 : BasePool := (.leaf ⟨((7223, -3520, 1936), (3520,
    7465, 440),
    (-1936, 440, 8023)), 2, 3, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0241 : BasePool := (.node gPool6p83_pool83Part0239
    gPool6p83_pool83Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0242 : BasePool := (.node gPool6p83_pool83Part0238
    gPool6p83_pool83Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0243 : BasePool := (.leaf ⟨((-6913, 1484, -4280), (-4084,
    1337, 7060), (1960, 8020, -385)), 2, 4, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0244 : BasePool := (.leaf ⟨((-4255, 932, 7024), (-4540,
    -6649,
    -1868), (5440, -4820, 3935)), 2, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0245 : BasePool := (.node gPool6p83_pool83Part0243
    gPool6p83_pool83Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0246 : BasePool := (.leaf ⟨((-287, 5660, -6016), (8260,
    185,
    -220), (-16, -6020, -5663)), 4, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0247 : BasePool := (.leaf ⟨((1025, -5684, -5912), (-140,
    5945, -5740),
    (8200, 812, 641)), 4, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0248 : BasePool := (.node gPool6p83_pool83Part0246
    gPool6p83_pool83Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0249 : BasePool := (.node gPool6p83_pool83Part0245
    gPool6p83_pool83Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0250 : BasePool := (.node gPool6p83_pool83Part0242
    gPool6p83_pool83Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0251 : BasePool := (.node gPool6p83_pool83Part0235
    gPool6p83_pool83Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0252 : BasePool := (.node gPool6p83_pool83Part0220
    gPool6p83_pool83Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0253 : BasePool := (.node gPool6p83_pool83Part0189
    gPool6p83_pool83Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0254 : BasePool := (.node gPool6p83_pool83Part0126
    gPool6p83_pool83Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0255 : BasePool := (.leaf ⟨((2825, 5272, 5704), (-7400,
    3671, 272), (-2360, -5200, 5975)), 4, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0256 : BasePool := (.leaf ⟨((1537, 5684, -5800), (-5516,
    5063, 3500), (5960, 3220, 4735)), 4, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0257 : BasePool := (.node gPool6p83_pool83Part0255
    gPool6p83_pool83Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0258 : BasePool := (.leaf ⟨((1537, 5800, -5684), (-5800,
    -3265, -4900), (-5684, 4900, 3463)), 1, 2, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0259 : BasePool := (.leaf ⟨((4193, -4100, 5824), (1180,
    -6265, -5260), (7024, 3500, -2593)), 4, 2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0260 : BasePool := (.node gPool6p83_pool83Part0258
    gPool6p83_pool83Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0261 : BasePool := (.node gPool6p83_pool83Part0257
    gPool6p83_pool83Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0262 : BasePool := (.leaf ⟨((-435, 7830, -2610), (7290,
    -861, -3798), (-3870, -2502, -6861)), 0, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0263 : BasePool := (.leaf ⟨((-769, 1208, -8140), (8200,
    -575, -860), (-692, -8156, -1145)), 1, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0264 : BasePool := (.node gPool6p83_pool83Part0262
    gPool6p83_pool83Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0265 : BasePool := (.leaf ⟨((2815, 6712, 3916), (-5720,
    4609, -3788), (-5260, -1420, 6215)), 1, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0266 : BasePool := (.leaf ⟨((2465, 7052, 3536), (-6380,
    3961, -3452), (-4640, -1700, 6625)), 1, 5, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0267 : BasePool := (.node gPool6p83_pool83Part0265
    gPool6p83_pool83Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0268 : BasePool := (.node gPool6p83_pool83Part0264
    gPool6p83_pool83Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0269 : BasePool := (.node gPool6p83_pool83Part0261
    gPool6p83_pool83Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0270 : BasePool := (.leaf ⟨((1505, -3196, -7472), (2140,
    -7175, 3500), (-7840, -2572,
    -479)), 2, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0271 : BasePool := (.leaf ⟨((-833, -7420, -3544), (4540,
    -3385, 6020), (-6856, -1340,
    4417)), 4, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0272 : BasePool := (.node gPool6p83_pool83Part0270
    gPool6p83_pool83Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0273 : BasePool := (.leaf ⟨((-6881, 4508, 800), (-4540,
    -6905, -140), (592, -556,
    8225)), 4, 4, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0274 : BasePool := (.leaf ⟨((5687, -400, -5984), (2960,
    -6985, 3280), (-5216, -4400,
    -4663)), 2, 2, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0275 : BasePool := (.node gPool6p83_pool83Part0273
    gPool6p83_pool83Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0276 : BasePool := (.node gPool6p83_pool83Part0272
    gPool6p83_pool83Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0277 : BasePool := (.leaf ⟨((8057, -1460, -1124), (1780,
    4865, 6440),
    (-476, -6520, 5057)), 4, 2, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0278 : BasePool := (.leaf ⟨((-2335, -7196, 3328), (-3140,
    4025, 6500),
    (-7280, 572, -3871)), 4, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0279 : BasePool := (.node gPool6p83_pool83Part0277
    gPool6p83_pool83Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0280 : BasePool := (.leaf ⟨((-2047, -2696, 7540), (-5704,
    5953, 580),
    (-5620, -5060, -3335)), 4, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0281 : BasePool := (.leaf ⟨((-6665, 2360, 4280), (3464,
    -2825, 6952),
    (3448, 7400, 1289)), 4, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0282 : BasePool := (.node gPool6p83_pool83Part0280
    gPool6p83_pool83Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0283 : BasePool := (.node gPool6p83_pool83Part0279
    gPool6p83_pool83Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0284 : BasePool := (.node gPool6p83_pool83Part0276
    gPool6p83_pool83Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0285 : BasePool := (.node gPool6p83_pool83Part0269
    gPool6p83_pool83Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0286 : BasePool := (.leaf ⟨((-5335, -2080,
    5960), (5408, 2519, 5720), (-3256, 7592, -265)), 1, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0287 : BasePool := (.leaf ⟨((199, -5060, 6532),
    (-6532, 3905, 3224), (-5060, -5240, -3905)), 1, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0288 : BasePool := (.node gPool6p83_pool83Part0286
    gPool6p83_pool83Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0289 : BasePool := (.leaf ⟨((-833, 7420,
    3544), (-4540, -3385, 6020), (6856, -1340, 4417)), 1, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0290 : BasePool := (.leaf ⟨((3935, 4820, -5440),
    (1868, -6649, -4540), (-7024, 932, -4255)), 1, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0291 : BasePool := (.node gPool6p83_pool83Part0289
    gPool6p83_pool83Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0292 : BasePool := (.node gPool6p83_pool83Part0288
    gPool6p83_pool83Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0293 : BasePool := (.leaf ⟨((3335,
    4988, 5684), (-1820, 6559, -4688), (-7340, 640, 3745)), 1, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0294 : BasePool := (.leaf ⟨((2015, -7312,
    3284), (2720, 3809, 6812), (-7540, -580, 3335)), 1, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0295 : BasePool := (.node gPool6p83_pool83Part0293
    gPool6p83_pool83Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0296 : BasePool := (.leaf ⟨((6815, 1340,
    -4480), (-4060, -2233, -6844), (-2320, 7844, -1183)), 1, 5, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0297 : BasePool := (.leaf ⟨((2825, 3464,
    -6952), (2360, 6665, 4280), (7400, -3448, 1289)), 1, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0298 : BasePool := (.node gPool6p83_pool83Part0296
    gPool6p83_pool83Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0299 : BasePool := (.node gPool6p83_pool83Part0295
    gPool6p83_pool83Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0300 : BasePool := (.node gPool6p83_pool83Part0292
    gPool6p83_pool83Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0301 : BasePool := (.leaf ⟨((833, -6856, 4540), (-3544,
    -4417, -6020), (7420, -1340, -3385)), 2, 1, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0302 : BasePool := (.leaf ⟨((-4343, 3976, -5800), (-5176,
    2807, 5800), (4760, 6680, 1015)), 2, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0303 : BasePool := (.node gPool6p83_pool83Part0301
    gPool6p83_pool83Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0304 : BasePool := (.leaf ⟨((223, -7760, -2836), (-4640,
    -2465, 6380), (-6836, 1420, -4423)), 2, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0305 : BasePool := (.leaf ⟨((-2465, 7060, -3520), (-116,
    3655, 7412), (7888, 2260, -991)), 2, 2, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0306 : BasePool := (.node gPool6p83_pool83Part0304
    gPool6p83_pool83Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0307 : BasePool := (.node gPool6p83_pool83Part0303
    gPool6p83_pool83Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0308 : BasePool := (.leaf ⟨((2047, 5620, -5704), (-7540,
    3335, 580), (2696, 5060, 5953)), 2, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0309 : BasePool := (.leaf ⟨((-3713, -6740, -3016), (-20,
    3385, -7540), (7384, -3380, -1537)), 2, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0310 : BasePool := (.node gPool6p83_pool83Part0308
    gPool6p83_pool83Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0311 : BasePool := (.leaf ⟨((-3871, -2272, 6940), (-4720,
    -5215, -4340), (5572, -5996, 1145)), 2, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0312 : BasePool := (.leaf ⟨((5975, 4400, 3640), (-5008,
    6569, 280), (-2744, -2408, 7415)), 2, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0313 : BasePool := (.node gPool6p83_pool83Part0311
    gPool6p83_pool83Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0314 : BasePool := (.node gPool6p83_pool83Part0310
    gPool6p83_pool83Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0315 : BasePool := (.node gPool6p83_pool83Part0307
    gPool6p83_pool83Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0316 : BasePool := (.node gPool6p83_pool83Part0300
    gPool6p83_pool83Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0317 : BasePool := (.node gPool6p83_pool83Part0285
    gPool6p83_pool83Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0318 : BasePool := (.leaf ⟨((-5215, -1780, 6160), (1172,
    -8071, -1340), (6304,
    28, 5345)), 2, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0319 : BasePool := (.leaf ⟨((377, 8236, -580), (2764,
    -673,
    -7760), (-7780, 160,
    -2785)), 3, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0320 : BasePool := (.node gPool6p83_pool83Part0318
    gPool6p83_pool83Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0321 : BasePool := (.leaf ⟨((-3193, 7060, 2876), (-7540,
    -2465, -2320), (-1124,
    -3520, 7393)), 3, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0322 : BasePool := (.leaf ⟨((-3745, -5684, 4688), (7340,
    -3335, 1820), (640, 4988,
    6559)), 3, 5, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0323 : BasePool := (.node gPool6p83_pool83Part0321
    gPool6p83_pool83Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0324 : BasePool := (.node gPool6p83_pool83Part0320
    gPool6p83_pool83Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0325 : BasePool := (.leaf ⟨((3457, -6100, 4376), (7340,
    1735, -3380),
    (1576, 5300, 6143)), 4, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0326 : BasePool := (.leaf ⟨((-2465, -7060, -3520), (116,
    3655, -7412), (7888,
    -2260, -991)), 4, 2, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0327 : BasePool := (.node gPool6p83_pool83Part0325
    gPool6p83_pool83Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0328 : BasePool := (.leaf ⟨((1375, -8140, -400), (596,
    505,
    -8228), (8128,
    1340, 671)), 4, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0329 : BasePool := (.leaf ⟨((2615, -6320, -4640), (5552,
    -1961, 5800), (-5536, -4952,
    3625)), 4, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0330 : BasePool := (.node gPool6p83_pool83Part0328
    gPool6p83_pool83Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0331 : BasePool := (.node gPool6p83_pool83Part0327
    gPool6p83_pool83Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0332 : BasePool := (.node gPool6p83_pool83Part0324
    gPool6p83_pool83Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0333 : BasePool := (.leaf ⟨((-505, -4460, 6940), (-5708,
    -4831,
    -3520), (5956, -5008, -2785)), 4, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0334 : BasePool := (.leaf ⟨((-1823, 7664, -2500), (-5536,
    673,
    6100), (5860, 3020, 4985)), 4, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0335 : BasePool := (.node gPool6p83_pool83Part0333
    gPool6p83_pool83Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0336 : BasePool := (.leaf ⟨((1145, -2948, 7636), (860,
    7711,
    2848), (-8140, 400, 1375)), 4, 5, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0337 : BasePool := (.leaf ⟨((-5855, -5824, 332), (1040,
    -1505, -8060),
    (5740, -5668, 1799)), 4, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0338 : BasePool := (.node gPool6p83_pool83Part0336
    gPool6p83_pool83Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0339 : BasePool := (.node gPool6p83_pool83Part0335
    gPool6p83_pool83Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0340 : BasePool := (.leaf ⟨((449, 932, -8200), (-1180,
    8135,
    860), (8168, 1124, 575)), 1, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0341 : BasePool := (.leaf ⟨((3455, 6440, 3860), (-6104,
    -65,
    5572),
    (4372, -5180, 4729)), 1, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0342 : BasePool := (.node gPool6p83_pool83Part0340
    gPool6p83_pool83Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0343 : BasePool := (.leaf ⟨((-4663, 4400, 5216), (3280,
    6985, -2960),
    (-5984, 400, -5687)), 1, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0344 : BasePool := (.leaf ⟨((449, 8200, 932), (8168,
    -575,
    1124), (1180, 860,
    -8135)), 3, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0345 : BasePool := (.node gPool6p83_pool83Part0343
    gPool6p83_pool83Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0346 : BasePool := (.node gPool6p83_pool83Part0342
    gPool6p83_pool83Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0347 : BasePool := (.node gPool6p83_pool83Part0339
    gPool6p83_pool83Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0348 : BasePool := (.node gPool6p83_pool83Part0332
    gPool6p83_pool83Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0349 : BasePool := (.leaf ⟨((-2183, -1420, 7844), (-2540,
    -7585, -2080), (7556, -2960, 1567)), 4, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0350 : BasePool := (.leaf ⟨((1375, 5204, 6272), (-6860,
    -2695, 3740), (4400, -5828, 3871)), 4, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0351 : BasePool := (.node gPool6p83_pool83Part0349
    gPool6p83_pool83Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0352 : BasePool := (.leaf ⟨((2519, -7360, 2792),
    (6208, 55, -5456), (4840, 3760, 5545)), 1, 2, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0353 : BasePool := (.leaf ⟨((7361, -1240, 3548), (3352,
    5695, -4964), (-1700, 5860, 5575)), 1, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0354 : BasePool := (.node gPool6p83_pool83Part0352
    gPool6p83_pool83Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0355 : BasePool := (.node gPool6p83_pool83Part0351
    gPool6p83_pool83Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0356 : BasePool := (.leaf ⟨((-1015, 6440,
    -5080), (5800, 4183, 4144), (5800, -3056, -5033)), 1, 5, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0357 : BasePool := (.leaf ⟨((1415, 6380,
    -5060), (8140, -1247, 704), (-220, -5104, -6497)), 2, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0358 : BasePool := (.node gPool6p83_pool83Part0356
    gPool6p83_pool83Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0359 : BasePool := (.leaf ⟨((-2755,
    6118, -4826), (-5510, -5149, -3382), (-5510, 2090, 5795)), 4, 5, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0360 : BasePool := (.leaf ⟨((-1985,
    -6236, -5048), (-5860, -2425, 5300), (-5480, 4852, -3839)), 1, 5, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0361 : BasePool := (.node gPool6p83_pool83Part0359
    gPool6p83_pool83Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0362 : BasePool := (.node gPool6p83_pool83Part0358
    gPool6p83_pool83Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0363 : BasePool := (.node gPool6p83_pool83Part0355
    gPool6p83_pool83Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0364 : BasePool := (.leaf ⟨((-3935, -6740, -2720), (1460,
    2297, -7804), (7120, -4196, 97)), 1, 5, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0365 : BasePool := (.leaf ⟨((-3745, 640, -7340), (4688,
    6559, -1820), (5684, -4988, -3335)), 4, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0366 : BasePool := (.node gPool6p83_pool83Part0364
    gPool6p83_pool83Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0367 : BasePool := (.leaf ⟨((2569, -5992, -5080), (-3160,
    4105, -6440), (7192, 3944, -1015)), 4, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0368 : BasePool := (.leaf ⟨((-6905, 3716, 2612), (-3940,
    -7265, -80), (2260, -1312, 7841)), 4, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0369 : BasePool := (.node gPool6p83_pool83Part0367
    gPool6p83_pool83Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0370 : BasePool := (.node gPool6p83_pool83Part0366
    gPool6p83_pool83Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0371 : BasePool := (.leaf ⟨((-3655, 4540, 5860), (-7004,
    -4255, -1072), (2428, -5440, 5729)), 4, 2,
    15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0372 : BasePool := (.leaf ⟨((6335, -4648, -2564), (-4280,
    -2111, -6748), (3140, 6500, -4025)), 2, 5, 14,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0373 : BasePool := (.node gPool6p83_pool83Part0371
    gPool6p83_pool83Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0374 : BasePool := (.leaf ⟨((-7265, 3760, -1180), (3200,
    7073, 2836), (2300, 2036, -7673)), 2, 6, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0375 : BasePool := (.leaf ⟨((7295, -3352, -1964), (3160,
    2689, 7148), (-2260, -7060, 3655)), 2, 6, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0376 : BasePool := (.node gPool6p83_pool83Part0374
    gPool6p83_pool83Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0377 : BasePool := (.node gPool6p83_pool83Part0373
    gPool6p83_pool83Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0378 : BasePool := (.node gPool6p83_pool83Part0370
    gPool6p83_pool83Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0379 : BasePool := (.node gPool6p83_pool83Part0363
    gPool6p83_pool83Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0380 : BasePool := (.node gPool6p83_pool83Part0348
    gPool6p83_pool83Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0381 : BasePool := (.node gPool6p83_pool83Part0317
    gPool6p83_pool83Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0382 : BasePool := (.leaf ⟨((-4663, 5216, 4400), (5984,
    5687,
    -400), (-3280, 2960, -6985)), 1, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0383 : BasePool := (.leaf ⟨((3457, 6100, -4376), (-7340,
    1735,
    -3380), (-1576, 5300, 6143)), 1, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0384 : BasePool := (.node gPool6p83_pool83Part0382
    gPool6p83_pool83Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0385 : BasePool := (.leaf ⟨((-7489, -580, -3448), (2948,
    3335, -6964), (1880, -7540, -2815)), 1, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0386 : BasePool := (.leaf ⟨((-2425, -5860, 5300), (-6404,
    4705, 2272), (-4628, -3440, -5921)), 1, 3, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0387 : BasePool := (.node gPool6p83_pool83Part0385
    gPool6p83_pool83Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0388 : BasePool := (.node gPool6p83_pool83Part0384
    gPool6p83_pool83Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0389 : BasePool := (.leaf ⟨((809, 8120,
    -1312), (2488, 1015, 7816), (7840, -1160, -2345)), 1, 3, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0390 : BasePool := (.leaf ⟨((-5215, -6160,
    1780), (-6304, 5345, 28), (-1172, -1340, -8071)), 2, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0391 : BasePool := (.node gPool6p83_pool83Part0389
    gPool6p83_pool83Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0392 : BasePool := (.leaf ⟨((-2785,
    -5860, -5120), (4796, -5575, 3772), (-6128, -1700, 5279)), 2, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0393 : BasePool := (.leaf ⟨((4087,
    -7160, 584), (6520, 3415, -3760), (3016, 2320, 7337)), 2, 3, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0394 : BasePool := (.node gPool6p83_pool83Part0392
    gPool6p83_pool83Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0395 : BasePool := (.node gPool6p83_pool83Part0391
    gPool6p83_pool83Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0396 : BasePool := (.node gPool6p83_pool83Part0388
    gPool6p83_pool83Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0397 : BasePool := (.leaf ⟨((-647, 6220, -5404), (4340,
    4865, 5080), (7004, -2440, -3647)), 2, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0398 : BasePool := (.leaf ⟨((-5975, 5200, 2360), (-5552,
    -6089, -640), (1336, -2048, 7895)), 2, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0399 : BasePool := (.node gPool6p83_pool83Part0397
    gPool6p83_pool83Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0400 : BasePool := (.leaf ⟨((4673, -5764, 3640), (2236,
    -2873, -7420), (6440, 5180, -65)), 2, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0401 : BasePool := (.leaf ⟨((3625, -7424, -232), (7360,
    3625, -1000), (1000, 232, 8201)), 2, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0402 : BasePool := (.node gPool6p83_pool83Part0400
    gPool6p83_pool83Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0403 : BasePool := (.node gPool6p83_pool83Part0399
    gPool6p83_pool83Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0404 : BasePool := (.leaf ⟨((-2495, -7868, -424), (4540,
    -1799, 6668), (-6440, 1780, 4865)), 2, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0405 : BasePool := (.leaf ⟨((-2975, -7268, 2576), (-2300,
    -1799, -7732), (7360, -3500, -1375)), 2, 5, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0406 : BasePool := (.node gPool6p83_pool83Part0404
    gPool6p83_pool83Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0407 : BasePool := (.leaf ⟨((545, -6796, 4672), (-7340,
    1735, 3380), (-3760, -4372, -5921)), 2, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0408 : BasePool := (.leaf ⟨((4865, -6520, -1460), (6440,
    5057, -1124), (1780, -476, 8057)), 2, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0409 : BasePool := (.node gPool6p83_pool83Part0407
    gPool6p83_pool83Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0410 : BasePool := (.node gPool6p83_pool83Part0406
    gPool6p83_pool83Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0411 : BasePool := (.node gPool6p83_pool83Part0403
    gPool6p83_pool83Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0412 : BasePool := (.node gPool6p83_pool83Part0396
    gPool6p83_pool83Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0413 : BasePool := (.leaf ⟨((-553, -3104, 7640), (6496,
    4553, 2320), (-5080, 6160, 2135)),
    3, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0414 : BasePool := (.leaf ⟨((-127, 7864, 2540), (8264,
    127,
    20), (-20, 2540, -7865)), 3, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0415 : BasePool := (.node gPool6p83_pool83Part0413
    gPool6p83_pool83Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0416 : BasePool := (.leaf ⟨((-1289, -8152, -440), (-4120,
    265, 7160), (-7048, 1336, -4105)), 3, 1, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0417 : BasePool := (.leaf ⟨((1289, 6952, 4280), (7400,
    -2825, 2360), (3448, 3464, -6665)), 3, 1, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0418 : BasePool := (.node gPool6p83_pool83Part0416
    gPool6p83_pool83Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0419 : BasePool := (.node gPool6p83_pool83Part0415
    gPool6p83_pool83Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0420 : BasePool := (.leaf ⟨((-2759, 4460, 6388), (2612,
    -5855, 5216), (7340, 3760, 545)), 3, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0421 : BasePool := (.leaf ⟨((-55, -8240, -640), (8144,
    55,
    -1408), (1408, -640, 8119)), 3, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0422 : BasePool := (.node gPool6p83_pool83Part0420
    gPool6p83_pool83Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0423 : BasePool := (.leaf ⟨((-2681, 2180, -7508), (-5308,
    -6335, 56), (-5740, 4840, 3455)), 3, 2, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0424 : BasePool := (.leaf ⟨((-641, -5740, -5912), (812,
    -5945, 5684), (-8200, -140, 1025)), 3, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0425 : BasePool := (.node gPool6p83_pool83Part0423
    gPool6p83_pool83Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0426 : BasePool := (.node gPool6p83_pool83Part0422
    gPool6p83_pool83Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0427 : BasePool := (.node gPool6p83_pool83Part0419
    gPool6p83_pool83Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0428 : BasePool := (.leaf ⟨((1343, -1700, 7976), (-7900,
    1735, 1700), (-2024, -7900, -1343)), 3, 3,
    15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0429 : BasePool := (.leaf ⟨((6265, -5260, 1180), (2956,
    4865, 5992), (-4508, -4120, 5569)), 3, 3, 20,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0430 : BasePool := (.node gPool6p83_pool83Part0428
    gPool6p83_pool83Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0431 : BasePool := (.leaf ⟨((3745, -4144, -6092), (-640,
    6625, -4900), (7340, 2692, 2681)), 3, 5, 7,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0432 : BasePool := (.leaf ⟨((-265, -7160, -4120), (8200,
    -727, 736), (-1000, -4064, 7127)), 3, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0433 : BasePool := (.node gPool6p83_pool83Part0431
    gPool6p83_pool83Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0434 : BasePool := (.node gPool6p83_pool83Part0430
    gPool6p83_pool83Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0435 : BasePool := (.leaf ⟨((2849, 7732, 640), (-7660,
    2695,
    1540), (1232, -1124, 8095)), 4, 1, 2,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0436 : BasePool := (.leaf ⟨((-4417, 3544, -6020), (6856,
    833, -4540), (-1340, -7420, -3385)), 4, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0437 : BasePool := (.node gPool6p83_pool83Part0435
    gPool6p83_pool83Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0438 : BasePool := (.leaf ⟨((1961, -5552, 5800), (6320,
    -2615, -4640), (4952, 5536, 3625)), 4, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0439 : BasePool := (.leaf ⟨((449, -8168, 1180), (-8200,
    -575, -860), (932, -1124, -8135)), 4, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0440 : BasePool := (.node gPool6p83_pool83Part0438
    gPool6p83_pool83Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0441 : BasePool := (.node gPool6p83_pool83Part0437
    gPool6p83_pool83Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0442 : BasePool := (.node gPool6p83_pool83Part0434
    gPool6p83_pool83Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0443 : BasePool := (.node gPool6p83_pool83Part0427
    gPool6p83_pool83Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0444 : BasePool := (.node gPool6p83_pool83Part0412
    gPool6p83_pool83Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0445 : BasePool := (.leaf ⟨((1927, 8036, 140), (7364,
    -1823,
    3280), (3220,
    -640, -7585)), 4, 1, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0446 : BasePool := (.leaf ⟨((-7295, 3860, 440), (-3884,
    -7225, -1012), (-88, -1100,
    8191)), 4, 2, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0447 : BasePool := (.node gPool6p83_pool83Part0445
    gPool6p83_pool83Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0448 : BasePool := (.leaf ⟨((-673, -8000, -1964), (-4400,
    2015, -6700), (6964, 500,
    -4423)), 4, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0449 : BasePool := (.leaf ⟨((4865, -4340, 5080), (-4084,
    -6905, -1988), (5288, -1340,
    -6209)), 4, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0450 : BasePool := (.node gPool6p83_pool83Part0448
    gPool6p83_pool83Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0451 : BasePool := (.node gPool6p83_pool83Part0447
    gPool6p83_pool83Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0452 : BasePool := (.leaf ⟨((1633, -7840, -2044), (-7280,
    -2335, 3140),
    (-3556, 1180, -7367)), 4, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0453 : BasePool := (.leaf ⟨((-3583, 5044, -5480), (-844,
    5767, 5860), (7400,
    3100, -1985)), 4, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0454 : BasePool := (.node gPool6p83_pool83Part0452
    gPool6p83_pool83Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0455 : BasePool := (.leaf ⟨((2495, 4540, -6440), (7868,
    -1799, 1780), (-424,
    -6668, -4865)), 4, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0456 : BasePool := (.leaf ⟨((-3935, -6220, -3760),
    (-4820,
    -967, 6644), (-5440,
    5356, -3167)), 4, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0457 : BasePool := (.node gPool6p83_pool83Part0455
    gPool6p83_pool83Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0458 : BasePool := (.node gPool6p83_pool83Part0454
    gPool6p83_pool83Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0459 : BasePool := (.node gPool6p83_pool83Part0451
    gPool6p83_pool83Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0460 : BasePool := (.leaf ⟨((-7945, 2104, -872), (1160,
    1015, -8120), (-1960, -7928, -1271)), 4, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0461 : BasePool := (.leaf ⟨((4735, -3220, 5960), (-3500,
    5063, 5516), (-5800, -5684, 1537)), 4, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0462 : BasePool := (.node gPool6p83_pool83Part0460
    gPool6p83_pool83Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0463 : BasePool := (.leaf ⟨((265, 7592, -3256), (5720,
    -2519, -5408), (-5960, -2080, -5335)), 4, 6, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0464 : BasePool := (.leaf ⟨((-127, 2540, -7864), (-20,
    -7865, -2540), (-8264, -20, 127)), 1, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0465 : BasePool := (.node gPool6p83_pool83Part0463
    gPool6p83_pool83Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0466 : BasePool := (.node gPool6p83_pool83Part0462
    gPool6p83_pool83Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0467 : BasePool := (.leaf ⟨((-193, -3676, 7400),
    (-4124, 6457, 3100), (-7160, -3620, -1985)), 1, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0468 : BasePool := (.leaf ⟨((-3839, -5300, 5048),
    (-4852, -2425, -6236), (5480, -5860, -1985)), 2, 2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0469 : BasePool := (.node gPool6p83_pool83Part0467
    gPool6p83_pool83Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0470 : BasePool := (.leaf ⟨((-1505, 5824,
    -5668), (1040, 5855, 5740), (8060, 332, -1799)), 2, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0471 : BasePool := (.leaf ⟨((7465, -3520, 440),
    (3520, 7223, -1936), (440, 1936, 8023)), 4, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0472 : BasePool := (.node gPool6p83_pool83Part0470
    gPool6p83_pool83Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0473 : BasePool := (.node gPool6p83_pool83Part0469
    gPool6p83_pool83Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0474 : BasePool := (.node gPool6p83_pool83Part0466
    gPool6p83_pool83Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0475 : BasePool := (.node gPool6p83_pool83Part0459
    gPool6p83_pool83Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0476 : BasePool := (.leaf ⟨((6185, 5272, 1504), (5480,
    -5879, -1928), (-160, 2440, -7895)), 4, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0477 : BasePool := (.leaf ⟨((-1145, -5572, 5996), (-6940,
    3871, 2272), (-4340, -4720, -5215)), 4, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0478 : BasePool := (.node gPool6p83_pool83Part0476
    gPool6p83_pool83Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0479 : BasePool := (.leaf ⟨((-5855, 3760, 4460), (-1040,
    5545, -6040), (-5740, -4840, -3455)), 2, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0480 : BasePool := (.leaf ⟨((3935, -592, -7244), (2720,
    -7519, 2092), (-6740, -3380, -3385)), 2, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0481 : BasePool := (.node gPool6p83_pool83Part0479
    gPool6p83_pool83Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0482 : BasePool := (.node gPool6p83_pool83Part0478
    gPool6p83_pool83Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0483 : BasePool := (.leaf ⟨((-7895, -904, -2272), (-2440,
    3415, 7120), (160, 7472, -3529)), 4, 5,
    9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0484 : BasePool := (.leaf ⟨((6045, -5310, 1890), (-5634,
    -5613, 2250), (-162, -2934, -7725)), 0, 4, 11,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0485 : BasePool := (.node gPool6p83_pool83Part0483
    gPool6p83_pool83Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0486 : BasePool := (.leaf ⟨((4193, 4100, -5824), (-1180,
    -6265, -5260), (-7024, 3500, -2593)), 1, 3,
    13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0487 : BasePool := (.leaf ⟨((-1351, 7868, -2140), (1180,
    2335, 7840), (8068, 976, -1505)), 1, 4, 8,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0488 : BasePool := (.node gPool6p83_pool83Part0486
    gPool6p83_pool83Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0489 : BasePool := (.node gPool6p83_pool83Part0485
    gPool6p83_pool83Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0490 : BasePool := (.node gPool6p83_pool83Part0482
    gPool6p83_pool83Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0491 : BasePool := (.leaf ⟨((-4127, 3520, 6236), (7120,
    2785, 3140), (-764, 6940,
    -4423)), 2, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0492 : BasePool := (.leaf ⟨((-1015, 2488, 7816), (8120,
    -809, 1312), (1160, 7840, -2345)),
    4, 6, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0493 : BasePool := (.node gPool6p83_pool83Part0491
    gPool6p83_pool83Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0494 : BasePool := (.leaf ⟨((1725, -2610, -7650), (8082,
    435, 1674), (-126, -7830, 2643)),
    0, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0495 : BasePool := (.leaf ⟨((4985, -1100, -6500), (3380,
    7423, 1336), (5660, -3464, 4927)), 4, 6,
    10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0496 : BasePool := (.node gPool6p83_pool83Part0494
    gPool6p83_pool83Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0497 : BasePool := (.node gPool6p83_pool83Part0493
    gPool6p83_pool83Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0498 : BasePool := (.leaf ⟨((8135, -1420, -340), (428,
    479,
    8240), (-1396, -8128, 545)),
    1, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0499 : BasePool := (.leaf ⟨((2495, -4540, 6440), (-7868,
    -1799, 1780), (424, -6668, -4865)), 1, 1,
    11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0500 : BasePool := (.node gPool6p83_pool83Part0498
    gPool6p83_pool83Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0501 : BasePool := (.leaf ⟨((8063, -1000, -1516), (680,
    -4735, 6740), (-1684, -6700, -4537)), 1,
    2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0502 : BasePool := (.leaf ⟨((6985, -4400, 400), (-3760,
    -6313, -3784), (2320, 3016, -7337)), 1, 5, 13,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0503 : BasePool := (.node gPool6p83_pool83Part0501
    gPool6p83_pool83Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0504 : BasePool := (.node gPool6p83_pool83Part0500
    gPool6p83_pool83Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0505 : BasePool := (.node gPool6p83_pool83Part0497
    gPool6p83_pool83Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0506 : BasePool := (.node gPool6p83_pool83Part0490
    gPool6p83_pool83Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0507 : BasePool := (.node gPool6p83_pool83Part0475
    gPool6p83_pool83Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0508 : BasePool := (.node gPool6p83_pool83Part0444
    gPool6p83_pool83Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0509 : BasePool := (.node gPool6p83_pool83Part0381
    gPool6p83_pool83Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p83_pool83Part0510 : BasePool := (.node gPool6p83_pool83Part0254
    gPool6p83_pool83Part0509)

/-- Generated certificate root. -/
noncomputable def pool83 : BasePool := gPool6p83_pool83Part0510

theorem pool83_ok : poolValid 19 29 dirs19 dirs29 pool83 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
