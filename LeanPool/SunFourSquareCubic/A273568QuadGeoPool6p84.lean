/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p84 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool84` for the quad geo pool6p84 case. -/
noncomputable abbrev gPool6p84_pool84_part_0000 : BasePool := (.leaf ⟨((-6433, 2156, 4720), (844,
    -6983, 4340), (5120, 3860, 5215)), 2, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0001 : BasePool := (.leaf ⟨((3625, 5800, 4640), (-4952,
    -1961,
    6320), (5536, -5552, 2615)), 2, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0002 : BasePool := (.node gPool6p84_pool84_part_0000
    gPool6p84_pool84_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0003 : BasePool := (.leaf ⟨((5641, 88, -6040), (-1240,
    8105,
    -1040), (5912, 1616, 5545)), 2, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0004 : BasePool := (.leaf ⟨((7775, -1792, -2156), (-2800,
    -5281,
    -5708), (-140, 6100, -5575)), 2, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0005 : BasePool := (.node gPool6p84_pool84_part_0003
    gPool6p84_pool84_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0006 : BasePool := (.node gPool6p84_pool84_part_0002
    gPool6p84_pool84_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0007 : BasePool := (.leaf ⟨((-6815, 3364, 3248),
    (-4540, -3385, -6020), (-1120, -6748, 4639)), 2, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0008 : BasePool := (.leaf ⟨((-2615, -6224, -4768),
    (3760, 3415, -6520), (6880, -4232, 1751)), 2, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0009 : BasePool := (.node gPool6p84_pool84_part_0007
    gPool6p84_pool84_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0010 : BasePool := (.leaf ⟨((-3079, 6628,
    -3860), (7580, 3265, -440), (1172, -3704, -7295)), 4, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0011 : BasePool := (.leaf ⟨((-71, -7900, -2428),
    (7972, 575, -2104), (2180, -2360, 7615)), 4, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0012 : BasePool := (.node gPool6p84_pool84_part_0010
    gPool6p84_pool84_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0013 : BasePool := (.node gPool6p84_pool84_part_0009
    gPool6p84_pool84_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0014 : BasePool := (.node gPool6p84_pool84_part_0006
    gPool6p84_pool84_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0015 : BasePool := (.leaf ⟨((5897, -3080, -4904), (-3640,
    -7415, 280), (-4504, 1960, -6647)), 4, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0016 : BasePool := (.leaf ⟨((4865, -6668, 424), (1780,
    1799,
    7868), (-6440, -4540, 2495)), 4, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0017 : BasePool := (.node gPool6p84_pool84_part_0015
    gPool6p84_pool84_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0018 : BasePool := (.leaf ⟨((-1607, -2876, -7580), (4124,
    -6943, 1760), (-6980, -3440, 2785)), 1, 1, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0019 : BasePool := (.leaf ⟨((3415, -6224, -4232), (3760,
    -2615, 6880), (-6520, -4768, 1751)), 1, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0020 : BasePool := (.node gPool6p84_pool84_part_0018
    gPool6p84_pool84_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0021 : BasePool := (.node gPool6p84_pool84_part_0017
    gPool6p84_pool84_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0022 : BasePool := (.leaf ⟨((-4423, -764, 6940), (-6236,
    4127, -3520), (-3140, -7120, -2785)), 4, 1, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0023 : BasePool := (.leaf ⟨((8135, 580, 1340), (860,
    -8033,
    -1744), (1180, 1856, -7967)), 3, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0024 : BasePool := (.node gPool6p84_pool84_part_0022
    gPool6p84_pool84_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0025 : BasePool := (.leaf ⟨((-3871, -7228, 1040), (1820,
    185, 8060), (-7072, 4004, 1505)), 1, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0026 : BasePool := (.leaf ⟨((223, -4640, -6836), (7760,
    2465, -1420), (2836, -6380, 4423)), 1, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0027 : BasePool := (.node gPool6p84_pool84_part_0025
    gPool6p84_pool84_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0028 : BasePool := (.node gPool6p84_pool84_part_0024
    gPool6p84_pool84_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0029 : BasePool := (.node gPool6p84_pool84_part_0021
    gPool6p84_pool84_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0030 : BasePool := (.node gPool6p84_pool84_part_0014
    gPool6p84_pool84_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0031 : BasePool := (.leaf ⟨((1439, 6880, -4348), (-5648,
    -2335, -5564), (-5860, 3940,
    4295)), 3, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0032 : BasePool := (.leaf ⟨((-2015, -7540, 2720), (-6100,
    -377, -5564), (5200, -3364,
    -5473)), 4, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0033 : BasePool := (.node gPool6p84_pool84_part_0031
    gPool6p84_pool84_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0034 : BasePool := (.leaf ⟨((-5663, 16, 6020), (6016,
    -287,
    5660), (220, 8260,
    185)), 2, 1, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0035 : BasePool := (.leaf ⟨((2519, 2792, 7360), (-4840,
    -5545, 3760), (6208, -5456, -55)),
    2, 1, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0036 : BasePool := (.node gPool6p84_pool84_part_0034
    gPool6p84_pool84_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0037 : BasePool := (.node gPool6p84_pool84_part_0033
    gPool6p84_pool84_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0038 : BasePool := (.leaf ⟨((1537, 8116, -280), (-116,
    -263,
    -8260), (-8120, 1540,
    65)), 2, 1, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0039 : BasePool := (.leaf ⟨((8033, -580, -1856), (860,
    8135,
    1180), (1744, -1340, 7967)), 2,
    2, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0040 : BasePool := (.node gPool6p84_pool84_part_0038
    gPool6p84_pool84_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0041 : BasePool := (.leaf ⟨((-7039, 3500, -2552), (-2348,
    -7175, -3364), (-3640, -2140,
    7105)), 2, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0042 : BasePool := (.leaf ⟨((-2881, 3080, 7108), (-7592,
    385, -3244), (-1540, -7660,
    2695)), 2, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0043 : BasePool := (.node gPool6p84_pool84_part_0041
    gPool6p84_pool84_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0044 : BasePool := (.node gPool6p84_pool84_part_0040
    gPool6p84_pool84_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0045 : BasePool := (.node gPool6p84_pool84_part_0037
    gPool6p84_pool84_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0046 : BasePool := (.leaf ⟨((4487, -4900, -4916), (6940,
    3265,
    3080), (116, -5800, 5887)), 2, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0047 : BasePool := (.leaf ⟨((-1799, -8060, 332), (5668,
    -1505, -5824),
    (5740, -1040, 5855)), 2, 3, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0048 : BasePool := (.node gPool6p84_pool84_part_0046
    gPool6p84_pool84_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0049 : BasePool := (.leaf ⟨((-1025, -140, -8200), (5684,
    5945,
    -812), (5912, -5740, -641)), 2, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0050 : BasePool := (.leaf ⟨((-4159, -6940, -1688),
    (-3812,
    505, 7316),
    (-6040, 4460, -3455)), 2, 3, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0051 : BasePool := (.node gPool6p84_pool84_part_0049
    gPool6p84_pool84_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0052 : BasePool := (.node gPool6p84_pool84_part_0048
    gPool6p84_pool84_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0053 : BasePool := (.leaf ⟨((6337, -3416, -4060), (-4984,
    -1663, -6380), (1820, 7340, -3335)), 2, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0054 : BasePool := (.leaf ⟨((4001, 7232, -20), (-7120,
    3935,
    -1460), (-1268, 724, 8135)), 2, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0055 : BasePool := (.node gPool6p84_pool84_part_0053
    gPool6p84_pool84_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0056 : BasePool := (.leaf ⟨((-6335, 5080, -1540), (3448,
    5761, 4820), (4036, 3052, -6535)), 2, 4, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0057 : BasePool := (.leaf ⟨((-671, 8128, 1340), (400,
    1375,
    -8140), (-8228, -596, -505)), 2, 4, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0058 : BasePool := (.node gPool6p84_pool84_part_0056
    gPool6p84_pool84_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0059 : BasePool := (.node gPool6p84_pool84_part_0055
    gPool6p84_pool84_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0060 : BasePool := (.node gPool6p84_pool84_part_0052
    gPool6p84_pool84_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0061 : BasePool := (.node gPool6p84_pool84_part_0045
    gPool6p84_pool84_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0062 : BasePool := (.node gPool6p84_pool84_part_0030
    gPool6p84_pool84_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0063 : BasePool := (.leaf ⟨((-505, -5956, -5708), (-6940,
    -2785, 3520), (-4460, 5008, -4831)), 2, 5, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0064 : BasePool := (.leaf ⟨((-1145, -7028, 4196), (4340,
    3071, 6328), (-6940, 3080, 3265)), 2, 5, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0065 : BasePool := (.node gPool6p84_pool84_part_0063
    gPool6p84_pool84_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0066 : BasePool := (.leaf ⟨((2785, -1616, -7612), (160,
    8095, -1660), (7780, 412, 2759)), 2, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0067 : BasePool := (.leaf ⟨((265, 7160, 4120), (-1336,
    4105,
    -7048), (-8152, -440, 1289)), 3, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0068 : BasePool := (.node gPool6p84_pool84_part_0066
    gPool6p84_pool84_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0069 : BasePool := (.node gPool6p84_pool84_part_0065
    gPool6p84_pool84_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0070 : BasePool := (.leaf ⟨((-5887, 5800, 116), (3080,
    3265,
    -6940), (-4916, -4900, -4487)), 3, 3, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0071 : BasePool := (.leaf ⟨((6985, -3760, -2320), (1616,
    -1865, 7888), (-4112, -7120, -841)), 4, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0072 : BasePool := (.node gPool6p84_pool84_part_0070
    gPool6p84_pool84_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0073 : BasePool := (.leaf ⟨((-2015, 1760, 7820), (-7664,
    -2785, -1348), (2348, -7580, 2311)), 4, 3, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0074 : BasePool := (.leaf ⟨((-449, -8200, 932), (-8168,
    575,
    1124), (-1180, -860, -8135)), 4, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0075 : BasePool := (.node gPool6p84_pool84_part_0073
    gPool6p84_pool84_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0076 : BasePool := (.node gPool6p84_pool84_part_0072
    gPool6p84_pool84_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0077 : BasePool := (.node gPool6p84_pool84_part_0069
    gPool6p84_pool84_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0078 : BasePool := (.leaf ⟨((343, 7760, -2824), (4720,
    2135,
    6440), (6776, -1880, -4343)),
    4, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0079 : BasePool := (.leaf ⟨((377, 2764, 7780), (-8236,
    673,
    160), (-580, -7760, 2785)), 4, 4, 12,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0080 : BasePool := (.node gPool6p84_pool84_part_0078
    gPool6p84_pool84_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0081 : BasePool := (.leaf ⟨((4535, -5888, 3616), (5120,
    -41,
    -6488), (4640, 5800, 3625)), 4, 5, 6,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0082 : BasePool := (.leaf ⟨((1415, -5060, -6380), (-220,
    -6497, 5104), (-8140, -704, -1247)), 4, 5, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0083 : BasePool := (.node gPool6p84_pool84_part_0081
    gPool6p84_pool84_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0084 : BasePool := (.node gPool6p84_pool84_part_0080
    gPool6p84_pool84_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0085 : BasePool := (.leaf ⟨((-1505, -5668, -5824), (8060,
    -1799, -332), (-1040, -5740,
    5855)), 4, 5, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0086 : BasePool := (.leaf ⟨((-4735, 4984, 4588), (-4760,
    1535, -6580), (-4820, -6412,
    1991)), 4, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0087 : BasePool := (.node gPool6p84_pool84_part_0085
    gPool6p84_pool84_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0088 : BasePool := (.leaf ⟨((-5215, -4720, -4340),
    (-2272,
    -3871, 6940), (-5996,
    5572, 1145)), 2, 1, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0089 : BasePool := (.leaf ⟨((545, -1396, 8128), (-340,
    8135,
    1420), (-8240, -428,
    479)), 2, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0090 : BasePool := (.node gPool6p84_pool84_part_0088
    gPool6p84_pool84_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0091 : BasePool := (.node gPool6p84_pool84_part_0087
    gPool6p84_pool84_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0092 : BasePool := (.node gPool6p84_pool84_part_0084
    gPool6p84_pool84_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0093 : BasePool := (.node gPool6p84_pool84_part_0077
    gPool6p84_pool84_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0094 : BasePool := (.leaf ⟨((-6817, -4556, 1040), (-556,
    2617, 7820), (-4640, 6380, -2465)), 3, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0095 : BasePool := (.leaf ⟨((2401, 368, 7900), (-800,
    8225,
    -140), (-7868, -724, 2425)), 3, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0096 : BasePool := (.node gPool6p84_pool84_part_0094
    gPool6p84_pool84_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0097 : BasePool := (.leaf ⟨((-1823, -5536, 5860), (-7664,
    -673, -3020), (2500, -6100, -4985)), 3, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0098 : BasePool := (.leaf ⟨((1799, 3500, -7268), (-7732,
    -1375, -2576), (-2300, 7360, 2975)), 2, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0099 : BasePool := (.node gPool6p84_pool84_part_0097
    gPool6p84_pool84_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0100 : BasePool := (.node gPool6p84_pool84_part_0096
    gPool6p84_pool84_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0101 : BasePool := (.leaf ⟨((-4897, -1904,
    6380), (6496, -3103, 4060), (1460, 7420, 3335)), 3, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0102 : BasePool := (.leaf ⟨((-1439, -4348, 6880),
    (-5860, -4295, -3940), (5648, -5564, -2335)), 3, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0103 : BasePool := (.node gPool6p84_pool84_part_0101
    gPool6p84_pool84_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0104 : BasePool := (.leaf ⟨((-959, -3512,
    -7420), (-6520, 4865, -1460), (4988, 5684, -3335)), 2, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0105 : BasePool := (.leaf ⟨((-377, -7780,
    -2764), (580, -2785, 7760), (-8236, 160, 673)), 4, 3, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0106 : BasePool := (.node gPool6p84_pool84_part_0104
    gPool6p84_pool84_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0107 : BasePool := (.node gPool6p84_pool84_part_0103
    gPool6p84_pool84_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0108 : BasePool := (.node gPool6p84_pool84_part_0100
    gPool6p84_pool84_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0109 : BasePool := (.leaf ⟨((199, -6532, 5060), (-5060,
    3905, 5240), (-6532, -3224, -3905)), 4, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0110 : BasePool := (.leaf ⟨((4865, 6520, -1460), (-6440,
    5057, 1124), (1780, 476, 8057)), 4, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0111 : BasePool := (.node gPool6p84_pool84_part_0109
    gPool6p84_pool84_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0112 : BasePool := (.leaf ⟨((1865, 3760, 7120), (7120,
    -4183, 344), (3760, 6056, -4183)), 4, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0113 : BasePool := (.leaf ⟨((-1889,
    7648, -2500), (7120, 2785, 3140), (3748, -1436, -7225)), 2, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0114 : BasePool := (.node gPool6p84_pool84_part_0112
    gPool6p84_pool84_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0115 : BasePool := (.node gPool6p84_pool84_part_0111
    gPool6p84_pool84_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0116 : BasePool := (.leaf ⟨((-575, 8200, 860), (8168,
    449,
    1180), (1124, 932, -8135)), 2, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0117 : BasePool := (.leaf ⟨((7225,
    2500, 3140), (2428, -7871, 680), (3196, 328, -7615)), 2, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0118 : BasePool := (.node gPool6p84_pool84_part_0116
    gPool6p84_pool84_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0119 : BasePool := (.leaf ⟨((3031,
    3808, 6680), (-2720, -6185, 4760), (7192, -3944, -1015)), 2, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0120 : BasePool := (.leaf ⟨((-5161,
    -448, -6440), (-4480, 6185, 3160), (4648, 5464, -4105)), 2, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0121 : BasePool := (.node gPool6p84_pool84_part_0119
    gPool6p84_pool84_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0122 : BasePool := (.node gPool6p84_pool84_part_0118
    gPool6p84_pool84_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0123 : BasePool := (.node gPool6p84_pool84_part_0115
    gPool6p84_pool84_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0124 : BasePool := (.node gPool6p84_pool84_part_0108
    gPool6p84_pool84_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0125 : BasePool := (.node gPool6p84_pool84_part_0093
    gPool6p84_pool84_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0126 : BasePool := (.node gPool6p84_pool84_part_0062
    gPool6p84_pool84_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0127 : BasePool := (.leaf ⟨((-2681, -7508, 2180), (5740,
    -3455, -4840), (5308, -56,
    6335)), 2, 1, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0128 : BasePool := (.leaf ⟨((-3079, 3860, 6628), (-1172,
    -7295, 3704), (7580, 440, 3265)),
    2, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0129 : BasePool := (.node gPool6p84_pool84_part_0127
    gPool6p84_pool84_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0130 : BasePool := (.leaf ⟨((6265, 5260, -1180), (-2956,
    4865, 5992), (4508, -4120,
    5569)), 2, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0131 : BasePool := (.leaf ⟨((-2311, 7820, 1348), (2348,
    2015, -7664), (-7580, -1760,
    -2785)), 2, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0132 : BasePool := (.node gPool6p84_pool84_part_0130
    gPool6p84_pool84_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0133 : BasePool := (.node gPool6p84_pool84_part_0129
    gPool6p84_pool84_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0134 : BasePool := (.leaf ⟨((-545, -8240, -340), (8128,
    -479, -1420),
    (1396, -428, 8135)), 2, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0135 : BasePool := (.leaf ⟨((-2759, 7612, -1660), (7780,
    2785, -160), (412,
    -1616, -8095)), 2, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0136 : BasePool := (.node gPool6p84_pool84_part_0134
    gPool6p84_pool84_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0137 : BasePool := (.leaf ⟨((385, -5240, 6380), (3080,
    6017,
    4756),
    (-7660, 2156, 2233)), 2, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0138 : BasePool := (.leaf ⟨((1111, 7280, -3752), (-7952,
    1865, 1264), (1960,
    3440, 7255)), 3, 2, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0139 : BasePool := (.node gPool6p84_pool84_part_0137
    gPool6p84_pool84_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0140 : BasePool := (.node gPool6p84_pool84_part_0136
    gPool6p84_pool84_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0141 : BasePool := (.node gPool6p84_pool84_part_0133
    gPool6p84_pool84_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0142 : BasePool := (.leaf ⟨((-3713, 6740, 3016), (20,
    3385,
    -7540), (-7384, -3380, -1537)), 3, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0143 : BasePool := (.leaf ⟨((-575, 7640, 3100), (-4904,
    -2815,
    6028), (6628, -1420, 4729)), 3, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0144 : BasePool := (.node gPool6p84_pool84_part_0142
    gPool6p84_pool84_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0145 : BasePool := (.leaf ⟨((4487, 4900, 4916), (-6940,
    3265,
    3080), (-116, -5800, 5887)), 3, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0146 : BasePool := (.leaf ⟨((-6815, -3760, -2780),
    (-1856,
    -2335,
    7708), (-4292, 6980, 1081)), 3, 3, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0147 : BasePool := (.node gPool6p84_pool84_part_0145
    gPool6p84_pool84_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0148 : BasePool := (.node gPool6p84_pool84_part_0144
    gPool6p84_pool84_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0149 : BasePool := (.leaf ⟨((3455, 5740, -4840),
    (-2156, -4345, -6692), (-7192, 4060, -319)), 3, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0150 : BasePool := (.leaf ⟨((6535, 4196, -2828),
    (-4060, 7105, 1160), (3020, 472, 7679)), 3, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0151 : BasePool := (.node gPool6p84_pool84_part_0149
    gPool6p84_pool84_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0152 : BasePool := (.leaf ⟨((-7295, -3160,
    -2260), (3352, -2689, -7060), (1964, -7148, 3655)), 4, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0153 : BasePool := (.leaf ⟨((-4535, -6880,
    -640), (-1312, 1609, -8000), (6784, -4288, -1975)), 4, 1, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0154 : BasePool := (.node gPool6p84_pool84_part_0152
    gPool6p84_pool84_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0155 : BasePool := (.node gPool6p84_pool84_part_0151
    gPool6p84_pool84_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0156 : BasePool := (.node gPool6p84_pool84_part_0148
    gPool6p84_pool84_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0157 : BasePool := (.node gPool6p84_pool84_part_0141
    gPool6p84_pool84_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0158 : BasePool := (.leaf ⟨((-2551, 5032, 6040), (680,
    -6185, 5440), (7832, 2176, 1495)), 4, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0159 : BasePool := (.leaf ⟨((-2759, -1660, -7612), (412,
    -8095, 1616), (-7780, 160, 2785)), 4, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0160 : BasePool := (.node gPool6p84_pool84_part_0158
    gPool6p84_pool84_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0161 : BasePool := (.leaf ⟨((-2015, -7540, 2720), (-3284,
    3335, 6812), (-7312, 580, -3809)), 4, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0162 : BasePool := (.leaf ⟨((-3335, -4060, 6380), (7556,
    -1505, 2992), (-308, 7040, 4319)), 4, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0163 : BasePool := (.node gPool6p84_pool84_part_0161
    gPool6p84_pool84_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0164 : BasePool := (.node gPool6p84_pool84_part_0160
    gPool6p84_pool84_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0165 : BasePool := (.leaf ⟨((-457, 8176, 1120), (-2576,
    -1207, 7760), (7840, 80, 2615)), 4, 4, 3,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0166 : BasePool := (.leaf ⟨((343, 6776, -4720), (-2824,
    -4343, -6440), (-7760, 1880, 2135)), 4, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0167 : BasePool := (.node gPool6p84_pool84_part_0165
    gPool6p84_pool84_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0168 : BasePool := (.leaf ⟨((2015, 7312, -3284), (-2720,
    3809, 6812), (7540, -580, 3335)), 4, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0169 : BasePool := (.leaf ⟨((265, -1000, -8200), (5720,
    -5897, 904), (-5960, -5704, 503)), 4, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0170 : BasePool := (.node gPool6p84_pool84_part_0168
    gPool6p84_pool84_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0171 : BasePool := (.node gPool6p84_pool84_part_0167
    gPool6p84_pool84_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0172 : BasePool := (.node gPool6p84_pool84_part_0164
    gPool6p84_pool84_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0173 : BasePool := (.leaf ⟨((-3809, -6812, 2720), (580,
    -3335, -7540), (7312, -3284, 2015)),
    2, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0174 : BasePool := (.leaf ⟨((-6497, -5060, 704), (-220,
    1415, 8140), (-5104, 6380, -1247)), 2, 2,
    3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0175 : BasePool := (.node gPool6p84_pool84_part_0173
    gPool6p84_pool84_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0176 : BasePool := (.leaf ⟨((1705, 6160, 5240), (7984,
    -2135, -88), (1288, 5080, -6391)), 2, 2,
    10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0177 : BasePool := (.leaf ⟨((5687, -5984, 400), (-5216,
    -4663, 4400), (-2960, -3280, -6985)), 4, 1, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0178 : BasePool := (.node gPool6p84_pool84_part_0176
    gPool6p84_pool84_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0179 : BasePool := (.node gPool6p84_pool84_part_0175
    gPool6p84_pool84_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0180 : BasePool := (.leaf ⟨((-1207, -7760, -2576), (-80,
    2615, -7840), (8176, -1120, -457)),
    4, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0181 : BasePool := (.leaf ⟨((-1663, -3416, -7340), (4984,
    -6337, 1820), (-6380, -4060, 3335)), 4,
    4, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0182 : BasePool := (.node gPool6p84_pool84_part_0180
    gPool6p84_pool84_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0183 : BasePool := (.leaf ⟨((-185, 7364, -3748), (-8260,
    -65, 280), (220, 3752, 7361)), 4, 5,
    6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0184 : BasePool := (.leaf ⟨((-7827, 1350, -2286), (486,
    7725, 2898), (2610, 2610, -7395)), 0, 2, 1,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0185 : BasePool := (.node gPool6p84_pool84_part_0183
    gPool6p84_pool84_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0186 : BasePool := (.node gPool6p84_pool84_part_0182
    gPool6p84_pool84_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0187 : BasePool := (.node gPool6p84_pool84_part_0179
    gPool6p84_pool84_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0188 : BasePool := (.node gPool6p84_pool84_part_0172
    gPool6p84_pool84_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0189 : BasePool := (.node gPool6p84_pool84_part_0157
    gPool6p84_pool84_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0190 : BasePool := (.leaf ⟨((-2617, -6380, -4556), (7820,
    -2465,
    -1040), (-556, -4640, 6817)), 4, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0191 : BasePool := (.leaf ⟨((-3871, 1820, 7072), (7228,
    -185, 4004),
    (1040, 8060, -1505)), 2, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0192 : BasePool := (.node gPool6p84_pool84_part_0190
    gPool6p84_pool84_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0193 : BasePool := (.leaf ⟨((841, -2320, 7888), (7312,
    -3415, -1784),
    (3760, 7160, 1705)), 3, 2, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0194 : BasePool := (.leaf ⟨((-1697, -1196, 8000), (6196,
    -5447, 500), (5200,
    6100, 2015)), 2, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0195 : BasePool := (.node gPool6p84_pool84_part_0193
    gPool6p84_pool84_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0196 : BasePool := (.node gPool6p84_pool84_part_0192
    gPool6p84_pool84_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0197 : BasePool := (.leaf ⟨((7585, 3280, 140), (2912,
    -6559,
    -4100),
    (-1516, 3812, -7175)), 2, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0198 : BasePool := (.leaf ⟨((4031, -580, 7192), (-7108,
    -1735, 3844),
    (1240, -8060, -1345)), 2, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0199 : BasePool := (.node gPool6p84_pool84_part_0197
    gPool6p84_pool84_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0200 : BasePool := (.leaf ⟨((6559, -640, -4988), (4688,
    3745, 5684),
    (1820, -7340, 3335)), 3, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0201 : BasePool := (.leaf ⟨((4423, -6940, 764), (-3140,
    -2785, -7120), (6236,
    3520, -4127)), 4, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0202 : BasePool := (.node gPool6p84_pool84_part_0200
    gPool6p84_pool84_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0203 : BasePool := (.node gPool6p84_pool84_part_0199
    gPool6p84_pool84_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0204 : BasePool := (.node gPool6p84_pool84_part_0196
    gPool6p84_pool84_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0205 : BasePool := (.leaf ⟨((7277, 3686, -1330), (-3914,
    6973, -2090), (190, 2470, 7885)), 1, 1, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0206 : BasePool := (.leaf ⟨((-5033, 6256, 1960), (-5744,
    -3017,
    -5120), (-3160, -4480, 6185)), 1, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0207 : BasePool := (.node gPool6p84_pool84_part_0205
    gPool6p84_pool84_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0208 : BasePool := (.leaf ⟨((3031, -6680, 3808), (7192,
    1015, -3944), (2720, 4760, 6185)), 1, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0209 : BasePool := (.leaf ⟨((-319, 8120, 1508), (-2408,
    -1535,
    7756), (7900, -140, 2425)), 1, 2, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0210 : BasePool := (.node gPool6p84_pool84_part_0208
    gPool6p84_pool84_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0211 : BasePool := (.node gPool6p84_pool84_part_0207
    gPool6p84_pool84_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0212 : BasePool := (.leaf ⟨((5113, -5180, 3916),
    (-3140, -6335, -4280), (5684, 1160, -5887)), 1, 3, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0213 : BasePool := (.leaf ⟨((-377, 6100, -5564),
    (-7540, 2015, 2720), (3364, 5200, 5473)), 1, 3, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0214 : BasePool := (.node gPool6p84_pool84_part_0212
    gPool6p84_pool84_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0215 : BasePool := (.leaf ⟨((1799, 2300, -7732),
    (7268, 2975, 2576), (3500, -7360, -1375)), 1, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0216 : BasePool := (.leaf ⟨((2785, 6940, 3520), (-5956,
    -505, 5708), (5008, -4460, 4831)), 1, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0217 : BasePool := (.node gPool6p84_pool84_part_0215
    gPool6p84_pool84_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0218 : BasePool := (.node gPool6p84_pool84_part_0214
    gPool6p84_pool84_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0219 : BasePool := (.node gPool6p84_pool84_part_0211
    gPool6p84_pool84_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0220 : BasePool := (.node gPool6p84_pool84_part_0204
    gPool6p84_pool84_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0221 : BasePool := (.leaf ⟨((-673, 8000, 1964), (4400,
    2015,
    -6700), (-6964, 500, -4423)), 1, 3, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0222 : BasePool := (.leaf ⟨((2041, -7988, 580), (6700,
    1375,
    -4640), (4388, 1616, 6815)), 1, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0223 : BasePool := (.node gPool6p84_pool84_part_0221
    gPool6p84_pool84_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0224 : BasePool := (.leaf ⟨((5279, -3772, 5120), (-1700,
    5575, 5860), (-6128, -4796, 2785)), 1, 4, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0225 : BasePool := (.leaf ⟨((-4865, -6440, 1780), (-6520,
    5057, 476), (-1460, -1124, -8057)), 1, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0226 : BasePool := (.node gPool6p84_pool84_part_0224
    gPool6p84_pool84_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0227 : BasePool := (.node gPool6p84_pool84_part_0223
    gPool6p84_pool84_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0228 : BasePool := (.leaf ⟨((-3905, 7228, 904), (1340,
    1721,
    -7972), (-7160, -3620, -1985)), 1, 5, 10,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0229 : BasePool := (.leaf ⟨((1025, 6476, -5032), (-8140,
    185, -1420), (-1000, 5132, 6401)), 1, 5, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0230 : BasePool := (.node gPool6p84_pool84_part_0228
    gPool6p84_pool84_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0231 : BasePool := (.leaf ⟨((-5945, -4508, 3556), (-4060,
    -319, -7192), (4060, -6920, -1985)), 1, 5, 20,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0232 : BasePool := (.leaf ⟨((-2615, -80, 7840), (-7760,
    1207, -2576), (-1120, -8176, -457)), 1, 6, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0233 : BasePool := (.node gPool6p84_pool84_part_0231
    gPool6p84_pool84_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0234 : BasePool := (.node gPool6p84_pool84_part_0230
    gPool6p84_pool84_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0235 : BasePool := (.node gPool6p84_pool84_part_0227
    gPool6p84_pool84_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0236 : BasePool := (.leaf ⟨((-3905, 904, 7228), (-7160,
    -1985, -3620), (1340, -7972,
    1721)), 1, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0237 : BasePool := (.leaf ⟨((2297, 4196, -6740), (7804,
    97,
    2720), (1460, -7120, -3935)),
    2, 1, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0238 : BasePool := (.node gPool6p84_pool84_part_0236
    gPool6p84_pool84_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0239 : BasePool := (.leaf ⟨((2233, 4756, 6380), (7756,
    -2783, -640), (1780, 6160, -5215)),
    2, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0240 : BasePool := (.leaf ⟨((1975, 4288, -6784), (-8000,
    1609, -1312), (640, 6880, 4535)), 2, 6,
    5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0241 : BasePool := (.node gPool6p84_pool84_part_0239
    gPool6p84_pool84_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0242 : BasePool := (.node gPool6p84_pool84_part_0238
    gPool6p84_pool84_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0243 : BasePool := (.leaf ⟨((5945, 5684, -812), (-5740,
    5855, -1040), (-140, 1312,
    8159)), 2, 6, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0244 : BasePool := (.leaf ⟨((319, -8008, 2020), (8120,
    -65,
    -1540), (1508, 2044, 7865)),
    3, 1, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0245 : BasePool := (.node gPool6p84_pool84_part_0243
    gPool6p84_pool84_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0246 : BasePool := (.leaf ⟨((-2311, -2348, 7580), (7820,
    -2015, 1760), (1348, 7664,
    2785)), 3, 1, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0247 : BasePool := (.leaf ⟨((-1145, -8140, -860), (7636,
    -1375, 2848), (-2948, -400,
    7711)), 3, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0248 : BasePool := (.node gPool6p84_pool84_part_0246
    gPool6p84_pool84_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0249 : BasePool := (.node gPool6p84_pool84_part_0245
    gPool6p84_pool84_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0250 : BasePool := (.node gPool6p84_pool84_part_0242
    gPool6p84_pool84_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0251 : BasePool := (.node gPool6p84_pool84_part_0235
    gPool6p84_pool84_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0252 : BasePool := (.node gPool6p84_pool84_part_0220
    gPool6p84_pool84_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0253 : BasePool := (.node gPool6p84_pool84_part_0189
    gPool6p84_pool84_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0254 : BasePool := (.node gPool6p84_pool84_part_0126
    gPool6p84_pool84_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0255 : BasePool := (.leaf ⟨((1289,
    -7400, -3448), (6952, 2825, -3464), (4280, -2360, 6665)), 3, 2, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0256 : BasePool := (.leaf ⟨((7223, 1936,
    -3520), (1936, -8023, -440), (-3520, -440, -7465)), 3, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0257 : BasePool := (.node gPool6p84_pool84_part_0255
    gPool6p84_pool84_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0258 : BasePool := (.leaf ⟨((-1537,
    -8120, -116), (-8120, 1535, 140), (-116, 140, -8263)), 4, 2, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0259 : BasePool := (.leaf ⟨((479, 7840,
    2572), (7472, -1505, 3196), (3500, 2140, -7175)), 4, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0260 : BasePool := (.node gPool6p84_pool84_part_0258
    gPool6p84_pool84_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0261 : BasePool := (.node gPool6p84_pool84_part_0257
    gPool6p84_pool84_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0262 : BasePool := (.leaf ⟨((-4417, 6856, -1340), (-3544,
    -833, 7420), (6020, 4540, 3385)), 4, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0263 : BasePool := (.leaf ⟨((2233, -6380, -4756), (-4060,
    3335, -6380), (6844, 4060, -2233)), 2, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0264 : BasePool := (.node gPool6p84_pool84_part_0262
    gPool6p84_pool84_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0265 : BasePool := (.leaf ⟨((4417, -6680, 2044), (5960,
    4865, 3020), (-3644, -140, 7417)), 1, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0266 : BasePool := (.leaf ⟨((3041, -5380, -5488), (-2212,
    -6265, 4916), (-7360, -340, -3745)), 1, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0267 : BasePool := (.node gPool6p84_pool84_part_0265
    gPool6p84_pool84_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0268 : BasePool := (.node gPool6p84_pool84_part_0264
    gPool6p84_pool84_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0269 : BasePool := (.node gPool6p84_pool84_part_0261
    gPool6p84_pool84_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0270 : BasePool := (.leaf ⟨((3455, -6040, 4460), (-7496,
    -2495, 2428), (-428, -5060, -6521)), 1, 3,
    17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0271 : BasePool := (.leaf ⟨((-5345, 3760, -5060), (4768,
    6751, -20), (4124, -2932, -6535)), 1, 4, 3,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0272 : BasePool := (.node gPool6p84_pool84_part_0270
    gPool6p84_pool84_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0273 : BasePool := (.leaf ⟨((-6265, -340, -5380), (3500,
    6017, -4456), (4100, -5656, -4417)), 1, 6,
    18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0274 : BasePool := (.leaf ⟨((-3041, 2212, -7360), (5380,
    6265, -340), (5488, -4916, -3745)), 2, 1, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0275 : BasePool := (.node gPool6p84_pool84_part_0273
    gPool6p84_pool84_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0276 : BasePool := (.node gPool6p84_pool84_part_0272
    gPool6p84_pool84_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0277 : BasePool := (.leaf ⟨((6185, 4480, -3160), (448,
    -5161, -6440), (-5464, 4648, -4105)),
    3, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0278 : BasePool := (.leaf ⟨((-1567, -1856, -7900), (944,
    -8033, 1700), (-8060, -580, 1735)), 3, 1,
    17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0279 : BasePool := (.node gPool6p84_pool84_part_0277
    gPool6p84_pool84_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0280 : BasePool := (.leaf ⟨((6143, -5300, -1576), (-3380,
    -1735, -7340), (4376, 6100, -3457)), 3,
    2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0281 : BasePool := (.leaf ⟨((-1567, -8060, 944), (7900,
    -1735, -1700), (1856, 580, 8033)), 3, 2, 15,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0282 : BasePool := (.node gPool6p84_pool84_part_0280
    gPool6p84_pool84_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0283 : BasePool := (.node gPool6p84_pool84_part_0279
    gPool6p84_pool84_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0284 : BasePool := (.node gPool6p84_pool84_part_0276
    gPool6p84_pool84_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0285 : BasePool := (.node gPool6p84_pool84_part_0269
    gPool6p84_pool84_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0286 : BasePool := (.leaf ⟨((-6209, 1340, -5288), (1988,
    -6905, -4084),
    (-5080, -4340, 4865)), 3, 3, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0287 : BasePool := (.leaf ⟨((-3809, 6812, -2720), (-580,
    -3335, -7540),
    (-7312, -3284, 2015)), 3, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0288 : BasePool := (.node gPool6p84_pool84_part_0286
    gPool6p84_pool84_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0289 : BasePool := (.leaf ⟨((-4393, -6776, 1760), (6776,
    -3593,
    3080), (-1760, 3080, 7465)), 3, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0290 : BasePool := (.leaf ⟨((2057, -6920, 4024), (-2440,
    3415, 7120),
    (-7624, -2960, -1193)), 4, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0291 : BasePool := (.node gPool6p84_pool84_part_0289
    gPool6p84_pool84_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0292 : BasePool := (.node gPool6p84_pool84_part_0288
    gPool6p84_pool84_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0293 : BasePool := (.leaf ⟨((-2873, -7420, -2236),
    (-5180,
    65, 6440), (-5764, 3640, -4673)), 4, 3, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0294 : BasePool := (.leaf ⟨((-1537, 7540, 3016), (-3380,
    -3385,
    6740), (7384, 20, 3713)), 4, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0295 : BasePool := (.node gPool6p84_pool84_part_0293
    gPool6p84_pool84_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0296 : BasePool := (.leaf ⟨((2785, -3520, -6940), (7120,
    4127,
    764), (3140, -6236, 4423)), 4, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0297 : BasePool := (.leaf ⟨((1537, -5684, 5800), (5516,
    5063, 3500),
    (-5960, 3220, 4735)), 1, 1, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0298 : BasePool := (.node gPool6p84_pool84_part_0296
    gPool6p84_pool84_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0299 : BasePool := (.node gPool6p84_pool84_part_0295
    gPool6p84_pool84_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0300 : BasePool := (.node gPool6p84_pool84_part_0292
    gPool6p84_pool84_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0301 : BasePool := (.leaf ⟨((-671, 1340, 8128),
    (-8228, -505, -596), (400, -8140, 1375)), 3, 3, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0302 : BasePool := (.leaf ⟨((-1567, 2960, 7556), (2080,
    7585, -2540), (-7844, 1420, -2183)), 1, 3, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0303 : BasePool := (.node gPool6p84_pool84_part_0301
    gPool6p84_pool84_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0304 : BasePool := (.leaf ⟨((4897, 6496, -1460),
    (-1904, 3103, 7420), (6380, -4060, 3335)), 1, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0305 : BasePool := (.leaf ⟨((5879, -5272, -2440), (5480,
    6185, -160), (1928, -1504, 7895)), 1, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0306 : BasePool := (.node gPool6p84_pool84_part_0304
    gPool6p84_pool84_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0307 : BasePool := (.node gPool6p84_pool84_part_0303
    gPool6p84_pool84_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0308 : BasePool := (.leaf ⟨((-2047, 2696,
    -7540), (5704, 5953, 580), (5620, -5060, -3335)), 1, 4, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0309 : BasePool := (.leaf ⟨((4865, -6580, 1160),
    (5260, 2887, -5684), (4120, 4084, 5887)), 1, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0310 : BasePool := (.node gPool6p84_pool84_part_0308
    gPool6p84_pool84_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0311 : BasePool := (.leaf ⟨((1375, -5204, 6272),
    (6860, -2695, -3740), (4400, 5828, 3871)), 2, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0312 : BasePool := (.leaf ⟨((-6497, 5060, -704), (220,
    1415, 8140), (5104, 6380, -1247)), 3, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0313 : BasePool := (.node gPool6p84_pool84_part_0311
    gPool6p84_pool84_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0314 : BasePool := (.node gPool6p84_pool84_part_0310
    gPool6p84_pool84_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0315 : BasePool := (.node gPool6p84_pool84_part_0307
    gPool6p84_pool84_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0316 : BasePool := (.node gPool6p84_pool84_part_0300
    gPool6p84_pool84_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0317 : BasePool := (.node gPool6p84_pool84_part_0285
    gPool6p84_pool84_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0318 : BasePool := (.leaf ⟨((4553, 6496, 2320), (-6304,
    5047, -1760), (-2800, -800, 7735)), 4, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0319 : BasePool := (.leaf ⟨((-2785, -7580, -1760),
    (-6980,
    1607, 4124), (-3440, 2876, -6943)), 4, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0320 : BasePool := (.node gPool6p84_pool84_part_0318
    gPool6p84_pool84_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0321 : BasePool := (.leaf ⟨((-3031, 2720, -7192), (-3808,
    6185, 3944), (6680, 4760, -1015)), 1, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0322 : BasePool := (.leaf ⟨((8135, -580, 1340), (-860,
    -8033, 1744), (1180, -1856, -7967)), 1, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0323 : BasePool := (.node gPool6p84_pool84_part_0321
    gPool6p84_pool84_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0324 : BasePool := (.node gPool6p84_pool84_part_0320
    gPool6p84_pool84_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0325 : BasePool := (.leaf ⟨((-6905, 140, 4540), (-556,
    -8225, -592), (4508, -800, 6881)), 3, 3, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0326 : BasePool := (.leaf ⟨((-4031, 1240, 7108), (-7192,
    -1345, -3844), (580, -8060, 1735)), 1, 3, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0327 : BasePool := (.node gPool6p84_pool84_part_0325
    gPool6p84_pool84_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0328 : BasePool := (.leaf ⟨((2057, 6920, -4024), (2440,
    3415, 7120), (7624, -2960, -1193)), 1, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0329 : BasePool := (.leaf ⟨((-5695, -5660, -1960),
    (-2524,
    -185, 7868), (-5432, 6020, -1601)), 3, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0330 : BasePool := (.node gPool6p84_pool84_part_0328
    gPool6p84_pool84_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0331 : BasePool := (.node gPool6p84_pool84_part_0327
    gPool6p84_pool84_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0332 : BasePool := (.node gPool6p84_pool84_part_0324
    gPool6p84_pool84_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0333 : BasePool := (.leaf ⟨((-1697, 1196, 8000), (-6196,
    -5447, -500), (5200, -6100, 2015)),
    4, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0334 : BasePool := (.leaf ⟨((-2615, 3760, 6880), (-6224,
    3415, -4232), (-4768, -6520, 1751)), 1, 2,
    11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0335 : BasePool := (.node gPool6p84_pool84_part_0333
    gPool6p84_pool84_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0336 : BasePool := (.leaf ⟨((-2759, 1660, 7612), (-412,
    -8095, 1616), (7780, 160, 2785)), 1, 3,
    10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0337 : BasePool := (.leaf ⟨((7415, -1960, 3080), (3416,
    6185, -4288), (-1288, 5120, 6359)), 1, 3, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0338 : BasePool := (.node gPool6p84_pool84_part_0336
    gPool6p84_pool84_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0339 : BasePool := (.node gPool6p84_pool84_part_0335
    gPool6p84_pool84_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0340 : BasePool := (.leaf ⟨((1183, 2320, -7844), (4480,
    -6815, -1340), (-6844, -4060,
    -2233)), 1, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0341 : BasePool := (.leaf ⟨((2233, -6380, 4756), (1780,
    5215, 6160), (-7756, -640, 2783)),
    1, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0342 : BasePool := (.node gPool6p84_pool84_part_0340
    gPool6p84_pool84_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0343 : BasePool := (.leaf ⟨((1415, 5060, 6380), (220,
    -6497,
    5104), (8140, -704, -1247)),
    1, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0344 : BasePool := (.leaf ⟨((-1823, 5536, -5860), (7664,
    -673, -3020), (-2500, -6100, -4985)), 2,
    1, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0345 : BasePool := (.node gPool6p84_pool84_part_0343
    gPool6p84_pool84_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0346 : BasePool := (.node gPool6p84_pool84_part_0342
    gPool6p84_pool84_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0347 : BasePool := (.node gPool6p84_pool84_part_0339
    gPool6p84_pool84_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0348 : BasePool := (.node gPool6p84_pool84_part_0332
    gPool6p84_pool84_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0349 : BasePool := (.leaf ⟨((-3071, -4340, -6328), (7028,
    1145,
    -4196), (3080, -6940, 3265)), 2, 2, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0350 : BasePool := (.leaf ⟨((-671, -1340, -8128), (8228,
    -505,
    -596), (-400, -8140, 1375)), 2, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0351 : BasePool := (.node gPool6p84_pool84_part_0349
    gPool6p84_pool84_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0352 : BasePool := (.leaf ⟨((-2335, -3940, 6880), (5564,
    4295, 4348), (-5648, 5860, 1439)), 2, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0353 : BasePool := (.leaf ⟨((479, -2572, 7840), (-3500,
    -7175,
    -2140), (7472, -3196, -1505)), 2, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0354 : BasePool := (.node gPool6p84_pool84_part_0352
    gPool6p84_pool84_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0355 : BasePool := (.node gPool6p84_pool84_part_0351
    gPool6p84_pool84_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0356 : BasePool := (.leaf ⟨((-2311, 2348, -7580),
    (-7820, -2015, 1760), (-1348, 7664, 2785)), 2, 4, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0357 : BasePool := (.leaf ⟨((6815, 4304, 1828),
    (-4640, 6625, 1700), (-580, -2428, 7879)), 2, 6, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0358 : BasePool := (.node gPool6p84_pool84_part_0356
    gPool6p84_pool84_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0359 : BasePool := (.leaf ⟨((-4127, -3520,
    -6236), (-7120, 2785, 3140), (764, 6940, -4423)), 3, 2, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0360 : BasePool := (.leaf ⟨((1207, 80, 8176),
    (-7760, 2615, 1120), (-2576, -7840, 457)), 3, 2, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0361 : BasePool := (.node gPool6p84_pool84_part_0359
    gPool6p84_pool84_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0362 : BasePool := (.node gPool6p84_pool84_part_0358
    gPool6p84_pool84_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0363 : BasePool := (.node gPool6p84_pool84_part_0355
    gPool6p84_pool84_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0364 : BasePool := (.leaf ⟨((2183, -2540, 7556), (1420,
    -7585, -2960), (7844, 2080, -1567)), 3, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0365 : BasePool := (.leaf ⟨((-5887, 3316, 4760), (116,
    -6713, 4820), (5800, 3500, 4735)), 3, 4, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0366 : BasePool := (.node gPool6p84_pool84_part_0364
    gPool6p84_pool84_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0367 : BasePool := (.leaf ⟨((1633, -2044, 7840), (3556,
    7367, 1180), (-7280, 3140, 2335)), 3, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0368 : BasePool := (.leaf ⟨((6313, -3784, 3760), (-3016,
    -7337, -2320), (4400, 400, -6985)), 3, 4, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0369 : BasePool := (.node gPool6p84_pool84_part_0367
    gPool6p84_pool84_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0370 : BasePool := (.node gPool6p84_pool84_part_0366
    gPool6p84_pool84_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0371 : BasePool := (.leaf ⟨((6985, 2960, 3280), (-400,
    -5687, 5984), (4400, -5216, -4663)), 3, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0372 : BasePool := (.leaf ⟨((-6185, 1688, -5216), (2920,
    -5641, -5288), (-4640, -5800, 3625)), 3, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0373 : BasePool := (.node gPool6p84_pool84_part_0371
    gPool6p84_pool84_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0374 : BasePool := (.leaf ⟨((-3905, -904, 7228), (7160,
    -1985, 3620), (1340, 7972, 1721)), 3, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0375 : BasePool := (.leaf ⟨((4865, 6520, 1460), (-6440,
    5057, -1124), (-1780, -476, 8057)), 3, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0376 : BasePool := (.node gPool6p84_pool84_part_0374
    gPool6p84_pool84_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0377 : BasePool := (.node gPool6p84_pool84_part_0373
    gPool6p84_pool84_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0378 : BasePool := (.node gPool6p84_pool84_part_0370
    gPool6p84_pool84_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0379 : BasePool := (.node gPool6p84_pool84_part_0363
    gPool6p84_pool84_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0380 : BasePool := (.node gPool6p84_pool84_part_0348
    gPool6p84_pool84_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0381 : BasePool := (.node gPool6p84_pool84_part_0317
    gPool6p84_pool84_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0382 : BasePool := (.leaf ⟨((647, -7004, -4340), (-5404,
    -3647, 5080),
    (-6220, 2440, -4865)), 4, 1, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0383 : BasePool := (.leaf ⟨((-4823, 800, -6664), (-2720,
    -7735, 1040),
    (-6136, 2800, 4777)), 4, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0384 : BasePool := (.node gPool6p84_pool84_part_0382
    gPool6p84_pool84_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0385 : BasePool := (.leaf ⟨((1865, 7120, 3760), (3760,
    -4183, 6056),
    (7120, 344, -4183)), 4, 5, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0386 : BasePool := (.leaf ⟨((-1567, 7844, -2080), (7556,
    2183, 2540), (2960,
    -1420, -7585)), 1, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0387 : BasePool := (.node gPool6p84_pool84_part_0385
    gPool6p84_pool84_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0388 : BasePool := (.node gPool6p84_pool84_part_0384
    gPool6p84_pool84_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0389 : BasePool := (.leaf ⟨((-3809, 7312, 580), (2720,
    2015,
    -7540),
    (-6812, -3284, -3335)), 1, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0390 : BasePool := (.leaf ⟨((-5945, -140, 5740), (812,
    8159,
    1040), (-5684,
    1312, -5855)), 1, 4, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0391 : BasePool := (.node gPool6p84_pool84_part_0389
    gPool6p84_pool84_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0392 : BasePool := (.leaf ⟨((-385, 6380, 5240), (-812,
    5191,
    -6380), (-8216,
    -812, 385)), 1, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0393 : BasePool := (.leaf ⟨((7673, 1340, 2764), (-2180,
    7615, 2360), (-2164, -2920,
    7423)), 2, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0394 : BasePool := (.node gPool6p84_pool84_part_0392
    gPool6p84_pool84_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0395 : BasePool := (.node gPool6p84_pool84_part_0391
    gPool6p84_pool84_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0396 : BasePool := (.node gPool6p84_pool84_part_0388
    gPool6p84_pool84_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0397 : BasePool := (.leaf ⟨((-5975, -2360, -5200),
    (-1336,
    7895,
    -2048), (5552, -640, -6089)), 2, 2, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0398 : BasePool := (.leaf ⟨((6239, 3248, -4340), (-4480,
    6815,
    -1340), (3052, 3364, 6905)), 2, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0399 : BasePool := (.node gPool6p84_pool84_part_0397
    gPool6p84_pool84_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0400 : BasePool := (.leaf ⟨((5641, -1240, -5912), (88,
    8105,
    -1616), (6040, 1040, 5545)), 3, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0401 : BasePool := (.leaf ⟨((-6335, 4280, -3140), (1160,
    5887, 5684),
    (5180, 3916, -5113)), 3, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0402 : BasePool := (.node gPool6p84_pool84_part_0400
    gPool6p84_pool84_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0403 : BasePool := (.node gPool6p84_pool84_part_0399
    gPool6p84_pool84_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0404 : BasePool := (.leaf ⟨((3905, 6532, 3224), (5060,
    199,
    -6532), (-5240, 5060, -3905)), 3, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0405 : BasePool := (.leaf ⟨((1865, 7120, -3760), (3760,
    -4183,
    -6056), (-7120, -344, -4183)), 3, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0406 : BasePool := (.node gPool6p84_pool84_part_0404
    gPool6p84_pool84_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0407 : BasePool := (.leaf ⟨((-6265, 5380, -340), (-4100,
    -4417, 5656), (3500, 4456, 6017)), 3, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0408 : BasePool := (.leaf ⟨((7465, 440, 3520), (440,
    8023,
    -1936), (-3520, 1936, 7223)), 3, 5, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0409 : BasePool := (.node gPool6p84_pool84_part_0407
    gPool6p84_pool84_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0410 : BasePool := (.node gPool6p84_pool84_part_0406
    gPool6p84_pool84_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0411 : BasePool := (.node gPool6p84_pool84_part_0403
    gPool6p84_pool84_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0412 : BasePool := (.node gPool6p84_pool84_part_0396
    gPool6p84_pool84_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0413 : BasePool := (.leaf ⟨((-2057,
    6920, 4024), (-2440, 3415, -7120), (-7624, -2960, 1193)), 3, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0414 : BasePool := (.leaf ⟨((3935,
    -3760, -6220), (3104, 7265, -2428), (6572, -1180, 4871)), 1, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0415 : BasePool := (.node gPool6p84_pool84_part_0413
    gPool6p84_pool84_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0416 : BasePool := (.leaf ⟨((2785,
    -1436, 7648), (-3140, 7225, 2500), (-7120, -3748, 1889)), 1, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0417 : BasePool := (.leaf ⟨((4039, -6548,
    3020), (-3220, -4735, -5960), (6452, 1736, -4865)), 2, 1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0418 : BasePool := (.node gPool6p84_pool84_part_0416
    gPool6p84_pool84_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0419 : BasePool := (.node gPool6p84_pool84_part_0415
    gPool6p84_pool84_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0420 : BasePool := (.leaf ⟨((545, -3760, -7340), (-4672,
    5921, -3380), (6796, 4372, -1735)), 2, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0421 : BasePool := (.leaf ⟨((1865, -7120, 3760), (-3760,
    -4183, -6056), (7120, -344, -4183)), 2, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0422 : BasePool := (.node gPool6p84_pool84_part_0420
    gPool6p84_pool84_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0423 : BasePool := (.leaf ⟨((-673, -4400, -6964), (-8000,
    2015, -500), (1964, 6700, -4423)), 3, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0424 : BasePool := (.leaf ⟨((3193, 1124, -7540), (2876,
    7393, 2320), (7060, -3520, 2465)), 4, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0425 : BasePool := (.node gPool6p84_pool84_part_0423
    gPool6p84_pool84_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0426 : BasePool := (.node gPool6p84_pool84_part_0422
    gPool6p84_pool84_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0427 : BasePool := (.node gPool6p84_pool84_part_0419
    gPool6p84_pool84_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0428 : BasePool := (.leaf ⟨((-1145, 5996, -5572), (-4340,
    -5215, -4720), (-6940, 2272, 3871)), 4, 5, 3,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0429 : BasePool := (.leaf ⟨((-7097, 3196, -2780), (4196,
    6047, -3760), (580, -4640, -6815)), 1, 4, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0430 : BasePool := (.node gPool6p84_pool84_part_0428
    gPool6p84_pool84_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0431 : BasePool := (.leaf ⟨((-7585, 3280, 140), (-640,
    -1823, 8036), (3220, 7364, 1927)), 3, 5, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0432 : BasePool := (.leaf ⟨((4417, 3644, 5960), (2044,
    -7417, 3020), (6680, -140, -4865)), 4, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0433 : BasePool := (.node gPool6p84_pool84_part_0431
    gPool6p84_pool84_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0434 : BasePool := (.node gPool6p84_pool84_part_0430
    gPool6p84_pool84_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0435 : BasePool := (.leaf ⟨((-6943, -2876, 3440), (4124,
    -1607, 6980), (-1760, 7580, 2785)), 3, 4, 18,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0436 : BasePool := (.leaf ⟨((1375, 6272, -5204), (4400,
    3871, 5828), (6860, -3740, -2695)), 3, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0437 : BasePool := (.node gPool6p84_pool84_part_0435
    gPool6p84_pool84_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0438 : BasePool := (.leaf ⟨((2015, -3284, 7312), (7540,
    3335, -580), (-2720, 6812, 3809)), 4, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0439 : BasePool := (.leaf ⟨((-5715, 5706, -1758), (2730,
    333, -7794), (-5310, -5970, -2115)), 0, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0440 : BasePool := (.node gPool6p84_pool84_part_0438
    gPool6p84_pool84_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0441 : BasePool := (.node gPool6p84_pool84_part_0437
    gPool6p84_pool84_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0442 : BasePool := (.node gPool6p84_pool84_part_0434
    gPool6p84_pool84_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0443 : BasePool := (.node gPool6p84_pool84_part_0427
    gPool6p84_pool84_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0444 : BasePool := (.node gPool6p84_pool84_part_0412
    gPool6p84_pool84_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0445 : BasePool := (.leaf ⟨((-505, 4460, -6940), (5708,
    -4831, -3520), (-5956,
    -5008, -2785)), 1, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0446 : BasePool := (.leaf ⟨((343, -6776, 4720), (2824,
    -4343, -6440), (7760, 1880,
    2135)), 1, 1, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0447 : BasePool := (.node gPool6p84_pool84_part_0445
    gPool6p84_pool84_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0448 : BasePool := (.leaf ⟨((-6665, -2360, -4280),
    (-3464,
    -2825, 6952), (-3448,
    7400, 1289)), 1, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0449 : BasePool := (.leaf ⟨((3625, 5536, -4952), (-4640,
    -2615, -6320), (-5800, 5552,
    1961)), 1, 5, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0450 : BasePool := (.node gPool6p84_pool84_part_0448
    gPool6p84_pool84_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0451 : BasePool := (.node gPool6p84_pool84_part_0447
    gPool6p84_pool84_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0452 : BasePool := (.leaf ⟨((-1735, -3844, -7108),
    (-8060,
    1345, 1240),
    (580, 7192, -4031)), 1, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0453 : BasePool := (.leaf ⟨((385, 7660, -3080), (6380,
    -2233, -4756), (-5240,
    -2156, -6017)), 1, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0454 : BasePool := (.node gPool6p84_pool84_part_0452
    gPool6p84_pool84_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0455 : BasePool := (.leaf ⟨((-2015, -7820, 1760), (2348,
    -2311, -7580),
    (7664, -1348, 2785)), 2, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0456 : BasePool := (.leaf ⟨((-4865, -4340, -5080), (4084,
    -6905, 1988),
    (-5288, -1340, 6209)), 2, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0457 : BasePool := (.node gPool6p84_pool84_part_0455
    gPool6p84_pool84_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0458 : BasePool := (.node gPool6p84_pool84_part_0454
    gPool6p84_pool84_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0459 : BasePool := (.node gPool6p84_pool84_part_0451
    gPool6p84_pool84_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0460 : BasePool := (.leaf ⟨((-7465, 3080, -1760),
    (3080, 3593, -6776), (-1760, -6776, -4393)), 2, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0461 : BasePool := (.leaf ⟨((-265, -4120, -7160),
    (-1000, 7127, -4064), (8200, 736, -727)), 2, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0462 : BasePool := (.node gPool6p84_pool84_part_0460
    gPool6p84_pool84_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0463 : BasePool := (.leaf ⟨((-4105, -5464, 4648),
    (-3160, 6185, 4480), (-6440, 448, -5161)), 2, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0464 : BasePool := (.leaf ⟨((2015, -6100, 5200), (-7540,
    377, 3364), (-2720, -5564, -5473)), 2, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0465 : BasePool := (.node gPool6p84_pool84_part_0463
    gPool6p84_pool84_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0466 : BasePool := (.node gPool6p84_pool84_part_0462
    gPool6p84_pool84_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0467 : BasePool := (.leaf ⟨((1345, 3844,
    -7192), (-8060, 1735, -580), (1240, 7108, 4031)), 2, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0468 : BasePool := (.leaf ⟨((4345, 4564, 5348),
    (6860, -1375, -4400), (-1540, 6752, -4511)), 2, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0469 : BasePool := (.node gPool6p84_pool84_part_0467
    gPool6p84_pool84_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0470 : BasePool := (.leaf ⟨((4577, 3760,
    5764), (-6880, 2335, 3940), (164, -6980, 4423)), 4, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0471 : BasePool := (.leaf ⟨((-7721, 1880, -2272),
    (-2728, -2135, 7504), (1120, 7760, 2615)), 4, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0472 : BasePool := (.node gPool6p84_pool84_part_0470
    gPool6p84_pool84_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0473 : BasePool := (.node gPool6p84_pool84_part_0469
    gPool6p84_pool84_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0474 : BasePool := (.node gPool6p84_pool84_part_0466
    gPool6p84_pool84_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0475 : BasePool := (.node gPool6p84_pool84_part_0459
    gPool6p84_pool84_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0476 : BasePool := (.leaf ⟨((-4865, 6440, -1780), (6520,
    5057, 476), (1460, -1124, -8057)), 4, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0477 : BasePool := (.leaf ⟨((1865, 7888, -1616), (7120,
    -841, 4112), (3760, -2320, -6985)), 4, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0478 : BasePool := (.node gPool6p84_pool84_part_0476
    gPool6p84_pool84_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0479 : BasePool := (.leaf ⟨((1025, -6476, 5032), (8140,
    185,
    -1420), (1000, 5132, 6401)), 4, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0480 : BasePool := (.leaf ⟨((-3455, -2836, -6952), (2260,
    6905, -3940), (7160, -3548, -2111)), 4, 6, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0481 : BasePool := (.node gPool6p84_pool84_part_0479
    gPool6p84_pool84_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0482 : BasePool := (.node gPool6p84_pool84_part_0478
    gPool6p84_pool84_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0483 : BasePool := (.leaf ⟨((4729, 4372, -5180), (3860,
    3455, 6440), (5572, -6104, -65)), 1, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0484 : BasePool := (.leaf ⟨((6625, -1700, -4640), (-2428,
    -7879, -580), (-4304, 1828, -6815)), 1, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0485 : BasePool := (.node gPool6p84_pool84_part_0483
    gPool6p84_pool84_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0486 : BasePool := (.leaf ⟨((3625, -1856, 7192), (-640,
    7895, 2360), (-7400, -1592, 3319)), 1, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0487 : BasePool := (.leaf ⟨((-1439, 4348, -6880), (5860,
    -4295, -3940), (-5648, -5564, -2335)), 2, 1, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0488 : BasePool := (.node gPool6p84_pool84_part_0486
    gPool6p84_pool84_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0489 : BasePool := (.node gPool6p84_pool84_part_0485
    gPool6p84_pool84_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0490 : BasePool := (.node gPool6p84_pool84_part_0482
    gPool6p84_pool84_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0491 : BasePool := (.leaf ⟨((-1535, 6412, -4984), (6580,
    -1991, -4588), (-4760, -4820,
    -4735)), 2, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0492 : BasePool := (.leaf ⟨((7105, -1508, 3944), (2140,
    -5369, -5908), (3640, 6100,
    -4225)), 2, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0493 : BasePool := (.node gPool6p84_pool84_part_0491
    gPool6p84_pool84_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0494 : BasePool := (.leaf ⟨((-1505, 5668, -5824), (-8060,
    -1799, 332), (-1040,
    5740, 5855)), 2, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0495 : BasePool := (.leaf ⟨((4553, -6496, -2320), (6304,
    5047, -1760), (2800, -800,
    7735)), 1, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0496 : BasePool := (.node gPool6p84_pool84_part_0494
    gPool6p84_pool84_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0497 : BasePool := (.node gPool6p84_pool84_part_0493
    gPool6p84_pool84_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0498 : BasePool := (.leaf ⟨((2465, 4640, -6380), (-1040,
    6817, 4556),
    (7820, -556, 2617)), 2, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0499 : BasePool := (.leaf ⟨((-6983, 2156, 3860), (-844,
    6433, -5120), (-4340,
    -4720, -5215)), 4, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0500 : BasePool := (.node gPool6p84_pool84_part_0498
    gPool6p84_pool84_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0501 : BasePool := (.leaf ⟨((-7519, 2720, 2092), (-592,
    3935, -7244),
    (-3380, -6740, -3385)), 2, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0502 : BasePool := (.leaf ⟨((449, -8200, -932), (-8168,
    -575, 1124),
    (-1180, 860, -8135)), 2, 3, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0503 : BasePool := (.node gPool6p84_pool84_part_0501
    gPool6p84_pool84_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0504 : BasePool := (.node gPool6p84_pool84_part_0500
    gPool6p84_pool84_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0505 : BasePool := (.node gPool6p84_pool84_part_0497
    gPool6p84_pool84_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0506 : BasePool := (.node gPool6p84_pool84_part_0490
    gPool6p84_pool84_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0507 : BasePool := (.node gPool6p84_pool84_part_0475
    gPool6p84_pool84_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0508 : BasePool := (.node gPool6p84_pool84_part_0444
    gPool6p84_pool84_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0509 : BasePool := (.node gPool6p84_pool84_part_0381
    gPool6p84_pool84_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p84_pool84_part_0510 : BasePool := (.node gPool6p84_pool84_part_0254
    gPool6p84_pool84_part_0509)

/-- Generated certificate root. -/
noncomputable def pool84 : BasePool := gPool6p84_pool84_part_0510

theorem pool84_ok : poolValid 19 29 dirs19 dirs29 pool84 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
