/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p59 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool59` for the quad geo pool6p59 case. -/
noncomputable abbrev gPool6p59_pool59Part0000 : BasePool := (.leaf ⟨((-6985, -2960, -3280),
    (-3280,
    7585, 140), (2960, 1420, -7585)), 3, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0001 : BasePool := (.leaf ⟨((6535, -20, -5060), (-2932,
    -6751,
    -3760), (-4124, 4768, -5345)), 1, 1, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0002 : BasePool := (.node gPool6p59_pool59Part0000
    gPool6p59_pool59Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0003 : BasePool := (.leaf ⟨((5057, 476, -6520), (1124,
    8057,
    1460), (6440, -1780, 4865)), 1, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0004 : BasePool := (.leaf ⟨((-6919, 4508, -340), (2300,
    2975, -7360),
    (-3892, -6256, -3745)), 1, 1, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0005 : BasePool := (.node gPool6p59_pool59Part0003
    gPool6p59_pool59Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0006 : BasePool := (.node gPool6p59_pool59Part0002
    gPool6p59_pool59Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0007 : BasePool := (.leaf ⟨((2297, 4196, 6740), (7804,
    97,
    -2720), (-1460, 7120, -3935)), 1, 1, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0008 : BasePool := (.leaf ⟨((-3905, -5240, -5060), (5368,
    -5951,
    2020), (-4924, -2332, 6215)), 1, 1, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0009 : BasePool := (.node gPool6p59_pool59Part0007
    gPool6p59_pool59Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0010 : BasePool := (.leaf ⟨((-7337, 400, 3784), (2320,
    6985,
    3760), (-3016, 4400, -6313)), 1, 2, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0011 : BasePool := (.leaf ⟨((4823, 2720, -6136), (800,
    -7735, -2800),
    (-6664, 1040, -4777)), 1, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0012 : BasePool := (.node gPool6p59_pool59Part0010
    gPool6p59_pool59Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0013 : BasePool := (.node gPool6p59_pool59Part0009
    gPool6p59_pool59Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0014 : BasePool := (.node gPool6p59_pool59Part0006
    gPool6p59_pool59Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0015 : BasePool := (.leaf ⟨((3625, 7360, 1000),
    (1856, -1975, 7808), (7192, -3200, -2519)), 1, 2, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0016 : BasePool := (.leaf ⟨((7361, -3352, -1700),
    (1240, 5695, -5860), (3548, 4964, 5575)), 2, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0017 : BasePool := (.node gPool6p59_pool59Part0015
    gPool6p59_pool59Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0018 : BasePool := (.leaf ⟨((-2113, -6184, -5060),
    (-7816, 2687, -20), (1660, 4780, -6535)), 2, 1, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0019 : BasePool := (.leaf ⟨((-65, 280, -8260), (-8120,
    1537, 116), (1540, 8116, 263)), 2, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0020 : BasePool := (.node gPool6p59_pool59Part0018
    gPool6p59_pool59Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0021 : BasePool := (.node gPool6p59_pool59Part0017
    gPool6p59_pool59Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0022 : BasePool := (.leaf ⟨((7361, 220, 3752),
    (-3748, -185, 7364), (280, -8260, -65)), 3, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0023 : BasePool := (.leaf ⟨((-6847, 4540, -904), (-2500,
    -4985, -6100), (-3896, -4780, 5503)), 3, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0024 : BasePool := (.node gPool6p59_pool59Part0022
    gPool6p59_pool59Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0025 : BasePool := (.leaf ⟨((-1505, -2992, -7556),
    (-7040, 4319, -308), (4060, 6380, -3335)), 3, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0026 : BasePool := (.leaf ⟨((6185, -680, -5440), (-680,
    -8233, 256), (-5440, 256, -6217)), 3, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0027 : BasePool := (.node gPool6p59_pool59Part0025
    gPool6p59_pool59Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0028 : BasePool := (.node gPool6p59_pool59Part0024
    gPool6p59_pool59Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0029 : BasePool := (.node gPool6p59_pool59Part0021
    gPool6p59_pool59Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0030 : BasePool := (.node gPool6p59_pool59Part0014
    gPool6p59_pool59Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0031 : BasePool := (.leaf ⟨((-5855, -5740, 1040), (332,
    -1799, -8060), (5824, -5668, 1505)), 4, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0032 : BasePool := (.leaf ⟨((-4703, -5260, 4304), (2540,
    -6215, -4820), (6304, -1420, 5153)), 4, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0033 : BasePool := (.node gPool6p59_pool59Part0031
    gPool6p59_pool59Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0034 : BasePool := (.leaf ⟨((-4295, 7052, -364), (140,
    511,
    8248), (7060, 4280, -385)), 4, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0035 : BasePool := (.leaf ⟨((4031, 7192, -580), (-5800,
    3625, 4640), (4292, -1856, 6815)), 3, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0036 : BasePool := (.node gPool6p59_pool59Part0034
    gPool6p59_pool59Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0037 : BasePool := (.node gPool6p59_pool59Part0033
    gPool6p59_pool59Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0038 : BasePool := (.leaf ⟨((-3625, -4640, -5800),
    (-1856,
    6815, -4292), (7192, -580, -4031)), 3, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0039 : BasePool := (.leaf ⟨((2135, -6160, 5080), (-4720,
    -5215, -4340), (6440, -1780, -4865)), 2, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0040 : BasePool := (.node gPool6p59_pool59Part0038
    gPool6p59_pool59Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0041 : BasePool := (.leaf ⟨((2465, -7540, -2320), (5356,
    -185, 6292), (-5792, -3380, 4831)), 1, 3, 13,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0042 : BasePool := (.leaf ⟨((1725, 7794, 2142), (-7650,
    867,
    3006), (2610, -2610, 7395)), 0, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0043 : BasePool := (.node gPool6p59_pool59Part0041
    gPool6p59_pool59Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0044 : BasePool := (.node gPool6p59_pool59Part0040
    gPool6p59_pool59Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0045 : BasePool := (.node gPool6p59_pool59Part0037
    gPool6p59_pool59Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0046 : BasePool := (.leaf ⟨((-2835, -4890, 6030), (7290,
    531, 3858), (-2670, 6642, 4131)),
    0, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0047 : BasePool := (.leaf ⟨((-6905, -3548, 2836), (3940,
    -2111, 6952), (-2260, 7160, 3455)), 1, 5,
    12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0048 : BasePool := (.node gPool6p59_pool59Part0046
    gPool6p59_pool59Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0049 : BasePool := (.leaf ⟨((-1375, -2848, 7636), (400,
    7711, 2948), (-8140, 860, -1145)), 2, 5,
    11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0050 : BasePool := (.leaf ⟨((2465, -6380, -4640), (-7820,
    -2617, -556), (-1040, 4556, -6817)), 4, 5, 10,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0051 : BasePool := (.node gPool6p59_pool59Part0049
    gPool6p59_pool59Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0052 : BasePool := (.node gPool6p59_pool59Part0048
    gPool6p59_pool59Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0053 : BasePool := (.leaf ⟨((4077, -5214, -4950), (6930,
    4365, 1110), (1914, -4698, 6525)),
    0, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0054 : BasePool := (.leaf ⟨((5517, 5370, 3006), (-1494,
    5085, -6342), (-5970, 3690, 4365)), 0, 2,
    8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0055 : BasePool := (.node gPool6p59_pool59Part0053
    gPool6p59_pool59Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0056 : BasePool := (.leaf ⟨((-5887, 5684, 1160), (3916,
    5113, -5180), (-4280, -3140, -6335)), 1,
    1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0057 : BasePool := (.leaf ⟨((1033, -8120, 1144), (-8200,
    -1015, 200), (-56, -1160, -8183)), 1, 2, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0058 : BasePool := (.node gPool6p59_pool59Part0056
    gPool6p59_pool59Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0059 : BasePool := (.node gPool6p59_pool59Part0055
    gPool6p59_pool59Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0060 : BasePool := (.node gPool6p59_pool59Part0052
    gPool6p59_pool59Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0061 : BasePool := (.node gPool6p59_pool59Part0045
    gPool6p59_pool59Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0062 : BasePool := (.node gPool6p59_pool59Part0030
    gPool6p59_pool59Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0063 : BasePool := (.leaf ⟨((-1111, 1960, 7952), (3752,
    7255, -1264),
    (-7280, 3440, -1865)), 3, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0064 : BasePool := (.leaf ⟨((185, -8060, -1820), (-4004,
    1505, -7072),
    (7228, 1040, -3871)), 4, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0065 : BasePool := (.node gPool6p59_pool59Part0063
    gPool6p59_pool59Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0066 : BasePool := (.leaf ⟨((-4995, 6210, 2190), (-6390,
    -5235,
    270), (1590, -1530, 7965)), 0, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0067 : BasePool := (.leaf ⟨((-385, -8020, -1960), (-7660,
    -385, 3080),
    (-3080, 1960, -7415)), 1, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0068 : BasePool := (.node gPool6p59_pool59Part0066
    gPool6p59_pool59Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0069 : BasePool := (.node gPool6p59_pool59Part0065
    gPool6p59_pool59Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0070 : BasePool := (.leaf ⟨((-8135, 1420, 340), (860,
    6215,
    -5380), (-1180, -5260, -6265)), 1, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0071 : BasePool := (.leaf ⟨((-2815, 7160, -3020), (5720,
    -265,
    -5960), (-5260, -4120, -4865)), 2, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0072 : BasePool := (.node gPool6p59_pool59Part0070
    gPool6p59_pool59Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0073 : BasePool := (.leaf ⟨((7585, -3280, 140), (-2960,
    -6985, -3280), (1420, 2960, -7585)), 4, 0, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0074 : BasePool := (.leaf ⟨((8135, -860, 1180), (1420,
    6215,
    -5260), (-340, 5380, 6265)), 4, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0075 : BasePool := (.node gPool6p59_pool59Part0073
    gPool6p59_pool59Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0076 : BasePool := (.node gPool6p59_pool59Part0072
    gPool6p59_pool59Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0077 : BasePool := (.node gPool6p59_pool59Part0069
    gPool6p59_pool59Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0078 : BasePool := (.leaf ⟨((-5619, -2142,
    5670), (2142, 6531, 4590), (-5670, 4590, -3885)), 0, 1, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0079 : BasePool := (.leaf ⟨((5517, -1494, 5970),
    (5370, 5085, -3690), (-3006, 6342, 4365)), 0, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0080 : BasePool := (.node gPool6p59_pool59Part0078
    gPool6p59_pool59Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0081 : BasePool := (.leaf ⟨((6525, 1350, 4890),
    (5046, -2547, -6030), (522, 7746, -2835)), 0, 1, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0082 : BasePool := (.leaf ⟨((-1827, -4350, -6786),
    (6786, 2925, -3702), (4350, -6390, 2925)), 0, 2, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0083 : BasePool := (.node gPool6p59_pool59Part0081
    gPool6p59_pool59Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0084 : BasePool := (.node gPool6p59_pool59Part0080
    gPool6p59_pool59Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0085 : BasePool := (.leaf ⟨((3405,
    -1890, 7290), (-2862, -7725, -666), (6966, -2250, -3837)), 0, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0086 : BasePool := (.leaf ⟨((-5887,
    5684, 1160), (-4084, -2887, -6580), (-4120, -5260, 4865)), 1, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0087 : BasePool := (.node gPool6p59_pool59Part0085
    gPool6p59_pool59Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0088 : BasePool := (.leaf ⟨((-5879, 5800, 328), (-3928,
    -3625, -6304), (-4280, -4640, 5335)), 1, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0089 : BasePool := (.leaf ⟨((127, -8264, 20), (-7864,
    -127,
    -2540), (2540, 20, -7865)), 2, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0090 : BasePool := (.node gPool6p59_pool59Part0088
    gPool6p59_pool59Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0091 : BasePool := (.node gPool6p59_pool59Part0087
    gPool6p59_pool59Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0092 : BasePool := (.node gPool6p59_pool59Part0084
    gPool6p59_pool59Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0093 : BasePool := (.node gPool6p59_pool59Part0077
    gPool6p59_pool59Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0094 : BasePool := (.leaf ⟨((-5113, 3140, -5684), (5180,
    6335, -1160), (3916, -4280, -5887)), 2, 2,
    20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0095 : BasePool := (.leaf ⟨((6815, -1120, 4540), (2320,
    7777, -1564), (-4060, 2564, 6727)), 2, 5, 10,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0096 : BasePool := (.node gPool6p59_pool59Part0094
    gPool6p59_pool59Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0097 : BasePool := (.leaf ⟨((-1015, -5080, -6440), (5800,
    -5033, 3056), (-5800, -4144, 4183)), 2, 5,
    18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0098 : BasePool := (.leaf ⟨((1537, 3380, 7384), (7540,
    -3385, -20), (3016, 6740, -3713)), 3, 3, 1,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0099 : BasePool := (.node gPool6p59_pool59Part0097
    gPool6p59_pool59Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0100 : BasePool := (.node gPool6p59_pool59Part0096
    gPool6p59_pool59Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0101 : BasePool := (.leaf ⟨((-4151, 7040, -1232), (5632,
    2345, -5576), (-4400, -3640,
    -5975)), 3, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0102 : BasePool := (.leaf ⟨((-7511, 1400, -3152), (-2552,
    2825, 7336), (2320, 7640,
    -2135)), 3, 3, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0103 : BasePool := (.node gPool6p59_pool59Part0101
    gPool6p59_pool59Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0104 : BasePool := (.leaf ⟨((-65, -3640, 7420), (6776,
    4225,
    2132), (-4732, 6100,
    2951)), 3, 3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0105 : BasePool := (.leaf ⟨((5249, -6380, -232), (-2068,
    -1415, -7876), (6040, 5060,
    -2495)), 3, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0106 : BasePool := (.node gPool6p59_pool59Part0104
    gPool6p59_pool59Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0107 : BasePool := (.node gPool6p59_pool59Part0103
    gPool6p59_pool59Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0108 : BasePool := (.node gPool6p59_pool59Part0100
    gPool6p59_pool59Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0109 : BasePool := (.leaf ⟨((7871, 2500, 328), (2428,
    -7225,
    -3196), (-680, 3140, -7615)), 4, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0110 : BasePool := (.leaf ⟨((5575, -5860, 1700), (-4796,
    -2785, 6128),
    (-3772, -5120, -5279)), 4, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0111 : BasePool := (.node gPool6p59_pool59Part0109
    gPool6p59_pool59Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0112 : BasePool := (.leaf ⟨((1849, -2260, -7732), (7468,
    3455, 776),
    (3020, -7160, 2815)), 4, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0113 : BasePool := (.leaf ⟨((1271, 1960, -7928), (872,
    7945,
    2104), (8120,
    -1160, 1015)), 4, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0114 : BasePool := (.node gPool6p59_pool59Part0112
    gPool6p59_pool59Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0115 : BasePool := (.node gPool6p59_pool59Part0111
    gPool6p59_pool59Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0116 : BasePool := (.leaf ⟨((-4423, -500, 6964), (-6700,
    -2015,
    -4400), (1964, -8000, 673)), 4, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0117 : BasePool := (.leaf ⟨((6049, 5632, 20), (-2320,
    2465,
    7540),
    (5132, -5524, 3385)), 2, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0118 : BasePool := (.node gPool6p59_pool59Part0116
    gPool6p59_pool59Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0119 : BasePool := (.leaf ⟨((2425, 7900, -140), (7868,
    -2401, 800),
    (724, -368, -8225)), 1, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0120 : BasePool := (.leaf ⟨((8265, 0, 0), (0, -969,
    8208),
    (0, -8208, -969)),
    0, 5, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0121 : BasePool := (.node gPool6p59_pool59Part0119
    gPool6p59_pool59Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0122 : BasePool := (.node gPool6p59_pool59Part0118
    gPool6p59_pool59Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0123 : BasePool := (.node gPool6p59_pool59Part0115
    gPool6p59_pool59Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0124 : BasePool := (.node gPool6p59_pool59Part0108
    gPool6p59_pool59Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0125 : BasePool := (.node gPool6p59_pool59Part0093
    gPool6p59_pool59Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0126 : BasePool := (.node gPool6p59_pool59Part0062
    gPool6p59_pool59Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0127 : BasePool := (.leaf ⟨((-4553, 6496, 2320),
    (6496, 3103, 4060), (2320, 4060, -6815)), 1, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0128 : BasePool := (.leaf ⟨((-6531, -5058, 270), (3042,
    -4269, -6390), (4050, -4950, 5235)), 0, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0129 : BasePool := (.node gPool6p59_pool59Part0127
    gPool6p59_pool59Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0130 : BasePool := (.leaf ⟨((-5855, -4460, 3760),
    (-4276, 6905, 1532), (-3968, -860, -7199)), 1, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0131 : BasePool := (.leaf ⟨((-2495, 7876, -232),
    (-5060, -1415, 6380), (6040, 2068, 5249)), 2, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0132 : BasePool := (.node gPool6p59_pool59Part0130
    gPool6p59_pool59Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0133 : BasePool := (.node gPool6p59_pool59Part0129
    gPool6p59_pool59Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0134 : BasePool := (.leaf ⟨((5975,
    -2360, 5200), (5704, 2825, -5272), (-272, 7400, 3671)), 4, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0135 : BasePool := (.leaf ⟨((-7885, -2470,
    -190), (-190, 1235, -8170), (2470, -7790, -1235)), 1, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0136 : BasePool := (.node gPool6p59_pool59Part0134
    gPool6p59_pool59Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0137 : BasePool := (.leaf ⟨((6525, -522,
    -5046), (2610, 7395, 2610), (4350, -3654, 6003)), 0, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0138 : BasePool := (.leaf ⟨((7315, -1330, 3610),
    (2090, 7885, -1330), (-3230, 2090, 7315)), 3, 0, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0139 : BasePool := (.node gPool6p59_pool59Part0137
    gPool6p59_pool59Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0140 : BasePool := (.node gPool6p59_pool59Part0136
    gPool6p59_pool59Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0141 : BasePool := (.node gPool6p59_pool59Part0133
    gPool6p59_pool59Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0142 : BasePool := (.leaf ⟨((-6327, -4560, 2736), (-2736,
    -855, -7752), (4560, -6840, -855)), 0, 3, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0143 : BasePool := (.leaf ⟨((-6815, 580, 4640), (-580,
    8033,
    -1856), (-4640, -1856, -6583)), 2, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0144 : BasePool := (.node gPool6p59_pool59Part0142
    gPool6p59_pool59Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0145 : BasePool := (.leaf ⟨((6815, 580, 4640), (-4292,
    4031,
    5800), (-1856, -7192, 3625)), 3, 4, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0146 : BasePool := (.leaf ⟨((-2465, 7424, 2668), (-4640,
    -3625, 5800), (6380, 232, 5249)), 3, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0147 : BasePool := (.node gPool6p59_pool59Part0145
    gPool6p59_pool59Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0148 : BasePool := (.node gPool6p59_pool59Part0144
    gPool6p59_pool59Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0149 : BasePool := (.leaf ⟨((-5945, -4060, -4060), (-812,
    -5191, 6380), (-5684, 4988, 3335)), 4, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0150 : BasePool := (.leaf ⟨((1247, -5104, -6380), (5104,
    -4553, 4640), (-6380, -4640, 2465)), 2, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0151 : BasePool := (.node gPool6p59_pool59Part0149
    gPool6p59_pool59Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0152 : BasePool := (.leaf ⟨((-7105, 1508, -3944), (4060,
    319, -7192), (-1160, -8120, -1015)), 2, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0153 : BasePool := (.leaf ⟨((8033, -1856, -580), (1856,
    6583, 4640), (-580, -4640, 6815)), 3, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0154 : BasePool := (.node gPool6p59_pool59Part0152
    gPool6p59_pool59Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0155 : BasePool := (.node gPool6p59_pool59Part0151
    gPool6p59_pool59Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0156 : BasePool := (.node gPool6p59_pool59Part0148
    gPool6p59_pool59Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0157 : BasePool := (.node gPool6p59_pool59Part0141
    gPool6p59_pool59Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0158 : BasePool := (.leaf ⟨((-3625, 7192, -1856), (-5800,
    -4031, -4292), (-4640,
    -580, 6815)), 4, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0159 : BasePool := (.leaf ⟨((5887, -5684, -1160), (-116,
    1537, -8120), (5800, 5800,
    1015)), 1, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0160 : BasePool := (.node gPool6p59_pool59Part0158
    gPool6p59_pool59Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0161 : BasePool := (.leaf ⟨((-5887, 1160, 5684), (5800,
    1015, 5800), (116, 8120,
    -1537)), 1, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0162 : BasePool := (.leaf ⟨((-5249, 5800, 2668), (-232,
    -3625, 7424), (6380, 4640, 2465)),
    1, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0163 : BasePool := (.node gPool6p59_pool59Part0161
    gPool6p59_pool59Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0164 : BasePool := (.node gPool6p59_pool59Part0160
    gPool6p59_pool59Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0165 : BasePool := (.leaf ⟨((2835, -7530, -1890), (2670,
    2835, -7290), (7290, 1890,
    3405)), 0, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0166 : BasePool := (.leaf ⟨((6061, -5510, 1102), (-4598,
    -5795, -3686), (3230, 2090,
    -7315)), 1, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0167 : BasePool := (.node gPool6p59_pool59Part0165
    gPool6p59_pool59Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0168 : BasePool := (.leaf ⟨((-1805, 7486, -3002), (5890,
    3325, 4750), (5510,
    -1102, -6061)), 1, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0169 : BasePool := (.leaf ⟨((2835, -4890, -6030), (6510,
    4995, -990), (4230, -4410,
    5565)), 0, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0170 : BasePool := (.node gPool6p59_pool59Part0168
    gPool6p59_pool59Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0171 : BasePool := (.node gPool6p59_pool59Part0167
    gPool6p59_pool59Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0172 : BasePool := (.node gPool6p59_pool59Part0164
    gPool6p59_pool59Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0173 : BasePool := (.leaf ⟨((5565, -4410, -4230), (-990,
    4995,
    -6510), (6030, 4890, 2835)), 0, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0174 : BasePool := (.leaf ⟨((-5795, 5890, -190), (-3154,
    -3325,
    -6878), (-4978, -4750, 4579)), 2, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0175 : BasePool := (.node gPool6p59_pool59Part0173
    gPool6p59_pool59Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0176 : BasePool := (.leaf ⟨((-5795, -190, 5890), (4978,
    -4579, 4750), (3154, 6878, 3325)), 3, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0177 : BasePool := (.leaf ⟨((3265, -7400, -1700), (-5800,
    -3625,
    4640), (-4900, -640, -6625)), 1, 0, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0178 : BasePool := (.node gPool6p59_pool59Part0176
    gPool6p59_pool59Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0179 : BasePool := (.node gPool6p59_pool59Part0175
    gPool6p59_pool59Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0180 : BasePool := (.leaf ⟨((-4735, 2540, -6280),
    (-3220, -7585, -640), (-5960, 2080, 5335)), 1, 0, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0181 : BasePool := (.leaf ⟨((7895, 2440, 160), (2360,
    -7745, 1660), (640, -1540, -8095)), 4, 0, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0182 : BasePool := (.node gPool6p59_pool59Part0180
    gPool6p59_pool59Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0183 : BasePool := (.leaf ⟨((7745, 2440, 1540),
    (-2360, 7895, -640), (-1660, 160, 8095)), 4, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0184 : BasePool := (.leaf ⟨((7745, 1540, 2440), (-1660,
    8095, 160), (-2360, -640, 7895)), 4, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0185 : BasePool := (.node gPool6p59_pool59Part0183
    gPool6p59_pool59Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0186 : BasePool := (.node gPool6p59_pool59Part0182
    gPool6p59_pool59Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0187 : BasePool := (.node gPool6p59_pool59Part0179
    gPool6p59_pool59Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0188 : BasePool := (.node gPool6p59_pool59Part0172
    gPool6p59_pool59Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0189 : BasePool := (.node gPool6p59_pool59Part0157
    gPool6p59_pool59Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0190 : BasePool := (.leaf ⟨((-1415, 6380, 5060), (-5060,
    3335, -5620), (-6380, -4060, 3335)), 4, 0, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0191 : BasePool := (.leaf ⟨((-7735, -2800, 800), (2800,
    -7775, -140), (800, 140, 8225)), 1, 0, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0192 : BasePool := (.node gPool6p59_pool59Part0190
    gPool6p59_pool59Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0193 : BasePool := (.leaf ⟨((-3335, 7540, 580), (1820,
    185,
    8060), (7340, 3380, -1735)), 1, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0194 : BasePool := (.leaf ⟨((3335, -580, -7540), (-7340,
    1735, -3380), (1820, 8060, 185)), 1, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0195 : BasePool := (.node gPool6p59_pool59Part0193
    gPool6p59_pool59Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0196 : BasePool := (.node gPool6p59_pool59Part0192
    gPool6p59_pool59Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0197 : BasePool := (.leaf ⟨((-3385, 20, 7540), (1340,
    8135,
    580), (-7420, 1460, -3335)), 2, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0198 : BasePool := (.leaf ⟨((3335, -7540, 580), (-1820,
    -185, 8060), (-7340, -3380, -1735)), 2, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0199 : BasePool := (.node gPool6p59_pool59Part0197
    gPool6p59_pool59Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0200 : BasePool := (.leaf ⟨((6215, 4820, -2540), (5060,
    -6535, -20), (-2020, -1540, -7865)), 2, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0201 : BasePool := (.leaf ⟨((-7105, -1160, -4060),
    (-1960,
    7945, 1160), (3740, 1960, -7105)), 3, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0202 : BasePool := (.node gPool6p59_pool59Part0200
    gPool6p59_pool59Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0203 : BasePool := (.node gPool6p59_pool59Part0199
    gPool6p59_pool59Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0204 : BasePool := (.node gPool6p59_pool59Part0196
    gPool6p59_pool59Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0205 : BasePool := (.leaf ⟨((6215, -2540, 4820), (-2020,
    -7865, -1540), (5060, -20, -6535)), 3, 0,
    10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0206 : BasePool := (.leaf ⟨((-7415, -1960, 3080), (-3080,
    -385, -7660), (1960, -8020, -385)), 4, 0, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0207 : BasePool := (.node gPool6p59_pool59Part0205
    gPool6p59_pool59Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0208 : BasePool := (.leaf ⟨((-6985, 400, -4400), (4400,
    1375, -6860), (400, -8140, -1375)), 4, 0,
    19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0209 : BasePool := (.leaf ⟨((1347, 90, -8154), (3654,
    -7395,
    522), (-7290, -3690, -1245)), 0, 2, 16,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0210 : BasePool := (.node gPool6p59_pool59Part0208
    gPool6p59_pool59Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0211 : BasePool := (.node gPool6p59_pool59Part0207
    gPool6p59_pool59Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0212 : BasePool := (.leaf ⟨((-5085, 270, 6510), (5970,
    3501,
    4518), (-2610, 7482, -2349)),
    0, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0213 : BasePool := (.leaf ⟨((5545, 4840, -3760), (-6040,
    3455, -4460), (-1040, 5740, 5855)), 2, 0,
    14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0214 : BasePool := (.node gPool6p59_pool59Part0212
    gPool6p59_pool59Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0215 : BasePool := (.leaf ⟨((7415, 3640, -280), (-280,
    -65,
    -8260), (-3640, 7420, 65)), 3, 0, 5,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0216 : BasePool := (.leaf ⟨((-1865, 7280, -3440), (-3760,
    2335, 6980), (7120, 3140, 2785)), 3, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0217 : BasePool := (.node gPool6p59_pool59Part0215
    gPool6p59_pool59Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0218 : BasePool := (.node gPool6p59_pool59Part0214
    gPool6p59_pool59Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0219 : BasePool := (.node gPool6p59_pool59Part0211
    gPool6p59_pool59Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0220 : BasePool := (.node gPool6p59_pool59Part0204
    gPool6p59_pool59Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0221 : BasePool := (.leaf ⟨((6215, -5060, -2020), (4820,
    6535, -1540), (2540, -20,
    7865)), 3, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0222 : BasePool := (.leaf ⟨((5545, -3760, 4840), (-1040,
    5855, 5740), (-6040, -4460,
    3455)), 3, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0223 : BasePool := (.node gPool6p59_pool59Part0221
    gPool6p59_pool59Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0224 : BasePool := (.leaf ⟨((-3455, -4840, 5740), (-6040,
    5545, 1040), (-4460,
    -3760, -5855)), 3, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0225 : BasePool := (.leaf ⟨((-7465, -3080, -1760), (-440,
    -3265, 7580), (-3520,
    6940, 2785)), 4, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0226 : BasePool := (.node gPool6p59_pool59Part0224
    gPool6p59_pool59Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0227 : BasePool := (.node gPool6p59_pool59Part0223
    gPool6p59_pool59Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0228 : BasePool := (.leaf ⟨((-1347, 3654, 7290), (90,
    7395,
    -3690),
    (-8154, -522, -1245)), 0, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0229 : BasePool := (.leaf ⟨((-6093, -3870, 4026), (-3426,
    -2115, -7218),
    (4410, -6990, -45)), 0, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0230 : BasePool := (.node gPool6p59_pool59Part0228
    gPool6p59_pool59Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0231 : BasePool := (.leaf ⟨((-7875, -1110, -2250),
    (-2502,
    2925,
    7314), (-186, 7650, -3123)), 0, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0232 : BasePool := (.leaf ⟨((2349, -7830, -1218), (-7050,
    -1485,
    -4050), (3618, 2190, -7101)), 0, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0233 : BasePool := (.node gPool6p59_pool59Part0231
    gPool6p59_pool59Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0234 : BasePool := (.node gPool6p59_pool59Part0230
    gPool6p59_pool59Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0235 : BasePool := (.node gPool6p59_pool59Part0227
    gPool6p59_pool59Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0236 : BasePool := (.leaf ⟨((-5139, 5970,
    -2502), (-5310, -5715, -2730), (-3702, -90, 7389)), 0, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0237 : BasePool := (.leaf ⟨((6045, -4410,
    3510), (-5382, -6045, 1674), (1674, -3510, -7293)), 0, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0238 : BasePool := (.node gPool6p59_pool59Part0236
    gPool6p59_pool59Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0239 : BasePool := (.leaf ⟨((4131, 90,
    -7158), (7050, -1485, 4050), (-1242, -8130, -819)), 0, 3, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0240 : BasePool := (.leaf ⟨((8163, 990, -834),
    (1266, -4995, 6462), (270, -6510, -5085)), 0, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0241 : BasePool := (.node gPool6p59_pool59Part0239
    gPool6p59_pool59Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0242 : BasePool := (.node gPool6p59_pool59Part0238
    gPool6p59_pool59Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0243 : BasePool := (.leaf ⟨((7155,
    -2610, 3210), (3858, 6525, -3294), (-1494, 4350, 6867)), 0, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0244 : BasePool := (.leaf ⟨((-6051, 5418,
    -1530), (-2682, -4749, -6210), (-4950, -4050, 5235)), 0, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0245 : BasePool := (.node gPool6p59_pool59Part0243
    gPool6p59_pool59Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0246 : BasePool := (.leaf ⟨((-1683,
    594, 8070), (-6510, -4995, -990), (4806, -6558, 1485)), 0, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0247 : BasePool := (.leaf ⟨((7725, 1350,
    -2610), (-2646, 3, -7830), (-1278, 8154, 435)), 0, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0248 : BasePool := (.node gPool6p59_pool59Part0246
    gPool6p59_pool59Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0249 : BasePool := (.node gPool6p59_pool59Part0245
    gPool6p59_pool59Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0250 : BasePool := (.node gPool6p59_pool59Part0242
    gPool6p59_pool59Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0251 : BasePool := (.node gPool6p59_pool59Part0235
    gPool6p59_pool59Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0252 : BasePool := (.node gPool6p59_pool59Part0220
    gPool6p59_pool59Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0253 : BasePool := (.node gPool6p59_pool59Part0189
    gPool6p59_pool59Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0254 : BasePool := (.node gPool6p59_pool59Part0126
    gPool6p59_pool59Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0255 : BasePool := (.leaf ⟨((-6525, 5046, -522), (-1350,
    -2547, -7746), (-4890,
    -6030, 2835)), 0, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0256 : BasePool := (.leaf ⟨((-7875, -2466, 462), (-1650,
    6237, 5166), (-1890, 4830,
    -6435)), 0, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0257 : BasePool := (.node gPool6p59_pool59Part0255
    gPool6p59_pool59Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0258 : BasePool := (.leaf ⟨((-7875, 462, -2466), (1890,
    6435, -4830), (1650,
    -5166, -6237)), 0, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0259 : BasePool := (.leaf ⟨((1985, 1960, -7780), (-5480,
    6185, 160), (5860, 5120,
    2785)), 3, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0260 : BasePool := (.node gPool6p59_pool59Part0258
    gPool6p59_pool59Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0261 : BasePool := (.node gPool6p59_pool59Part0257
    gPool6p59_pool59Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0262 : BasePool := (.leaf ⟨((-2643, 7650, -1674), (-126,
    1725, 8082), (7830,
    2610, -435)), 0, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0263 : BasePool := (.leaf ⟨((6867, -4230, 1806), (294,
    -2835, -7758), (4590, 6510,
    -2205)), 0, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0264 : BasePool := (.node gPool6p59_pool59Part0262
    gPool6p59_pool59Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0265 : BasePool := (.leaf ⟨((-531, -4890, -6642), (-7290,
    -2835, 2670), (-3858,
    6030, -4131)), 0, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0266 : BasePool := (.leaf ⟨((-2835, -294, 7758), (4230,
    6867, 1806), (-6510, 4590,
    -2205)), 0, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0267 : BasePool := (.node gPool6p59_pool59Part0265
    gPool6p59_pool59Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0268 : BasePool := (.node gPool6p59_pool59Part0264
    gPool6p59_pool59Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0269 : BasePool := (.node gPool6p59_pool59Part0261
    gPool6p59_pool59Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0270 : BasePool := (.leaf ⟨((1485, -6450, -4950), (-990,
    4851,
    -6618), (8070, 1782, 99)), 0, 6, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0271 : BasePool := (.leaf ⟨((6723, 4614, -1350), (4410,
    -4995, 4890),
    (1914, -4698, -6525)), 0, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0272 : BasePool := (.node gPool6p59_pool59Part0270
    gPool6p59_pool59Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0273 : BasePool := (.leaf ⟨((6909, 4230, 1638), (4410,
    -5565,
    -4230), (-1062, 4410, -6909)), 0, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0274 : BasePool := (.leaf ⟨((7533, 1590, 3006), (-2106,
    -3555,
    7158), (2670, -7290, -2835)), 0, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0275 : BasePool := (.node gPool6p59_pool59Part0273
    gPool6p59_pool59Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0276 : BasePool := (.node gPool6p59_pool59Part0272
    gPool6p59_pool59Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0277 : BasePool := (.leaf ⟨((-6003, -2610, -5046),
    (354, 7155, -4122), (5670, -3210, -5085)), 0, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0278 : BasePool := (.leaf ⟨((3457, 1576, -7340),
    (-4376, -6143, -3380), (-6100, 5300, -1735)), 1, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0279 : BasePool := (.node gPool6p59_pool59Part0277
    gPool6p59_pool59Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0280 : BasePool := (.leaf ⟨((5825, 200,
    -5860), (4168, -5951, 3940), (-4124, -5732, -4295)), 1, 1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0281 : BasePool := (.leaf ⟨((1111, -3752,
    -7280), (-1960, -7255, 3440), (-7952, 1264, -1865)), 1, 1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0282 : BasePool := (.node gPool6p59_pool59Part0280
    gPool6p59_pool59Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0283 : BasePool := (.node gPool6p59_pool59Part0279
    gPool6p59_pool59Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0284 : BasePool := (.node gPool6p59_pool59Part0276
    gPool6p59_pool59Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0285 : BasePool := (.node gPool6p59_pool59Part0269
    gPool6p59_pool59Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0286 : BasePool := (.leaf ⟨((-2057, 7624, 2440), (-4024,
    1193, -7120), (-6920, -2960, 3415)), 1, 1, 8,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0287 : BasePool := (.leaf ⟨((727, -4064, -7160), (736,
    -7127, 4120), (-8200, -1000, -265)), 1, 1, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0288 : BasePool := (.node gPool6p59_pool59Part0286
    gPool6p59_pool59Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0289 : BasePool := (.leaf ⟨((-1375, 4400, 6860), (6752,
    4511, -1540), (-4564, 5348, -4345)), 1, 1, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0290 : BasePool := (.leaf ⟨((5161, 448, -6440), (4480,
    -6185, 3160), (-4648, -5464, -4105)), 1, 1, 17,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0291 : BasePool := (.node gPool6p59_pool59Part0289
    gPool6p59_pool59Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0292 : BasePool := (.node gPool6p59_pool59Part0288
    gPool6p59_pool59Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0293 : BasePool := (.leaf ⟨((-1025, 1000, 8140), (4808,
    6719, -220), (-6644, 4708, -1415)),
    1, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0294 : BasePool := (.leaf ⟨((7073, 3200, -2836), (3760,
    -7265, 1180), (-2036, -2300, -7673)), 1,
    2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0295 : BasePool := (.node gPool6p59_pool59Part0293
    gPool6p59_pool59Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0296 : BasePool := (.leaf ⟨((3457, -7340, 1576), (6100,
    1735, -5300), (4376, 3380, 6143)), 1,
    2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0297 : BasePool := (.leaf ⟨((-2057, 2440, 7624), (6920,
    -3415, 2960), (4024, 7120, -1193)), 1, 2, 6,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0298 : BasePool := (.node gPool6p59_pool59Part0296
    gPool6p59_pool59Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0299 : BasePool := (.node gPool6p59_pool59Part0295
    gPool6p59_pool59Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0300 : BasePool := (.node gPool6p59_pool59Part0292
    gPool6p59_pool59Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0301 : BasePool := (.leaf ⟨((-7865, -2540, -20), (-2444,
    7585, -2192), (692, -2080,
    -7969)), 1, 2, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0302 : BasePool := (.leaf ⟨((-5161, 6440, -448), (4648,
    4105, 5464), (4480, 3160, -6185)),
    1, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0303 : BasePool := (.node gPool6p59_pool59Part0301
    gPool6p59_pool59Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0304 : BasePool := (.leaf ⟨((1025, -8140, -1000), (6644,
    1415, -4708), (4808, -220,
    6719)), 1, 2, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0305 : BasePool := (.leaf ⟨((1337, -7060, -4084), (8020,
    385, 1960), (-1484, -4280,
    6913)), 1, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0306 : BasePool := (.node gPool6p59_pool59Part0304
    gPool6p59_pool59Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0307 : BasePool := (.node gPool6p59_pool59Part0303
    gPool6p59_pool59Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0308 : BasePool := (.leaf ⟨((7945, 1960, -1160), (2264,
    -7255, 3248),
    (-248, -3440, -7511)), 1, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0309 : BasePool := (.leaf ⟨((3079, -7580, -1172), (6628,
    3265, -3704), (3860,
    440, 7295)), 1, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0310 : BasePool := (.node gPool6p59_pool59Part0308
    gPool6p59_pool59Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0311 : BasePool := (.leaf ⟨((-3167, 5440, 5356), (-3760,
    3935, -6220), (-6644,
    -4820, 967)), 1, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0312 : BasePool := (.leaf ⟨((-1537, 8120, 116), (280,
    -65,
    8260), (8116, 1540,
    -263)), 1, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0313 : BasePool := (.node gPool6p59_pool59Part0311
    gPool6p59_pool59Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0314 : BasePool := (.node gPool6p59_pool59Part0310
    gPool6p59_pool59Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0315 : BasePool := (.node gPool6p59_pool59Part0307
    gPool6p59_pool59Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0316 : BasePool := (.node gPool6p59_pool59Part0300
    gPool6p59_pool59Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0317 : BasePool := (.node gPool6p59_pool59Part0285
    gPool6p59_pool59Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0318 : BasePool := (.leaf ⟨((4105, 3160, -6440),
    (-5464, 6185, -448), (4648, 4480, 5161)), 1, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0319 : BasePool := (.leaf ⟨((-3335, 7540, 580), (-3284,
    -2015, 7312), (6812, 2720, 3809)), 1, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0320 : BasePool := (.node gPool6p59_pool59Part0318
    gPool6p59_pool59Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0321 : BasePool := (.leaf ⟨((-7423, 3380, -1336),
    (-1100, -4985, -6500), (-3464, -5660, 4927)), 1, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0322 : BasePool := (.leaf ⟨((1375, -6860, -4400),
    (5204, -2695, 5828), (-6272, -3740, 3871)), 1, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0323 : BasePool := (.node gPool6p59_pool59Part0321
    gPool6p59_pool59Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0324 : BasePool := (.node gPool6p59_pool59Part0320
    gPool6p59_pool59Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0325 : BasePool := (.leaf ⟨((8191,
    -440, 1012), (88, -7295, -3884), (1100, 3860, -7225)), 1, 3, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0326 : BasePool := (.leaf ⟨((1537, -116,
    -8120), (8116, -263, 1540), (-280, -8260, 65)), 1, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0327 : BasePool := (.node gPool6p59_pool59Part0325
    gPool6p59_pool59Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0328 : BasePool := (.leaf ⟨((6665, 680,
    -4840), (2008, 7081, 3760), (4456, -4208, 5545)), 1, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0329 : BasePool := (.leaf ⟨((4105, -6440, 3160),
    (4648, 5161, 4480), (-5464, -448, 6185)), 1, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0330 : BasePool := (.node gPool6p59_pool59Part0328
    gPool6p59_pool59Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0331 : BasePool := (.node gPool6p59_pool59Part0327
    gPool6p59_pool59Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0332 : BasePool := (.node gPool6p59_pool59Part0324
    gPool6p59_pool59Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0333 : BasePool := (.leaf ⟨((-3079, 1172, 7580), (3860,
    7295, 440), (-6628, 3704, -3265)), 1, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0334 : BasePool := (.leaf ⟨((3167,
    -5356, -5440), (-6644, 967, -4820), (3760, 6220, -3935)), 1, 4, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0335 : BasePool := (.node gPool6p59_pool59Part0333
    gPool6p59_pool59Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0336 : BasePool := (.leaf ⟨((-3335, 580, 7540), (-6812,
    -3809, -2720), (3284, -7312, 2015)), 1, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0337 : BasePool := (.leaf ⟨((-7423, -1336, 3380), (-3464,
    4927, -5660), (-1100, -6500, -4985)), 1, 4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0338 : BasePool := (.node gPool6p59_pool59Part0336
    gPool6p59_pool59Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0339 : BasePool := (.node gPool6p59_pool59Part0335
    gPool6p59_pool59Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0340 : BasePool := (.leaf ⟨((-1375, 4400, 6860), (6272,
    -3871, 3740), (5204, 5828, -2695)), 1, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0341 : BasePool := (.leaf ⟨((-8191, -1012, 440), (-1100,
    7225, -3860), (88, -3884, -7295)), 1, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0342 : BasePool := (.node gPool6p59_pool59Part0340
    gPool6p59_pool59Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0343 : BasePool := (.leaf ⟨((2425, -6236, 4852), (5860,
    -1985, -5480), (5300, 5048, 3839)), 1, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0344 : BasePool := (.leaf ⟨((4255, -6896, -1628), (-4960,
    -4255, 5060), (-5060, -1628, -6329)), 1, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0345 : BasePool := (.node gPool6p59_pool59Part0343
    gPool6p59_pool59Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0346 : BasePool := (.node gPool6p59_pool59Part0342
    gPool6p59_pool59Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0347 : BasePool := (.node gPool6p59_pool59Part0339
    gPool6p59_pool59Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0348 : BasePool := (.node gPool6p59_pool59Part0332
    gPool6p59_pool59Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0349 : BasePool := (.leaf ⟨((-6335, 4840, -2180), (5080,
    4543, -4676), (-1540, -4924,
    -6457)), 1, 5, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0350 : BasePool := (.leaf ⟨((-185, 8212, 916), (-4780,
    641,
    -6712), (-6740, -680, 4735)),
    1, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0351 : BasePool := (.node gPool6p59_pool59Part0349
    gPool6p59_pool59Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0352 : BasePool := (.leaf ⟨((8225, 212, -784), (-500,
    7609,
    -3188), (640, 3220, 7585)), 1,
    5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0353 : BasePool := (.leaf ⟨((2465, -7888, 116), (6880,
    2209,
    4012), (-3860, -1100, 7225)), 1, 5, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0354 : BasePool := (.node gPool6p59_pool59Part0352
    gPool6p59_pool59Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0355 : BasePool := (.node gPool6p59_pool59Part0351
    gPool6p59_pool59Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0356 : BasePool := (.leaf ⟨((3905, -6532, 3224), (-5060,
    199, 6532), (-5240, -5060, -3905)),
    1, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0357 : BasePool := (.leaf ⟨((-8225, -368, 724), (-800,
    2401,
    -7868), (140, -7900, -2425)), 1, 6,
    5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0358 : BasePool := (.node gPool6p59_pool59Part0356
    gPool6p59_pool59Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0359 : BasePool := (.leaf ⟨((-6535, 5060, 20), (-1660,
    -2113, -7816), (-4780, -6184, 2687)), 1,
    6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0360 : BasePool := (.leaf ⟨((3905, 3224, -6532), (-5240,
    -3905, -5060), (-5060, 6532, 199)), 1, 6, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0361 : BasePool := (.node gPool6p59_pool59Part0359
    gPool6p59_pool59Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0362 : BasePool := (.node gPool6p59_pool59Part0358
    gPool6p59_pool59Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0363 : BasePool := (.node gPool6p59_pool59Part0355
    gPool6p59_pool59Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0364 : BasePool := (.leaf ⟨((-5825, -4808, -3356),
    (-5800,
    4031, 4292), (-860, 5380,
    -6215)), 1, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0365 : BasePool := (.leaf ⟨((4865, -5080, 4340), (2440,
    -3647, -7004), (6220, 5404,
    -647)), 1, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0366 : BasePool := (.node gPool6p59_pool59Part0364
    gPool6p59_pool59Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0367 : BasePool := (.leaf ⟨((-4985, 4540, 4780), (-2500,
    -6847, 3896), (6100, 904,
    5503)), 1, 6, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0368 : BasePool := (.leaf ⟨((-4255, 5060, 4960), (1628,
    6329, -5060), (-6896, -1628,
    -4255)), 2, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0369 : BasePool := (.node gPool6p59_pool59Part0367
    gPool6p59_pool59Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0370 : BasePool := (.node gPool6p59_pool59Part0366
    gPool6p59_pool59Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0371 : BasePool := (.leaf ⟨((-5695, -5860, 1240), (-1828,
    71, -8060),
    (5704, -5828, -1345)), 2, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0372 : BasePool := (.leaf ⟨((7175, 4100, -140), (3812,
    -6559, 3280), (1516,
    -2912, -7585)), 2, 1, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0373 : BasePool := (.node gPool6p59_pool59Part0371
    gPool6p59_pool59Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0374 : BasePool := (.leaf ⟨((-7199, -3332, -2320),
    (-4060,
    5945, 4060),
    (32, 4676, -6815)), 2, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0375 : BasePool := (.leaf ⟨((6433, 844, 5120), (-2156,
    -6983, 3860), (4720,
    -4340, -5215)), 2, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0376 : BasePool := (.node gPool6p59_pool59Part0374
    gPool6p59_pool59Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0377 : BasePool := (.node gPool6p59_pool59Part0373
    gPool6p59_pool59Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0378 : BasePool := (.node gPool6p59_pool59Part0370
    gPool6p59_pool59Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0379 : BasePool := (.node gPool6p59_pool59Part0363
    gPool6p59_pool59Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0380 : BasePool := (.node gPool6p59_pool59Part0348
    gPool6p59_pool59Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0381 : BasePool := (.node gPool6p59_pool59Part0317
    gPool6p59_pool59Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0382 : BasePool := (.leaf ⟨((5921,
    -4672, -3380), (-3760, 545, -7340), (4372, 6796, -1735)), 2, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0383 : BasePool := (.leaf ⟨((6185, 5480,
    160), (-5272, 5879, 2440), (1504, -1928, 7895)), 2, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0384 : BasePool := (.node gPool6p59_pool59Part0382
    gPool6p59_pool59Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0385 : BasePool := (.leaf ⟨((-3647, 5404,
    -5080), (7004, 647, -4340), (-2440, -6220, -4865)), 2, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0386 : BasePool := (.leaf ⟨((4703, -6796,
    -80), (5996, 4103, 3940), (-3200, -2300, 7265)), 2, 1, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0387 : BasePool := (.node gPool6p59_pool59Part0385
    gPool6p59_pool59Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0388 : BasePool := (.node gPool6p59_pool59Part0384
    gPool6p59_pool59Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0389 : BasePool := (.leaf ⟨((5825, -5860, -200), (-5156,
    -4985, -4108), (2792, 3020, -7169)), 2, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0390 : BasePool := (.leaf ⟨((-8095, -640, 1540), (1424,
    -6625, 4732), (868, 4900, 6599)), 2, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0391 : BasePool := (.node gPool6p59_pool59Part0389
    gPool6p59_pool59Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0392 : BasePool := (.leaf ⟨((7673, 2300, -2036), (-1180,
    7265, 3760), (2836, -3200, 7073)), 2, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0393 : BasePool := (.leaf ⟨((-5473, 2720, -5564), (-5200,
    2015, 6100), (3364, 7540, 377)), 2, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0394 : BasePool := (.node gPool6p59_pool59Part0392
    gPool6p59_pool59Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0395 : BasePool := (.node gPool6p59_pool59Part0391
    gPool6p59_pool59Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0396 : BasePool := (.node gPool6p59_pool59Part0388
    gPool6p59_pool59Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0397 : BasePool := (.leaf ⟨((-7615, -3160, 580), (2824,
    -7295, -2668), (1532, -2260, 7801)), 2, 2,
    14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0398 : BasePool := (.leaf ⟨((-3455, 6040, 4460), (-7496,
    -2495, -2428), (-428, -5060, 6521)), 2, 2, 16,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0399 : BasePool := (.node gPool6p59_pool59Part0397
    gPool6p59_pool59Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0400 : BasePool := (.leaf ⟨((71, -5860, -5828), (1828,
    5695,
    -5704), (8060, -1240, 1345)), 2, 3, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0401 : BasePool := (.leaf ⟨((-7511, -1160, 3248), (248,
    -7945, -2264), (3440, -1960, 7255)), 2, 3, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0402 : BasePool := (.node gPool6p59_pool59Part0400
    gPool6p59_pool59Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0403 : BasePool := (.node gPool6p59_pool59Part0399
    gPool6p59_pool59Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0404 : BasePool := (.leaf ⟨((-6185, 5272, -1504), (-5480,
    -5879, 1928), (160, 2440, 7895)),
    2, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0405 : BasePool := (.leaf ⟨((6535, -5060, 20), (-1660,
    -2113, 7816), (-4780, -6184, -2687)), 2, 5,
    6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0406 : BasePool := (.node gPool6p59_pool59Part0404
    gPool6p59_pool59Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0407 : BasePool := (.leaf ⟨((1985, -3100, -7400), (-5860,
    -5767, 844), (-5480, 5044, -3583)), 2,
    5, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0408 : BasePool := (.leaf ⟨((-2975, 6256, 4508), (-7360,
    -3745, 340), (2300, -3892, 6919)), 2, 5, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0409 : BasePool := (.node gPool6p59_pool59Part0407
    gPool6p59_pool59Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0410 : BasePool := (.node gPool6p59_pool59Part0406
    gPool6p59_pool59Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0411 : BasePool := (.node gPool6p59_pool59Part0403
    gPool6p59_pool59Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0412 : BasePool := (.node gPool6p59_pool59Part0396
    gPool6p59_pool59Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0413 : BasePool := (.leaf ⟨((-185, 916, -8212), (-6740,
    4735, 680), (4780,
    6712, 641)), 2, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0414 : BasePool := (.leaf ⟨((-7895, -1856, 1592), (640,
    3625, 7400), (-2360, 7192,
    -3319)), 2, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0415 : BasePool := (.node gPool6p59_pool59Part0413
    gPool6p59_pool59Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0416 : BasePool := (.leaf ⟨((-6215, 2332, -4924), (-2020,
    5951, 5368), (5060,
    5240, -3905)), 2, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0417 : BasePool := (.leaf ⟨((-7175, -2348, -3364),
    (-3500,
    7039, 2552), (2140,
    3640, -7105)), 2, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0418 : BasePool := (.node gPool6p59_pool59Part0416
    gPool6p59_pool59Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0419 : BasePool := (.node gPool6p59_pool59Part0415
    gPool6p59_pool59Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0420 : BasePool := (.leaf ⟨((-4255, 7004, 1072), (-4540,
    -3655,
    5860), (5440, 2428, 5729)), 2, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0421 : BasePool := (.leaf ⟨((-4865, 6580, 1160), (-5260,
    -2887,
    -5684), (-4120, -4084, 5887)), 2, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0422 : BasePool := (.node gPool6p59_pool59Part0420
    gPool6p59_pool59Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0423 : BasePool := (.leaf ⟨((-8135, 892, -1156), (580,
    -4031,
    -7192), (-1340, -7160, 3905)), 2, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0424 : BasePool := (.leaf ⟨((6665, -4840, -680), (680,
    2057,
    -7976),
    (4840, 6376, 2057)), 2, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0425 : BasePool := (.node gPool6p59_pool59Part0423
    gPool6p59_pool59Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0426 : BasePool := (.node gPool6p59_pool59Part0422
    gPool6p59_pool59Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0427 : BasePool := (.node gPool6p59_pool59Part0419
    gPool6p59_pool59Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0428 : BasePool := (.leaf ⟨((6905, -3676, 2668),
    (-860, -5825, -5800), (4460, 4568, -5249)), 2, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0429 : BasePool := (.leaf ⟨((-2345, 3448, 7136), (-1160,
    -7511, 3248), (7840, -80, 2615)), 2, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0430 : BasePool := (.node gPool6p59_pool59Part0428
    gPool6p59_pool59Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0431 : BasePool := (.leaf ⟨((7615, -680, 3140), (-3160,
    -127, 7636), (-580, -8236, -377)), 2, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0432 : BasePool := (.leaf ⟨((7615, 3196, -328), (-3140,
    7225,
    -2500), (-680, 2428, 7871)), 2, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0433 : BasePool := (.node gPool6p59_pool59Part0431
    gPool6p59_pool59Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0434 : BasePool := (.node gPool6p59_pool59Part0430
    gPool6p59_pool59Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0435 : BasePool := (.leaf ⟨((6665, 2360, -4280),
    (-4280, 6313, -3184), (2360, 4784, 6313)), 2, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0436 : BasePool := (.leaf ⟨((-1505, 7072, 4004), (1040,
    -3871, 7228), (8060, 1820, -185)), 2, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0437 : BasePool := (.node gPool6p59_pool59Part0435
    gPool6p59_pool59Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0438 : BasePool := (.leaf ⟨((-4865, -3020, 5960), (-140,
    7417, 3644), (-6680, 2044, -4417)), 2, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0439 : BasePool := (.leaf ⟨((-1535, -140, 8120), (-140,
    8263,
    116), (-8120, -116, -1537)), 2, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0440 : BasePool := (.node gPool6p59_pool59Part0438
    gPool6p59_pool59Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0441 : BasePool := (.node gPool6p59_pool59Part0437
    gPool6p59_pool59Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0442 : BasePool := (.node gPool6p59_pool59Part0434
    gPool6p59_pool59Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0443 : BasePool := (.node gPool6p59_pool59Part0427
    gPool6p59_pool59Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0444 : BasePool := (.node gPool6p59_pool59Part0412
    gPool6p59_pool59Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0445 : BasePool := (.leaf ⟨((-3265, 7400, -1700), (7400,
    2687, -2516), (-1700, -2516, -7687)), 2, 6, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0446 : BasePool := (.leaf ⟨((6665, 3464, 3448), (-2360,
    -2825, 7400), (4280, -6952, -1289)), 2, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0447 : BasePool := (.node gPool6p59_pool59Part0445
    gPool6p59_pool59Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0448 : BasePool := (.leaf ⟨((-6535, -1660, 4780), (-5060,
    2113, -6184), (20, -7816, -2687)), 2, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0449 : BasePool := (.leaf ⟨((-1375, 2576, 7732), (-7360,
    2975, -2300), (-3500, -7268, 1799)), 2, 6, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0450 : BasePool := (.node gPool6p59_pool59Part0448
    gPool6p59_pool59Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0451 : BasePool := (.node gPool6p59_pool59Part0447
    gPool6p59_pool59Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0452 : BasePool := (.leaf ⟨((4735, -4820, 4760), (3500,
    6713, 3316), (-5800, 116, 5887)), 2, 6, 19,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0453 : BasePool := (.leaf ⟨((7673, -2036, 2300), (2836,
    7073, -3200), (-1180, 3760, 7265)), 3, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0454 : BasePool := (.node gPool6p59_pool59Part0452
    gPool6p59_pool59Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0455 : BasePool := (.leaf ⟨((-8225, 800, -140), (592,
    6881,
    4540), (556, 4508, -6905)), 3, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0456 : BasePool := (.leaf ⟨((-5825, 200, 5860), (2792,
    -7169, 3020), (5156, 4108, 4985)), 3, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0457 : BasePool := (.node gPool6p59_pool59Part0455
    gPool6p59_pool59Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0458 : BasePool := (.node gPool6p59_pool59Part0454
    gPool6p59_pool59Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0459 : BasePool := (.node gPool6p59_pool59Part0451
    gPool6p59_pool59Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0460 : BasePool := (.leaf ⟨((-8119, 1408, -640), (640,
    -55,
    -8240), (-1408, -8144, -55)), 3, 1, 6,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0461 : BasePool := (.leaf ⟨((-7777, 1564, -2320), (-2564,
    -6727, 4060), (-1120, 4540, 6815)), 3, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0462 : BasePool := (.node gPool6p59_pool59Part0460
    gPool6p59_pool59Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0463 : BasePool := (.leaf ⟨((-7423, -3464, 1100), (1336,
    -4927, -6500), (3380, -5660, 4985)), 3, 1, 8,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0464 : BasePool := (.leaf ⟨((2233, -4756, -6380), (-2156,
    6017, -5240), (7660, 3080, 385)), 3, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0465 : BasePool := (.node gPool6p59_pool59Part0463
    gPool6p59_pool59Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0466 : BasePool := (.node gPool6p59_pool59Part0462
    gPool6p59_pool59Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0467 : BasePool := (.leaf ⟨((-7255, 3760, -1240), (3632,
    7351, 1040), (1576, 368, -8105)), 3, 1,
    16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0468 : BasePool := (.leaf ⟨((-97, -4196, -7120), (7804,
    2297, -1460), (2720, -6740, 3935)), 3, 1, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0469 : BasePool := (.node gPool6p59_pool59Part0467
    gPool6p59_pool59Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0470 : BasePool := (.leaf ⟨((5855, -4460, -3760), (2612,
    -2759, 7340), (-5216, -6388, -545)), 3, 1,
    18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0471 : BasePool := (.leaf ⟨((3455, -4460, -6040), (428,
    -6521, 5060), (-7496, -2428, -2495)), 3, 1, 19,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0472 : BasePool := (.node gPool6p59_pool59Part0470
    gPool6p59_pool59Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0473 : BasePool := (.node gPool6p59_pool59Part0469
    gPool6p59_pool59Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0474 : BasePool := (.node gPool6p59_pool59Part0466
    gPool6p59_pool59Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0475 : BasePool := (.node gPool6p59_pool59Part0459
    gPool6p59_pool59Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0476 : BasePool := (.leaf ⟨((-5695, 1240, -5860), (-5704,
    1345, 5828),
    (1828, 8060, -71)), 3, 2, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0477 : BasePool := (.leaf ⟨((-6599, -4900, 868), (-4732,
    6625, 1424), (-1540,
    640, -8095)), 3, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0478 : BasePool := (.node gPool6p59_pool59Part0476
    gPool6p59_pool59Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0479 : BasePool := (.leaf ⟨((-3935, -3760, 6220), (-3104,
    7265, 2428),
    (-6572, -1180, -4871)), 3, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0480 : BasePool := (.leaf ⟨((-8063, -1000, 1516), (-680,
    -4735, -6740),
    (1684, -6700, 4537)), 3, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0481 : BasePool := (.node gPool6p59_pool59Part0479
    gPool6p59_pool59Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0482 : BasePool := (.node gPool6p59_pool59Part0478
    gPool6p59_pool59Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0483 : BasePool := (.leaf ⟨((7895, 160, -2440), (1504,
    6185,
    5272), (1928, -5480, 5879)), 3, 2, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0484 : BasePool := (.leaf ⟨((1193, -8120, -976), (200,
    1015,
    -8200),
    (8176, 1160, 343)), 3, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0485 : BasePool := (.node gPool6p59_pool59Part0483
    gPool6p59_pool59Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0486 : BasePool := (.leaf ⟨((5921, -3380, -4672), (-4372,
    1735, -6796),
    (3760, 7340, -545)), 3, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0487 : BasePool := (.leaf ⟨((6185, 160, 5480), (-1504,
    -7895, 1928), (5272,
    -2440, -5879)), 3, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0488 : BasePool := (.node gPool6p59_pool59Part0486
    gPool6p59_pool59Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0489 : BasePool := (.node gPool6p59_pool59Part0485
    gPool6p59_pool59Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0490 : BasePool := (.node gPool6p59_pool59Part0482
    gPool6p59_pool59Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0491 : BasePool := (.leaf ⟨((3847, -6580, 3196), (-6580,
    -1535, 4760), (-3196, -4760, -5953)), 3, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0492 : BasePool := (.leaf ⟨((-8095, 1660, -160), (-1436,
    -6535, 4852), (848, 4780, 6689)), 3, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0493 : BasePool := (.node gPool6p59_pool59Part0491
    gPool6p59_pool59Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0494 : BasePool := (.leaf ⟨((5831, -3740, 4508), (1508,
    7105, 3944), (-5660, -1960, 5695)), 3, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0495 : BasePool := (.leaf ⟨((-7169, 200, 4108), (2792,
    -5825,
    5156), (3020, 5860, 4985)), 3, 2, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0496 : BasePool := (.node gPool6p59_pool59Part0494
    gPool6p59_pool59Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0497 : BasePool := (.node gPool6p59_pool59Part0493
    gPool6p59_pool59Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0498 : BasePool := (.leaf ⟨((-4703, 80, 6796), (3200,
    -7265, 2300), (5996, 3940, 4103)), 3, 2, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0499 : BasePool := (.leaf ⟨((-71, 5828, 5860), (-8060,
    -1345,
    1240), (1828, -5704, 5695)), 3, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0500 : BasePool := (.node gPool6p59_pool59Part0498
    gPool6p59_pool59Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0501 : BasePool := (.leaf ⟨((-7511, 3248, -1160), (3440,
    7255,
    -1960), (248, -2264, -7945)), 3, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0502 : BasePool := (.leaf ⟨((-2345, 1160, 7840), (3448,
    7511, -80),
    (-7136, 3248, -2615)), 3, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0503 : BasePool := (.node gPool6p59_pool59Part0501
    gPool6p59_pool59Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0504 : BasePool := (.node gPool6p59_pool59Part0500
    gPool6p59_pool59Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0505 : BasePool := (.node gPool6p59_pool59Part0497
    gPool6p59_pool59Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0506 : BasePool := (.node gPool6p59_pool59Part0490
    gPool6p59_pool59Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0507 : BasePool := (.node gPool6p59_pool59Part0475
    gPool6p59_pool59Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0508 : BasePool := (.node gPool6p59_pool59Part0444
    gPool6p59_pool59Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0509 : BasePool := (.node gPool6p59_pool59Part0381
    gPool6p59_pool59Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p59_pool59Part0510 : BasePool := (.node gPool6p59_pool59Part0254
    gPool6p59_pool59Part0509)

/-- Generated certificate root. -/
noncomputable def pool59 : BasePool := gPool6p59_pool59Part0510

theorem pool59_ok : poolValid 19 29 dirs19 dirs29 pool59 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
