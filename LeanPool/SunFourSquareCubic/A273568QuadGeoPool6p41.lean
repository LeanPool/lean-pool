/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p41 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool41` for the quad geo pool6p41 case. -/
noncomputable abbrev gPool6p41_pool41_part_0000 : BasePool := (.leaf ⟨((-503, 904, -8200), (-5704,
    5897, 1000), (5960, 5720, 265)), 2, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0001 : BasePool := (.leaf ⟨((-7417, -2044, -3020),
    (-3644,
    4417,
    5960), (140, 6680, -4865)), 2, 4, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0002 : BasePool := (.node gPool6p41_pool41_part_0000
    gPool6p41_pool41_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0003 : BasePool := (.leaf ⟨((-2615, 1120, 7760), (2272,
    -7721,
    1880), (7504, 2728, 2135)), 2, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0004 : BasePool := (.leaf ⟨((6689, 848, 4780), (-160,
    -8095,
    1660),
    (4852, -1436, -6535)), 2, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0005 : BasePool := (.node gPool6p41_pool41_part_0003
    gPool6p41_pool41_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0006 : BasePool := (.node gPool6p41_pool41_part_0002
    gPool6p41_pool41_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0007 : BasePool := (.leaf ⟨((-5191, 4988, 4060), (4060,
    -1505, 7040), (4988, 6416, -1505)), 2, 4, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0008 : BasePool := (.leaf ⟨((-2695, 1124, 7732), (1540,
    8095,
    -640), (-7660, 1232, -2849)), 2, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0009 : BasePool := (.node gPool6p41_pool41_part_0007
    gPool6p41_pool41_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0010 : BasePool := (.leaf ⟨((2815, -1880, -7540), (-5720,
    4927, -3364), (5260, 6364, 377)), 2, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0011 : BasePool := (.leaf ⟨((-3905, 1156, -7192), (1340,
    8135,
    580), (7160, -892, -4031)), 2, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0012 : BasePool := (.node gPool6p41_pool41_part_0010
    gPool6p41_pool41_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0013 : BasePool := (.node gPool6p41_pool41_part_0009
    gPool6p41_pool41_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0014 : BasePool := (.node gPool6p41_pool41_part_0006
    gPool6p41_pool41_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0015 : BasePool := (.leaf ⟨((2815, -5720,
    -5260), (-1880, 4927, -6364), (7540, 3364, 377)), 2, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0016 : BasePool := (.leaf ⟨((385, 7060, 4280),
    (8020, -1337, 1484), (1960, 4084, -6913)), 2, 5, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0017 : BasePool := (.node gPool6p41_pool41_part_0015
    gPool6p41_pool41_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0018 : BasePool := (.leaf ⟨((-5215, -16, 6412),
    (-640, 8225, -500), (-6380, -812, -5191)), 2, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0019 : BasePool := (.leaf ⟨((-2345, -7136, -3448),
    (-7840, 2615, -80), (1160, 3248, -7511)), 2, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0020 : BasePool := (.node gPool6p41_pool41_part_0018
    gPool6p41_pool41_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0021 : BasePool := (.node gPool6p41_pool41_part_0017
    gPool6p41_pool41_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0022 : BasePool := (.leaf ⟨((3265, -4196,
    -6328), (-6940, 1145, -4340), (3080, 7028, -3071)), 2, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0023 : BasePool := (.leaf ⟨((-3455, -7508, 56),
    (5740, -2681, -5308), (4840, -2180, 6335)), 2, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0024 : BasePool := (.node gPool6p41_pool41_part_0022
    gPool6p41_pool41_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0025 : BasePool := (.leaf ⟨((2135, 7640, 2320),
    (-5080, -553, 6496), (6160, -3104, 4553)), 2, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0026 : BasePool := (.leaf ⟨((1735, -5300, -6100), (3380,
    6143, -4376), (7340, -1576, 3457)), 2, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0027 : BasePool := (.node gPool6p41_pool41_part_0025
    gPool6p41_pool41_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0028 : BasePool := (.node gPool6p41_pool41_part_0024
    gPool6p41_pool41_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0029 : BasePool := (.node gPool6p41_pool41_part_0021
    gPool6p41_pool41_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0030 : BasePool := (.node gPool6p41_pool41_part_0014
    gPool6p41_pool41_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0031 : BasePool := (.leaf ⟨((6905, 1988, 4084), (1340,
    6209,
    -5288), (-4340, 5080, 4865)), 2, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0032 : BasePool := (.leaf ⟨((3415,
    -1784, -7312), (-7160, 1705, -3760), (2320, 7888, -841)), 2, 5, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0033 : BasePool := (.node gPool6p41_pool41_part_0031
    gPool6p41_pool41_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0034 : BasePool := (.leaf ⟨((-1505, -4988, 6416), (4060,
    5191, 4988), (-7040, 4060, 1505)), 2, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0035 : BasePool := (.leaf ⟨((2615, -4768, -6224), (6880,
    -1751, 4232), (-3760, -6520, 3415)), 2, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0036 : BasePool := (.node gPool6p41_pool41_part_0034
    gPool6p41_pool41_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0037 : BasePool := (.node gPool6p41_pool41_part_0033
    gPool6p41_pool41_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0038 : BasePool := (.leaf ⟨((-1735, 1700, 7900), (580,
    -8033, 1856), (8060, 944, 1567)), 2, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0039 : BasePool := (.leaf ⟨((3455, -2836, 6952), (2260,
    -6905, -3940), (7160, 3548, -2111)), 2, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0040 : BasePool := (.node gPool6p41_pool41_part_0038
    gPool6p41_pool41_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0041 : BasePool := (.leaf ⟨((385, -7592, -3244), (3080,
    -2881, 7108), (-7660, -1540, 2695)), 2, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0042 : BasePool := (.leaf ⟨((-3455, -56, 7508), (-4840,
    6335, -2180), (-5740, -5308, -2681)), 2, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0043 : BasePool := (.node gPool6p41_pool41_part_0041
    gPool6p41_pool41_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0044 : BasePool := (.node gPool6p41_pool41_part_0040
    gPool6p41_pool41_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0045 : BasePool := (.node gPool6p41_pool41_part_0037
    gPool6p41_pool41_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0046 : BasePool := (.leaf ⟨((-6815, 2320, -4060), (-1120,
    -7777, -2564), (-4540, -1564,
    6727)), 2, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0047 : BasePool := (.leaf ⟨((1015, -200, -8200), (8120,
    1193, 976), (1160, -8176, 343)), 2,
    6, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0048 : BasePool := (.node gPool6p41_pool41_part_0046
    gPool6p41_pool41_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0049 : BasePool := (.leaf ⟨((6185, -1504, 5272), (160,
    -7895, -2440), (5480, 1928, -5879)), 2,
    6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0050 : BasePool := (.leaf ⟨((4985, -4108, -5156), (3020,
    7169, -2792), (5860, -200, 5825)), 2, 6, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0051 : BasePool := (.node gPool6p41_pool41_part_0049
    gPool6p41_pool41_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0052 : BasePool := (.node gPool6p41_pool41_part_0048
    gPool6p41_pool41_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0053 : BasePool := (.leaf ⟨((-1015, 4760, -6680), (5800,
    -4343, -3976), (-5800, -5176,
    -2807)), 2, 6, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0054 : BasePool := (.leaf ⟨((-3625, -5536, -4952),
    (-4640,
    -2615, 6320), (-5800, 5552,
    -1961)), 2, 6, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0055 : BasePool := (.node gPool6p41_pool41_part_0053
    gPool6p41_pool41_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0056 : BasePool := (.leaf ⟨((545, -6388, -5216), (-7340,
    -2759, 2612), (-3760,
    4460, -5855)), 2, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0057 : BasePool := (.leaf ⟨((-2015, 6700, 4400), (500,
    -4423, 6964), (8000, 1964,
    673)), 2, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0058 : BasePool := (.node gPool6p41_pool41_part_0056
    gPool6p41_pool41_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0059 : BasePool := (.node gPool6p41_pool41_part_0055
    gPool6p41_pool41_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0060 : BasePool := (.node gPool6p41_pool41_part_0052
    gPool6p41_pool41_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0061 : BasePool := (.node gPool6p41_pool41_part_0045
    gPool6p41_pool41_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0062 : BasePool := (.node gPool6p41_pool41_part_0030
    gPool6p41_pool41_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0063 : BasePool := (.leaf ⟨((7105, -1508, 3944),
    (3740, 5831, -4508), (-1960, 5660, 5695)), 2, 6, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0064 : BasePool := (.leaf ⟨((5335, 2080, 5960), (-4640,
    6583, 1856), (-4280, -4544, 5417)), 2, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0065 : BasePool := (.node gPool6p41_pool41_part_0063
    gPool6p41_pool41_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0066 : BasePool := (.leaf ⟨((265, 3256, 7592), (5960,
    -5335, 2080), (5720, 5408, -2519)), 2, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0067 : BasePool := (.leaf ⟨((5945, 5684, -812), (-140,
    -1025,
    -8200), (-5740, 5912, -641)), 2, 6, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0068 : BasePool := (.node gPool6p41_pool41_part_0066
    gPool6p41_pool41_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0069 : BasePool := (.node gPool6p41_pool41_part_0065
    gPool6p41_pool41_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0070 : BasePool := (.leaf ⟨((6185, -3160, 4480),
    (-1960, 5033, 6256), (-5120, -5744, 3017)), 2, 6, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0071 : BasePool := (.leaf ⟨((-7775, -2156, -1792),
    (140, -5575, 6100), (-2800, 5708, 5281)), 2, 6, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0072 : BasePool := (.node gPool6p41_pool41_part_0070
    gPool6p41_pool41_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0073 : BasePool := (.leaf ⟨((-4025, 3860, 6100),
    (7084, 3455, 2488), (-1388, 6440, -4991)), 3, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0074 : BasePool := (.leaf ⟨((4255, 5060, 4960), (-7076,
    3335, 2668), (-368, -5620, 6049)), 3, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0075 : BasePool := (.node gPool6p41_pool41_part_0073
    gPool6p41_pool41_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0076 : BasePool := (.node gPool6p41_pool41_part_0072
    gPool6p41_pool41_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0077 : BasePool := (.node gPool6p41_pool41_part_0069
    gPool6p41_pool41_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0078 : BasePool := (.leaf ⟨((-575, 860,
    8200), (8156, -1145, 692), (1208, 8140, -769)), 3, 3, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0079 : BasePool := (.leaf ⟨((-55, 3760, -7360),
    (-5456, -5545, -2792), (-6208, 4840, 2519)), 3, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0080 : BasePool := (.node gPool6p41_pool41_part_0078
    gPool6p41_pool41_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0081 : BasePool := (.leaf ⟨((-5279, 1700,
    -6128), (-3772, 5575, 4796), (5120, 5860, -2785)), 3, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0082 : BasePool := (.leaf ⟨((-991, -5120,
    -6412), (5488, -5215, 3316), (-6100, -3860, 4025)), 3, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0083 : BasePool := (.node gPool6p41_pool41_part_0081
    gPool6p41_pool41_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0084 : BasePool := (.node gPool6p41_pool41_part_0080
    gPool6p41_pool41_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0085 : BasePool := (.leaf ⟨((1505, 2140, -7840), (-3196,
    -7175, -2572), (-7472, 3500, -479)), 3, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0086 : BasePool := (.leaf ⟨((2873, -5180, -5764), (-7420,
    -65, -3640), (2236, 6440, -4673)), 3, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0087 : BasePool := (.node gPool6p41_pool41_part_0085
    gPool6p41_pool41_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0088 : BasePool := (.leaf ⟨((2519, 1000, 7808), (7192,
    -3625, -1856), (3200, 7360, -1975)), 3, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0089 : BasePool := (.leaf ⟨((-5191, 4060, 4988), (-4988,
    1505, -6416), (-4060, -7040, 1505)), 3, 3, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0090 : BasePool := (.node gPool6p41_pool41_part_0088
    gPool6p41_pool41_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0091 : BasePool := (.node gPool6p41_pool41_part_0087
    gPool6p41_pool41_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0092 : BasePool := (.node gPool6p41_pool41_part_0084
    gPool6p41_pool41_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0093 : BasePool := (.node gPool6p41_pool41_part_0077
    gPool6p41_pool41_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0094 : BasePool := (.leaf ⟨((2233, -1780, 7756), (6380,
    5215, -640), (-4756, 6160, 2783)),
    3, 3, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0095 : BasePool := (.leaf ⟨((-841, 3760, -7312), (7888,
    -1705, -1784), (-2320, -7160, -3415)), 3,
    3, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0096 : BasePool := (.node gPool6p41_pool41_part_0094
    gPool6p41_pool41_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0097 : BasePool := (.leaf ⟨((-8191, -440, -1012), (-88,
    -7295, 3884), (-1100, 3860, 7225)),
    3, 3, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0098 : BasePool := (.leaf ⟨((-4537, -3620, -5884), (-580,
    -6815, 4640), (-6884, 2960, 3487)), 3,
    3, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0099 : BasePool := (.node gPool6p41_pool41_part_0097
    gPool6p41_pool41_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0100 : BasePool := (.node gPool6p41_pool41_part_0096
    gPool6p41_pool41_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0101 : BasePool := (.leaf ⟨((185, 1420, -8140), (5132,
    -6401, -1000), (-6476, -5032,
    -1025)), 3, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0102 : BasePool := (.leaf ⟨((7073, 2836, 3200), (-2036,
    7673, -2300), (-3760, 1180,
    7265)), 3, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0103 : BasePool := (.node gPool6p41_pool41_part_0101
    gPool6p41_pool41_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0104 : BasePool := (.leaf ⟨((71, 7972, 2180), (7900, 575,
    -2360), (-2428, 2104,
    -7615)), 3, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0105 : BasePool := (.leaf ⟨((-3385, -20, -7540), (5132,
    6049, -2320), (5524, -5632,
    -2465)), 3, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0106 : BasePool := (.node gPool6p41_pool41_part_0104
    gPool6p41_pool41_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0107 : BasePool := (.node gPool6p41_pool41_part_0103
    gPool6p41_pool41_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0108 : BasePool := (.node gPool6p41_pool41_part_0100
    gPool6p41_pool41_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0109 : BasePool := (.leaf ⟨((-2785, -5120, -5860), (6128,
    -5279,
    1700), (-4796, -3772, 5575)), 3, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0110 : BasePool := (.leaf ⟨((377, 3364, -7540), (-6364,
    4927, 1880),
    (5260, 5720, 2815)), 3, 4, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0111 : BasePool := (.node gPool6p41_pool41_part_0109
    gPool6p41_pool41_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0112 : BasePool := (.leaf ⟨((-4927, 1336, 6500), (-3464,
    -7423,
    -1100), (5660, -3380, 4985)), 3, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0113 : BasePool := (.leaf ⟨((1889, 3748, -7120), (2500,
    -7225,
    -3140), (-7648, -1436, -2785)), 3, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0114 : BasePool := (.node gPool6p41_pool41_part_0112
    gPool6p41_pool41_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0115 : BasePool := (.node gPool6p41_pool41_part_0111
    gPool6p41_pool41_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0116 : BasePool := (.leaf ⟨((505, 4460, 6940),
    (5708, 4831, -3520), (-5956, 5008, -2785)), 3, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0117 : BasePool := (.leaf ⟨((-4729, -1628, -6580),
    (4060, -7105, -1160), (-5428, -3896, 4865)), 3, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0118 : BasePool := (.node gPool6p41_pool41_part_0116
    gPool6p41_pool41_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0119 : BasePool := (.leaf ⟨((-4031, -7192,
    580), (-1240, 1345, 8060), (-7108, 3844, -1735)), 3, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0120 : BasePool := (.leaf ⟨((-343, -6776, -4720),
    (-2824, -4343, 6440), (-7760, 1880, -2135)), 3, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0121 : BasePool := (.node gPool6p41_pool41_part_0119
    gPool6p41_pool41_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0122 : BasePool := (.node gPool6p41_pool41_part_0118
    gPool6p41_pool41_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0123 : BasePool := (.node gPool6p41_pool41_part_0115
    gPool6p41_pool41_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0124 : BasePool := (.node gPool6p41_pool41_part_0108
    gPool6p41_pool41_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0125 : BasePool := (.node gPool6p41_pool41_part_0093
    gPool6p41_pool41_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0126 : BasePool := (.node gPool6p41_pool41_part_0062
    gPool6p41_pool41_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0127 : BasePool := (.leaf ⟨((7735, 800, 2800), (1760,
    5047,
    -6304), (-2320, 6496, 4553)), 3, 5, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0128 : BasePool := (.leaf ⟨((6535, 3020, 4060), (4820,
    -1697, -6496), (-1540, 7504, -3103)), 3, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0129 : BasePool := (.node gPool6p41_pool41_part_0127
    gPool6p41_pool41_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0130 : BasePool := (.leaf ⟨((1505, -7472, -3196), (-7840,
    -479, -2572), (2140, 3500, -7175)), 3, 5, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0131 : BasePool := (.leaf ⟨((-65, 3752, -7364), (-280,
    -7361, -3748), (-8260, 220, 185)), 3, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0132 : BasePool := (.node gPool6p41_pool41_part_0130
    gPool6p41_pool41_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0133 : BasePool := (.node gPool6p41_pool41_part_0129
    gPool6p41_pool41_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0134 : BasePool := (.leaf ⟨((-5825, -3676, -4568), (860,
    -6905, 4460), (-5800, 2668, 5249)), 3, 5,
    6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0135 : BasePool := (.leaf ⟨((-1015, -200, -8200), (1160,
    -8183, 56), (-8120, -1144, 1033)), 3, 5, 6,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0136 : BasePool := (.node gPool6p41_pool41_part_0134
    gPool6p41_pool41_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0137 : BasePool := (.leaf ⟨((-3455, 776, 7468), (7160,
    2815,
    3020), (-2260, 7732, -1849)), 3, 5, 7,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0138 : BasePool := (.leaf ⟨((-6815, 1856, -4292), (-3760,
    2335, 6980), (2780, 7708, -1081)), 3, 5, 7,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0139 : BasePool := (.node gPool6p41_pool41_part_0137
    gPool6p41_pool41_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0140 : BasePool := (.node gPool6p41_pool41_part_0136
    gPool6p41_pool41_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0141 : BasePool := (.node gPool6p41_pool41_part_0133
    gPool6p41_pool41_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0142 : BasePool := (.leaf ⟨((-2785, -7424, -2332), (7760,
    -2465, -1420), (580,
    -2668, 7801)), 3, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0143 : BasePool := (.leaf ⟨((1865, 3760, -7120), (7120,
    -4183, -344), (-3760, -6056,
    -4183)), 3, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0144 : BasePool := (.node gPool6p41_pool41_part_0142
    gPool6p41_pool41_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0145 : BasePool := (.leaf ⟨((-4345, -2156, 6692), (5740,
    3455, 4840), (-4060,
    7192, -319)), 3, 5, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0146 : BasePool := (.leaf ⟨((1985, -3620, 7160), (-3100,
    6457, 4124), (-7400, -3676,
    193)), 3, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0147 : BasePool := (.node gPool6p41_pool41_part_0145
    gPool6p41_pool41_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0148 : BasePool := (.node gPool6p41_pool41_part_0144
    gPool6p41_pool41_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0149 : BasePool := (.leaf ⟨((-3335, -580, 7540), (-5060,
    -5953, -2696),
    (5620, -5704, 2047)), 3, 6, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0150 : BasePool := (.leaf ⟨((-1015, 7192, 3944), (-6680,
    -3031, 3808), (4760,
    -2720, 6185)), 3, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0151 : BasePool := (.node gPool6p41_pool41_part_0149
    gPool6p41_pool41_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0152 : BasePool := (.leaf ⟨((2815, 3020, -7160), (1420,
    -7687, -2684),
    (-7640, -316, -3137)), 3, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0153 : BasePool := (.leaf ⟨((3335, -3284, 6812), (-7540,
    -2015, 2720), (580,
    -7312, -3809)), 3, 6, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0154 : BasePool := (.node gPool6p41_pool41_part_0152
    gPool6p41_pool41_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0155 : BasePool := (.node gPool6p41_pool41_part_0151
    gPool6p41_pool41_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0156 : BasePool := (.node gPool6p41_pool41_part_0148
    gPool6p41_pool41_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0157 : BasePool := (.node gPool6p41_pool41_part_0141
    gPool6p41_pool41_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0158 : BasePool := (.leaf ⟨((385, 7592, 3244),
    (-3080, -2881, 7108), (7660, -1540, 2695)), 3, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0159 : BasePool := (.leaf ⟨((65, 5572, 6104), (5180,
    4729, -4372), (-6440, 3860, -3455)), 3, 6, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0160 : BasePool := (.node gPool6p41_pool41_part_0158
    gPool6p41_pool41_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0161 : BasePool := (.leaf ⟨((7585, 140, 3280), (-3220,
    1927, 7364), (-640, -8036, 1823)), 3, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0162 : BasePool := (.leaf ⟨((-3625, 5536, 4952), (4640,
    -2615,
    6320), (5800, 5552, -1961)), 3, 6, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0163 : BasePool := (.node gPool6p41_pool41_part_0161
    gPool6p41_pool41_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0164 : BasePool := (.node gPool6p41_pool41_part_0160
    gPool6p41_pool41_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0165 : BasePool := (.leaf ⟨((-1145, 2948, 7636),
    (860, 7711, -2848), (-8140, 400, -1375)), 3, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0166 : BasePool := (.leaf ⟨((1975, -6016, -5312), (640,
    -5335, 6280), (-8000, -1912, -809)), 3, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0167 : BasePool := (.node gPool6p41_pool41_part_0165
    gPool6p41_pool41_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0168 : BasePool := (.leaf ⟨((3385, -2092, -7244),
    (-3380, -7519, 592), (-6740, 2720, -3935)), 3, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0169 : BasePool := (.leaf ⟨((6905, 4276, 1532), (4460,
    -5855, -3760), (-860, 3968, -7199)), 3, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0170 : BasePool := (.node gPool6p41_pool41_part_0168
    gPool6p41_pool41_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0171 : BasePool := (.node gPool6p41_pool41_part_0167
    gPool6p41_pool41_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0172 : BasePool := (.node gPool6p41_pool41_part_0164
    gPool6p41_pool41_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0173 : BasePool := (.leaf ⟨((-5215,
    -1172, -6304), (1780, -8071, 28), (-6160, -1340, 5345)), 3, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0174 : BasePool := (.leaf ⟨((4985, 5860,
    3020), (2500, 1823, -7664), (-6100, 5536, -673)), 3, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0175 : BasePool := (.node gPool6p41_pool41_part_0173
    gPool6p41_pool41_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0176 : BasePool := (.leaf ⟨((-7585,
    -2540, -2080), (-1420, -2183, 7844), (-2960, 7556, 1567)), 3, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0177 : BasePool := (.leaf ⟨((4985,
    1660, -6380), (2876, -7745, 232), (-5932, -2360, -5249)), 4, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0178 : BasePool := (.node gPool6p41_pool41_part_0176
    gPool6p41_pool41_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0179 : BasePool := (.node gPool6p41_pool41_part_0175
    gPool6p41_pool41_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0180 : BasePool := (.leaf ⟨((4025, -3860, 6100), (-3316,
    5215, 5488), (-6412, -5120, 991)), 4, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0181 : BasePool := (.leaf ⟨((-4511, 4400, 5348), (6752,
    1375, 4564), (1540, 6860, -4345)), 4, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0182 : BasePool := (.node gPool6p41_pool41_part_0180
    gPool6p41_pool41_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0183 : BasePool := (.leaf ⟨((-3745, 340, 7360), (4916,
    6265,
    2212), (-5488, 5380, -3041)), 4, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0184 : BasePool := (.leaf ⟨((-575,
    -5860, -5800), (-6044, -3655, 4292), (-5608, 4540, -4031)), 4, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0185 : BasePool := (.node gPool6p41_pool41_part_0183
    gPool6p41_pool41_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0186 : BasePool := (.node gPool6p41_pool41_part_0182
    gPool6p41_pool41_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0187 : BasePool := (.node gPool6p41_pool41_part_0179
    gPool6p41_pool41_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0188 : BasePool := (.node gPool6p41_pool41_part_0172
    gPool6p41_pool41_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0189 : BasePool := (.node gPool6p41_pool41_part_0157
    gPool6p41_pool41_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0190 : BasePool := (.leaf ⟨((-3497, -2920, 6896), (-5480,
    6185, -160), (-5104, -4640,
    -4553)), 4, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0191 : BasePool := (.leaf ⟨((511, 140, -8248), (7052,
    -4295,
    364), (-4280, -7060, -385)),
    4, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0192 : BasePool := (.node gPool6p41_pool41_part_0190
    gPool6p41_pool41_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0193 : BasePool := (.leaf ⟨((-2519, -2080, 7592), (-5408,
    -5335, -3256), (5720, -5960,
    265)), 4, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0194 : BasePool := (.leaf ⟨((-1697, 3020, -7504), (-4820,
    -6535, -1540), (-6496, 4060,
    3103)), 4, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0195 : BasePool := (.node gPool6p41_pool41_part_0193
    gPool6p41_pool41_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0196 : BasePool := (.node gPool6p41_pool41_part_0192
    gPool6p41_pool41_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0197 : BasePool := (.leaf ⟨((-2465, 3860, -6880), (-116,
    -7225, -4012),
    (-7888, -1100, 2209)), 4, 3, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0198 : BasePool := (.leaf ⟨((4537, -580, 6884), (-3620,
    6815, 2960),
    (-5884, -4640, 3487)), 4, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0199 : BasePool := (.node gPool6p41_pool41_part_0197
    gPool6p41_pool41_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0200 : BasePool := (.leaf ⟨((4735, 3500, -5800), (-3220,
    -5063,
    -5684), (-5960, 5516, -1537)), 4, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0201 : BasePool := (.leaf ⟨((4705, 764, 6752), (-5660,
    4985,
    3380),
    (-3760, -6548, 3361)), 4, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0202 : BasePool := (.node gPool6p41_pool41_part_0200
    gPool6p41_pool41_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0203 : BasePool := (.node gPool6p41_pool41_part_0199
    gPool6p41_pool41_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0204 : BasePool := (.node gPool6p41_pool41_part_0196
    gPool6p41_pool41_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0205 : BasePool := (.leaf ⟨((-1375, -308, -8144),
    (-3500, 7481, 308), (7360, 3500, -1375)), 4, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0206 : BasePool := (.leaf ⟨((-7865, -1540, -2020), (2020,
    -7777, -1936), (-1540, -2336, 7777)), 4, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0207 : BasePool := (.node gPool6p41_pool41_part_0205
    gPool6p41_pool41_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0208 : BasePool := (.leaf ⟨((-1375, 7636, 2848),
    (-8140, -1145, -860), (-400, -2948, 7711)), 4, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0209 : BasePool := (.leaf ⟨((-4735, 1000, 6700),
    (-6280, -3713, -3884), (2540, -7316, 2887)), 4, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0210 : BasePool := (.node gPool6p41_pool41_part_0208
    gPool6p41_pool41_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0211 : BasePool := (.node gPool6p41_pool41_part_0207
    gPool6p41_pool41_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0212 : BasePool := (.leaf ⟨((1705,
    1784, -7888), (-7160, -3415, -2320), (-3760, 7312, 841)), 4, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0213 : BasePool := (.leaf ⟨((-3265, 5800,
    4900), (-5800, 1537, -5684), (-4900, -5684, 3463)), 4, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0214 : BasePool := (.node gPool6p41_pool41_part_0212
    gPool6p41_pool41_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0215 : BasePool := (.leaf ⟨((-6335,
    -5080, -1540), (4840, -4543, -4924), (2180, -4676, 6457)), 4, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0216 : BasePool := (.leaf ⟨((3935,
    -1460, 7120), (-6740, 2297, 4196), (-2720, -7804, -97)), 4, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0217 : BasePool := (.node gPool6p41_pool41_part_0215
    gPool6p41_pool41_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0218 : BasePool := (.node gPool6p41_pool41_part_0214
    gPool6p41_pool41_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0219 : BasePool := (.node gPool6p41_pool41_part_0211
    gPool6p41_pool41_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0220 : BasePool := (.node gPool6p41_pool41_part_0204
    gPool6p41_pool41_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0221 : BasePool := (.leaf ⟨((-185, -2524, 7868), (-5660,
    -5695, -1960), (6020, -5432, -1601)), 4,
    5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0222 : BasePool := (.leaf ⟨((-4345, -6692, -2156), (4060,
    -319, -7192), (5740, -4840, 3455)), 4, 5,
    17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0223 : BasePool := (.node gPool6p41_pool41_part_0221
    gPool6p41_pool41_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0224 : BasePool := (.leaf ⟨((-4865, -2440, -6220), (5080,
    3647, -5404), (4340, -7004, -647)), 4,
    5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0225 : BasePool := (.leaf ⟨((3625, 1856, -7192), (-7360,
    1975, -3200), (1000, 7808, 2519)), 4, 5, 19,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0226 : BasePool := (.node gPool6p41_pool41_part_0224
    gPool6p41_pool41_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0227 : BasePool := (.node gPool6p41_pool41_part_0223
    gPool6p41_pool41_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0228 : BasePool := (.leaf ⟨((-5335, 2080, -5960), (4640,
    6583, -1856), (4280, -4544, -5417)),
    4, 5, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0229 : BasePool := (.leaf ⟨((1985, 7780, 1960), (7900,
    -1543, -1876), (-1400, 2324, -7807)), 4, 6,
    1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0230 : BasePool := (.node gPool6p41_pool41_part_0228
    gPool6p41_pool41_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0231 : BasePool := (.leaf ⟨((2465, 1420, -7760), (6380,
    4423, 2836), (4640, -6836, 223)), 4, 6, 1,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0232 : BasePool := (.leaf ⟨((-4535, -640, -6880), (-640,
    8233, -344), (6880, 344, -4567)), 4, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0233 : BasePool := (.node gPool6p41_pool41_part_0231
    gPool6p41_pool41_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0234 : BasePool := (.node gPool6p41_pool41_part_0230
    gPool6p41_pool41_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0235 : BasePool := (.node gPool6p41_pool41_part_0227
    gPool6p41_pool41_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0236 : BasePool := (.leaf ⟨((-3335, -7540, -580), (-4780,
    2593, -6224), (5860, -2176,
    -5407)), 4, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0237 : BasePool := (.leaf ⟨((1015, -5800, -5800), (6680,
    -2807, 3976), (-4760, -5176,
    4343)), 4, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0238 : BasePool := (.node gPool6p41_pool41_part_0236
    gPool6p41_pool41_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0239 : BasePool := (.leaf ⟨((2815, -3916, -6712), (5260,
    6215, -1420), (5720,
    -3788, 4609)), 4, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0240 : BasePool := (.leaf ⟨((-7735, -2912, 16), (-2720,
    7241, 2912), (-1040, 2720,
    -7735)), 4, 6, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0241 : BasePool := (.node gPool6p41_pool41_part_0239
    gPool6p41_pool41_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0242 : BasePool := (.node gPool6p41_pool41_part_0238
    gPool6p41_pool41_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0243 : BasePool := (.leaf ⟨((-3265, 4900, 5800), (-4900,
    3463, -5684),
    (-5800, -5684, 1537)), 4, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0244 : BasePool := (.leaf ⟨((-6985, 400, -4400), (2320,
    7337, -3016), (3760,
    -3784, -6313)), 4, 6, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0245 : BasePool := (.node gPool6p41_pool41_part_0243
    gPool6p41_pool41_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0246 : BasePool := (.leaf ⟨((-3335, -4060, -6380), (-580,
    -6815, 4640),
    (-7540, 2320, 2465)), 3, 0, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0247 : BasePool := (.leaf ⟨((-1235, -2470, -7790), (190,
    -7885, 2470),
    (-8170, 190, 1235)), 3, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0248 : BasePool := (.node gPool6p41_pool41_part_0246
    gPool6p41_pool41_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0249 : BasePool := (.node gPool6p41_pool41_part_0245
    gPool6p41_pool41_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0250 : BasePool := (.node gPool6p41_pool41_part_0242
    gPool6p41_pool41_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0251 : BasePool := (.node gPool6p41_pool41_part_0235
    gPool6p41_pool41_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0252 : BasePool := (.node gPool6p41_pool41_part_0220
    gPool6p41_pool41_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0253 : BasePool := (.node gPool6p41_pool41_part_0189
    gPool6p41_pool41_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0254 : BasePool := (.node gPool6p41_pool41_part_0126
    gPool6p41_pool41_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0255 : BasePool := (.leaf ⟨((7315, -1330, -3610), (2090,
    7885, 1330), (3230, -2090, 7315)), 4, 0, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0256 : BasePool := (.leaf ⟨((-5249, -6380, 232), (-2668,
    2465, 7424), (-5800, 4640, -3625)), 1, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0257 : BasePool := (.node gPool6p41_pool41_part_0255
    gPool6p41_pool41_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0258 : BasePool := (.leaf ⟨((-7105, -4060, -1160), (1508,
    -319, -8120), (3944, -7192, 1015)), 2, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0259 : BasePool := (.leaf ⟨((6815, -3248, -3364), (-2320,
    -7511, 2552), (-4060, -1160, -7105)), 3, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0260 : BasePool := (.node gPool6p41_pool41_part_0258
    gPool6p41_pool41_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0261 : BasePool := (.node gPool6p41_pool41_part_0257
    gPool6p41_pool41_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0262 : BasePool := (.leaf ⟨((-2465, 2668, 7424), (6380,
    5249, 232), (-4640, 5800, -3625)), 2, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0263 : BasePool := (.leaf ⟨((-3335, 4060, 6380), (580,
    -6815, 4640), (7540, 2320, 2465)), 2, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0264 : BasePool := (.node gPool6p41_pool41_part_0262
    gPool6p41_pool41_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0265 : BasePool := (.leaf ⟨((6815, 3248, 3364), (2320,
    -7511, 2552), (4060, -1160, -7105)), 2, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0266 : BasePool := (.leaf ⟨((-5945, -812, 5684), (-4060,
    -5191, -4988), (4060, -6380, 3335)), 2, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0267 : BasePool := (.node gPool6p41_pool41_part_0265
    gPool6p41_pool41_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0268 : BasePool := (.node gPool6p41_pool41_part_0264
    gPool6p41_pool41_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0269 : BasePool := (.node gPool6p41_pool41_part_0261
    gPool6p41_pool41_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0270 : BasePool := (.leaf ⟨((-5945, 812, -5684), (4060,
    -5191, -4988), (-4060, -6380, 3335)), 3, 5,
    13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0271 : BasePool := (.leaf ⟨((-1235, -8170, 190), (-6650,
    893, -4826), (4750, -874, -6707)), 3, 5, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0272 : BasePool := (.node gPool6p41_pool41_part_0270
    gPool6p41_pool41_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0273 : BasePool := (.leaf ⟨((-3625, 5800, 4640), (-232,
    -5249, 6380), (7424, 2668, 2465)), 3, 4, 5,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0274 : BasePool := (.leaf ⟨((3335, -7076, -2668), (-7540,
    -3335, -580), (-580, 2668, -7801)), 3, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0275 : BasePool := (.node gPool6p41_pool41_part_0273
    gPool6p41_pool41_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0276 : BasePool := (.node gPool6p41_pool41_part_0272
    gPool6p41_pool41_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0277 : BasePool := (.leaf ⟨((3335, 580, 7540), (-7540,
    -377,
    3364), (580, -8236, 377)), 4, 5, 1,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0278 : BasePool := (.leaf ⟨((1235, 7714, -2698), (-190,
    2755, 7790), (8170, -1102, 589)), 3, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0279 : BasePool := (.node gPool6p41_pool41_part_0277
    gPool6p41_pool41_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0280 : BasePool := (.leaf ⟨((-2755, 7714, 1102), (190,
    1235,
    -8170), (-7790, -2698, -589)), 4, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0281 : BasePool := (.leaf ⟨((6061, 5510, 1102), (4598,
    -5795, 3686), (3230, -2090, -7315)), 3, 3, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0282 : BasePool := (.node gPool6p41_pool41_part_0280
    gPool6p41_pool41_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0283 : BasePool := (.node gPool6p41_pool41_part_0279
    gPool6p41_pool41_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0284 : BasePool := (.node gPool6p41_pool41_part_0276
    gPool6p41_pool41_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0285 : BasePool := (.node gPool6p41_pool41_part_0269
    gPool6p41_pool41_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0286 : BasePool := (.leaf ⟨((-3325, 3610, -6650), (7334,
    3325, -1862), (1862, -6650,
    -4541)), 4, 3, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0287 : BasePool := (.leaf ⟨((-1235, 2470, 7790), (-190,
    -7885, 2470), (8170, 190, 1235)),
    2, 0, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0288 : BasePool := (.node gPool6p41_pool41_part_0286
    gPool6p41_pool41_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0289 : BasePool := (.leaf ⟨((1235, 4750, -6650), (-190,
    -6707, -4826), (-8170, 874, -893)),
    4, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0290 : BasePool := (.leaf ⟨((-7155, 2190, 3510), (3210,
    -1485, 7470), (2610, 7830, 435)), 0, 0, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0291 : BasePool := (.node gPool6p41_pool41_part_0289
    gPool6p41_pool41_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0292 : BasePool := (.node gPool6p41_pool41_part_0288
    gPool6p41_pool41_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0293 : BasePool := (.leaf ⟨((-3885, -270, 7290), (5670,
    5085, 3210), (-4590, 6510, -2205)),
    0, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0294 : BasePool := (.leaf ⟨((-1805, -4978, -6346),
    (-5890,
    -3629, 4522), (-5510, 5510, -2755)), 4,
    6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0295 : BasePool := (.node gPool6p41_pool41_part_0293
    gPool6p41_pool41_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0296 : BasePool := (.leaf ⟨((1235, -7714, 2698), (190,
    2755,
    7790), (-8170, -1102, 589)), 2,
    5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0297 : BasePool := (.leaf ⟨((6045, -4410, -3510), (-1890,
    -6435, 4830), (-5310, -2730, -5715)), 0, 0,
    17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0298 : BasePool := (.node gPool6p41_pool41_part_0296
    gPool6p41_pool41_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0299 : BasePool := (.node gPool6p41_pool41_part_0295
    gPool6p41_pool41_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0300 : BasePool := (.node gPool6p41_pool41_part_0292
    gPool6p41_pool41_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0301 : BasePool := (.leaf ⟨((1485, 2190, 7830), (3210,
    7155,
    -2610), (-7470,
    3510, 435)), 0, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0302 : BasePool := (.leaf ⟨((-915, -4410, -6930), (8190,
    45,
    -1110), (630, -6990,
    4365)), 0, 0, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0303 : BasePool := (.node gPool6p41_pool41_part_0301
    gPool6p41_pool41_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0304 : BasePool := (.leaf ⟨((-6535, 20, 5060), (1540,
    -7865,
    2020), (4820, 2540,
    6215)), 1, 0, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0305 : BasePool := (.leaf ⟨((-7175, -4100, -140), (-3500,
    6265, -4100), (2140, -3500,
    -7175)), 1, 0, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0306 : BasePool := (.node gPool6p41_pool41_part_0304
    gPool6p41_pool41_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0307 : BasePool := (.node gPool6p41_pool41_part_0303
    gPool6p41_pool41_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0308 : BasePool := (.leaf ⟨((6265, -4100, -3500), (-3500,
    -7175, 2140),
    (-4100, -140, -7175)), 1, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0309 : BasePool := (.leaf ⟨((7225, 3140, 2500), (3860,
    -4025, -6100),
    (-1100, 6500, -4985)), 3, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0310 : BasePool := (.node gPool6p41_pool41_part_0308
    gPool6p41_pool41_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0311 : BasePool := (.leaf ⟨((-6531, -3042, -4050), (5058,
    -4269,
    -4950), (-270, -6390, 5235)), 0, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0312 : BasePool := (.leaf ⟨((2925, 2502, -7314), (1110,
    -7875,
    -2250), (-7650, -186, -3123)), 0, 5, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0313 : BasePool := (.node gPool6p41_pool41_part_0311
    gPool6p41_pool41_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0314 : BasePool := (.node gPool6p41_pool41_part_0310
    gPool6p41_pool41_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0315 : BasePool := (.node gPool6p41_pool41_part_0307
    gPool6p41_pool41_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0316 : BasePool := (.node gPool6p41_pool41_part_0300
    gPool6p41_pool41_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0317 : BasePool := (.node gPool6p41_pool41_part_0285
    gPool6p41_pool41_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0318 : BasePool := (.leaf ⟨((-6525, 4350, 2610), (-4890,
    -6525, -1350), (1350, -2610, 7725)), 0, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0319 : BasePool := (.leaf ⟨((6045, 4410, 3510), (1890,
    -6435, 4830), (5310, -2730, -5715)), 0, 0, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0320 : BasePool := (.node gPool6p41_pool41_part_0318
    gPool6p41_pool41_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0321 : BasePool := (.leaf ⟨((4345, 4060, 5740), (5740,
    -5945, -140), (4060, 4060, -5945)), 1, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0322 : BasePool := (.leaf ⟨((1015, -8120, -1160), (-6440,
    -65, -5180), (5080, 1540, -6335)), 1, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0323 : BasePool := (.node gPool6p41_pool41_part_0321
    gPool6p41_pool41_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0324 : BasePool := (.node gPool6p41_pool41_part_0320
    gPool6p41_pool41_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0325 : BasePool := (.leaf ⟨((-4025, -3140, -6500), (3860,
    -7225, 1100), (-6100, -2500, 4985)), 1, 0, 19,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0326 : BasePool := (.leaf ⟨((1145, 4340, 6940), (860,
    6905,
    -4460), (-8140, 1340, 505)), 2, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0327 : BasePool := (.node gPool6p41_pool41_part_0325
    gPool6p41_pool41_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0328 : BasePool := (.leaf ⟨((5335, -5240, -3520), (4280,
    -385, 7060), (-4640, -6380, 2465)), 2, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0329 : BasePool := (.leaf ⟨((-2615, 7840, 80), (-6880,
    -2335, 3940), (3760, 1180, 7265)), 2, 0, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0330 : BasePool := (.node gPool6p41_pool41_part_0328
    gPool6p41_pool41_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0331 : BasePool := (.node gPool6p41_pool41_part_0327
    gPool6p41_pool41_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0332 : BasePool := (.node gPool6p41_pool41_part_0324
    gPool6p41_pool41_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0333 : BasePool := (.leaf ⟨((1495, -6440, -4960), (-6040,
    2495, -5060), (5440, 4540, -4255)), 2, 0,
    10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0334 : BasePool := (.leaf ⟨((-3935, -6740, 2720), (4820,
    -4735, -4760), (5440, -680, 6185)), 2, 0, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0335 : BasePool := (.node gPool6p41_pool41_part_0333
    gPool6p41_pool41_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0336 : BasePool := (.leaf ⟨((-3625, 7400, 640), (5800,
    3265,
    -4900), (-4640, -1700, -6625)), 2, 0,
    13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0337 : BasePool := (.leaf ⟨((-2615, -7840, -80), (6880,
    -2335, 3940), (-3760, 1180, 7265)), 3, 0, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0338 : BasePool := (.node gPool6p41_pool41_part_0336
    gPool6p41_pool41_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0339 : BasePool := (.node gPool6p41_pool41_part_0335
    gPool6p41_pool41_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0340 : BasePool := (.leaf ⟨((4735, 6740, -680), (4820,
    -3935, -5440), (-4760, 2720, -6185)),
    3, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0341 : BasePool := (.leaf ⟨((3335, -6380, -4060), (5860,
    4985, -3020), (4780, -1660, 6535)), 3, 0,
    14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0342 : BasePool := (.node gPool6p41_pool41_part_0340
    gPool6p41_pool41_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0343 : BasePool := (.leaf ⟨((1975, 3200, 7360), (-3200,
    7265, -2300), (-7360, -2300, 2975)), 3,
    0, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0344 : BasePool := (.leaf ⟨((4345, -4060, -5740), (-5740,
    -5945, -140), (-4060, 4060, -5945)), 4, 0,
    7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0345 : BasePool := (.node gPool6p41_pool41_part_0343
    gPool6p41_pool41_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0346 : BasePool := (.node gPool6p41_pool41_part_0342
    gPool6p41_pool41_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0347 : BasePool := (.node gPool6p41_pool41_part_0339
    gPool6p41_pool41_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0348 : BasePool := (.node gPool6p41_pool41_part_0332
    gPool6p41_pool41_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0349 : BasePool := (.leaf ⟨((3935, -6740, -2720), (4820,
    4735, -4760),
    (5440, 680, 6185)), 4, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0350 : BasePool := (.leaf ⟨((3507, -1530, -7326), (5274,
    -5235, 3618), (-5310,
    -6210, -1245)), 0, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0351 : BasePool := (.node gPool6p41_pool41_part_0349
    gPool6p41_pool41_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0352 : BasePool := (.leaf ⟨((-6003, 3654, 4350), (-1590,
    4995, -6390),
    (-5454, -5478, -2925)), 0, 4, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0353 : BasePool := (.leaf ⟨((5235, 1530, -6210), (4950,
    -6051, 2682),
    (-4050, -5418, -4749)), 0, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0354 : BasePool := (.node gPool6p41_pool41_part_0352
    gPool6p41_pool41_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0355 : BasePool := (.node gPool6p41_pool41_part_0351
    gPool6p41_pool41_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0356 : BasePool := (.leaf ⟨((5235, -1530, 6210), (-4950,
    -6051, 2682), (4050, -5418, -4749)), 0, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0357 : BasePool := (.leaf ⟨((-3405, -5886, -4698), (1890,
    4323,
    -6786), (7290, -3870, -435)), 0, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0358 : BasePool := (.node gPool6p41_pool41_part_0356
    gPool6p41_pool41_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0359 : BasePool := (.leaf ⟨((6525, 1854, 4722), (-4350,
    6003,
    3654), (-2610, -5370, 5715)), 0, 5, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0360 : BasePool := (.leaf ⟨((7155, 1002, -4014), (-3510,
    5715,
    -4830), (2190, 5886, 5373)), 0, 5, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0361 : BasePool := (.node gPool6p41_pool41_part_0359
    gPool6p41_pool41_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0362 : BasePool := (.node gPool6p41_pool41_part_0358
    gPool6p41_pool41_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0363 : BasePool := (.node gPool6p41_pool41_part_0355
    gPool6p41_pool41_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0364 : BasePool := (.leaf ⟨((3885, -4590,
    -5670), (-4590, -6531, 2142), (-5670, 2142, -5619)), 0, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0365 : BasePool := (.leaf ⟨((-5235, 3618,
    5274), (6210, 1245, 5310), (1530, 7326, -3507)), 0, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0366 : BasePool := (.node gPool6p41_pool41_part_0364
    gPool6p41_pool41_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0367 : BasePool := (.leaf ⟨((3885, 4590,
    5670), (4590, -6531, 2142), (5670, 2142, -5619)), 0, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0368 : BasePool := (.leaf ⟨((-4995, 5106, 4158),
    (-6210, -1917, -5106), (-2190, -6210, 4995)), 0, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0369 : BasePool := (.node gPool6p41_pool41_part_0367
    gPool6p41_pool41_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0370 : BasePool := (.node gPool6p41_pool41_part_0366
    gPool6p41_pool41_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0371 : BasePool := (.leaf ⟨((-2835,
    -2670, -7290), (6030, 4131, -3858), (4890, -6642, 531)), 0, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0372 : BasePool := (.leaf ⟨((-5715, 5862,
    1134), (90, -1485, 8130), (5970, 5634, 963)), 0, 6, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0373 : BasePool := (.node gPool6p41_pool41_part_0371
    gPool6p41_pool41_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0374 : BasePool := (.leaf ⟨((-5085, 5970,
    2610), (5370, 5715, -2610), (-3690, 90, -7395)), 0, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0375 : BasePool := (.leaf ⟨((4995, 4410, 4890),
    (990, 5565, -6030), (-6510, 4230, 2835)), 0, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0376 : BasePool := (.node gPool6p41_pool41_part_0374
    gPool6p41_pool41_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0377 : BasePool := (.node gPool6p41_pool41_part_0373
    gPool6p41_pool41_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0378 : BasePool := (.node gPool6p41_pool41_part_0370
    gPool6p41_pool41_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0379 : BasePool := (.node gPool6p41_pool41_part_0363
    gPool6p41_pool41_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0380 : BasePool := (.node gPool6p41_pool41_part_0348
    gPool6p41_pool41_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0381 : BasePool := (.node gPool6p41_pool41_part_0317
    gPool6p41_pool41_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0382 : BasePool := (.leaf ⟨((-1485, 4950, 6450), (4050,
    -5235, 4950), (7050, 4050, -1485)), 0, 0,
    10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0383 : BasePool := (.leaf ⟨((6815, -4060, -2320), (2780,
    6815, -3760), (3760, 2320, 6985)), 1, 0, 7,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0384 : BasePool := (.node gPool6p41_pool41_part_0382
    gPool6p41_pool41_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0385 : BasePool := (.leaf ⟨((-7225, 3860, 1100), (-3140,
    -4025, -6500), (-2500, -6100, 4985)), 1, 0,
    13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0386 : BasePool := (.leaf ⟨((-1985, -1400, 7900), (7400,
    2825, 2360), (-3100, 7640, 575)), 1, 0, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0387 : BasePool := (.node gPool6p41_pool41_part_0385
    gPool6p41_pool41_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0388 : BasePool := (.node gPool6p41_pool41_part_0384
    gPool6p41_pool41_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0389 : BasePool := (.leaf ⟨((-6905, -4340, 1340), (860,
    1145, 8140), (-4460, 6940, -505)), 2,
    0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0390 : BasePool := (.leaf ⟨((6185, -1960, -5120), (5480,
    1985, 5860), (-160, -7780, 2785)), 2, 0, 3,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0391 : BasePool := (.node gPool6p41_pool41_part_0389
    gPool6p41_pool41_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0392 : BasePool := (.leaf ⟨((-2465, -7820, 1040), (7540,
    -2015, 2720), (-2320, 1760, 7735)), 2, 0,
    4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0393 : BasePool := (.leaf ⟨((7225, -3140, -2500), (-3860,
    -4025, -6100), (1100, 6500, -4985)), 2, 0, 7,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0394 : BasePool := (.node gPool6p41_pool41_part_0392
    gPool6p41_pool41_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0395 : BasePool := (.node gPool6p41_pool41_part_0391
    gPool6p41_pool41_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0396 : BasePool := (.node gPool6p41_pool41_part_0388
    gPool6p41_pool41_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0397 : BasePool := (.leaf ⟨((6815, 2780, 3760), (4060,
    -6815, -2320), (2320, 3760,
    -6985)), 2, 0, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0398 : BasePool := (.leaf ⟨((-185, -3380, -7540), (8060,
    -1735, 580), (-1820, -7340,
    3335)), 2, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0399 : BasePool := (.node gPool6p41_pool41_part_0397
    gPool6p41_pool41_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0400 : BasePool := (.leaf ⟨((265, 8200, -1000), (1000,
    -1025, -8140), (-8200, 140,
    -1025)), 2, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0401 : BasePool := (.leaf ⟨((-1015, -5080, -6440), (1160,
    6335, -5180), (8120, -1540,
    -65)), 2, 0, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0402 : BasePool := (.node gPool6p41_pool41_part_0400
    gPool6p41_pool41_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0403 : BasePool := (.node gPool6p41_pool41_part_0399
    gPool6p41_pool41_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0404 : BasePool := (.leaf ⟨((-8225, 800, -140), (-800,
    -7735, 2800), (140,
    2800, 7775)), 3, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0405 : BasePool := (.leaf ⟨((5345, 3760, 5060), (6160,
    -1705, -5240), (-1340, 7160,
    -3905)), 3, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0406 : BasePool := (.node gPool6p41_pool41_part_0404
    gPool6p41_pool41_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0407 : BasePool := (.leaf ⟨((-2465, 7820, -1040), (-7540,
    -2015, 2720), (2320,
    1760, 7735)), 3, 0, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0408 : BasePool := (.leaf ⟨((-1505, -4060, -7040), (2140,
    -7105, 3640), (-7840,
    -1160, 2345)), 3, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0409 : BasePool := (.node gPool6p41_pool41_part_0407
    gPool6p41_pool41_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0410 : BasePool := (.node gPool6p41_pool41_part_0406
    gPool6p41_pool41_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0411 : BasePool := (.node gPool6p41_pool41_part_0403
    gPool6p41_pool41_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0412 : BasePool := (.node gPool6p41_pool41_part_0396
    gPool6p41_pool41_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0413 : BasePool := (.leaf ⟨((-5695, 1240, 5860),
    (1960, -7255, 3440), (5660, 3760, 4705)), 4, 0, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0414 : BasePool := (.leaf ⟨((6265, 4100, 3500), (3500,
    -7175, 2140), (4100, -140, -7175)), 4, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0415 : BasePool := (.node gPool6p41_pool41_part_0413
    gPool6p41_pool41_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0416 : BasePool := (.leaf ⟨((-3385, -3380, -6740),
    (-4540, -4985, 4780), (-6020, 5660, 185)), 4, 0, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0417 : BasePool := (.leaf ⟨((3699, 1590, 7218), (7290,
    -2115, -3270), (1218, 7830, -2349)), 0, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0418 : BasePool := (.node gPool6p41_pool41_part_0416
    gPool6p41_pool41_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0419 : BasePool := (.node gPool6p41_pool41_part_0415
    gPool6p41_pool41_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0420 : BasePool := (.leaf ⟨((-4851, -990,
    6618), (6450, 1485, 4950), (-1782, 8070, -99)), 0, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0421 : BasePool := (.leaf ⟨((3699, -7290, 1218),
    (1590, 2115, 7830), (-7218, -3270, 2349)), 0, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0422 : BasePool := (.node gPool6p41_pool41_part_0420
    gPool6p41_pool41_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0423 : BasePool := (.leaf ⟨((2349, -3270, 7218),
    (-7830, -2115, 1590), (1218, -7290, -3699)), 0, 3, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0424 : BasePool := (.leaf ⟨((2115, -5310, -5970),
    (1758, -5715, 5706), (-7794, -2730, -333)), 0, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0425 : BasePool := (.node gPool6p41_pool41_part_0423
    gPool6p41_pool41_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0426 : BasePool := (.node gPool6p41_pool41_part_0422
    gPool6p41_pool41_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0427 : BasePool := (.node gPool6p41_pool41_part_0419
    gPool6p41_pool41_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0428 : BasePool := (.leaf ⟨((-2925, -4350, -6390),
    (-6786,
    -1827, 4350), (-3702, 6786, -2925)), 0, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0429 : BasePool := (.leaf ⟨((5085, 5370, 3690), (1494,
    -5517, 5970), (6342, -3006, -4365)), 0, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0430 : BasePool := (.node gPool6p41_pool41_part_0428
    gPool6p41_pool41_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0431 : BasePool := (.leaf ⟨((-7677, 1386, 2730), (2730,
    6435, 4410), (-1386, 4998, -6435)), 0, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0432 : BasePool := (.leaf ⟨((-1485, -7470, -3210), (2946,
    2547, -7290), (7578, -2454, 2205)), 0, 4, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0433 : BasePool := (.node gPool6p41_pool41_part_0431
    gPool6p41_pool41_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0434 : BasePool := (.node gPool6p41_pool41_part_0430
    gPool6p41_pool41_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0435 : BasePool := (.leaf ⟨((-3357, -1974, -7290),
    (-6390,
    4995, 1590), (4026, 6282, -3555)), 0, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0436 : BasePool := (.leaf ⟨((6051, -5418, -1530), (-2682,
    -4749, 6210), (-4950, -4050, -5235)), 0, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0437 : BasePool := (.node gPool6p41_pool41_part_0435
    gPool6p41_pool41_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0438 : BasePool := (.leaf ⟨((2349, 1218, -7830), (3618,
    7101, 2190), (7050, -4050, 1485)), 0, 4, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0439 : BasePool := (.leaf ⟨((1827, 4014, 6990), (4350,
    -6525, 2610), (6786, 3102, -3555)), 0, 4, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0440 : BasePool := (.node gPool6p41_pool41_part_0438
    gPool6p41_pool41_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0441 : BasePool := (.node gPool6p41_pool41_part_0437
    gPool6p41_pool41_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0442 : BasePool := (.node gPool6p41_pool41_part_0434
    gPool6p41_pool41_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0443 : BasePool := (.node gPool6p41_pool41_part_0427
    gPool6p41_pool41_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0444 : BasePool := (.node gPool6p41_pool41_part_0412
    gPool6p41_pool41_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0445 : BasePool := (.leaf ⟨((-3405, 1890, -7290), (-5886,
    4323, 3870), (4698,
    6786, -435)), 0, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0446 : BasePool := (.leaf ⟨((-3405, 5886, 4698), (-1890,
    4323, -6786), (-7290,
    -3870, -435)), 0, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0447 : BasePool := (.node gPool6p41_pool41_part_0445
    gPool6p41_pool41_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0448 : BasePool := (.leaf ⟨((6525, -1854, -4722), (4350,
    6003, 3654), (2610,
    -5370, 5715)), 0, 5, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0449 : BasePool := (.leaf ⟨((2925, 5478, 5454), (6390,
    -4995, 1590), (4350, 3654,
    -6003)), 0, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0450 : BasePool := (.node gPool6p41_pool41_part_0448
    gPool6p41_pool41_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0451 : BasePool := (.node gPool6p41_pool41_part_0447
    gPool6p41_pool41_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0452 : BasePool := (.leaf ⟨((915, -630, -8190), (-630,
    8211,
    -702), (8190,
    702, 861)), 0, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0453 : BasePool := (.leaf ⟨((5085, 834, 6462), (270,
    8163,
    -1266), (-6510, 990, 4995)),
    0, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0454 : BasePool := (.node gPool6p41_pool41_part_0452
    gPool6p41_pool41_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0455 : BasePool := (.leaf ⟨((4365, -6342, -3006), (-3690,
    -5085, 5370), (-5970, -1494,
    -5517)), 0, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0456 : BasePool := (.leaf ⟨((5085, -834, -6462), (-270,
    8163, -1266), (6510, 990, 4995)),
    0, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0457 : BasePool := (.node gPool6p41_pool41_part_0455
    gPool6p41_pool41_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0458 : BasePool := (.node gPool6p41_pool41_part_0454
    gPool6p41_pool41_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0459 : BasePool := (.node gPool6p41_pool41_part_0451
    gPool6p41_pool41_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0460 : BasePool := (.leaf ⟨((-1725, -6678, -4554), (6390,
    1725, -4950),
    (4950, -4554, 4803)), 0, 5, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0461 : BasePool := (.leaf ⟨((435, -1278, -8154), (-2610,
    7725, -1350),
    (7830, 2646, 3)), 0, 5, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0462 : BasePool := (.node gPool6p41_pool41_part_0460
    gPool6p41_pool41_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0463 : BasePool := (.leaf ⟨((5715, -3654, -4722), (-5370,
    -6003, -1854),
    (-2610, 4350, -6525)), 0, 5, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0464 : BasePool := (.leaf ⟨((-1485, 7902, -1914), (-2190,
    1485, 7830),
    (7830, 1914, 1827)), 0, 5, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0465 : BasePool := (.node gPool6p41_pool41_part_0463
    gPool6p41_pool41_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0466 : BasePool := (.node gPool6p41_pool41_part_0462
    gPool6p41_pool41_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0467 : BasePool := (.leaf ⟨((-435, 8082, 1674), (2610,
    1725,
    -7650), (-7830, 126, -2643)), 0, 6, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0468 : BasePool := (.leaf ⟨((-1505, -1040, -8060),
    (-5824,
    5855,
    332), (5668, 5740, -1799)), 1, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0469 : BasePool := (.node gPool6p41_pool41_part_0467
    gPool6p41_pool41_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0470 : BasePool := (.leaf ⟨((1865, 3440, 7280), (-1264,
    -7255,
    3752), (7952, -1960, -1111)), 1, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0471 : BasePool := (.leaf ⟨((-6817, 1040, 4556), (-4640,
    -2465,
    -6380), (556, -7820, 2617)), 1, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0472 : BasePool := (.node gPool6p41_pool41_part_0470
    gPool6p41_pool41_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0473 : BasePool := (.node gPool6p41_pool41_part_0469
    gPool6p41_pool41_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0474 : BasePool := (.node gPool6p41_pool41_part_0466
    gPool6p41_pool41_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0475 : BasePool := (.node gPool6p41_pool41_part_0459
    gPool6p41_pool41_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0476 : BasePool := (.leaf ⟨((4777,
    -1040, 6664), (2800, 7735, -800), (-6136, 2720, 4823)), 1, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0477 : BasePool := (.leaf ⟨((-6313, 2360,
    4784), (-4280, -6665, -2360), (3184, -4280, 6313)), 1, 3, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0478 : BasePool := (.node gPool6p41_pool41_part_0476
    gPool6p41_pool41_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0479 : BasePool := (.leaf ⟨((-5303,
    5104, 3760), (-496, 4553, -6880), (-6320, -4640, -2615)), 1, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0480 : BasePool := (.leaf ⟨((5887, 4084,
    4120), (-5684, 2887, 5260), (1160, -6580, 4865)), 1, 4, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0481 : BasePool := (.node gPool6p41_pool41_part_0479
    gPool6p41_pool41_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0482 : BasePool := (.node gPool6p41_pool41_part_0478
    gPool6p41_pool41_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0483 : BasePool := (.leaf ⟨((2695, -6860, -3740), (-7052,
    -3839, 1960), (-3364, 2552, -7105)), 1, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0484 : BasePool := (.leaf ⟨((-1961, -4952, -6320), (5800,
    3625, -4640), (5552, -5536, 2615)), 1, 4, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0485 : BasePool := (.node gPool6p41_pool41_part_0483
    gPool6p41_pool41_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0486 : BasePool := (.leaf ⟨((377, -8236, -580), (7636,
    127,
    3160), (-3140, -680, 7615)), 1, 4, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0487 : BasePool := (.leaf ⟨((-6689, -848, 4780), (160,
    8095,
    1660), (-4852, 1436, -6535)), 1, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0488 : BasePool := (.node gPool6p41_pool41_part_0486
    gPool6p41_pool41_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0489 : BasePool := (.node gPool6p41_pool41_part_0485
    gPool6p41_pool41_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0490 : BasePool := (.node gPool6p41_pool41_part_0482
    gPool6p41_pool41_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0491 : BasePool := (.leaf ⟨((-2335, 6980, -3760), (-3940,
    -4423, -5764), (-6880, 164, 4577)), 1, 5,
    3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0492 : BasePool := (.leaf ⟨((8095, -1616, 412), (160,
    2785,
    7780), (-1660, -7612, 2759)), 1, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0493 : BasePool := (.node gPool6p41_pool41_part_0491
    gPool6p41_pool41_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0494 : BasePool := (.leaf ⟨((1015, 5800, 5800), (-6680,
    -2807, 3976), (4760, -5176, 4343)), 1, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0495 : BasePool := (.leaf ⟨((2785, 6556, 4192), (-4540,
    4985, -4780), (-6320, -692, 5281)), 1, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0496 : BasePool := (.node gPool6p41_pool41_part_0494
    gPool6p41_pool41_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0497 : BasePool := (.node gPool6p41_pool41_part_0493
    gPool6p41_pool41_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0498 : BasePool := (.leaf ⟨((-641, -812, -8200), (-5740,
    5945, -140), (5912, 5684, -1025)), 2, 4,
    1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0499 : BasePool := (.leaf ⟨((-1537, 116, -8120), (-116,
    8263, 140), (8120, 140, -1535)), 2, 4, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0500 : BasePool := (.node gPool6p41_pool41_part_0498
    gPool6p41_pool41_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0501 : BasePool := (.leaf ⟨((-6713, -116, 4820), (-3316,
    -5887, -4760), (3500, -5800, 4735)), 2, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0502 : BasePool := (.leaf ⟨((-3871, -7072, -1820),
    (-1040,
    -1505, 8060), (-7228, 4004, -185)), 2, 4, 10,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0503 : BasePool := (.node gPool6p41_pool41_part_0501
    gPool6p41_pool41_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0504 : BasePool := (.node gPool6p41_pool41_part_0500
    gPool6p41_pool41_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0505 : BasePool := (.node gPool6p41_pool41_part_0497
    gPool6p41_pool41_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0506 : BasePool := (.node gPool6p41_pool41_part_0490
    gPool6p41_pool41_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0507 : BasePool := (.node gPool6p41_pool41_part_0475
    gPool6p41_pool41_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0508 : BasePool := (.node gPool6p41_pool41_part_0444
    gPool6p41_pool41_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0509 : BasePool := (.node gPool6p41_pool41_part_0381
    gPool6p41_pool41_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p41_pool41_part_0510 : BasePool := (.node gPool6p41_pool41_part_0254
    gPool6p41_pool41_part_0509)

/-- Generated certificate root. -/
noncomputable def pool41 : BasePool := gPool6p41_pool41_part_0510

theorem pool41_ok : poolValid 19 29 dirs19 dirs29 pool41 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
