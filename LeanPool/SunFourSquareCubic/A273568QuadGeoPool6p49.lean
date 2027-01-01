/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p49 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool49` for the quad geo pool6p49 case. -/
noncomputable abbrev gPool6p49_pool49_part_0000 : BasePool := (.leaf ⟨((8095, -1660, -160), (-412,
    -2759, 7780), (-1616, -7612, -2785)), 4, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0001 : BasePool := (.leaf ⟨((-7519, 592, -3380), (-2720,
    3935, 6740), (2092, 7244, -3385)), 4, 4, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0002 : BasePool := (.node gPool6p49_pool49_part_0000
    gPool6p49_pool49_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0003 : BasePool := (.leaf ⟨((1375, 3788, -7216), (6700,
    3641, 3188), (4640, -6380, -2465)), 4, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0004 : BasePool := (.leaf ⟨((-4535, -6784, -1312), (-640,
    1975,
    -8000), (6880, -4288, -1609)), 4, 5, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0005 : BasePool := (.node gPool6p49_pool49_part_0003
    gPool6p49_pool49_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0006 : BasePool := (.node gPool6p49_pool49_part_0002
    gPool6p49_pool49_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0007 : BasePool := (.leaf ⟨((-1485, -3210, 7470),
    (7578, 2205, 2454), (-2946, 7290, 2547)), 0, 2, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0008 : BasePool := (.leaf ⟨((-3357, 4626, 5970), (-4350,
    -6525, 2610), (6174, -2082, 5085)), 0, 4, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0009 : BasePool := (.node gPool6p49_pool49_part_0007
    gPool6p49_pool49_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0010 : BasePool := (.leaf ⟨((5369, 892, 6220), (-1540,
    -7745, 2440), (6092, -2744, -4865)), 4, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0011 : BasePool := (.leaf ⟨((3655, -5860, 4540), (-7060,
    -4295, 140), (2260, -3940, -6905)), 3, 0, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0012 : BasePool := (.node gPool6p49_pool49_part_0010
    gPool6p49_pool49_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0013 : BasePool := (.node gPool6p49_pool49_part_0009
    gPool6p49_pool49_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0014 : BasePool := (.node gPool6p49_pool49_part_0006
    gPool6p49_pool49_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0015 : BasePool := (.leaf ⟨((-4865,
    6680, -140), (-1160, -1015, -8120), (-6580, -4760, 1535)), 3, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0016 : BasePool := (.leaf ⟨((6215,
    5380, -860), (5260, -6265, -1180), (-1420, 340, -8135)), 4, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0017 : BasePool := (.node gPool6p49_pool49_part_0015
    gPool6p49_pool49_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0018 : BasePool := (.leaf ⟨((4735, -4820, -4760), (6740,
    3935, 2720), (680, -5440, 6185)), 1, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0019 : BasePool := (.leaf ⟨((-5085, 2610, -5970), (-3690,
    -7395, -90), (-5370, 2610, 5715)), 0, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0020 : BasePool := (.node gPool6p49_pool49_part_0018
    gPool6p49_pool49_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0021 : BasePool := (.node gPool6p49_pool49_part_0017
    gPool6p49_pool49_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0022 : BasePool := (.leaf ⟨((-8225, -640, -500), (640,
    -1975, -8000), (500, -8000, 2015)), 3, 0, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0023 : BasePool := (.leaf ⟨((-2835, -4230, 6510), (-294,
    -6867, -4590), (7758, -1806, 2205)), 0, 1, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0024 : BasePool := (.node gPool6p49_pool49_part_0022
    gPool6p49_pool49_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0025 : BasePool := (.leaf ⟨((-4995, -6210, 2190), (-5106,
    1917, -6210), (4158, -5106, -4995)), 0, 1, 19,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0026 : BasePool := (.leaf ⟨((8205, 846, -522), (-990,
    7347,
    -3654), (90, 3690, 7395)), 0, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0027 : BasePool := (.node gPool6p49_pool49_part_0025
    gPool6p49_pool49_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0028 : BasePool := (.node gPool6p49_pool49_part_0024
    gPool6p49_pool49_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0029 : BasePool := (.node gPool6p49_pool49_part_0021
    gPool6p49_pool49_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0030 : BasePool := (.node gPool6p49_pool49_part_0014
    gPool6p49_pool49_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0031 : BasePool := (.leaf ⟨((5085, -5670, -3210), (5370,
    1341, 6138), (-3690, -5862,
    4509)), 0, 5, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0032 : BasePool := (.leaf ⟨((2925, 7314, -2502), (-7650,
    3123, 186), (1110, 2250, 7875)),
    0, 6, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0033 : BasePool := (.node gPool6p49_pool49_part_0031
    gPool6p49_pool49_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0034 : BasePool := (.leaf ⟨((7155, 4134, -162), (3510,
    -6237, -4134), (-2190, 3510,
    -7155)), 0, 6, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0035 : BasePool := (.leaf ⟨((-5715, -5970, -90), (-5310,
    5139, -3702), (2730, -2502,
    -7389)), 0, 6, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0036 : BasePool := (.node gPool6p49_pool49_part_0034
    gPool6p49_pool49_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0037 : BasePool := (.node gPool6p49_pool49_part_0033
    gPool6p49_pool49_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0038 : BasePool := (.leaf ⟨((-5897, -5720, 904), (-1000,
    -265, -8200),
    (5704, -5960, -503)), 1, 2, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0039 : BasePool := (.leaf ⟨((5945, -5740, 140), (5684,
    5855,
    -1312), (812,
    1040, 8159)), 1, 3, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0040 : BasePool := (.node gPool6p49_pool49_part_0038
    gPool6p49_pool49_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0041 : BasePool := (.leaf ⟨((2615, 6320, 4640), (3760,
    -5303, 5104), (6880,
    496, -4553)), 1, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0042 : BasePool := (.leaf ⟨((7735, -2320, 1760), (1552,
    7511, 3080), (-2464, -2552,
    7465)), 4, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0043 : BasePool := (.node gPool6p49_pool49_part_0041
    gPool6p49_pool49_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0044 : BasePool := (.node gPool6p49_pool49_part_0040
    gPool6p49_pool49_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0045 : BasePool := (.node gPool6p49_pool49_part_0037
    gPool6p49_pool49_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0046 : BasePool := (.leaf ⟨((2887, -4084, -6580), (5684,
    5887,
    -1160), (5260, -4120, 4865)), 4, 1, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0047 : BasePool := (.leaf ⟨((2425, 5300, -5860), (4628,
    -5921,
    -3440), (-6404, -2272, -4705)), 4, 1, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0048 : BasePool := (.node gPool6p49_pool49_part_0046
    gPool6p49_pool49_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0049 : BasePool := (.leaf ⟨((-3103, 4060, 6496), (-7420,
    -3335, -1460), (1904, -6380, 4897)), 4, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0050 : BasePool := (.leaf ⟨((1345, 8060, -1240), (-3844,
    1735,
    7108), (7192, -580, 4031)), 4, 2, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0051 : BasePool := (.node gPool6p49_pool49_part_0049
    gPool6p49_pool49_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0052 : BasePool := (.node gPool6p49_pool49_part_0048
    gPool6p49_pool49_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0053 : BasePool := (.leaf ⟨((-5887, 4120, 4084), (1160,
    -4865, 6580), (5684, 5260, 2887)), 4, 2, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0054 : BasePool := (.leaf ⟨((7073, 3760, -2036), (3200,
    -7265,
    -2300), (-2836, 1180, -7673)), 4, 2, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0055 : BasePool := (.node gPool6p49_pool49_part_0053
    gPool6p49_pool49_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0056 : BasePool := (.leaf ⟨((-6215, -5260, -1420), (3916,
    -2815, -6712), (3788, -5720, 4609)), 4, 2, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0057 : BasePool := (.leaf ⟨((6359, -5120, 1288), (-4288,
    -6185, -3416), (3080, 1960, -7415)), 4, 3, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0058 : BasePool := (.node gPool6p49_pool49_part_0056
    gPool6p49_pool49_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0059 : BasePool := (.node gPool6p49_pool49_part_0055
    gPool6p49_pool49_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0060 : BasePool := (.node gPool6p49_pool49_part_0052
    gPool6p49_pool49_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0061 : BasePool := (.node gPool6p49_pool49_part_0045
    gPool6p49_pool49_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0062 : BasePool := (.node gPool6p49_pool49_part_0030
    gPool6p49_pool49_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0063 : BasePool := (.leaf ⟨((4735, 2540, -6280), (2836,
    6215, 4652), (6152, -4820, 2689)), 4, 3, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0064 : BasePool := (.leaf ⟨((-3641, 3788, 6380), (6700,
    -1375, 4640), (3188, 7216, -2465)), 4, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0065 : BasePool := (.node gPool6p49_pool49_part_0063
    gPool6p49_pool49_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0066 : BasePool := (.leaf ⟨((-4897, -1904, -6380), (6496,
    -3103, -4060), (-1460, -7420, 3335)), 4, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0067 : BasePool := (.leaf ⟨((2785, -4192, -6556), (6320,
    5281, -692), (4540, -4780, 4985)), 4, 5, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0068 : BasePool := (.node gPool6p49_pool49_part_0066
    gPool6p49_pool49_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0069 : BasePool := (.node gPool6p49_pool49_part_0065
    gPool6p49_pool49_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0070 : BasePool := (.leaf ⟨((5215, -5488, -3316), (5120,
    991, 6412), (-3860, -6100, 4025)), 4, 6, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0071 : BasePool := (.leaf ⟨((673, -8140, 1264), (6740,
    -185,
    -4780), (4736, 1420, 6623)), 3, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0072 : BasePool := (.node gPool6p49_pool49_part_0070
    gPool6p49_pool49_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0073 : BasePool := (.leaf ⟨((-6583, -4640, -1856), (4640,
    -4535, -5120), (1856, -5120, 6217)), 4, 3, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0074 : BasePool := (.leaf ⟨((-1485, -990, 8070), (6558,
    -4995, 594), (4806, 6510, 1683)), 0, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0075 : BasePool := (.node gPool6p49_pool49_part_0073
    gPool6p49_pool49_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0076 : BasePool := (.node gPool6p49_pool49_part_0072
    gPool6p49_pool49_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0077 : BasePool := (.node gPool6p49_pool49_part_0069
    gPool6p49_pool49_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0078 : BasePool := (.leaf ⟨((2465, 4640, 6380), (-3536,
    6625, -3452), (-7052, -1700, 3961)),
    1, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0079 : BasePool := (.leaf ⟨((-6881, 800, -4508), (-592,
    -8225, -556), (-4540, -140, 6905)), 3, 2,
    17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0080 : BasePool := (.node gPool6p49_pool49_part_0078
    gPool6p49_pool49_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0081 : BasePool := (.leaf ⟨((2349, -7830, 1218), (-7050,
    -1485, 4050), (-3618, -2190, -7101)),
    0, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0082 : BasePool := (.leaf ⟨((-7875, 2238, 1134), (1890,
    2835, 7530), (1650, 7434, -3213)), 0, 5,
    15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0083 : BasePool := (.node gPool6p49_pool49_part_0081
    gPool6p49_pool49_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0084 : BasePool := (.node gPool6p49_pool49_part_0080
    gPool6p49_pool49_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0085 : BasePool := (.leaf ⟨((2925, -7314, 2502), (7650,
    3123, 186), (-1110, 2250,
    7875)), 0, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0086 : BasePool := (.leaf ⟨((-2233, 4060, -6844), (-1340,
    6815, 4480), (7844, 2320,
    -1183)), 3, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0087 : BasePool := (.node gPool6p49_pool49_part_0085
    gPool6p49_pool49_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0088 : BasePool := (.leaf ⟨((-1985, -5860, 5480), (6236,
    2425, 4852), (-5048,
    5300, 3839)), 4, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0089 : BasePool := (.leaf ⟨((-3625, -4640, 5800), (-640,
    6625, 4900), (-7400, 1700,
    -3265)), 4, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0090 : BasePool := (.node gPool6p49_pool49_part_0088
    gPool6p49_pool49_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0091 : BasePool := (.node gPool6p49_pool49_part_0087
    gPool6p49_pool49_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0092 : BasePool := (.node gPool6p49_pool49_part_0084
    gPool6p49_pool49_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0093 : BasePool := (.node gPool6p49_pool49_part_0077
    gPool6p49_pool49_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0094 : BasePool := (.leaf ⟨((-435, 2610, 7830), (3870,
    -6861, 2502), (7290, 3798, -861)), 0, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0095 : BasePool := (.leaf ⟨((915, 6930, 4410), (-6930,
    -1731,
    4158), (4410, -4158, 5619)), 0, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0096 : BasePool := (.node gPool6p49_pool49_part_0094
    gPool6p49_pool49_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0097 : BasePool := (.leaf ⟨((2465, -7760, 1420), (4640,
    223,
    -6836), (6380, 2836, 4423)), 4, 5, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0098 : BasePool := (.leaf ⟨((-5795, 2090, -5510), (-5890,
    -1805,
    5510), (190, 7790, 2755)), 3, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0099 : BasePool := (.node gPool6p49_pool49_part_0097
    gPool6p49_pool49_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0100 : BasePool := (.node gPool6p49_pool49_part_0096
    gPool6p49_pool49_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0101 : BasePool := (.leaf ⟨((-3629, -5890, 4522), (-4978,
    -1805, -6346), (5510, -5510, -2755)), 3, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0102 : BasePool := (.leaf ⟨((5695, -1240, 5860), (1960,
    -7255,
    -3440), (5660, 3760, -4705)), 3, 0, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0103 : BasePool := (.node gPool6p49_pool49_part_0101
    gPool6p49_pool49_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0104 : BasePool := (.leaf ⟨((-915, 7686, 2898), (-630,
    -2973,
    7686), (8190, 630, 915)), 0, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0105 : BasePool := (.leaf ⟨((-915, -7686, -2898), (630,
    -2973, 7686),
    (-8190, 630, 915)), 0, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0106 : BasePool := (.node gPool6p49_pool49_part_0104
    gPool6p49_pool49_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0107 : BasePool := (.node gPool6p49_pool49_part_0103
    gPool6p49_pool49_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0108 : BasePool := (.node gPool6p49_pool49_part_0100
    gPool6p49_pool49_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0109 : BasePool := (.leaf ⟨((-6185, 2720, -4760),
    (-5440, -3935, 4820), (-680, 6740, 4735)), 3, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0110 : BasePool := (.leaf ⟨((-7255, 1240, -3760), (1960,
    -5695, -5660), (-3440, -5860, 4705)), 3, 0, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0111 : BasePool := (.node gPool6p49_pool49_part_0109
    gPool6p49_pool49_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0112 : BasePool := (.leaf ⟨((2785, -7120, 3140),
    (3440, -1865, -7280), (6980, 3760, 2335)), 4, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0113 : BasePool := (.leaf ⟨((7875, 1650, -1890), (2466,
    -6237, 4830), (-462, -5166, -6435)), 0, 1, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0114 : BasePool := (.node gPool6p49_pool49_part_0112
    gPool6p49_pool49_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0115 : BasePool := (.node gPool6p49_pool49_part_0111
    gPool6p49_pool49_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0116 : BasePool := (.leaf ⟨((-6579, -3690,
    3378), (-1110, -4365, -6930), (4878, -5970, 2979)), 0, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0117 : BasePool := (.leaf ⟨((-6525, -1110,
    -4950), (4698, -4365, -5214), (-1914, -6930, 4077)), 0, 3, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0118 : BasePool := (.node gPool6p49_pool49_part_0116
    gPool6p49_pool49_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0119 : BasePool := (.leaf ⟨((7725,
    -2250, 1890), (-2934, -5613, 5310), (-162, -5634, -6045)), 0, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0120 : BasePool := (.leaf ⟨((1677,
    -6786, 4410), (-7470, 435, 3510), (-3114, -4698, -6045)), 0, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0121 : BasePool := (.node gPool6p49_pool49_part_0119
    gPool6p49_pool49_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0122 : BasePool := (.node gPool6p49_pool49_part_0118
    gPool6p49_pool49_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0123 : BasePool := (.node gPool6p49_pool49_part_0115
    gPool6p49_pool49_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0124 : BasePool := (.node gPool6p49_pool49_part_0108
    gPool6p49_pool49_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0125 : BasePool := (.node gPool6p49_pool49_part_0093
    gPool6p49_pool49_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0126 : BasePool := (.node gPool6p49_pool49_part_0062
    gPool6p49_pool49_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0127 : BasePool := (.leaf ⟨((-3885, 7074, -1782), (270,
    2157, 7974), (7290, 3690,
    -1245)), 0, 6, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0128 : BasePool := (.leaf ⟨((263, 1700, 8084), (7580,
    -3265,
    440), (3284, 7400, -1663)),
    1, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0129 : BasePool := (.node gPool6p49_pool49_part_0127
    gPool6p49_pool49_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0130 : BasePool := (.leaf ⟨((-959, 6520, -4988), (3512,
    4865, 5684), (7420, -1460,
    -3335)), 1, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0131 : BasePool := (.leaf ⟨((-7105, -1960, 3740), (3944,
    -5695, 4508), (1508, 5660, 5831)),
    1, 3, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0132 : BasePool := (.node gPool6p49_pool49_part_0130
    gPool6p49_pool49_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0133 : BasePool := (.node gPool6p49_pool49_part_0129
    gPool6p49_pool49_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0134 : BasePool := (.leaf ⟨((5825, -5800, 860), (4808,
    4031,
    -5380), (3356, 4292,
    6215)), 1, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0135 : BasePool := (.leaf ⟨((2519, 7808, -1000), (3200,
    -1975, -7360), (-7192, 1856,
    -3625)), 1, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0136 : BasePool := (.node gPool6p49_pool49_part_0134
    gPool6p49_pool49_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0137 : BasePool := (.leaf ⟨((2015, 2720, -7540), (-5200,
    -5473, -3364), (-6100,
    5564, 377)), 1, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0138 : BasePool := (.leaf ⟨((2041, 7988, 580), (-6700,
    1375,
    4640), (4388, -1616,
    6815)), 3, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0139 : BasePool := (.node gPool6p49_pool49_part_0137
    gPool6p49_pool49_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0140 : BasePool := (.node gPool6p49_pool49_part_0136
    gPool6p49_pool49_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0141 : BasePool := (.node gPool6p49_pool49_part_0133
    gPool6p49_pool49_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0142 : BasePool := (.leaf ⟨((-6905, 4460, -860), (2668,
    5249, 5800),
    (3676, 4568, -5825)), 3, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0143 : BasePool := (.leaf ⟨((6905, -860, 4460), (-1532,
    7199, 3760), (-4276,
    -3968, 5855)), 3, 1, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0144 : BasePool := (.node gPool6p49_pool49_part_0142
    gPool6p49_pool49_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0145 : BasePool := (.leaf ⟨((4553, 2320, -6496), (-2800,
    7735, 800), (6304,
    1760, 5047)), 3, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0146 : BasePool := (.leaf ⟨((-1025, -8140, 1000), (-6644,
    1415, 4708), (-4808, -220,
    -6719)), 3, 2, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0147 : BasePool := (.node gPool6p49_pool49_part_0145
    gPool6p49_pool49_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0148 : BasePool := (.node gPool6p49_pool49_part_0144
    gPool6p49_pool49_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0149 : BasePool := (.leaf ⟨((-4705, -5660, -3760), (764,
    -4985, 6548),
    (-6752, 3380, 3361)), 3, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0150 : BasePool := (.leaf ⟨((-3625, 7360, -1000), (-7424,
    -3625, 232), (-232,
    1000, 8201)), 3, 3, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0151 : BasePool := (.node gPool6p49_pool49_part_0149
    gPool6p49_pool49_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0152 : BasePool := (.leaf ⟨((-2689, -4820, 6152), (-4652,
    6215, 2836),
    (-6280, -2540, -4735)), 3, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0153 : BasePool := (.leaf ⟨((2785, 1760, -7580), (7664,
    -2015, 2348),
    (-1348, -7820, -2311)), 3, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0154 : BasePool := (.node gPool6p49_pool49_part_0152
    gPool6p49_pool49_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0155 : BasePool := (.node gPool6p49_pool49_part_0151
    gPool6p49_pool49_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0156 : BasePool := (.node gPool6p49_pool49_part_0148
    gPool6p49_pool49_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0157 : BasePool := (.node gPool6p49_pool49_part_0141
    gPool6p49_pool49_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0158 : BasePool := (.leaf ⟨((-5545, -1040,
    -6040), (1616, -8105, -88), (-5912, -1240, 5641)), 3, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0159 : BasePool := (.leaf ⟨((-6623, -1420,
    4736), (-4780, -185, -6740), (1264, -8140, -673)), 4, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0160 : BasePool := (.node gPool6p49_pool49_part_0158
    gPool6p49_pool49_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0161 : BasePool := (.leaf ⟨((4423,
    -6700, 1964), (-500, 2015, 8000), (-6964, -4400, 673)), 4, 2, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0162 : BasePool := (.leaf ⟨((-1015, -1160,
    -8120), (7816, 2345, -1312), (2488, -7840, 809)), 4, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0163 : BasePool := (.node gPool6p49_pool49_part_0161
    gPool6p49_pool49_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0164 : BasePool := (.node gPool6p49_pool49_part_0160
    gPool6p49_pool49_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0165 : BasePool := (.leaf ⟨((-6535, 1540, -4820), (-4036,
    -6335, 3448), (-3052, 5080, 5761)), 4, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0166 : BasePool := (.leaf ⟨((-319, -8120, -1508), (8008,
    65,
    -2044), (2020, -1540, 7865)), 4, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0167 : BasePool := (.node gPool6p49_pool49_part_0165
    gPool6p49_pool49_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0168 : BasePool := (.leaf ⟨((6919, 3620, 2708), (-4292,
    6815, 1856), (-1420, -2960, 7585)), 4, 3, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0169 : BasePool := (.leaf ⟨((-5335, -5408, 3256), (-2080,
    -2519, -7592), (5960, -5720, 265)), 4, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0170 : BasePool := (.node gPool6p49_pool49_part_0168
    gPool6p49_pool49_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0171 : BasePool := (.node gPool6p49_pool49_part_0167
    gPool6p49_pool49_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0172 : BasePool := (.node gPool6p49_pool49_part_0164
    gPool6p49_pool49_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0173 : BasePool := (.leaf ⟨((3385, 3380, 6740), (7540,
    -1537, -3016), (20, 7384, -3713)), 4, 5, 16,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0174 : BasePool := (.leaf ⟨((4735, 2540, -6280), (-6700,
    2887, -3884), (1000, 7316, 3713)), 4, 5, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0175 : BasePool := (.node gPool6p49_pool49_part_0173
    gPool6p49_pool49_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0176 : BasePool := (.leaf ⟨((-6335, -3448, -4036),
    (-5080,
    5761, 3052), (1540, 4820, -6535)), 4, 6, 3,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0177 : BasePool := (.leaf ⟨((-2887, -5260, 5684), (6580,
    -4865, -1160), (4084, 4120, 5887)), 1, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0178 : BasePool := (.node gPool6p49_pool49_part_0176
    gPool6p49_pool49_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0179 : BasePool := (.node gPool6p49_pool49_part_0175
    gPool6p49_pool49_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0180 : BasePool := (.leaf ⟨((5545, -4208, 4456), (3760,
    7081, 2008), (-4840, 680, 6665)), 1, 5, 9,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0181 : BasePool := (.leaf ⟨((3583, 7400, 844), (-5480,
    1985,
    5860), (5044, -3100, 5767)), 3, 2, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0182 : BasePool := (.node gPool6p49_pool49_part_0180
    gPool6p49_pool49_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0183 : BasePool := (.leaf ⟨((-2569, 3160, 7192), (5992,
    -4105, 3944), (5080, 6440, -1015)), 4, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0184 : BasePool := (.leaf ⟨((2755, -190, -7790), (5510,
    -5795, 2090), (-5510, -5890, -1805)), 3, 0, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0185 : BasePool := (.node gPool6p49_pool49_part_0183
    gPool6p49_pool49_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0186 : BasePool := (.node gPool6p49_pool49_part_0182
    gPool6p49_pool49_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0187 : BasePool := (.node gPool6p49_pool49_part_0179
    gPool6p49_pool49_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0188 : BasePool := (.node gPool6p49_pool49_part_0172
    gPool6p49_pool49_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0189 : BasePool := (.node gPool6p49_pool49_part_0157
    gPool6p49_pool49_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0190 : BasePool := (.leaf ⟨((1501, -1330, 8018), (2318,
    7885, 874), (-7790,
    2090, 1805)), 4, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0191 : BasePool := (.leaf ⟨((-1485, -6558, -4806), (-990,
    4995, -6510), (8070, -594,
    -1683)), 0, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0192 : BasePool := (.node gPool6p49_pool49_part_0190
    gPool6p49_pool49_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0193 : BasePool := (.leaf ⟨((-7295, -440, -3860), (3704,
    -3265, -6628), (-1172,
    -7580, 3079)), 1, 2, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0194 : BasePool := (.leaf ⟨((-2345, -3776, -6968), (7040,
    2345, -3640), (3640,
    -6968, 2551)), 1, 5, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0195 : BasePool := (.node gPool6p49_pool49_part_0193
    gPool6p49_pool49_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0196 : BasePool := (.node gPool6p49_pool49_part_0192
    gPool6p49_pool49_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0197 : BasePool := (.leaf ⟨((-2425, -5300, -5860), (4628,
    -5921,
    3440), (-6404, -2272, 4705)), 3, 1, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0198 : BasePool := (.leaf ⟨((-3071, -6328, -4340), (3080,
    3265,
    -6940), (7028, -4196, 1145)), 3, 1, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0199 : BasePool := (.node gPool6p49_pool49_part_0197
    gPool6p49_pool49_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0200 : BasePool := (.leaf ⟨((4319, -7040, 308), (-2992,
    -1505, 7556), (-6380, -4060, -3335)), 3, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0201 : BasePool := (.leaf ⟨((-1375, -6860, 4400), (-5204,
    -2695, -5828), (6272, -3740, -3871)), 3, 3, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0202 : BasePool := (.node gPool6p49_pool49_part_0200
    gPool6p49_pool49_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0203 : BasePool := (.node gPool6p49_pool49_part_0199
    gPool6p49_pool49_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0204 : BasePool := (.node gPool6p49_pool49_part_0196
    gPool6p49_pool49_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0205 : BasePool := (.leaf ⟨((7295,
    -440, -3860), (-88, 8191, -1100), (3884, 1012, 7225)), 4, 1, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0206 : BasePool := (.leaf ⟨((-2111, -6748,
    4280), (-6500, 4025, 3140), (-4648, -2564, -6335)), 4, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0207 : BasePool := (.node gPool6p49_pool49_part_0205
    gPool6p49_pool49_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0208 : BasePool := (.leaf ⟨((5249,
    -4460, -4568), (-2668, -6905, 3676), (-5800, -860, -5825)), 4, 2, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0209 : BasePool := (.leaf ⟨((-7105,
    1960, -3740), (-3944, -5695, 4508), (-1508, 5660, 5831)), 4, 2, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0210 : BasePool := (.node gPool6p49_pool49_part_0208
    gPool6p49_pool49_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0211 : BasePool := (.node gPool6p49_pool49_part_0207
    gPool6p49_pool49_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0212 : BasePool := (.leaf ⟨((6061, -4750, 3002), (1102,
    -3325, -7486), (5510, 5890, -1805)), 4, 3, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0213 : BasePool := (.leaf ⟨((6525, 1350, -4890), (-2610,
    7725, -1350), (4350, 2610, 6525)), 0, 0, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0214 : BasePool := (.node gPool6p49_pool49_part_0212
    gPool6p49_pool49_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0215 : BasePool := (.leaf ⟨((7175, 140, 4100), (2140,
    -7175,
    -3500), (3500, 4100, -6265)), 1, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0216 : BasePool := (.leaf ⟨((-6985, 3760, -2320), (2320,
    6815, 4060), (3760, 2780, -6815)), 3, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0217 : BasePool := (.node gPool6p49_pool49_part_0215
    gPool6p49_pool49_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0218 : BasePool := (.node gPool6p49_pool49_part_0214
    gPool6p49_pool49_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0219 : BasePool := (.node gPool6p49_pool49_part_0211
    gPool6p49_pool49_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0220 : BasePool := (.node gPool6p49_pool49_part_0204
    gPool6p49_pool49_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0221 : BasePool := (.leaf ⟨((-5215, 640, -6380), (-5120,
    4535, 4640), (3860, 6880, -2465)),
    4, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0222 : BasePool := (.leaf ⟨((6335, 1540, 5080), (5180,
    -65,
    -6440), (-1160, 8120, -1015)), 4, 0,
    17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0223 : BasePool := (.node gPool6p49_pool49_part_0221
    gPool6p49_pool49_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0224 : BasePool := (.leaf ⟨((-1827, 7830, -1914), (1914,
    -1485, -7902), (-7830, -2190, -1485)),
    0, 3, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0225 : BasePool := (.leaf ⟨((6525, -1350, 4890), (2610,
    7725, -1350), (-4350, 2610, 6525)), 0, 0,
    13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0226 : BasePool := (.node gPool6p49_pool49_part_0224
    gPool6p49_pool49_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0227 : BasePool := (.node gPool6p49_pool49_part_0223
    gPool6p49_pool49_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0228 : BasePool := (.leaf ⟨((-1735, -3380, 7340), (-8060,
    185, -1820), (580, -7540,
    -3335)), 3, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0229 : BasePool := (.leaf ⟨((-5945, -4060, -4060),
    (-5740,
    4345, 4060), (140, 5740,
    -5945)), 4, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0230 : BasePool := (.node gPool6p49_pool49_part_0228
    gPool6p49_pool49_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0231 : BasePool := (.leaf ⟨((861, -702, 8190), (702,
    8211,
    630), (-8190, 630,
    915)), 0, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0232 : BasePool := (.leaf ⟨((6525, -2610, -4350), (-3102,
    3555, -6786), (4014, 6990,
    1827)), 0, 2, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0233 : BasePool := (.node gPool6p49_pool49_part_0231
    gPool6p49_pool49_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0234 : BasePool := (.node gPool6p49_pool49_part_0230
    gPool6p49_pool49_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0235 : BasePool := (.node gPool6p49_pool49_part_0227
    gPool6p49_pool49_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0236 : BasePool := (.leaf ⟨((-4995, 5478, -3654), (-6390,
    -2925,
    4350), (1590, 5454, 6003)), 0, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0237 : BasePool := (.leaf ⟨((-5715, -1758, -5706), (5310,
    2115, -5970),
    (2730, -7794, -333)), 0, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0238 : BasePool := (.node gPool6p49_pool49_part_0236
    gPool6p49_pool49_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0239 : BasePool := (.leaf ⟨((6525, -2610, 4350), (4722,
    5715,
    -3654), (-1854, 5370, 6003)), 0, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0240 : BasePool := (.leaf ⟨((7347, 990, 3654), (-846,
    8205,
    -522),
    (-3690, 90, 7395)), 0, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0241 : BasePool := (.node gPool6p49_pool49_part_0239
    gPool6p49_pool49_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0242 : BasePool := (.node gPool6p49_pool49_part_0238
    gPool6p49_pool49_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0243 : BasePool := (.leaf ⟨((7725, 2610, -1350), (-2898,
    7395,
    -2286), (486, 2610, 7827)), 0, 3, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0244 : BasePool := (.leaf ⟨((6003, -354, 5670), (-2610,
    7155, 3210),
    (-5046, -4122, 5085)), 0, 4, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0245 : BasePool := (.node gPool6p49_pool49_part_0243
    gPool6p49_pool49_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0246 : BasePool := (.leaf ⟨((-7725, -486, 2898), (-1350,
    7827,
    -2286), (-2610, -2610, -7395)), 0, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0247 : BasePool := (.leaf ⟨((-2115, -5970, 5310), (-3870,
    5571,
    4722), (-6990, -1278, -4221)), 0, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0248 : BasePool := (.node gPool6p49_pool49_part_0246
    gPool6p49_pool49_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0249 : BasePool := (.node gPool6p49_pool49_part_0245
    gPool6p49_pool49_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0250 : BasePool := (.node gPool6p49_pool49_part_0242
    gPool6p49_pool49_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0251 : BasePool := (.node gPool6p49_pool49_part_0235
    gPool6p49_pool49_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0252 : BasePool := (.node gPool6p49_pool49_part_0220
    gPool6p49_pool49_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0253 : BasePool := (.node gPool6p49_pool49_part_0189
    gPool6p49_pool49_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0254 : BasePool := (.node gPool6p49_pool49_part_0126
    gPool6p49_pool49_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0255 : BasePool := (.leaf ⟨((4609, 2440, 6412), (-88,
    7745,
    -2884), (-6860, 1540, 4345)), 1, 2, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0256 : BasePool := (.leaf ⟨((-6335, -3140, -4280), (2564,
    4025, -6748), (4648, -6500, -2111)), 1, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0257 : BasePool := (.node gPool6p49_pool49_part_0255
    gPool6p49_pool49_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0258 : BasePool := (.leaf ⟨((265, -5720, -5960), (-7592,
    -2519, 2080), (-3256, 5408, -5335)), 1, 4, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0259 : BasePool := (.leaf ⟨((97, 5104, -6500), (-8096,
    -1247, -1100), (-1660, 6380, 4985)), 1, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0260 : BasePool := (.node gPool6p49_pool49_part_0258
    gPool6p49_pool49_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0261 : BasePool := (.node gPool6p49_pool49_part_0257
    gPool6p49_pool49_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0262 : BasePool := (.leaf ⟨((4025, -7084, 1388), (-3860,
    -3455, -6440), (6100, 2488, -4991)), 1, 5,
    8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0263 : BasePool := (.leaf ⟨((2135, -7336, 3152), (7640,
    2825, 1400), (-2320, 2552, 7511)), 1, 5, 12,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0264 : BasePool := (.node gPool6p49_pool49_part_0262
    gPool6p49_pool49_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0265 : BasePool := (.leaf ⟨((-185, -3380, 7540), (-3380,
    6913, 3016), (-7540, -3016, -1537)), 1, 6,
    18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0266 : BasePool := (.leaf ⟨((-1375, 6700, 4640), (3788,
    -3641, 6380), (7216, 3188, -2465)), 3, 1, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0267 : BasePool := (.node gPool6p49_pool49_part_0265
    gPool6p49_pool49_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0268 : BasePool := (.node gPool6p49_pool49_part_0264
    gPool6p49_pool49_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0269 : BasePool := (.node gPool6p49_pool49_part_0261
    gPool6p49_pool49_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0270 : BasePool := (.leaf ⟨((-6497, 704, -5060), (-5104,
    -1247, 6380), (-220, 8140,
    1415)), 3, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0271 : BasePool := (.leaf ⟨((4031, 5608, -4540), (-5800,
    -575, -5860), (-4292, 6044,
    3655)), 3, 1, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0272 : BasePool := (.node gPool6p49_pool49_part_0270
    gPool6p49_pool49_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0273 : BasePool := (.leaf ⟨((-4423, 2836, 6380), (6836,
    223,
    4640), (1420, 7760,
    -2465)), 3, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0274 : BasePool := (.leaf ⟨((5281, -1792, 6100), (-2800,
    -7775, 140), (5708, -2156,
    -5575)), 3, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0275 : BasePool := (.node gPool6p49_pool49_part_0273
    gPool6p49_pool49_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0276 : BasePool := (.node gPool6p49_pool49_part_0272
    gPool6p49_pool49_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0277 : BasePool := (.leaf ⟨((727, 7160, -4064), (-8200,
    265,
    -1000),
    (-736, 4120, 7127)), 3, 2, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0278 : BasePool := (.leaf ⟨((-1145, -6940, -4340),
    (-4196,
    -3265, 6328),
    (-7028, 3080, -3071)), 3, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0279 : BasePool := (.node gPool6p49_pool49_part_0277
    gPool6p49_pool49_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0280 : BasePool := (.leaf ⟨((-7105, -1160, -4060),
    (-1816,
    -6335,
    4988), (-3812, 5180, 5191)), 3, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0281 : BasePool := (.leaf ⟨((4417, 1400, 6844), (6920,
    -1985, -4060),
    (956, 7900, -2233)), 3, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0282 : BasePool := (.node gPool6p49_pool49_part_0280
    gPool6p49_pool49_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0283 : BasePool := (.node gPool6p49_pool49_part_0279
    gPool6p49_pool49_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0284 : BasePool := (.node gPool6p49_pool49_part_0276
    gPool6p49_pool49_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0285 : BasePool := (.node gPool6p49_pool49_part_0269
    gPool6p49_pool49_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0286 : BasePool := (.leaf ⟨((-6335, -1540,
    5080), (4036, -6535, 3052), (3448, 4820, 5761)), 3, 3, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0287 : BasePool := (.leaf ⟨((-1567, -2960, 7556),
    (-2080, 7585, 2540), (-7844, -1420, -2183)), 3, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0288 : BasePool := (.node gPool6p49_pool49_part_0286
    gPool6p49_pool49_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0289 : BasePool := (.leaf ⟨((265, 5720,
    5960), (7592, -2519, 2080), (3256, 5408, -5335)), 4, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0290 : BasePool := (.leaf ⟨((3385, 3380, 6740),
    (2092, -7519, 2720), (7244, 592, -3935)), 4, 1, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0291 : BasePool := (.node gPool6p49_pool49_part_0289
    gPool6p49_pool49_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0292 : BasePool := (.node gPool6p49_pool49_part_0288
    gPool6p49_pool49_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0293 : BasePool := (.leaf ⟨((-8119, 640,
    1408), (1408, -55, 8144), (640, 8240, -55)), 4, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0294 : BasePool := (.leaf ⟨((-385, 7660, -3080),
    (3244, -2695, -7108), (-7592, -1540, -2881)), 4, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0295 : BasePool := (.node gPool6p49_pool49_part_0293
    gPool6p49_pool49_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0296 : BasePool := (.leaf ⟨((-4897, -1460,
    6496), (-6380, 3335, -4060), (-1904, -7420, -3103)), 4, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0297 : BasePool := (.leaf ⟨((2615, -6320,
    -4640), (-3760, -5303, 5104), (-6880, 496, -4553)), 4, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0298 : BasePool := (.node gPool6p49_pool49_part_0296
    gPool6p49_pool49_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0299 : BasePool := (.node gPool6p49_pool49_part_0295
    gPool6p49_pool49_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0300 : BasePool := (.node gPool6p49_pool49_part_0292
    gPool6p49_pool49_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0301 : BasePool := (.leaf ⟨((-6723, 1350, -4614), (-1914,
    6525, 4698), (4410, 4890, -4995)), 0, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0302 : BasePool := (.leaf ⟨((531, -7290, -3858), (-4890,
    2835, -6030), (6642, 2670, -4131)), 0, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0303 : BasePool := (.node gPool6p49_pool49_part_0301
    gPool6p49_pool49_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0304 : BasePool := (.leaf ⟨((-7241, -2720, -2912),
    (-2912,
    7735, 16), (2720, 1040, -7735)), 1, 3, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0305 : BasePool := (.leaf ⟨((-7895, 1928, -1504), (-2440,
    -5879, 5272), (160, 5480, 6185)), 4, 6, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0306 : BasePool := (.node gPool6p49_pool49_part_0304
    gPool6p49_pool49_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0307 : BasePool := (.node gPool6p49_pool49_part_0303
    gPool6p49_pool49_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0308 : BasePool := (.leaf ⟨((-2465, 7424, -2668), (-4640,
    -3625, -5800), (-6380, -232, 5249)), 4, 5, 8,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0309 : BasePool := (.leaf ⟨((-5085, -2610, 5970), (3690,
    -7395, -90), (5370, 2610, 5715)), 0, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0310 : BasePool := (.node gPool6p49_pool49_part_0308
    gPool6p49_pool49_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0311 : BasePool := (.leaf ⟨((3507, -5274, 5310), (1530,
    -5235, -6210), (7326, 3618, -1245)), 0, 1, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0312 : BasePool := (.leaf ⟨((6525, -4890, -1350), (-4698,
    -4995, -4614), (1914, 4410, -6723)), 0, 2, 15,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0313 : BasePool := (.node gPool6p49_pool49_part_0311
    gPool6p49_pool49_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0314 : BasePool := (.node gPool6p49_pool49_part_0310
    gPool6p49_pool49_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0315 : BasePool := (.node gPool6p49_pool49_part_0307
    gPool6p49_pool49_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0316 : BasePool := (.node gPool6p49_pool49_part_0300
    gPool6p49_pool49_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0317 : BasePool := (.node gPool6p49_pool49_part_0285
    gPool6p49_pool49_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0318 : BasePool := (.leaf ⟨((-7745, 1540, 2440), (-2884,
    -4345,
    -6412), (88, -6860, 4609)), 1, 2, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0319 : BasePool := (.leaf ⟨((-8063, 1684, -680), (1516,
    4537, -6740),
    (-1000, -6700, -4735)), 1, 4, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0320 : BasePool := (.node gPool6p49_pool49_part_0318
    gPool6p49_pool49_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0321 : BasePool := (.leaf ⟨((-377, -580, 8236), (-7540,
    -3335,
    -580), (3364, -7540, -377)), 3, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0322 : BasePool := (.leaf ⟨((-8105, 1240, -1040), (-1240,
    -1345, 8060),
    (1040, 8060, 1505)), 1, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0323 : BasePool := (.node gPool6p49_pool49_part_0321
    gPool6p49_pool49_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0324 : BasePool := (.node gPool6p49_pool49_part_0320
    gPool6p49_pool49_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0325 : BasePool := (.leaf ⟨((-505, 6940, -4460), (8140,
    1145,
    860), (1340, -4340, -6905)), 4, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0326 : BasePool := (.leaf ⟨((-6045, -5310, -1890),
    (-1422,
    -1245,
    8046), (-5454, 6210, -3)), 0, 3, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0327 : BasePool := (.node gPool6p49_pool49_part_0325
    gPool6p49_pool49_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0328 : BasePool := (.leaf ⟨((7965, 1098, 1914), (-1590,
    -2115,
    7830), (1530, -7914, -1827)), 0, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0329 : BasePool := (.leaf ⟨((-3871, -5828, 4400), (-3740,
    -2695,
    -6860), (6272, -5204, -1375)), 3, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0330 : BasePool := (.node gPool6p49_pool49_part_0328
    gPool6p49_pool49_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0331 : BasePool := (.node gPool6p49_pool49_part_0327
    gPool6p49_pool49_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0332 : BasePool := (.node gPool6p49_pool49_part_0324
    gPool6p49_pool49_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0333 : BasePool := (.leaf ⟨((7265, -3104,
    2428), (-3760, -3935, 6220), (-1180, -6572, -4871)), 4, 5, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0334 : BasePool := (.leaf ⟨((99, 5370, 6282),
    (3510, -5715, 4830), (7482, 2610, -2349)), 0, 2, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0335 : BasePool := (.node gPool6p49_pool49_part_0333
    gPool6p49_pool49_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0336 : BasePool := (.leaf ⟨((-1341, -5670,
    -5862), (-5370, 5085, -3690), (6138, 3210, -4509)), 0, 3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0337 : BasePool := (.leaf ⟨((-2115, -1590,
    7830), (-7290, 3699, -1218), (-3270, -7218, -2349)), 0, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0338 : BasePool := (.node gPool6p49_pool49_part_0336
    gPool6p49_pool49_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0339 : BasePool := (.node gPool6p49_pool49_part_0335
    gPool6p49_pool49_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0340 : BasePool := (.leaf ⟨((-7725, 486, -2898), (1350,
    7827, -2286), (2610, -2610, -7395)), 0, 6, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0341 : BasePool := (.leaf ⟨((-2975, -2576, -7268),
    (-7360,
    -1375, 3500), (-2300, 7732, -1799)), 1, 5, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0342 : BasePool := (.node gPool6p49_pool49_part_0340
    gPool6p49_pool49_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0343 : BasePool := (.leaf ⟨((5825, -4168, 4124), (200,
    5951,
    5732), (-5860, -3940, 4295)), 1, 6, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0344 : BasePool := (.leaf ⟨((-6217, -1856, -5120), (1856,
    6583, -4640), (5120, -4640, -4535)), 4, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0345 : BasePool := (.node gPool6p49_pool49_part_0343
    gPool6p49_pool49_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0346 : BasePool := (.node gPool6p49_pool49_part_0342
    gPool6p49_pool49_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0347 : BasePool := (.node gPool6p49_pool49_part_0339
    gPool6p49_pool49_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0348 : BasePool := (.node gPool6p49_pool49_part_0332
    gPool6p49_pool49_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0349 : BasePool := (.leaf ⟨((2755, 190, 7790), (-5510,
    -5795, 2090), (5510, -5890, -1805)),
    2, 0, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0350 : BasePool := (.leaf ⟨((5985, -5472, -1596), (4560,
    5985, -3420), (3420, 1596, 7353)), 0, 5,
    0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0351 : BasePool := (.node gPool6p49_pool49_part_0349
    gPool6p49_pool49_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0352 : BasePool := (.leaf ⟨((-377, 580, -8236), (7540,
    -3335, -580), (-3364, -7540, -377)), 2, 2,
    12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0353 : BasePool := (.leaf ⟨((6973, -3914, -2090), (3686,
    7277, -1330), (2470, 190, 7885)), 1, 4, 0,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0354 : BasePool := (.node gPool6p49_pool49_part_0352
    gPool6p49_pool49_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0355 : BasePool := (.node gPool6p49_pool49_part_0351
    gPool6p49_pool49_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0356 : BasePool := (.leaf ⟨((589, 1102, 8170), (7790,
    -2755,
    -190), (2698, 7714, -1235)), 1,
    1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0357 : BasePool := (.leaf ⟨((-2755, -4522, -6346), (5510,
    3629, -4978), (5510, -5890, 1805)), 1, 5, 0,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0358 : BasePool := (.node gPool6p49_pool49_part_0356
    gPool6p49_pool49_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0359 : BasePool := (.leaf ⟨((7315, 2090, -3230), (3686,
    -5795, 4598), (-1102, -5510, -6061)), 3, 2,
    0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0360 : BasePool := (.leaf ⟨((5855, -5740, -1040), (4460,
    3455, 6040), (-3760, -4840, 5545)), 2, 0, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0361 : BasePool := (.node gPool6p49_pool49_part_0359
    gPool6p49_pool49_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0362 : BasePool := (.node gPool6p49_pool49_part_0358
    gPool6p49_pool49_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0363 : BasePool := (.node gPool6p49_pool49_part_0355
    gPool6p49_pool49_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0364 : BasePool := (.leaf ⟨((185, 6020, 5660), (6740,
    -3385,
    3380), (4780, 4540,
    -4985)), 1, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0365 : BasePool := (.leaf ⟨((-2495, 6440, 4540), (6040,
    -1495, 5440), (5060, 4960,
    -4255)), 3, 0, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0366 : BasePool := (.node gPool6p49_pool49_part_0364
    gPool6p49_pool49_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0367 : BasePool := (.leaf ⟨((1725, 4950, 6390), (-7686,
    3027, -270), (-2502,
    -5886, 5235)), 0, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0368 : BasePool := (.leaf ⟨((-4995, 6462, 1266), (6510,
    5085, -270), (-990, 834,
    -8163)), 0, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0369 : BasePool := (.node gPool6p49_pool49_part_0367
    gPool6p49_pool49_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0370 : BasePool := (.node gPool6p49_pool49_part_0366
    gPool6p49_pool49_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0371 : BasePool := (.leaf ⟨((-3555, 2106, -7158), (-1590,
    7533, 3006),
    (7290, 2670, -2835)), 0, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0372 : BasePool := (.leaf ⟨((-963, -1134, 8130), (5970,
    -5715, -90), (5634,
    5862, 1485)), 0, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0373 : BasePool := (.node gPool6p49_pool49_part_0371
    gPool6p49_pool49_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0374 : BasePool := (.leaf ⟨((-915, 630, -8190), (-7686,
    -2973, 630), (-2898,
    7686, 915)), 0, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0375 : BasePool := (.leaf ⟨((7725, 1350, -2610), (-486,
    7827, 2610), (2898, -2286,
    7395)), 0, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0376 : BasePool := (.node gPool6p49_pool49_part_0374
    gPool6p49_pool49_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0377 : BasePool := (.node gPool6p49_pool49_part_0373
    gPool6p49_pool49_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0378 : BasePool := (.node gPool6p49_pool49_part_0370
    gPool6p49_pool49_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0379 : BasePool := (.node gPool6p49_pool49_part_0363
    gPool6p49_pool49_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0380 : BasePool := (.node gPool6p49_pool49_part_0348
    gPool6p49_pool49_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0381 : BasePool := (.node gPool6p49_pool49_part_0317
    gPool6p49_pool49_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0382 : BasePool := (.leaf ⟨((1341, -5370,
    6138), (5670, 5085, 3210), (-5862, 3690, 4509)), 0, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0383 : BasePool := (.leaf ⟨((-915, 4410, 6930),
    (-5418, -5565, 2826), (6174, -4230, 3507)), 0, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0384 : BasePool := (.node gPool6p49_pool49_part_0382
    gPool6p49_pool49_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0385 : BasePool := (.leaf ⟨((5085, -1494,
    -6342), (5370, 5517, 3006), (3690, -5970, 4365)), 0, 5, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0386 : BasePool := (.leaf ⟨((-5565, -738, -6066),
    (-990, 8205, -90), (6030, 666, -5613)), 0, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0387 : BasePool := (.node gPool6p49_pool49_part_0385
    gPool6p49_pool49_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0388 : BasePool := (.node gPool6p49_pool49_part_0384
    gPool6p49_pool49_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0389 : BasePool := (.leaf ⟨((-2425, 140,
    -7900), (-5860, -5575, 1700), (-5300, 6100, 1735)), 1, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0390 : BasePool := (.leaf ⟨((-7105, 4060,
    1160), (3740, 7105, -1960), (-1960, -1160, -7945)), 3, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0391 : BasePool := (.node gPool6p49_pool49_part_0389
    gPool6p49_pool49_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0392 : BasePool := (.leaf ⟨((6237, 2466,
    -4830), (1650, -7875, -1890), (-5166, 462, -6435)), 0, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0393 : BasePool := (.leaf ⟨((-991, -7888,
    -2260), (3520, -2465, 7060), (-7412, -116, 3655)), 1, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0394 : BasePool := (.node gPool6p49_pool49_part_0392
    gPool6p49_pool49_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0395 : BasePool := (.node gPool6p49_pool49_part_0391
    gPool6p49_pool49_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0396 : BasePool := (.node gPool6p49_pool49_part_0388
    gPool6p49_pool49_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0397 : BasePool := (.leaf ⟨((641, -6712, -4780), (680,
    -4735, 6740), (-8212, -916, 185)), 1, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0398 : BasePool := (.leaf ⟨((-1247,
    5104, -6380), (-704, -6497, -5060), (-8140, -220, 1415)), 1, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0399 : BasePool := (.node gPool6p49_pool49_part_0397
    gPool6p49_pool49_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0400 : BasePool := (.leaf ⟨((-55,
    -640, 8240), (-1408, -8119, -640), (8144, -1408, -55)), 1, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0401 : BasePool := (.leaf ⟨((-575, 3100,
    -7640), (-6628, -4729, -1420), (-4904, 6028, 2815)), 1, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0402 : BasePool := (.node gPool6p49_pool49_part_0400
    gPool6p49_pool49_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0403 : BasePool := (.node gPool6p49_pool49_part_0399
    gPool6p49_pool49_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0404 : BasePool := (.leaf ⟨((-4543, -4924, -4840), (4676,
    -6457, 2180), (-5080, -1540, 6335)), 1, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0405 : BasePool := (.leaf ⟨((4831, -5792, -3380), (2320,
    -2465, 7540), (-6292, -5356, 185)), 1, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0406 : BasePool := (.node gPool6p49_pool49_part_0404
    gPool6p49_pool49_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0407 : BasePool := (.leaf ⟨((-5953, 5060, 2696), (580,
    -3335, 7540), (5704, 5620, 2047)), 1, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0408 : BasePool := (.leaf ⟨((-457, -1120, -8176), (7840,
    -2615, -80), (-2576, -7760, 1207)), 1, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0409 : BasePool := (.node gPool6p49_pool49_part_0407
    gPool6p49_pool49_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0410 : BasePool := (.node gPool6p49_pool49_part_0406
    gPool6p49_pool49_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0411 : BasePool := (.node gPool6p49_pool49_part_0403
    gPool6p49_pool49_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0412 : BasePool := (.node gPool6p49_pool49_part_0396
    gPool6p49_pool49_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0413 : BasePool := (.leaf ⟨((727, -7160, -4064), (8200,
    265,
    1000), (-736, -4120, 7127)), 1,
    2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0414 : BasePool := (.leaf ⟨((-343, -4720, 6776), (7760,
    2135, 1880), (-2824, 6440, 4343)), 1, 2, 18,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0415 : BasePool := (.node gPool6p49_pool49_part_0413
    gPool6p49_pool49_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0416 : BasePool := (.leaf ⟨((-1505, 4060, -7040), (-7556,
    -3335, -308), (-2992, 6380, 4319)), 1, 2,
    19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0417 : BasePool := (.leaf ⟨((3671, -5200, -5272), (272,
    5975, -5704), (7400, 2360, 2825)), 1, 2, 19,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0418 : BasePool := (.node gPool6p49_pool49_part_0416
    gPool6p49_pool49_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0419 : BasePool := (.node gPool6p49_pool49_part_0415
    gPool6p49_pool49_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0420 : BasePool := (.leaf ⟨((7255, 1960, -3440), (2264,
    -7945, 248), (-3248, -1160, -7511)),
    1, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0421 : BasePool := (.leaf ⟨((-6815, 4060, 2320), (196,
    4345,
    -7028), (-4672, -5740, -3679)), 1, 3,
    7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0422 : BasePool := (.node gPool6p49_pool49_part_0420
    gPool6p49_pool49_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0423 : BasePool := (.leaf ⟨((5249, 4460, 4568), (2668,
    -6905, 3676), (5800, -860, -5825)), 1, 3,
    7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0424 : BasePool := (.leaf ⟨((-3871, 1820, -7072), (7228,
    -185, -4004), (-1040, -8060, -1505)), 1, 3, 9,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0425 : BasePool := (.node gPool6p49_pool49_part_0423
    gPool6p49_pool49_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0426 : BasePool := (.node gPool6p49_pool49_part_0422
    gPool6p49_pool49_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0427 : BasePool := (.node gPool6p49_pool49_part_0419
    gPool6p49_pool49_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0428 : BasePool := (.leaf ⟨((6049, 2320, -5132), (5632,
    -2465, 5524), (20, -7540,
    -3385)), 1, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0429 : BasePool := (.leaf ⟨((-4345, -1540, 6860), (2884,
    -7745, 88), (6412, 2440, 4609)),
    1, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0430 : BasePool := (.node gPool6p49_pool49_part_0428
    gPool6p49_pool49_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0431 : BasePool := (.leaf ⟨((6337, 4060, -3416), (-1820,
    -3335, -7340), (-4984, 6380,
    -1663)), 1, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0432 : BasePool := (.leaf ⟨((-2551, -6040, -5032),
    (-7832,
    1495, 2176), (-680, 5440,
    -6185)), 1, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0433 : BasePool := (.node gPool6p49_pool49_part_0431
    gPool6p49_pool49_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0434 : BasePool := (.node gPool6p49_pool49_part_0430
    gPool6p49_pool49_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0435 : BasePool := (.leaf ⟨((4031, -5608, -4540), (5800,
    -575, 5860),
    (-4292, -6044, 3655)), 1, 4, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0436 : BasePool := (.leaf ⟨((-6017, 5656, 340), (4456,
    4417,
    5380), (3500,
    4100, -6265)), 1, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0437 : BasePool := (.node gPool6p49_pool49_part_0435
    gPool6p49_pool49_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0438 : BasePool := (.leaf ⟨((2183, 7556, 2540), (7844,
    -1567, -2080),
    (-1420, 2960, -7585)), 1, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0439 : BasePool := (.leaf ⟨((3935, 2720, 6740), (-592,
    -7519, 3380), (7244,
    -2092, -3385)), 1, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0440 : BasePool := (.node gPool6p49_pool49_part_0438
    gPool6p49_pool49_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0441 : BasePool := (.node gPool6p49_pool49_part_0437
    gPool6p49_pool49_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0442 : BasePool := (.node gPool6p49_pool49_part_0434
    gPool6p49_pool49_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0443 : BasePool := (.node gPool6p49_pool49_part_0427
    gPool6p49_pool49_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0444 : BasePool := (.node gPool6p49_pool49_part_0412
    gPool6p49_pool49_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0445 : BasePool := (.leaf ⟨((385, -4280,
    7060), (-1960, -6913, -4084), (8020, -1484, -1337)), 1, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0446 : BasePool := (.leaf ⟨((-7265, 3760,
    1180), (3200, 7073, -2836), (-2300, -2036, -7673)), 1, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0447 : BasePool := (.node gPool6p49_pool49_part_0445
    gPool6p49_pool49_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0448 : BasePool := (.leaf ⟨((-575,
    -8168, -1124), (-8200, 449, 932), (-860, 1180, -8135)), 1, 5, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0449 : BasePool := (.leaf ⟨((-265, 5960,
    5720), (-8200, 503, -904), (-1000, -5704, 5897)), 1, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0450 : BasePool := (.node gPool6p49_pool49_part_0448
    gPool6p49_pool49_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0451 : BasePool := (.node gPool6p49_pool49_part_0447
    gPool6p49_pool49_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0452 : BasePool := (.leaf ⟨((265,
    1000, 8200), (-4120, 7127, -736), (-7160, -4064, 727)), 1, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0453 : BasePool := (.leaf ⟨((-4343, 5176,
    4760), (-3976, 2807, -6680), (-5800, -5800, 1015)), 2, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0454 : BasePool := (.node gPool6p49_pool49_part_0452
    gPool6p49_pool49_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0455 : BasePool := (.leaf ⟨((-6359,
    4288, 3080), (5120, 6185, 1960), (-1288, 3416, -7415)), 2, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0456 : BasePool := (.leaf ⟨((4105, -7160,
    440), (-6392, -3881, -3520), (3256, 1408, -7465)), 2, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0457 : BasePool := (.node gPool6p49_pool49_part_0455
    gPool6p49_pool49_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0458 : BasePool := (.node gPool6p49_pool49_part_0454
    gPool6p49_pool49_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0459 : BasePool := (.node gPool6p49_pool49_part_0451
    gPool6p49_pool49_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0460 : BasePool := (.leaf ⟨((6815, -4480, -1340), (-3248,
    -6239, 4340), (-3364, -3052, -6905)), 2, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0461 : BasePool := (.leaf ⟨((-127, -8236, -680), (-7636,
    377, -3140), (3160, 580, -7615)), 2, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0462 : BasePool := (.node gPool6p49_pool49_part_0460
    gPool6p49_pool49_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0463 : BasePool := (.leaf ⟨((5545, -1040, -6040), (6128,
    1079, 5440), (104, -8128, 1495)), 2, 1, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0464 : BasePool := (.leaf ⟨((-1289, -440, -8152), (-7048,
    -4105, 1336), (-4120, 7160, 265)), 2, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0465 : BasePool := (.node gPool6p49_pool49_part_0463
    gPool6p49_pool49_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0466 : BasePool := (.node gPool6p49_pool49_part_0462
    gPool6p49_pool49_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0467 : BasePool := (.leaf ⟨((2465, 4640, -6380), (-7216,
    -1375, -3788), (-3188, 6700, 3641)), 2, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0468 : BasePool := (.leaf ⟨((-1183, -2320, -7844), (4480,
    -6815, 1340), (-6844, -4060, 2233)), 2, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0469 : BasePool := (.node gPool6p49_pool49_part_0467
    gPool6p49_pool49_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0470 : BasePool := (.leaf ⟨((-5545, 1040, 6040), (-1616,
    -8105, -88), (5912, -1240, 5641)), 2, 2, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0471 : BasePool := (.leaf ⟨((-1889, 2500, -7648), (3748,
    7225, 1436), (7120, -3140, -2785)), 2, 3, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0472 : BasePool := (.node gPool6p49_pool49_part_0470
    gPool6p49_pool49_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0473 : BasePool := (.node gPool6p49_pool49_part_0469
    gPool6p49_pool49_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0474 : BasePool := (.node gPool6p49_pool49_part_0466
    gPool6p49_pool49_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0475 : BasePool := (.node gPool6p49_pool49_part_0459
    gPool6p49_pool49_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0476 : BasePool := (.leaf ⟨((6433, -5120, -844), (4720,
    5215, 4340), (-2156, -3860,
    6983)), 2, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0477 : BasePool := (.leaf ⟨((-7175, 2140, 3500), (-3196,
    1505, -7472), (-2572, -7840,
    -479)), 2, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0478 : BasePool := (.node gPool6p49_pool49_part_0476
    gPool6p49_pool49_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0479 : BasePool := (.leaf ⟨((-3745, -340, 7360), (-4916,
    6265, -2212), (-5488,
    -5380, -3041)), 2, 3, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0480 : BasePool := (.leaf ⟨((4705, 3760, 5660), (2624,
    5345,
    -5732), (-6268, 5060,
    1849)), 2, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0481 : BasePool := (.node gPool6p49_pool49_part_0479
    gPool6p49_pool49_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0482 : BasePool := (.node gPool6p49_pool49_part_0478
    gPool6p49_pool49_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0483 : BasePool := (.leaf ⟨((-1985, 5860, 5480), (-6236,
    2425, -4852),
    (-5048, -5300, 3839)), 2, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0484 : BasePool := (.leaf ⟨((-5215, 4340, 4720), (-5996,
    -1145, -5572),
    (-2272, -6940, 3871)), 2, 3, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0485 : BasePool := (.node gPool6p49_pool49_part_0483
    gPool6p49_pool49_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0486 : BasePool := (.leaf ⟨((-1751, -4232, -6880),
    (-6520,
    -3415,
    3760), (-4768, 6224, -2615)), 2, 4, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0487 : BasePool := (.leaf ⟨((809, -1312, -8120), (7840,
    -2345,
    1160), (-2488, -7816, 1015)), 2, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0488 : BasePool := (.node gPool6p49_pool49_part_0486
    gPool6p49_pool49_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0489 : BasePool := (.node gPool6p49_pool49_part_0485
    gPool6p49_pool49_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0490 : BasePool := (.node gPool6p49_pool49_part_0482
    gPool6p49_pool49_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0491 : BasePool := (.leaf ⟨((-4031, -4292,
    -5800), (4540, 3655, -5860), (5608, -6044, 575)), 2, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0492 : BasePool := (.leaf ⟨((4255, -1628, 6896),
    (-5060, -6329, 1628), (4960, -5060, -4255)), 2, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0493 : BasePool := (.node gPool6p49_pool49_part_0491
    gPool6p49_pool49_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0494 : BasePool := (.leaf ⟨((2425, 4852, 6236),
    (5300, 3839, -5048), (-5860, 5480, -1985)), 2, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0495 : BasePool := (.leaf ⟨((1705, 7888, 1784), (3760,
    841, -7312), (-7160, 2320, -3415)), 2, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0496 : BasePool := (.node gPool6p49_pool49_part_0494
    gPool6p49_pool49_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0497 : BasePool := (.node gPool6p49_pool49_part_0493
    gPool6p49_pool49_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0498 : BasePool := (.leaf ⟨((4865, -424,
    -6668), (6440, 2495, 4540), (1780, -7868, 1799)), 2, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0499 : BasePool := (.leaf ⟨((1985, 5480, 5860),
    (-7400, 3583, -844), (-3100, -5044, 5767)), 2, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0500 : BasePool := (.node gPool6p49_pool49_part_0498
    gPool6p49_pool49_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0501 : BasePool := (.leaf ⟨((2785, 7120, 3140),
    (-3520, 4127, -6236), (-6940, 764, 4423)), 2, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0502 : BasePool := (.leaf ⟨((3745, 5488, 4916), (7360,
    -3041, -2212), (340, 5380, -6265)), 2, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0503 : BasePool := (.node gPool6p49_pool49_part_0501
    gPool6p49_pool49_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0504 : BasePool := (.node gPool6p49_pool49_part_0500
    gPool6p49_pool49_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0505 : BasePool := (.node gPool6p49_pool49_part_0497
    gPool6p49_pool49_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0506 : BasePool := (.node gPool6p49_pool49_part_0490
    gPool6p49_pool49_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0507 : BasePool := (.node gPool6p49_pool49_part_0475
    gPool6p49_pool49_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0508 : BasePool := (.node gPool6p49_pool49_part_0444
    gPool6p49_pool49_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0509 : BasePool := (.node gPool6p49_pool49_part_0381
    gPool6p49_pool49_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p49_pool49_part_0510 : BasePool := (.node gPool6p49_pool49_part_0254
    gPool6p49_pool49_part_0509)

/-- Generated certificate root. -/
noncomputable def pool49 : BasePool := gPool6p49_pool49_part_0510

theorem pool49_ok : poolValid 19 29 dirs19 dirs29 pool49 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
