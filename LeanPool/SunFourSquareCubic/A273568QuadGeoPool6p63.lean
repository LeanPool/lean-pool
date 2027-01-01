/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p63 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool63` for the quad geo pool6p63 case. -/
noncomputable abbrev gPool6p63_pool63_part_0000 : BasePool := (.leaf ⟨((4001, -2800, -6668), (1568,
    7775, -2324), (7060, -140, 4295)), 2, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0001 : BasePool := (.leaf ⟨((2465, -5524, 5632), (-7540,
    -3385,
    -20), (2320, -5132, -6049)), 2, 6, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0002 : BasePool := (.node gPool6p63_pool63_part_0000
    gPool6p63_pool63_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0003 : BasePool := (.leaf ⟨((5975, 2744, 5008), (-3640,
    7415,
    280), (-4400, -2408, 6569)), 2, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0004 : BasePool := (.leaf ⟨((3745, 340, -7360), (7340,
    545,
    3760),
    (640, -8240, -55)), 2, 0, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0005 : BasePool := (.node gPool6p63_pool63_part_0003
    gPool6p63_pool63_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0006 : BasePool := (.node gPool6p63_pool63_part_0002
    gPool6p63_pool63_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0007 : BasePool := (.leaf ⟨((319, -4508, -6920), (4060,
    -5945,
    4060), (-7192, -3556, 1985)), 1, 1, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0008 : BasePool := (.leaf ⟨((-641, -680, -8212), (6712,
    4735, -916),
    (4780, -6740, 185)), 2, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0009 : BasePool := (.node gPool6p63_pool63_part_0007
    gPool6p63_pool63_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0010 : BasePool := (.leaf ⟨((4031, -5380, -4808), (-4292,
    -6215,
    3356), (-5800, 860, -5825)), 2, 3, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0011 : BasePool := (.leaf ⟨((-2135, -5080, 6160), (-88,
    6391, 5240),
    (-7984, 1288, -1705)), 3, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0012 : BasePool := (.node gPool6p63_pool63_part_0010
    gPool6p63_pool63_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0013 : BasePool := (.node gPool6p63_pool63_part_0009
    gPool6p63_pool63_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0014 : BasePool := (.node gPool6p63_pool63_part_0006
    gPool6p63_pool63_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0015 : BasePool := (.leaf ⟨((6061, 4598, -3230),
    (-5510, 5795, -2090), (1102, 3686, 7315)), 3, 1, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0016 : BasePool := (.leaf ⟨((-1025, -140, -8200), (8140,
    -1025, -1000), (-1000, -8200, 265)), 2, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0017 : BasePool := (.node gPool6p63_pool63_part_0015
    gPool6p63_pool63_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0018 : BasePool := (.leaf ⟨((5897, -904, 5720),
    (-5704, 503, 5960), (-1000, -8200, -265)), 1, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0019 : BasePool := (.leaf ⟨((-6815, 4540, 1120),
    (-3364, -3385, -6748), (-3248, -6020, 4639)), 1, 3, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0020 : BasePool := (.node gPool6p63_pool63_part_0018
    gPool6p63_pool63_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0021 : BasePool := (.node gPool6p63_pool63_part_0017
    gPool6p63_pool63_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0022 : BasePool := (.leaf ⟨((4831,
    2320, 6292), (5792, 2465, -5356), (-3380, 7540, -185)), 1, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0023 : BasePool := (.leaf ⟨((-3385, -4540,
    -6020), (-7420, 833, 3544), (-1340, 6856, -4417)), 2, 5, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0024 : BasePool := (.node gPool6p63_pool63_part_0022
    gPool6p63_pool63_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0025 : BasePool := (.leaf ⟨((-6559,
    -3812, -3280), (-4100, 7175, -140), (2912, 1516, -7585)), 3, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0026 : BasePool := (.leaf ⟨((5953, -3196,
    -4760), (-3196, 3847, -6580), (4760, 6580, 1535)), 3, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0027 : BasePool := (.node gPool6p63_pool63_part_0025
    gPool6p63_pool63_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0028 : BasePool := (.node gPool6p63_pool63_part_0024
    gPool6p63_pool63_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0029 : BasePool := (.node gPool6p63_pool63_part_0021
    gPool6p63_pool63_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0030 : BasePool := (.node gPool6p63_pool63_part_0014
    gPool6p63_pool63_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0031 : BasePool := (.leaf ⟨((-479, -8128, 1420), (8240,
    -545, -340), (428, 1396, 8135)), 3, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0032 : BasePool := (.leaf ⟨((-4001, 6668, 2800), (7060,
    4295, -140), (-1568, 2324, -7775)), 3, 4, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0033 : BasePool := (.node gPool6p63_pool63_part_0031
    gPool6p63_pool63_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0034 : BasePool := (.leaf ⟨((2465, 5632, -5524), (2320,
    -6049, -5132), (-7540, -20, -3385)), 3, 5, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0035 : BasePool := (.leaf ⟨((6265, 3500, -4100), (340,
    6017,
    5656), (5380, -4456, 4417)), 3, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0036 : BasePool := (.node gPool6p63_pool63_part_0034
    gPool6p63_pool63_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0037 : BasePool := (.node gPool6p63_pool63_part_0033
    gPool6p63_pool63_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0038 : BasePool := (.leaf ⟨((575, -7736, 2852), (-7640,
    575,
    3100), (-3100, -2852, -7111)), 3, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0039 : BasePool := (.leaf ⟨((5887, 116, 5800), (-5684,
    -1537, 5800), (1160, -8120, -1015)), 3, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0040 : BasePool := (.node gPool6p63_pool63_part_0038
    gPool6p63_pool63_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0041 : BasePool := (.leaf ⟨((641, 8212, 680), (4780, 185,
    -6740), (-6712, 916, -4735)), 3, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0042 : BasePool := (.leaf ⟨((-2615, 6880, -3760), (7840,
    2335, -1180), (80, -3940, -7265)), 2, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0043 : BasePool := (.node gPool6p63_pool63_part_0041
    gPool6p63_pool63_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0044 : BasePool := (.node gPool6p63_pool63_part_0040
    gPool6p63_pool63_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0045 : BasePool := (.node gPool6p63_pool63_part_0037
    gPool6p63_pool63_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0046 : BasePool := (.leaf ⟨((-319, 2408, 7900), (-8120,
    -1535, 140), (1508, -7756, 2425)), 2, 1, 4,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0047 : BasePool := (.leaf ⟨((-2135, 6160, -5080), (-7984,
    -1705, 1288), (-88, 5240, 6391)), 2, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0048 : BasePool := (.node gPool6p63_pool63_part_0046
    gPool6p63_pool63_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0049 : BasePool := (.leaf ⟨((4031, -4808, -5380), (5800,
    5825, -860), (4292, -3356, 6215)), 3, 4, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0050 : BasePool := (.leaf ⟨((7395, 522, 3654), (2610,
    -6525,
    -4350), (2610, 5046, -6003)), 0, 6, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0051 : BasePool := (.node gPool6p63_pool63_part_0049
    gPool6p63_pool63_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0052 : BasePool := (.node gPool6p63_pool63_part_0048
    gPool6p63_pool63_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0053 : BasePool := (.leaf ⟨((8151, -1368, 0), (1368,
    8151,
    0), (0, 0, 8265)), 0, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0054 : BasePool := (.leaf ⟨((-7885, 2090, 1330), (-874,
    1805, -8018), (-2318, -7790, -1501)), 2, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0055 : BasePool := (.node gPool6p63_pool63_part_0053
    gPool6p63_pool63_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0056 : BasePool := (.leaf ⟨((5795, 4978, -3154), (190,
    -4579, -6878), (-5890, 4750, -3325)), 3, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0057 : BasePool := (.leaf ⟨((7775, 2800, -140), (2800,
    -7735, 800), (140, -800, -8225)), 4, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0058 : BasePool := (.node gPool6p63_pool63_part_0056
    gPool6p63_pool63_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0059 : BasePool := (.node gPool6p63_pool63_part_0055
    gPool6p63_pool63_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0060 : BasePool := (.node gPool6p63_pool63_part_0052
    gPool6p63_pool63_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0061 : BasePool := (.node gPool6p63_pool63_part_0045
    gPool6p63_pool63_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0062 : BasePool := (.node gPool6p63_pool63_part_0030
    gPool6p63_pool63_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0063 : BasePool := (.leaf ⟨((-1505, 7040, -4060), (7840,
    2345, 1160), (2140, -3640,
    -7105)), 4, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0064 : BasePool := (.leaf ⟨((-8205, 990, 90), (846, 7347,
    -3690), (-522, -3654, -7395)),
    0, 4, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0065 : BasePool := (.node gPool6p63_pool63_part_0063
    gPool6p63_pool63_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0066 : BasePool := (.leaf ⟨((-7615, -2920, 1340), (3160,
    -6185, 4480), (-580, 4640,
    6815)), 1, 0, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0067 : BasePool := (.leaf ⟨((6625, -640, -4900), (-4640,
    -3625, -5800), (-1700, 7400,
    -3265)), 4, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0068 : BasePool := (.node gPool6p63_pool63_part_0066
    gPool6p63_pool63_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0069 : BasePool := (.node gPool6p63_pool63_part_0065
    gPool6p63_pool63_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0070 : BasePool := (.leaf ⟨((575, 3100, -7640), (-7900,
    -1985, -1400),
    (-2360, 7400, 2825)), 4, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0071 : BasePool := (.leaf ⟨((-2465, -2320, -7540),
    (-1040,
    -7735, 2720),
    (-7820, 1760, 2015)), 4, 0, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0072 : BasePool := (.node gPool6p63_pool63_part_0070
    gPool6p63_pool63_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0073 : BasePool := (.leaf ⟨((-8259, -270, -162), (270,
    -3885,
    -7290), (162, -7290, 3891)), 0, 2, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0074 : BasePool := (.leaf ⟨((867, 7650, -3006), (7794,
    -1725, -2142),
    (-2610, -2610, -7395)), 0, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0075 : BasePool := (.node gPool6p63_pool63_part_0073
    gPool6p63_pool63_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0076 : BasePool := (.node gPool6p63_pool63_part_0072
    gPool6p63_pool63_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0077 : BasePool := (.node gPool6p63_pool63_part_0069
    gPool6p63_pool63_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0078 : BasePool := (.leaf ⟨((3837, -7290, -666),
    (-6966, -3405, -2862), (2250, 1890, -7725)), 0, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0079 : BasePool := (.leaf ⟨((-4295, 7060, 140), (5860,
    3655, -4540), (-3940, -2260, -6905)), 2, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0080 : BasePool := (.node gPool6p63_pool63_part_0078
    gPool6p63_pool63_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0081 : BasePool := (.leaf ⟨((6265, -340, 5380),
    (1180, 8135, -860), (-5260, 1420, 6215)), 3, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0082 : BasePool := (.leaf ⟨((6909, 1062, -4410), (-1638,
    -6909, -4230), (-4230, 4410, -5565)), 0, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0083 : BasePool := (.node gPool6p63_pool63_part_0081
    gPool6p63_pool63_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0084 : BasePool := (.node gPool6p63_pool63_part_0080
    gPool6p63_pool63_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0085 : BasePool := (.leaf ⟨((7155, -3210,
    -2610), (1494, 6867, -4350), (3858, 3294, 6525)), 0, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0086 : BasePool := (.leaf ⟨((-2205, 6510, -4590),
    (-3906, 3267, 6510), (6942, 3906, 2205)), 0, 1, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0087 : BasePool := (.node gPool6p63_pool63_part_0085
    gPool6p63_pool63_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0088 : BasePool := (.leaf ⟨((-7875, -1890,
    -1650), (2238, -2835, -7434), (1134, -7530, 3213)), 0, 3, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0089 : BasePool := (.leaf ⟨((-6093, -4410,
    -3426), (-4026, -45, 7218), (-3870, 6990, -2115)), 0, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0090 : BasePool := (.node gPool6p63_pool63_part_0088
    gPool6p63_pool63_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0091 : BasePool := (.node gPool6p63_pool63_part_0087
    gPool6p63_pool63_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0092 : BasePool := (.node gPool6p63_pool63_part_0084
    gPool6p63_pool63_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0093 : BasePool := (.node gPool6p63_pool63_part_0077
    gPool6p63_pool63_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0094 : BasePool := (.leaf ⟨((-3501, -270, -7482), (5970,
    -5085, -2610), (-4518, -6510, 2349)), 0, 3, 11,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0095 : BasePool := (.leaf ⟨((-8259, -270, 162), (270,
    -3885,
    7290), (-162, 7290, 3891)), 0, 3, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0096 : BasePool := (.node gPool6p63_pool63_part_0094
    gPool6p63_pool63_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0097 : BasePool := (.leaf ⟨((-8205, -90, 990), (522,
    -7395,
    3654), (846, 3690, 7347)), 0, 3, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0098 : BasePool := (.leaf ⟨((-6381, 1758, 4950), (4158,
    -3069, 6450), (3210, 7470, 1485)), 0, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0099 : BasePool := (.node gPool6p63_pool63_part_0097
    gPool6p63_pool63_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0100 : BasePool := (.node gPool6p63_pool63_part_0096
    gPool6p63_pool63_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0101 : BasePool := (.leaf ⟨((7895, 2440, -160), (2360,
    -7745, -1660), (-640, 1540, -8095)), 3, 0,
    11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0102 : BasePool := (.leaf ⟨((5215, -1780, 6160), (4340,
    -4865, -5080), (4720, 6440, -2135)), 3, 0, 20,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0103 : BasePool := (.node gPool6p63_pool63_part_0101
    gPool6p63_pool63_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0104 : BasePool := (.leaf ⟨((8057, 476, -1780), (-1124,
    -5057, -6440), (-1460, 6520, -4865)), 1, 1,
    2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0105 : BasePool := (.leaf ⟨((-841, 4112, -7120), (2320,
    6985, 3760), (7888, -1616, -1865)), 1, 1, 6,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0106 : BasePool := (.node gPool6p63_pool63_part_0104
    gPool6p63_pool63_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0107 : BasePool := (.node gPool6p63_pool63_part_0103
    gPool6p63_pool63_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0108 : BasePool := (.node gPool6p63_pool63_part_0100
    gPool6p63_pool63_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0109 : BasePool := (.leaf ⟨((-5825, 5800, -860), (4568,
    5249, 4460), (3676, 2668,
    -6905)), 1, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0110 : BasePool := (.leaf ⟨((-4567, 344, -6880), (344,
    -8233, -640), (-6880, -640, 4535)),
    1, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0111 : BasePool := (.node gPool6p63_pool63_part_0109
    gPool6p63_pool63_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0112 : BasePool := (.leaf ⟨((-2689, -3352, -7060), (3160,
    -7295, 2260), (-7148, -1964,
    3655)), 1, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0113 : BasePool := (.leaf ⟨((7609, -3188, -500), (-3220,
    -7585, -640), (-212, 784,
    -8225)), 1, 1, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0114 : BasePool := (.node gPool6p63_pool63_part_0112
    gPool6p63_pool63_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0115 : BasePool := (.node gPool6p63_pool63_part_0111
    gPool6p63_pool63_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0116 : BasePool := (.leaf ⟨((3625, -7400, 640), (232,
    -599,
    -8240),
    (7424, 3632, -55)), 1, 1, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0117 : BasePool := (.leaf ⟨((-7481, -3500, -308), (-308,
    1375, -8144), (3500,
    -7360, -1375)), 1, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0118 : BasePool := (.node gPool6p63_pool63_part_0116
    gPool6p63_pool63_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0119 : BasePool := (.leaf ⟨((5033, -5080, -4144), (-5800,
    -1015, -5800),
    (3056, 6440, -4183)), 1, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0120 : BasePool := (.leaf ⟨((-1439, 5860, -5648), (4348,
    -4295, -5564),
    (-6880, -3940, -2335)), 1, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0121 : BasePool := (.node gPool6p63_pool63_part_0119
    gPool6p63_pool63_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0122 : BasePool := (.node gPool6p63_pool63_part_0118
    gPool6p63_pool63_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0123 : BasePool := (.node gPool6p63_pool63_part_0115
    gPool6p63_pool63_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0124 : BasePool := (.node gPool6p63_pool63_part_0108
    gPool6p63_pool63_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0125 : BasePool := (.node gPool6p63_pool63_part_0093
    gPool6p63_pool63_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0126 : BasePool := (.node gPool6p63_pool63_part_0062
    gPool6p63_pool63_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0127 : BasePool := (.leaf ⟨((-3913, 7280, -16), (-3440,
    -1865, -7280), (-6416, -3440, 3913)), 1, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0128 : BasePool := (.leaf ⟨((2785, -3140, 7120), (1436,
    -7225, -3748), (7648, 2500, -1889)), 1, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0129 : BasePool := (.node gPool6p63_pool63_part_0127
    gPool6p63_pool63_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0130 : BasePool := (.leaf ⟨((-5641, -2920, 5288), (-1688,
    -6185, -5216), (5800, -4640, 3625)), 1, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0131 : BasePool := (.leaf ⟨((1633, -7280, 3556), (7840,
    2335, 1180), (-2044, 3140, 7367)), 1, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0132 : BasePool := (.node gPool6p63_pool63_part_0130
    gPool6p63_pool63_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0133 : BasePool := (.node gPool6p63_pool63_part_0129
    gPool6p63_pool63_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0134 : BasePool := (.leaf ⟨((-991, 5120, -6412), (-5488,
    -5215, -3316), (-6100, 3860, 4025)), 1, 3,
    11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0135 : BasePool := (.leaf ⟨((-4703, -3200, -5996), (80,
    7265, -3940), (6796, -2300, -4103)), 1, 3, 11,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0136 : BasePool := (.node gPool6p63_pool63_part_0134
    gPool6p63_pool63_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0137 : BasePool := (.leaf ⟨((4991, -6100, -2488), (-1388,
    -4025, 7084), (-6440, -3860, -3455)), 1,
    3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0138 : BasePool := (.leaf ⟨((8183, 200, -1144), (-1160,
    1015, -8120), (-56, 8200, 1033)), 1, 3, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0139 : BasePool := (.node gPool6p63_pool63_part_0137
    gPool6p63_pool63_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0140 : BasePool := (.node gPool6p63_pool63_part_0136
    gPool6p63_pool63_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0141 : BasePool := (.node gPool6p63_pool63_part_0133
    gPool6p63_pool63_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0142 : BasePool := (.leaf ⟨((2951, -7420, 2132), (4732,
    -65,
    -6776), (6100, 3640,
    4225)), 1, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0143 : BasePool := (.leaf ⟨((5345, -6160, 1340), (-6304,
    -5215, 1172), (-28, -1780,
    -8071)), 1, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0144 : BasePool := (.node gPool6p63_pool63_part_0142
    gPool6p63_pool63_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0145 : BasePool := (.leaf ⟨((-7969, 20, 2192), (-692,
    -7865,
    -2444), (2080,
    -2540, 7585)), 1, 3, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0146 : BasePool := (.leaf ⟨((-4151, -1232, -7040),
    (-4400,
    -5975, 3640), (-5632,
    5576, 2345)), 1, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0147 : BasePool := (.node gPool6p63_pool63_part_0145
    gPool6p63_pool63_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0148 : BasePool := (.node gPool6p63_pool63_part_0144
    gPool6p63_pool63_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0149 : BasePool := (.leaf ⟨((-97, 8096, -1660), (5104,
    -1247, -6380),
    (-6500, -1100, -4985)), 1, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0150 : BasePool := (.leaf ⟨((809, -1912, 8000), (-6280,
    -5335, -640),
    (5312, -6016, -1975)), 1, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0151 : BasePool := (.node gPool6p63_pool63_part_0149
    gPool6p63_pool63_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0152 : BasePool := (.leaf ⟨((-7879, -2428, -580), (-1700,
    6625,
    -4640), (1828, -4304, -6815)), 1, 4, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0153 : BasePool := (.leaf ⟨((7105, 3364, -2552), (2140,
    -7175,
    -3500), (-3640, 2348, -7039)), 1, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0154 : BasePool := (.node gPool6p63_pool63_part_0152
    gPool6p63_pool63_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0155 : BasePool := (.node gPool6p63_pool63_part_0151
    gPool6p63_pool63_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0156 : BasePool := (.node gPool6p63_pool63_part_0148
    gPool6p63_pool63_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0157 : BasePool := (.node gPool6p63_pool63_part_0141
    gPool6p63_pool63_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0158 : BasePool := (.leaf ⟨((7615,
    580, 3160), (-3140, -377, 7636), (680, -8236, -127)), 1, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0159 : BasePool := (.leaf ⟨((-2495, 7672,
    -1796), (6440, 3071, 4172), (4540, -140, -6905)), 1, 6, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0160 : BasePool := (.node gPool6p63_pool63_part_0158
    gPool6p63_pool63_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0161 : BasePool := (.leaf ⟨((7735,
    -1760, -2320), (2464, 7465, 2552), (1552, -3080, 7511)), 2, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0162 : BasePool := (.leaf ⟨((-8063, -680,
    -1684), (-1000, -4735, 6700), (-1516, 6740, 4537)), 2, 2, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0163 : BasePool := (.node gPool6p63_pool63_part_0161
    gPool6p63_pool63_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0164 : BasePool := (.node gPool6p63_pool63_part_0160
    gPool6p63_pool63_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0165 : BasePool := (.leaf ⟨((-5113, 5180, 3916), (-3140,
    -6335, 4280), (5684, 1160, 5887)), 2, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0166 : BasePool := (.leaf ⟨((6985, 3760, -2320), (-1616,
    -1865, -7888), (-4112, 7120, -841)), 2, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0167 : BasePool := (.node gPool6p63_pool63_part_0165
    gPool6p63_pool63_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0168 : BasePool := (.leaf ⟨((3335, -5860, 4780), (7076,
    575,
    -4232), (2668, 5800, 5249)), 2, 2, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0169 : BasePool := (.leaf ⟨((4105, -440, 7160), (3256,
    7465,
    -1408), (-6392, 3520, 3881)), 2, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0170 : BasePool := (.node gPool6p63_pool63_part_0168
    gPool6p63_pool63_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0171 : BasePool := (.node gPool6p63_pool63_part_0167
    gPool6p63_pool63_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0172 : BasePool := (.node gPool6p63_pool63_part_0164
    gPool6p63_pool63_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0173 : BasePool := (.leaf ⟨((6521, 5060, -428), (-2428,
    2495, -7496), (-4460, 6040, 3455)), 2, 3,
    15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0174 : BasePool := (.leaf ⟨((8071, 1780, -28), (-1172,
    5215,
    -6304), (-1340, 6160, 5345)), 2, 3, 15,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0175 : BasePool := (.node gPool6p63_pool63_part_0173
    gPool6p63_pool63_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0176 : BasePool := (.leaf ⟨((3871, -3740, 6272), (5828,
    -2695, -5204), (4400, 6860, 1375)), 2, 3,
    20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0177 : BasePool := (.leaf ⟨((2681, -5308, 5740), (2180,
    6335, 4840), (-7508, -56, 3455)), 2, 4, 5,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0178 : BasePool := (.node gPool6p63_pool63_part_0176
    gPool6p63_pool63_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0179 : BasePool := (.node gPool6p63_pool63_part_0175
    gPool6p63_pool63_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0180 : BasePool := (.leaf ⟨((3361, -6548, -3760), (-3380,
    -4985, 5660), (-6752, -764,
    -4705)), 2, 4, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0181 : BasePool := (.leaf ⟨((-71, 2428, -7900), (-2180,
    7615, 2360), (7972, 2104, 575)),
    2, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0182 : BasePool := (.node gPool6p63_pool63_part_0180
    gPool6p63_pool63_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0183 : BasePool := (.leaf ⟨((-3415, 6920, -2960), (6152,
    4439, 3280), (4336, -848,
    -6985)), 2, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0184 : BasePool := (.leaf ⟨((1991, -4588, 6580), (4820,
    -4735, -4760), (6412, 4984,
    1535)), 2, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0185 : BasePool := (.node gPool6p63_pool63_part_0183
    gPool6p63_pool63_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0186 : BasePool := (.node gPool6p63_pool63_part_0182
    gPool6p63_pool63_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0187 : BasePool := (.node gPool6p63_pool63_part_0179
    gPool6p63_pool63_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0188 : BasePool := (.node gPool6p63_pool63_part_0172
    gPool6p63_pool63_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0189 : BasePool := (.node gPool6p63_pool63_part_0157
    gPool6p63_pool63_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0190 : BasePool := (.leaf ⟨((7415, 3080, 1960),
    (-1288, 6359, -5120), (-3416, 4288, 6185)), 2, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0191 : BasePool := (.leaf ⟨((-7081, 4208, -680),
    (3760, 5545, -4840), (-2008, -4456, -6665)), 2, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0192 : BasePool := (.node gPool6p63_pool63_part_0190
    gPool6p63_pool63_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0193 : BasePool := (.leaf ⟨((-673, 7664,
    -3020), (5536, -1823, -5860), (-6100, -2500, -4985)), 2, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0194 : BasePool := (.leaf ⟨((-8135, 1180,
    860), (932, 449, 8200), (1124, 8168, -575)), 2, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0195 : BasePool := (.node gPool6p63_pool63_part_0193
    gPool6p63_pool63_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0196 : BasePool := (.node gPool6p63_pool63_part_0192
    gPool6p63_pool63_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0197 : BasePool := (.leaf ⟨((-4985,
    4780, -4540), (-692, 5281, 6320), (6556, 4192, -2785)), 2, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0198 : BasePool := (.leaf ⟨((4865, -6220,
    2440), (-6092, -5369, -1540), (2744, -892, -7745)), 2, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0199 : BasePool := (.node gPool6p63_pool63_part_0197
    gPool6p63_pool63_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0200 : BasePool := (.leaf ⟨((3319,
    -1592, 7400), (-2360, -7895, -640), (7192, -1856, -3625)), 2, 4, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0201 : BasePool := (.leaf ⟨((-385,
    -8020, 1960), (2132, 1799, 7780), (-7976, 868, 1985)), 2, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0202 : BasePool := (.node gPool6p63_pool63_part_0200
    gPool6p63_pool63_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0203 : BasePool := (.node gPool6p63_pool63_part_0199
    gPool6p63_pool63_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0204 : BasePool := (.node gPool6p63_pool63_part_0196
    gPool6p63_pool63_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0205 : BasePool := (.leaf ⟨((-3655, 7148, -1964), (-7060,
    -2689, 3352), (2260, 3160, 7295)), 2, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0206 : BasePool := (.leaf ⟨((-4535, 6880, -640), (-6880,
    -4567, -344), (-640, 344, 8233)), 2, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0207 : BasePool := (.node gPool6p63_pool63_part_0205
    gPool6p63_pool63_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0208 : BasePool := (.leaf ⟨((-6625, -4144, 2692), (-640,
    -3745, -7340), (4900, -6092, 2681)), 2, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0209 : BasePool := (.leaf ⟨((-2615, 7840, 80), (-1120,
    -457,
    8176), (7760, 2576, 1207)), 2, 6, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0210 : BasePool := (.node gPool6p63_pool63_part_0208
    gPool6p63_pool63_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0211 : BasePool := (.node gPool6p63_pool63_part_0207
    gPool6p63_pool63_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0212 : BasePool := (.leaf ⟨((-4225, 6572, -2696), (6700,
    4729, 1028), (2360, -1660, -7745)), 2, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0213 : BasePool := (.leaf ⟨((-6815, 3364, 3248), (-1340,
    -6905, 4340), (4480, 3052, 6239)), 2, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0214 : BasePool := (.node gPool6p63_pool63_part_0212
    gPool6p63_pool63_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0215 : BasePool := (.leaf ⟨((-5695, 5432, 2524), (1960,
    -1601, 7868), (5660, 6020, -185)), 2, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0216 : BasePool := (.leaf ⟨((-4705, -2272, -6404), (3440,
    5921, -4628), (5860, -5300, -2425)), 2, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0217 : BasePool := (.node gPool6p63_pool63_part_0215
    gPool6p63_pool63_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0218 : BasePool := (.node gPool6p63_pool63_part_0214
    gPool6p63_pool63_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0219 : BasePool := (.node gPool6p63_pool63_part_0211
    gPool6p63_pool63_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0220 : BasePool := (.node gPool6p63_pool63_part_0204
    gPool6p63_pool63_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0221 : BasePool := (.leaf ⟨((-2695, 1540, -7660), (7108,
    -2881, -3080), (-3244, -7592,
    -385)), 3, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0222 : BasePool := (.leaf ⟨((-7711, -2948, -400), (860,
    -1145, -8140), (2848, -7636,
    1375)), 3, 1, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0223 : BasePool := (.node gPool6p63_pool63_part_0221
    gPool6p63_pool63_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0224 : BasePool := (.leaf ⟨((2113, -7816, 1660), (6184,
    2687, 4780), (-5060, 20,
    6535)), 3, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0225 : BasePool := (.leaf ⟨((-4025, 6500, -3140), (-572,
    -3871, -7280), (-7196, -3328,
    2335)), 3, 1, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0226 : BasePool := (.node gPool6p63_pool63_part_0224
    gPool6p63_pool63_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0227 : BasePool := (.node gPool6p63_pool63_part_0223
    gPool6p63_pool63_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0228 : BasePool := (.leaf ⟨((-7465, -1760, 3080), (2464,
    -7735, 1552),
    (2552, 2320, 7511)), 3, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0229 : BasePool := (.leaf ⟨((2695, -1540, 7660), (-1124,
    -8095, -1232), (7732,
    -640, -2849)), 3, 2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0230 : BasePool := (.node gPool6p63_pool63_part_0228
    gPool6p63_pool63_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0231 : BasePool := (.leaf ⟨((3905, -7160, 1340), (-904,
    -1985, -7972),
    (7228, 3620, -1721)), 3, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0232 : BasePool := (.leaf ⟨((1081, 6980, -4292), (-7708,
    2335, 1856), (2780,
    3760, 6815)), 3, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0233 : BasePool := (.node gPool6p63_pool63_part_0231
    gPool6p63_pool63_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0234 : BasePool := (.node gPool6p63_pool63_part_0230
    gPool6p63_pool63_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0235 : BasePool := (.node gPool6p63_pool63_part_0227
    gPool6p63_pool63_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0236 : BasePool := (.leaf ⟨((2569, -5080, 5992), (-7192,
    1015,
    3944), (-3160, -6440, -4105)), 3, 2, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0237 : BasePool := (.leaf ⟨((6751, 20, 4768), (-2932,
    6535,
    4124),
    (-3760, -5060, 5345)), 3, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0238 : BasePool := (.node gPool6p63_pool63_part_0236
    gPool6p63_pool63_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0239 : BasePool := (.leaf ⟨((-6919, -3620, 2708), (-4292,
    6815,
    -1856), (-1420, -2960, -7585)), 3, 2, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0240 : BasePool := (.leaf ⟨((-3497, 5480, 5104), (-2920,
    -6185,
    4640), (6896, 160, 4553)), 3, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0241 : BasePool := (.node gPool6p63_pool63_part_0239
    gPool6p63_pool63_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0242 : BasePool := (.node gPool6p63_pool63_part_0238
    gPool6p63_pool63_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0243 : BasePool := (.leaf ⟨((5569, -4120, -4508), (5992,
    4865, 2956), (1180, -5260, 6265)), 3, 2, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0244 : BasePool := (.leaf ⟨((7721, -1880, -2272), (-2728,
    -2135, -7504), (1120, 7760, -2615)), 3, 2, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0245 : BasePool := (.node gPool6p63_pool63_part_0243
    gPool6p63_pool63_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0246 : BasePool := (.leaf ⟨((2593, -5824, 5260),
    (7024, 4193, 1180), (-3500, 4100, 6265)), 3, 4, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0247 : BasePool := (.leaf ⟨((8191, -88, -1100), (-440,
    7295, -3860), (1012, 3884, 7225)), 3, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0248 : BasePool := (.node gPool6p63_pool63_part_0246
    gPool6p63_pool63_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0249 : BasePool := (.node gPool6p63_pool63_part_0245
    gPool6p63_pool63_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0250 : BasePool := (.node gPool6p63_pool63_part_0242
    gPool6p63_pool63_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0251 : BasePool := (.node gPool6p63_pool63_part_0235
    gPool6p63_pool63_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0252 : BasePool := (.node gPool6p63_pool63_part_0220
    gPool6p63_pool63_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0253 : BasePool := (.node gPool6p63_pool63_part_0189
    gPool6p63_pool63_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0254 : BasePool := (.node gPool6p63_pool63_part_0126
    gPool6p63_pool63_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0255 : BasePool := (.leaf ⟨((6727, 2564, 4060), (1564,
    -7777, 2320), (4540, -1120, -6815)), 3, 4,
    7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0256 : BasePool := (.leaf ⟨((-6919, -4508, -340), (-2300,
    2975, 7360), (-3892, 6256, -3745)), 3, 4, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0257 : BasePool := (.node gPool6p63_pool63_part_0255
    gPool6p63_pool63_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0258 : BasePool := (.leaf ⟨((-3199, -4568, -6100),
    (-6680,
    4865, -140), (3668, 4876, -5575)), 3, 4,
    16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0259 : BasePool := (.leaf ⟨((-6521, 428, -5060), (4460,
    -3455, -6040), (-2428, -7496, 2495)), 3, 4, 20,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0260 : BasePool := (.node gPool6p63_pool63_part_0258
    gPool6p63_pool63_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0261 : BasePool := (.node gPool6p63_pool63_part_0257
    gPool6p63_pool63_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0262 : BasePool := (.leaf ⟨((-4417, 5656, 4100), (-4456,
    -6017, 3500), (5380, -340, 6265)),
    3, 4, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0263 : BasePool := (.leaf ⟨((-8071, 28, -1780), (1340,
    -5345, -6160), (-1172, -6304, 5215)), 3, 4,
    20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0264 : BasePool := (.node gPool6p63_pool63_part_0262
    gPool6p63_pool63_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0265 : BasePool := (.leaf ⟨((-5825, 3356, -4808), (860,
    -6215, -5380), (-5800, -4292, 4031)), 3,
    6, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0266 : BasePool := (.leaf ⟨((-4735, 4588, -4984), (-4820,
    1991, 6412), (4760, 6580, 1535)), 3, 6, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0267 : BasePool := (.node gPool6p63_pool63_part_0265
    gPool6p63_pool63_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0268 : BasePool := (.node gPool6p63_pool63_part_0264
    gPool6p63_pool63_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0269 : BasePool := (.node gPool6p63_pool63_part_0261
    gPool6p63_pool63_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0270 : BasePool := (.leaf ⟨((3745, -3892, 6256), (340,
    -6919, -4508), (7360, 2300,
    -2975)), 3, 6, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0271 : BasePool := (.leaf ⟨((55, 8240, -640), (3632,
    -599,
    -7400), (-7424, -232, -3625)),
    4, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0272 : BasePool := (.node gPool6p63_pool63_part_0270
    gPool6p63_pool63_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0273 : BasePool := (.leaf ⟨((-5473, -5564, -2720), (3364,
    377, -7540), (5200, -6100,
    2015)), 4, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0274 : BasePool := (.leaf ⟨((4927, -6364, 1880), (3364,
    377,
    -7540), (5720, 5260, 2815)),
    4, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0275 : BasePool := (.node gPool6p63_pool63_part_0273
    gPool6p63_pool63_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0276 : BasePool := (.node gPool6p63_pool63_part_0272
    gPool6p63_pool63_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0277 : BasePool := (.leaf ⟨((-6457, -4676, -2180), (4924,
    -4543, -4840), (1540,
    -5080, 6335)), 4, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0278 : BasePool := (.leaf ⟨((1079, -6128, 5440), (1040,
    5545, 6040), (-8128, -104,
    1495)), 4, 1, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0279 : BasePool := (.node gPool6p63_pool63_part_0277
    gPool6p63_pool63_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0280 : BasePool := (.leaf ⟨((4511, -6752, 1540), (4400,
    1375, -6860), (5348, 4564,
    4345)), 4, 1, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0281 : BasePool := (.leaf ⟨((-3713, 7316, -1000), (-3884,
    -2887, -6700), (-6280, -2540,
    4735)), 4, 1, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0282 : BasePool := (.node gPool6p63_pool63_part_0280
    gPool6p63_pool63_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0283 : BasePool := (.node gPool6p63_pool63_part_0279
    gPool6p63_pool63_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0284 : BasePool := (.node gPool6p63_pool63_part_0276
    gPool6p63_pool63_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0285 : BasePool := (.node gPool6p63_pool63_part_0269
    gPool6p63_pool63_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0286 : BasePool := (.leaf ⟨((3017, 4480, 6256), (-5120,
    6185, -1960), (-5744, -3160, 5033)), 4, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0287 : BasePool := (.leaf ⟨((3529, -160, 7472), (2272,
    7895,
    -904), (-7120, 2440, 3415)), 4, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0288 : BasePool := (.node gPool6p63_pool63_part_0286
    gPool6p63_pool63_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0289 : BasePool := (.leaf ⟨((7679, -1160, -2828), (472,
    -7105,
    4196), (-3020, -4060, -6535)), 4, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0290 : BasePool := (.leaf ⟨((-6559, -4100, -2912),
    (-3812,
    7175,
    -1516), (3280, 140, -7585)), 4, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0291 : BasePool := (.node gPool6p63_pool63_part_0289
    gPool6p63_pool63_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0292 : BasePool := (.node gPool6p63_pool63_part_0288
    gPool6p63_pool63_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0293 : BasePool := (.leaf ⟨((5825, -860, 5800), (-3356,
    6215, 4292), (-4808, -5380, 4031)), 4, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0294 : BasePool := (.leaf ⟨((-5473, -2720, -5564), (5200,
    2015,
    -6100), (3364, -7540, 377)), 4, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0295 : BasePool := (.node gPool6p63_pool63_part_0293
    gPool6p63_pool63_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0296 : BasePool := (.leaf ⟨((-4031, 7160, -892), (-7192,
    -3905, 1156), (580, 1340, 8135)), 4, 3, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0297 : BasePool := (.leaf ⟨((5407, -580, 6224), (-5860,
    -3335,
    4780), (2176, -7540, -2593)), 4, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0298 : BasePool := (.node gPool6p63_pool63_part_0296
    gPool6p63_pool63_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0299 : BasePool := (.node gPool6p63_pool63_part_0295
    gPool6p63_pool63_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0300 : BasePool := (.node gPool6p63_pool63_part_0292
    gPool6p63_pool63_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0301 : BasePool := (.leaf ⟨((5921, -5300,
    2272), (4628, 2425, -6404), (3440, 5860, 4705)), 4, 3, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0302 : BasePool := (.leaf ⟨((-7465, -440, 3520),
    (-3256, 4105, -6392), (-1408, -7160, -3881)), 4, 3, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0303 : BasePool := (.node gPool6p63_pool63_part_0301
    gPool6p63_pool63_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0304 : BasePool := (.leaf ⟨((5641, -1240,
    5912), (88, 8105, 1616), (-6040, -1040, 5545)), 4, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0305 : BasePool := (.leaf ⟨((2111, -7160, -3548),
    (6952, 3455, -2836), (3940, -2260, 6905)), 4, 3, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0306 : BasePool := (.node gPool6p63_pool63_part_0304
    gPool6p63_pool63_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0307 : BasePool := (.node gPool6p63_pool63_part_0303
    gPool6p63_pool63_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0308 : BasePool := (.leaf ⟨((-7735,
    -1040, -2720), (16, -7735, 2912), (-2912, 2720, 7241)), 4, 3, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0309 : BasePool := (.leaf ⟨((5407, 6224,
    -580), (-2176, 2593, 7540), (5860, -4780, 3335)), 4, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0310 : BasePool := (.node gPool6p63_pool63_part_0308
    gPool6p63_pool63_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0311 : BasePool := (.leaf ⟨((-3103, 7504,
    1540), (6496, 1697, 4820), (4060, 3020, -6535)), 4, 4, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0312 : BasePool := (.leaf ⟨((6497, -4796, -1760),
    (-2596, -647, -7820), (4400, 6700, -2015)), 4, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0313 : BasePool := (.node gPool6p63_pool63_part_0311
    gPool6p63_pool63_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0314 : BasePool := (.node gPool6p63_pool63_part_0310
    gPool6p63_pool63_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0315 : BasePool := (.node gPool6p63_pool63_part_0307
    gPool6p63_pool63_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0316 : BasePool := (.node gPool6p63_pool63_part_0300
    gPool6p63_pool63_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0317 : BasePool := (.node gPool6p63_pool63_part_0285
    gPool6p63_pool63_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0318 : BasePool := (.leaf ⟨((7711, -2848, 860), (-400,
    1375,
    8140), (-2948, -7636, 1145)), 4, 4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0319 : BasePool := (.leaf ⟨((-7465, 3520, -440), (1408,
    3881, 7160), (3256, 6392, -4105)), 4, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0320 : BasePool := (.node gPool6p63_pool63_part_0318
    gPool6p63_pool63_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0321 : BasePool := (.leaf ⟨((-5369, -5908, -2140),
    (-6100,
    4225, 3640), (-1508, 3944, -7105)), 4, 4, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0322 : BasePool := (.leaf ⟨((7415, 3640, 280), (3080,
    -5897,
    -4904), (-1960, 4504, -6647)), 4, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0323 : BasePool := (.node gPool6p63_pool63_part_0321
    gPool6p63_pool63_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0324 : BasePool := (.node gPool6p63_pool63_part_0320
    gPool6p63_pool63_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0325 : BasePool := (.leaf ⟨((-5215, 1780, 6160), (-6380,
    -2233, -4756), (640, -7756, 2783)), 4, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0326 : BasePool := (.leaf ⟨((1015, -8120, -1160), (7192,
    319, 4060), (-3944, -1508, 7105)), 1, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0327 : BasePool := (.node gPool6p63_pool63_part_0325
    gPool6p63_pool63_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0328 : BasePool := (.leaf ⟨((5085, 3690, 5370), (-2610,
    7395, -2610), (-5970, -90, 5715)), 0, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0329 : BasePool := (.leaf ⟨((435, 7830, -2610), (-7470,
    1485, 3210), (3510, 2190, 7155)), 0, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0330 : BasePool := (.node gPool6p63_pool63_part_0328
    gPool6p63_pool63_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0331 : BasePool := (.node gPool6p63_pool63_part_0327
    gPool6p63_pool63_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0332 : BasePool := (.node gPool6p63_pool63_part_0324
    gPool6p63_pool63_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0333 : BasePool := (.leaf ⟨((1805, -7790, 2090), (8018,
    1501, -1330), (874, 2318, 7885)), 3, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0334 : BasePool := (.leaf ⟨((-6985, 400, 4400), (4400,
    1375,
    6860), (-400, 8140, -1375)), 3, 0, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0335 : BasePool := (.node gPool6p63_pool63_part_0333
    gPool6p63_pool63_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0336 : BasePool := (.leaf ⟨((2925, -6390, 4350), (-5478,
    -4995, -3654), (5454, -1590, -6003)), 0, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0337 : BasePool := (.leaf ⟨((5695, -5660, 1960), (-5860,
    -4705, 3440), (-1240, -3760, -7255)), 1, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0338 : BasePool := (.node gPool6p63_pool63_part_0336
    gPool6p63_pool63_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0339 : BasePool := (.node gPool6p63_pool63_part_0335
    gPool6p63_pool63_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0340 : BasePool := (.leaf ⟨((-1415, 5060, -6380), (-6380,
    3335, 4060), (5060, 5620, 3335)), 3, 0,
    17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0341 : BasePool := (.leaf ⟨((-7775, 140, -2800), (140,
    -8225, -800), (-2800, -800, 7735)), 4, 0, 10,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0342 : BasePool := (.node gPool6p63_pool63_part_0340
    gPool6p63_pool63_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0343 : BasePool := (.leaf ⟨((819, -4410, -6942), (-2730,
    6435, -4410), (7758, 2730, -819)), 0, 3, 8,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0344 : BasePool := (.leaf ⟨((-4735, 2540, 6280), (-3220,
    -7585, 640), (5960, -2080, 5335)), 2, 0, 15,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0345 : BasePool := (.node gPool6p63_pool63_part_0343
    gPool6p63_pool63_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0346 : BasePool := (.node gPool6p63_pool63_part_0342
    gPool6p63_pool63_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0347 : BasePool := (.node gPool6p63_pool63_part_0339
    gPool6p63_pool63_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0348 : BasePool := (.node gPool6p63_pool63_part_0332
    gPool6p63_pool63_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0349 : BasePool := (.leaf ⟨((-1985, -7900, 1400), (3100,
    575, 7640), (-7400,
    2360, 2825)), 4, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0350 : BasePool := (.leaf ⟨((3789, 1890, 7098), (-6510,
    -2835, 4230), (3402, -7530,
    189)), 0, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0351 : BasePool := (.node gPool6p63_pool63_part_0349
    gPool6p63_pool63_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0352 : BasePool := (.leaf ⟨((819, 2730, 7758), (-4410,
    -6435, 2730), (6942, -4410,
    819)), 0, 3, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0353 : BasePool := (.leaf ⟨((6525, -2610, 4350), (-3102,
    3555, 6786), (-4014, -6990,
    1827)), 0, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0354 : BasePool := (.node gPool6p63_pool63_part_0352
    gPool6p63_pool63_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0355 : BasePool := (.node gPool6p63_pool63_part_0351
    gPool6p63_pool63_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0356 : BasePool := (.leaf ⟨((-6531, 4050, -3042), (270,
    5235, 6390), (5058,
    4950, -4269)), 0, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0357 : BasePool := (.leaf ⟨((-7967, -1856, 1180), (-1744,
    8033, 860), (-1340, 580,
    -8135)), 1, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0358 : BasePool := (.node gPool6p63_pool63_part_0356
    gPool6p63_pool63_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0359 : BasePool := (.leaf ⟨((7585, -140, 3280), (-1516,
    7175, 3812), (-2912, -4100,
    6559)), 1, 2, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0360 : BasePool := (.leaf ⟨((1991, 4820, -6412), (-4588,
    -4735, -4984), (-6580, 4760,
    1535)), 1, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0361 : BasePool := (.node gPool6p63_pool63_part_0359
    gPool6p63_pool63_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0362 : BasePool := (.node gPool6p63_pool63_part_0358
    gPool6p63_pool63_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0363 : BasePool := (.node gPool6p63_pool63_part_0355
    gPool6p63_pool63_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0364 : BasePool := (.leaf ⟨((2615, -7840, 80), (-7136,
    -2345,
    3448), (-3248, -1160, -7511)), 1, 3, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0365 : BasePool := (.leaf ⟨((8183, 56, 1160), (1144,
    1033,
    -8120),
    (-200, 8200, 1015)), 1, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0366 : BasePool := (.node gPool6p63_pool63_part_0364
    gPool6p63_pool63_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0367 : BasePool := (.leaf ⟨((-4735, 3500, -5800), (4820,
    6713, 116),
    (4760, -3316, -5887)), 1, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0368 : BasePool := (.leaf ⟨((-809, 6280, 5312), (-1912,
    -5335, 6016), (8000,
    -640, 1975)), 2, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0369 : BasePool := (.node gPool6p63_pool63_part_0367
    gPool6p63_pool63_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0370 : BasePool := (.node gPool6p63_pool63_part_0366
    gPool6p63_pool63_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0371 : BasePool := (.leaf ⟨((-673, 7760, 2764), (160,
    2785,
    -7780),
    (-8236, -580, -377)), 2, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0372 : BasePool := (.leaf ⟨((7937, -1816, 1420), (1784,
    8063, 340), (-1460,
    -20, 8135)), 2, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0373 : BasePool := (.node gPool6p63_pool63_part_0371
    gPool6p63_pool63_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0374 : BasePool := (.leaf ⟨((-7225, 1100, -3860), (-4012,
    -2209, 6880), (-116,
    7888, 2465)), 2, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0375 : BasePool := (.leaf ⟨((-4417, 956, -6920), (-6844,
    -2233, 4060), (-1400, 7900,
    1985)), 2, 4, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0376 : BasePool := (.node gPool6p63_pool63_part_0374
    gPool6p63_pool63_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0377 : BasePool := (.node gPool6p63_pool63_part_0373
    gPool6p63_pool63_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0378 : BasePool := (.node gPool6p63_pool63_part_0370
    gPool6p63_pool63_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0379 : BasePool := (.node gPool6p63_pool63_part_0363
    gPool6p63_pool63_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0380 : BasePool := (.node gPool6p63_pool63_part_0348
    gPool6p63_pool63_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0381 : BasePool := (.node gPool6p63_pool63_part_0317
    gPool6p63_pool63_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0382 : BasePool := (.leaf ⟨((2887, -5260,
    -5684), (-6580, -4865, 1160), (-4084, 4120, -5887)), 3, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0383 : BasePool := (.leaf ⟨((-647, 4796,
    6700), (2596, 6497, -4400), (-7820, 1760, -2015)), 3, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0384 : BasePool := (.node gPool6p63_pool63_part_0382
    gPool6p63_pool63_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0385 : BasePool := (.leaf ⟨((-7465,
    3520, 440), (1408, 3881, -7160), (-3256, -6392, -4105)), 3, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0386 : BasePool := (.leaf ⟨((2785, 4796,
    -6128), (-5860, 5575, 1700), (5120, 3772, 5279)), 3, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0387 : BasePool := (.node gPool6p63_pool63_part_0385
    gPool6p63_pool63_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0388 : BasePool := (.node gPool6p63_pool63_part_0384
    gPool6p63_pool63_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0389 : BasePool := (.leaf ⟨((2807, 3976, -6680), (5176,
    4343, 4760), (5800, -5800, -1015)), 4, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0390 : BasePool := (.leaf ⟨((6199, 3200, -4432), (-3968,
    -1975, -6976), (-3760, 7360, 55)), 4, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0391 : BasePool := (.node gPool6p63_pool63_part_0389
    gPool6p63_pool63_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0392 : BasePool := (.leaf ⟨((-479, 3500, 7472), (2572,
    7175,
    -3196), (-7840, 2140, -1505)), 4, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0393 : BasePool := (.leaf ⟨((-7511, 1160, 3248), (-3448,
    -2345, -7136), (-80, -7840, 2615)), 4, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0394 : BasePool := (.node gPool6p63_pool63_part_0392
    gPool6p63_pool63_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0395 : BasePool := (.node gPool6p63_pool63_part_0391
    gPool6p63_pool63_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0396 : BasePool := (.node gPool6p63_pool63_part_0388
    gPool6p63_pool63_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0397 : BasePool := (.leaf ⟨((1235, 4750, 6650), (-190,
    -6707, 4826), (8170, -874, -893)), 3, 6, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0398 : BasePool := (.leaf ⟨((-6905, -1340, 4340), (4460,
    -505, 6940), (-860, 8140, 1145)), 2, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0399 : BasePool := (.node gPool6p63_pool63_part_0397
    gPool6p63_pool63_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0400 : BasePool := (.leaf ⟨((3935, 2720, -6740), (-5440,
    6185, -680), (4820, 4760, 4735)), 2, 0, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0401 : BasePool := (.leaf ⟨((-4851, -6450, -1782), (990,
    1485, -8070), (6618, -4950, -99)), 0, 3, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0402 : BasePool := (.node gPool6p63_pool63_part_0400
    gPool6p63_pool63_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0403 : BasePool := (.node gPool6p63_pool63_part_0399
    gPool6p63_pool63_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0404 : BasePool := (.leaf ⟨((6905, 4460, 860), (-4276,
    5855,
    3968), (1532, -3760, 7199)), 1, 3, 11,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0405 : BasePool := (.leaf ⟨((-3455, -3860, 6440), (-7084,
    4025, -1388), (-2488, -6100, -4991)), 2, 3, 8,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0406 : BasePool := (.node gPool6p63_pool63_part_0404
    gPool6p63_pool63_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0407 : BasePool := (.leaf ⟨((3385, 7420, 1340), (-4540,
    833,
    6856), (6020, -3544, 4417)), 2, 6, 12,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0408 : BasePool := (.leaf ⟨((1799, 5740, 5668), (-332,
    5855,
    -5824), (-8060, 1040, 1505)), 4, 3, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0409 : BasePool := (.node gPool6p63_pool63_part_0407
    gPool6p63_pool63_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0410 : BasePool := (.node gPool6p63_pool63_part_0406
    gPool6p63_pool63_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0411 : BasePool := (.node gPool6p63_pool63_part_0403
    gPool6p63_pool63_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0412 : BasePool := (.node gPool6p63_pool63_part_0396
    gPool6p63_pool63_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0413 : BasePool := (.leaf ⟨((2755, -1102, -7714), (5510,
    6061, 1102), (5510, -5510,
    2755)), 4, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0414 : BasePool := (.leaf ⟨((-65, 1540, -8120), (5180,
    6335,
    1160), (6440, -5080, -1015)),
    1, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0415 : BasePool := (.node gPool6p63_pool63_part_0413
    gPool6p63_pool63_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0416 : BasePool := (.leaf ⟨((2785, -7580, 1760), (6940,
    3265, 3080), (-3520, 440, 7465)),
    2, 0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0417 : BasePool := (.leaf ⟨((5715, 4830, 3510), (2610,
    2349,
    -7482), (-5370, 6282, 99)), 0, 6, 8,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0418 : BasePool := (.node gPool6p63_pool63_part_0416
    gPool6p63_pool63_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0419 : BasePool := (.node gPool6p63_pool63_part_0415
    gPool6p63_pool63_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0420 : BasePool := (.leaf ⟨((2717, 3230, 7106), (3230,
    -7315, 2090), (7106, 2090, -3667)), 1,
    2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0421 : BasePool := (.leaf ⟨((-1975, -640, 8000), (640,
    -8225, -500), (8000, 500, 2015)), 1, 0, 5,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0422 : BasePool := (.node gPool6p63_pool63_part_0420
    gPool6p63_pool63_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0423 : BasePool := (.leaf ⟨((5215, 6160, -1780), (4720,
    -2135, 6440), (4340, -5080, -4865)), 2, 0,
    15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0424 : BasePool := (.leaf ⟨((3501, 270, -7482), (5970,
    -5085, 2610), (-4518, -6510, -2349)), 0, 2, 12,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0425 : BasePool := (.node gPool6p63_pool63_part_0423
    gPool6p63_pool63_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0426 : BasePool := (.node gPool6p63_pool63_part_0422
    gPool6p63_pool63_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0427 : BasePool := (.node gPool6p63_pool63_part_0419
    gPool6p63_pool63_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0428 : BasePool := (.leaf ⟨((2925, 1110, 7650), (-7722,
    45,
    2946), (354, -8190,
    1053)), 0, 3, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0429 : BasePool := (.leaf ⟨((-7725, 2862, -666), (1890,
    3405, -7290), (-2250, -6966,
    -3837)), 0, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0430 : BasePool := (.node gPool6p63_pool63_part_0428
    gPool6p63_pool63_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0431 : BasePool := (.leaf ⟨((-5687, -2960, -5216), (400,
    6985, -4400), (5984,
    -3280, -4663)), 1, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0432 : BasePool := (.leaf ⟨((-1351, -2140, -7868), (8068,
    -1505, -976), (-1180,
    -7840, 2335)), 2, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0433 : BasePool := (.node gPool6p63_pool63_part_0431
    gPool6p63_pool63_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0434 : BasePool := (.node gPool6p63_pool63_part_0430
    gPool6p63_pool63_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0435 : BasePool := (.leaf ⟨((-3017, -5120, 5744), (-4480,
    6185,
    3160), (-6256, -1960, -5033)), 2, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0436 : BasePool := (.leaf ⟨((-647, 2596, 7820), (4796,
    6497,
    -1760), (-6700, 4400, -2015)), 2, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0437 : BasePool := (.node gPool6p63_pool63_part_0435
    gPool6p63_pool63_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0438 : BasePool := (.leaf ⟨((3591, -3420, 6612), (5700,
    5985, 0), (-4788, 4560, 4959)), 0, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0439 : BasePool := (.leaf ⟨((3385, -1340, 7420), (-20,
    -8135,
    -1460), (7540, 580, -3335)), 1, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0440 : BasePool := (.node gPool6p63_pool63_part_0438
    gPool6p63_pool63_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0441 : BasePool := (.node gPool6p63_pool63_part_0437
    gPool6p63_pool63_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0442 : BasePool := (.node gPool6p63_pool63_part_0434
    gPool6p63_pool63_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0443 : BasePool := (.node gPool6p63_pool63_part_0427
    gPool6p63_pool63_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0444 : BasePool := (.node gPool6p63_pool63_part_0412
    gPool6p63_pool63_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0445 : BasePool := (.leaf ⟨((7615, -3160, 580), (2920,
    6185,
    -4640), (1340, 4480, 6815)), 3, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0446 : BasePool := (.leaf ⟨((5129,
    1400, 6328), (6328, -2825, -4504), (1400, 7640, -2825)), 2, 3, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0447 : BasePool := (.node gPool6p63_pool63_part_0445
    gPool6p63_pool63_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0448 : BasePool := (.leaf ⟨((1289,
    -4120, 7048), (8152, 265, -1336), (440, 7160, 4105)), 2, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0449 : BasePool := (.leaf ⟨((3169, -7420,
    -1792), (-4508, -3385, 6044), (-6160, -1340, -5345)), 4, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0450 : BasePool := (.node gPool6p63_pool63_part_0448
    gPool6p63_pool63_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0451 : BasePool := (.node gPool6p63_pool63_part_0447
    gPool6p63_pool63_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0452 : BasePool := (.leaf ⟨((5491, -5662, -2470), (-5890,
    -5795, 190), (-1862, 1634, -7885)), 4, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0453 : BasePool := (.leaf ⟨((-5335, -4280, 4640), (-5240,
    -385, -6380), (3520, -7060, -2465)), 3, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0454 : BasePool := (.node gPool6p63_pool63_part_0452
    gPool6p63_pool63_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0455 : BasePool := (.leaf ⟨((-6535, -5060, 20), (-4820,
    6215, -2540), (1540, -2020, -7865)), 3, 0, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0456 : BasePool := (.leaf ⟨((-7875, -1134, -2238), (1650,
    3213, -7434), (1890, -7530, -2835)), 0, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0457 : BasePool := (.node gPool6p63_pool63_part_0455
    gPool6p63_pool63_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0458 : BasePool := (.node gPool6p63_pool63_part_0454
    gPool6p63_pool63_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0459 : BasePool := (.node gPool6p63_pool63_part_0451
    gPool6p63_pool63_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0460 : BasePool := (.leaf ⟨((-5249, -6380, -232), (-2668,
    2465, -7424), (5800, -4640, -3625)), 2,
    2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0461 : BasePool := (.leaf ⟨((3335, -580, 7540), (-2668,
    -7801, 580), (7076, -2668, -3335)), 2, 4, 7,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0462 : BasePool := (.node gPool6p63_pool63_part_0460
    gPool6p63_pool63_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0463 : BasePool := (.leaf ⟨((265, 1000, 8200), (8200,
    -1025,
    -140), (1000, 8140, -1025)), 1, 0, 13,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0464 : BasePool := (.leaf ⟨((-2785, -5860, 5120), (7780,
    -1985, 1960), (-160, 5480, 6185)), 1, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0465 : BasePool := (.node gPool6p63_pool63_part_0463
    gPool6p63_pool63_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0466 : BasePool := (.node gPool6p63_pool63_part_0462
    gPool6p63_pool63_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0467 : BasePool := (.leaf ⟨((-5335, -6280, -640), (-5960,
    4735, 3220), (-2080, 2540, -7585)), 1, 0,
    20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0468 : BasePool := (.leaf ⟨((-7465, -1760, 3080), (-3520,
    2785, -6940), (440, -7580, -3265)), 3, 0, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0469 : BasePool := (.node gPool6p63_pool63_part_0467
    gPool6p63_pool63_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0470 : BasePool := (.leaf ⟨((-4735, 1000, -6700), (5800,
    -3625, -4640), (-3500, -7360, 1375)), 3, 0,
    11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0471 : BasePool := (.leaf ⟨((-2465, -3860, -6880), (6380,
    -5215, 640), (-4640, -5120, 4535)), 2, 0, 20,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0472 : BasePool := (.node gPool6p63_pool63_part_0470
    gPool6p63_pool63_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0473 : BasePool := (.node gPool6p63_pool63_part_0469
    gPool6p63_pool63_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0474 : BasePool := (.node gPool6p63_pool63_part_0466
    gPool6p63_pool63_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0475 : BasePool := (.node gPool6p63_pool63_part_0459
    gPool6p63_pool63_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0476 : BasePool := (.leaf ⟨((4345, 6860, 1540), (1540,
    -2695, 7660), (6860,
    -3740, -2695)), 3, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0477 : BasePool := (.leaf ⟨((2349, 4830, 6282), (-2610,
    -5715, 5370), (7482, -3510,
    -99)), 0, 2, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0478 : BasePool := (.node gPool6p63_pool63_part_0476
    gPool6p63_pool63_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0479 : BasePool := (.leaf ⟨((-2349, -4830, 6282), (2610,
    5715, 5370), (-7482, 3510,
    -99)), 0, 3, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0480 : BasePool := (.leaf ⟨((6525, 4626, 2082), (-4350,
    3357, 6174), (2610, -5970, 5085)),
    0, 6, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0481 : BasePool := (.node gPool6p63_pool63_part_0479
    gPool6p63_pool63_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0482 : BasePool := (.node gPool6p63_pool63_part_0478
    gPool6p63_pool63_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0483 : BasePool := (.leaf ⟨((1439, -4348, -6880), (5860,
    -4295, 3940), (-5648,
    -5564, 2335)), 1, 1, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0484 : BasePool := (.leaf ⟨((5503, 904, 6100), (-3896,
    6847,
    2500), (-4780, -4540,
    4985)), 1, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0485 : BasePool := (.node gPool6p63_pool63_part_0483
    gPool6p63_pool63_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0486 : BasePool := (.leaf ⟨((-7039, 2552, 3500), (3640,
    7105, 2140), (-2348, 3364,
    -7175)), 1, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0487 : BasePool := (.leaf ⟨((6329, 5060, -1628), (1628,
    -4255, -6896), (-5060, 4960,
    -4255)), 2, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0488 : BasePool := (.node gPool6p63_pool63_part_0486
    gPool6p63_pool63_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0489 : BasePool := (.node gPool6p63_pool63_part_0485
    gPool6p63_pool63_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0490 : BasePool := (.node gPool6p63_pool63_part_0482
    gPool6p63_pool63_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0491 : BasePool := (.leaf ⟨((6401, -1420, 5032), (5132,
    185,
    -6476), (1000, 8140, 1025)), 2, 3, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0492 : BasePool := (.leaf ⟨((769, -692, -8200), (8140,
    -1145, 860),
    (-1208, -8156, 575)), 2, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0493 : BasePool := (.node gPool6p63_pool63_part_0491
    gPool6p63_pool63_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0494 : BasePool := (.leaf ⟨((-7721, -2728, 1120), (1880,
    -2135,
    7760), (-2272, 7504, 2615)), 3, 1, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0495 : BasePool := (.leaf ⟨((-4703, -5260, -4304), (2540,
    -6215,
    4820), (-6304, 1420, 5153)), 3, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0496 : BasePool := (.node gPool6p63_pool63_part_0494
    gPool6p63_pool63_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0497 : BasePool := (.node gPool6p63_pool63_part_0493
    gPool6p63_pool63_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0498 : BasePool := (.leaf ⟨((-6649, -1868, -4540),
    (-4820, 3935, 5440), (932, 7024, -4255)), 3, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0499 : BasePool := (.leaf ⟨((-185, 5132, -6476), (1420,
    6401, 5032), (8140, -1000, -1025)), 3, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0500 : BasePool := (.node gPool6p63_pool63_part_0498
    gPool6p63_pool63_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0501 : BasePool := (.leaf ⟨((3415, -6520, 3760), (7160,
    4087, 584), (-2320, 3016, 7337)), 3, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0502 : BasePool := (.leaf ⟨((-2695, -7660, 1540), (3740,
    -2695,
    -6860), (6860, -1540, 4345)), 2, 0, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0503 : BasePool := (.node gPool6p63_pool63_part_0501
    gPool6p63_pool63_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0504 : BasePool := (.node gPool6p63_pool63_part_0500
    gPool6p63_pool63_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0505 : BasePool := (.node gPool6p63_pool63_part_0497
    gPool6p63_pool63_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0506 : BasePool := (.node gPool6p63_pool63_part_0490
    gPool6p63_pool63_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0507 : BasePool := (.node gPool6p63_pool63_part_0475
    gPool6p63_pool63_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0508 : BasePool := (.node gPool6p63_pool63_part_0444
    gPool6p63_pool63_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0509 : BasePool := (.node gPool6p63_pool63_part_0381
    gPool6p63_pool63_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p63_pool63_part_0510 : BasePool := (.node gPool6p63_pool63_part_0254
    gPool6p63_pool63_part_0509)

/-- Generated certificate root. -/
noncomputable def pool63 : BasePool := gPool6p63_pool63_part_0510

theorem pool63_ok : poolValid 19 29 dirs19 dirs29 pool63 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
