/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p42 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool42` for the quad geo pool6p42 case. -/
noncomputable abbrev gPool6p42_pool42_part_0000 : BasePool := (.leaf ⟨((-5887, 116, 5800), (4916,
    4487, 4900), (-3080, 6940, -3265)), 2, 4, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0001 : BasePool := (.leaf ⟨((7097, -3196, -2780), (-4196,
    -6047, -3760), (-580, 4640, -6815)), 2, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0002 : BasePool := (.node gPool6p42_pool42_part_0000
    gPool6p42_pool42_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0003 : BasePool := (.leaf ⟨((5335, 6304, -328),
    (-4640, 3625, -5800), (-4280, 3928, 5879)), 2, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0004 : BasePool := (.leaf ⟨((-6815, -1856, 4292),
    (3760, 2335, 6980), (-2780, 7708, -1081)), 2, 5, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0005 : BasePool := (.node gPool6p42_pool42_part_0003
    gPool6p42_pool42_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0006 : BasePool := (.node gPool6p42_pool42_part_0002
    gPool6p42_pool42_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0007 : BasePool := (.leaf ⟨((-3335,
    -6812, 3284), (580, -3809, -7312), (7540, -2720, 2015)), 2, 5, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0008 : BasePool := (.leaf ⟨((1345, -5828,
    -5704), (-8060, -71, -1828), (1240, 5860, -5695)), 2, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0009 : BasePool := (.node gPool6p42_pool42_part_0007
    gPool6p42_pool42_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0010 : BasePool := (.leaf ⟨((-1015, 200,
    8200), (-1160, -8183, 56), (8120, -1144, 1033)), 2, 5, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0011 : BasePool := (.leaf ⟨((385, -8216, 812),
    (-5240, 385, 6380), (-6380, -812, -5191)), 2, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0012 : BasePool := (.node gPool6p42_pool42_part_0010
    gPool6p42_pool42_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0013 : BasePool := (.node gPool6p42_pool42_part_0009
    gPool6p42_pool42_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0014 : BasePool := (.node gPool6p42_pool42_part_0006
    gPool6p42_pool42_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0015 : BasePool := (.leaf ⟨((-3265, 3080, 6940), (5800,
    5887, 116), (-4900, 4916, -4487)), 2, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0016 : BasePool := (.leaf ⟨((3335,
    -5620, -5060), (7540, 2047, 2696), (-580, -5704, 5953)), 2, 5, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0017 : BasePool := (.node gPool6p42_pool42_part_0015
    gPool6p42_pool42_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0018 : BasePool := (.leaf ⟨((-6583, 2080, 4544), (4640,
    5335, 4280), (-1856, 5960, -5417)), 3, 3, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0019 : BasePool := (.leaf ⟨((-2617, -6380, 4556), (7820,
    -2465, 1040), (556, 4640, 6817)), 3, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0020 : BasePool := (.node gPool6p42_pool42_part_0018
    gPool6p42_pool42_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0021 : BasePool := (.node gPool6p42_pool42_part_0017
    gPool6p42_pool42_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0022 : BasePool := (.leaf ⟨((-263, -8260, -116), (1540,
    65,
    -8120), (8116, -280, 1537)), 3, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0023 : BasePool := (.leaf ⟨((4225, -6700, -2360), (6572,
    4729, -1660), (2696, -1028, 7745)), 3, 4, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0024 : BasePool := (.node gPool6p42_pool42_part_0022
    gPool6p42_pool42_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0025 : BasePool := (.leaf ⟨((6391, -88, -5240), (-5080,
    -2135, -6160), (-1288, 7984, -1705)), 3, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0026 : BasePool := (.leaf ⟨((5831, -1508, 5660), (3740,
    7105, -1960), (-4508, 3944, 5695)), 3, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0027 : BasePool := (.node gPool6p42_pool42_part_0025
    gPool6p42_pool42_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0028 : BasePool := (.node gPool6p42_pool42_part_0024
    gPool6p42_pool42_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0029 : BasePool := (.node gPool6p42_pool42_part_0021
    gPool6p42_pool42_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0030 : BasePool := (.node gPool6p42_pool42_part_0014
    gPool6p42_pool42_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0031 : BasePool := (.leaf ⟨((-671, 8228, 400), (-1340,
    -505,
    8140), (8128, 596,
    1375)), 3, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0032 : BasePool := (.leaf ⟨((-5447, 1196, 6100), (-6196,
    -1697, -5200), (500, -8000,
    2015)), 3, 4, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0033 : BasePool := (.node gPool6p42_pool42_part_0031
    gPool6p42_pool42_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0034 : BasePool := (.leaf ⟨((1567, 944, -8060), (1856,
    -8033, -580), (-7900,
    -1700, -1735)), 3, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0035 : BasePool := (.leaf ⟨((2815, 1880, 7540), (5720,
    4927,
    -3364), (-5260, 6364,
    377)), 3, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0036 : BasePool := (.node gPool6p42_pool42_part_0034
    gPool6p42_pool42_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0037 : BasePool := (.node gPool6p42_pool42_part_0033
    gPool6p42_pool42_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0038 : BasePool := (.leaf ⟨((1865, -1616, -7888), (3760,
    -6985, 2320),
    (-7120, -4112, -841)), 3, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0039 : BasePool := (.leaf ⟨((4535, 3616, 5888), (4640,
    3625,
    -5800), (-5120,
    6488, -41)), 3, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0040 : BasePool := (.node gPool6p42_pool42_part_0038
    gPool6p42_pool42_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0041 : BasePool := (.leaf ⟨((-3335, 6812, -3284), (-580,
    -3809, -7312), (-7540,
    -2720, 2015)), 3, 5, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0042 : BasePool := (.leaf ⟨((2015, 6700, 4400), (-7820,
    647,
    2596), (1760, -4796,
    6497)), 3, 5, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0043 : BasePool := (.node gPool6p42_pool42_part_0041
    gPool6p42_pool42_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0044 : BasePool := (.node gPool6p42_pool42_part_0040
    gPool6p42_pool42_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0045 : BasePool := (.node gPool6p42_pool42_part_0037
    gPool6p42_pool42_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0046 : BasePool := (.leaf ⟨((2465, -3536, 7052), (4640,
    6625,
    1700), (-6380, 3452, 3961)), 3, 5, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0047 : BasePool := (.leaf ⟨((-2785, 7612, 1616), (-7780,
    -2759,
    -412), (160, -1660, 8095)), 3, 5, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0048 : BasePool := (.node gPool6p42_pool42_part_0046
    gPool6p42_pool42_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0049 : BasePool := (.leaf ⟨((4127, 3520, -6236), (7120,
    -2785,
    3140), (-764, -6940, -4423)), 4, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0050 : BasePool := (.leaf ⟨((-4729, 6580, -1628), (-5428,
    -4865,
    -3896), (-4060, -1160, 7105)), 4, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0051 : BasePool := (.node gPool6p42_pool42_part_0049
    gPool6p42_pool42_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0052 : BasePool := (.node gPool6p42_pool42_part_0048
    gPool6p42_pool42_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0053 : BasePool := (.leaf ⟨((-2815, -7640, 1420),
    (-4904, 575, -6628), (6028, -3100, -4729)), 4, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0054 : BasePool := (.leaf ⟨((-809, -7840, -2488),
    (1312, 2345, -7816), (8120, -1160, 1015)), 4, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0055 : BasePool := (.node gPool6p42_pool42_part_0053
    gPool6p42_pool42_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0056 : BasePool := (.leaf ⟨((2783, 640, 7756),
    (-6160, 5215, 1780), (-4756, -6380, 2233)), 4, 3, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0057 : BasePool := (.leaf ⟨((4039, 3020, 6548),
    (-6452, 4865, 1736), (-3220, -5960, 4735)), 4, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0058 : BasePool := (.node gPool6p42_pool42_part_0056
    gPool6p42_pool42_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0059 : BasePool := (.node gPool6p42_pool42_part_0055
    gPool6p42_pool42_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0060 : BasePool := (.node gPool6p42_pool42_part_0052
    gPool6p42_pool42_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0061 : BasePool := (.node gPool6p42_pool42_part_0045
    gPool6p42_pool42_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0062 : BasePool := (.node gPool6p42_pool42_part_0030
    gPool6p42_pool42_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0063 : BasePool := (.leaf ⟨((4225, -3640, -6100), (-6776,
    65, -4732), (2132, 7420, -2951)), 4, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0064 : BasePool := (.leaf ⟨((-127, -680, 8236), (-3160,
    7615, 580), (-7636, -3140, -377)), 4, 3, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0065 : BasePool := (.node gPool6p42_pool42_part_0063
    gPool6p42_pool42_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0066 : BasePool := (.leaf ⟨((-1799, 8060, 332), (-5668,
    -1505, 5824), (5740, 1040, 5855)), 4, 3, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0067 : BasePool := (.leaf ⟨((7295, -3704, -1172), (-440,
    -3265, 7580), (-3860, -6628, -3079)), 4, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0068 : BasePool := (.node gPool6p42_pool42_part_0066
    gPool6p42_pool42_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0069 : BasePool := (.node gPool6p42_pool42_part_0065
    gPool6p42_pool42_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0070 : BasePool := (.leaf ⟨((-3335, -2668, 7076), (5620,
    -6049, 368), (5060, 4960, 4255)), 4, 5, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0071 : BasePool := (.leaf ⟨((6905, 4084, -1988), (-4340,
    4865, -5080), (-1340, 5288, 6209)), 4, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0072 : BasePool := (.node gPool6p42_pool42_part_0070
    gPool6p42_pool42_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0073 : BasePool := (.leaf ⟨((4985, 4780, 4540), (6100,
    -5503, -904), (2500, 3896, -6847)), 4, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0074 : BasePool := (.leaf ⟨((5825, -2792, -5156), (-200,
    7169, -4108), (5860, 3020, 4985)), 4, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0075 : BasePool := (.node gPool6p42_pool42_part_0073
    gPool6p42_pool42_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0076 : BasePool := (.node gPool6p42_pool42_part_0072
    gPool6p42_pool42_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0077 : BasePool := (.node gPool6p42_pool42_part_0069
    gPool6p42_pool42_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0078 : BasePool := (.leaf ⟨((6535, -1660, -4780), (5060,
    2113, 6184), (-20, -7816, 2687)),
    4, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0079 : BasePool := (.leaf ⟨((-5825, 5156, 2792), (5860,
    4985, 3020), (200, 4108, -7169)), 4, 6, 18,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0080 : BasePool := (.node gPool6p42_pool42_part_0078
    gPool6p42_pool42_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0081 : BasePool := (.leaf ⟨((-2465, -2668, -7424),
    (-6380,
    5249, 232), (4640, 5800, -3625)), 3, 5,
    5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0082 : BasePool := (.leaf ⟨((5985, 0, -5700), (-4560,
    -4959,
    -4788), (-3420, 6612, -3591)), 0, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0083 : BasePool := (.node gPool6p42_pool42_part_0081
    gPool6p42_pool42_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0084 : BasePool := (.node gPool6p42_pool42_part_0080
    gPool6p42_pool42_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0085 : BasePool := (.leaf ⟨((-4995, -5106, -4158), (6210,
    -1917, -5106), (2190, -6210, 4995)), 0,
    5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0086 : BasePool := (.leaf ⟨((4295, 3940, 5860), (-140,
    6905,
    -4540), (-7060, 2260, 3655)), 4, 0, 13,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0087 : BasePool := (.node gPool6p42_pool42_part_0085
    gPool6p42_pool42_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0088 : BasePool := (.leaf ⟨((-5335, -2080, 5960), (-4640,
    6583, -1856), (-4280, -4544, -5417)), 1,
    5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0089 : BasePool := (.leaf ⟨((6535, -4780, 1660), (-20,
    2687,
    7816), (-5060, -6184, 2113)), 3, 5, 19,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0090 : BasePool := (.node gPool6p42_pool42_part_0088
    gPool6p42_pool42_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0091 : BasePool := (.node gPool6p42_pool42_part_0087
    gPool6p42_pool42_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0092 : BasePool := (.node gPool6p42_pool42_part_0084
    gPool6p42_pool42_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0093 : BasePool := (.node gPool6p42_pool42_part_0077
    gPool6p42_pool42_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0094 : BasePool := (.leaf ⟨((-1805, -5890, 5510), (2090,
    -5795, -5510),
    (7790, 190, 2755)), 4, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0095 : BasePool := (.leaf ⟨((1805, -8018, -874), (-7790,
    -1501, -2318), (2090,
    1330, -7885)), 3, 5, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0096 : BasePool := (.node gPool6p42_pool42_part_0094
    gPool6p42_pool42_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0097 : BasePool := (.leaf ⟨((-7725, 1278, -2646), (-2610,
    435, 7830), (1350,
    8154, -3)), 0, 5, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0098 : BasePool := (.leaf ⟨((4735, -6740, 680), (-4820,
    -3935, -5440), (4760, 2720,
    -6185)), 2, 0, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0099 : BasePool := (.node gPool6p42_pool42_part_0097
    gPool6p42_pool42_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0100 : BasePool := (.node gPool6p42_pool42_part_0096
    gPool6p42_pool42_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0101 : BasePool := (.leaf ⟨((6815, -2780, -3760), (-4060,
    -6815, -2320),
    (-2320, 3760, -6985)), 3, 0, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0102 : BasePool := (.leaf ⟨((-2815, -3020, -7160),
    (-5260,
    -4865, 4120),
    (-5720, 5960, -265)), 4, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0103 : BasePool := (.node gPool6p42_pool42_part_0101
    gPool6p42_pool42_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0104 : BasePool := (.leaf ⟨((2925, -354, -7722), (7650,
    -1053, 2946),
    (-1110, -8190, -45)), 0, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0105 : BasePool := (.leaf ⟨((5085, -3210, 5670), (3690,
    -4509, -5862),
    (5370, 6138, -1341)), 0, 5, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0106 : BasePool := (.node gPool6p42_pool42_part_0104
    gPool6p42_pool42_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0107 : BasePool := (.node gPool6p42_pool42_part_0103
    gPool6p42_pool42_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0108 : BasePool := (.node gPool6p42_pool42_part_0100
    gPool6p42_pool42_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0109 : BasePool := (.leaf ⟨((-7225, -1012, 3884),
    (1100, -8191, -88), (3860, 440, 7295)), 1, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0110 : BasePool := (.leaf ⟨((-3265, -5800, -4900), (5800,
    1537, -5684), (4900, -5684, 3463)), 1, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0111 : BasePool := (.node gPool6p42_pool42_part_0109
    gPool6p42_pool42_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0112 : BasePool := (.leaf ⟨((-4345, 196, 7028), (4060,
    6815, 2320), (-5740, 4672, -3679)), 3, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0113 : BasePool := (.leaf ⟨((-4535, 5120, -4640), (-5120,
    -6217, -1856), (-4640, 1856, 6583)), 3, 5, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0114 : BasePool := (.node gPool6p42_pool42_part_0112
    gPool6p42_pool42_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0115 : BasePool := (.node gPool6p42_pool42_part_0111
    gPool6p42_pool42_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0116 : BasePool := (.leaf ⟨((-7735, -800,
    2800), (-2720, 4823, -6136), (-1040, -6664, -4777)), 4, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0117 : BasePool := (.leaf ⟨((8225, 724, -368),
    (140, 2425, 7900), (800, -7868, 2401)), 4, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0118 : BasePool := (.node gPool6p42_pool42_part_0116
    gPool6p42_pool42_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0119 : BasePool := (.leaf ⟨((-7225, 1012, -3884),
    (-1100, -8191, -88), (-3860, 440, 7295)), 4, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0120 : BasePool := (.leaf ⟨((-3335, -2668, 7076), (-4780,
    -5249, -4232), (5860, -5800, 575)), 4, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0121 : BasePool := (.node gPool6p42_pool42_part_0119
    gPool6p42_pool42_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0122 : BasePool := (.node gPool6p42_pool42_part_0118
    gPool6p42_pool42_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0123 : BasePool := (.node gPool6p42_pool42_part_0115
    gPool6p42_pool42_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0124 : BasePool := (.node gPool6p42_pool42_part_0108
    gPool6p42_pool42_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0125 : BasePool := (.node gPool6p42_pool42_part_0093
    gPool6p42_pool42_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0126 : BasePool := (.node gPool6p42_pool42_part_0062
    gPool6p42_pool42_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0127 : BasePool := (.leaf ⟨((2015, -7664, -2348), (-1760,
    -2785, 7580), (-7820, -1348, -2311)), 4, 6, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0128 : BasePool := (.leaf ⟨((3325, -6650, -3610), (7562,
    3059, 1330), (266, -3838, 7315)), 2, 4, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0129 : BasePool := (.node gPool6p42_pool42_part_0127
    gPool6p42_pool42_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0130 : BasePool := (.leaf ⟨((-3325, -3154, -6878), (5890,
    -5795, -190), (-4750, -4978, 4579)), 2, 6, 0,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0131 : BasePool := (.leaf ⟨((3335, 6380, -4060), (4060,
    2233, 6844), (6380, -4756, -2233)), 1, 5, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0132 : BasePool := (.node gPool6p42_pool42_part_0130
    gPool6p42_pool42_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0133 : BasePool := (.node gPool6p42_pool42_part_0129
    gPool6p42_pool42_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0134 : BasePool := (.leaf ⟨((3335, -6380, 4060), (-4060,
    2233, 6844), (-6380, -4756, -2233)), 4, 5,
    18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0135 : BasePool := (.leaf ⟨((-1805, 5890, 5510), (-4978,
    3629, -5510), (-6346, -4522, 2755)), 2, 4, 0,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0136 : BasePool := (.node gPool6p42_pool42_part_0134
    gPool6p42_pool42_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0137 : BasePool := (.leaf ⟨((-1235, 5054, 6422), (-7790,
    1235, -2470), (-2470, -6422, 4579)), 4, 5,
    0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0138 : BasePool := (.leaf ⟨((-1235, 8170, -190), (6650,
    893,
    -4826), (-4750, -874, -6707)), 2, 5, 0,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0139 : BasePool := (.node gPool6p42_pool42_part_0137
    gPool6p42_pool42_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0140 : BasePool := (.node gPool6p42_pool42_part_0136
    gPool6p42_pool42_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0141 : BasePool := (.node gPool6p42_pool42_part_0133
    gPool6p42_pool42_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0142 : BasePool := (.leaf ⟨((-3885, 270, -7290), (-5670,
    5085, 3210), (4590, 6510,
    -2205)), 0, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0143 : BasePool := (.leaf ⟨((-5825, 860, 5800), (-5860,
    -575, -5800), (-200, -8200,
    1015)), 3, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0144 : BasePool := (.node gPool6p42_pool42_part_0142
    gPool6p42_pool42_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0145 : BasePool := (.leaf ⟨((-4995, -1266, 6462), (-990,
    8163, 834), (-6510, -270,
    -5085)), 0, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0146 : BasePool := (.leaf ⟨((6403, 1330, -5054), (1330,
    7315, 3610), (5054, -3610, 5453)),
    1, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0147 : BasePool := (.node gPool6p42_pool42_part_0145
    gPool6p42_pool42_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0148 : BasePool := (.node gPool6p42_pool42_part_0144
    gPool6p42_pool42_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0149 : BasePool := (.leaf ⟨((7895, 160, 2440), (640,
    -8095,
    -1540), (2360, 1660,
    -7745)), 4, 0, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0150 : BasePool := (.leaf ⟨((6867, -1806, -4230), (-4590,
    -2205, -6510), (294, 7758,
    -2835)), 0, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0151 : BasePool := (.node gPool6p42_pool42_part_0149
    gPool6p42_pool42_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0152 : BasePool := (.leaf ⟨((-2115, 7830, 1590), (3270,
    2349, -7218), (-7290,
    -1218, -3699)), 0, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0153 : BasePool := (.leaf ⟨((-7875, 2454, -522), (2250,
    6147, -5046), (-1110, -4950,
    -6525)), 0, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0154 : BasePool := (.node gPool6p42_pool42_part_0152
    gPool6p42_pool42_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0155 : BasePool := (.node gPool6p42_pool42_part_0151
    gPool6p42_pool42_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0156 : BasePool := (.node gPool6p42_pool42_part_0148
    gPool6p42_pool42_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0157 : BasePool := (.node gPool6p42_pool42_part_0141
    gPool6p42_pool42_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0158 : BasePool := (.leaf ⟨((-1725, -4554, -6678),
    (-4950,
    -4803, 4554), (-6390, 4950, -1725)), 0, 6, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0159 : BasePool := (.leaf ⟨((-4535, 640, 6880), (5120,
    -5215,
    3860), (4640, 6380, 2465)), 1, 0, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0160 : BasePool := (.node gPool6p42_pool42_part_0158
    gPool6p42_pool42_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0161 : BasePool := (.leaf ⟨((4535, 4640, 5120), (6880,
    -2465,
    -3860), (-640, 6380, -5215)), 1, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0162 : BasePool := (.leaf ⟨((3455, -6040, 4460), (4840,
    5545, 3760),
    (-5740, 1040, 5855)), 1, 0, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0163 : BasePool := (.node gPool6p42_pool42_part_0161
    gPool6p42_pool42_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0164 : BasePool := (.node gPool6p42_pool42_part_0160
    gPool6p42_pool42_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0165 : BasePool := (.leaf ⟨((-2815, -5260, -5720), (3020,
    4865, -5960), (7160, -4120, 265)), 2, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0166 : BasePool := (.leaf ⟨((2015, 4400, 6700), (5200,
    -5975,
    2360), (6100, 3640, -4225)), 2, 0, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0167 : BasePool := (.node gPool6p42_pool42_part_0165
    gPool6p42_pool42_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0168 : BasePool := (.leaf ⟨((-265, -5720, 5960), (-7160,
    -2815, -3020), (4120, -5260, -4865)), 3, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0169 : BasePool := (.leaf ⟨((-4985, 1100, -6500), (-2500,
    7225, 3140), (6100, 3860, -4025)), 3, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0170 : BasePool := (.node gPool6p42_pool42_part_0168
    gPool6p42_pool42_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0171 : BasePool := (.node gPool6p42_pool42_part_0167
    gPool6p42_pool42_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0172 : BasePool := (.node gPool6p42_pool42_part_0164
    gPool6p42_pool42_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0173 : BasePool := (.leaf ⟨((185, -5660,
    6020), (-4780, -4985, -4540), (6740, -3380, -3385)), 3, 0, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0174 : BasePool := (.leaf ⟨((2695, 3740,
    6860), (7660, -2695, -1540), (1540, 6860, -4345)), 4, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0175 : BasePool := (.node gPool6p42_pool42_part_0173
    gPool6p42_pool42_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0176 : BasePool := (.leaf ⟨((-2465,
    -7060, -3520), (-6380, -385, 5240), (-4640, 4280, -5335)), 4, 0, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0177 : BasePool := (.leaf ⟨((-1865,
    3440, 7280), (-7120, 2785, -3140), (-3760, -6980, 2335)), 4, 0, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0178 : BasePool := (.node gPool6p42_pool42_part_0176
    gPool6p42_pool42_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0179 : BasePool := (.node gPool6p42_pool42_part_0175
    gPool6p42_pool42_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0180 : BasePool := (.leaf ⟨((-2335, -3140, -7280),
    (-6980,
    -2785, 3440), (-3760, 7120, -1865)), 4, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0181 : BasePool := (.leaf ⟨((2115, -3870, 6990), (3426,
    -6093, -4410), (7218, 4026, 45)), 0, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0182 : BasePool := (.node gPool6p42_pool42_part_0180
    gPool6p42_pool42_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0183 : BasePool := (.leaf ⟨((2643, 126, 7830), (-7650,
    -1725, 2610), (1674, -8082, -435)), 0, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0184 : BasePool := (.leaf ⟨((-6147,
    -2454, -4950), (2250, -7875, 1110), (-5046, -522, 6525)), 0, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0185 : BasePool := (.node gPool6p42_pool42_part_0183
    gPool6p42_pool42_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0186 : BasePool := (.node gPool6p42_pool42_part_0182
    gPool6p42_pool42_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0187 : BasePool := (.node gPool6p42_pool42_part_0179
    gPool6p42_pool42_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0188 : BasePool := (.node gPool6p42_pool42_part_0172
    gPool6p42_pool42_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0189 : BasePool := (.node gPool6p42_pool42_part_0157
    gPool6p42_pool42_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0190 : BasePool := (.leaf ⟨((867, -3006, -7650), (-2610,
    -7395, 2610), (-7794, 2142,
    -1725)), 0, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0191 : BasePool := (.leaf ⟨((-4995, 1266, -6462), (990,
    8163, 834), (6510, -270, -5085)),
    0, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0192 : BasePool := (.node gPool6p42_pool42_part_0190
    gPool6p42_pool42_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0193 : BasePool := (.leaf ⟨((1485, -6450, -4950), (-7470,
    -3069, 1758), (-3210, 4158,
    -6381)), 0, 5, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0194 : BasePool := (.leaf ⟨((435, -3510, 7470), (7830,
    2541,
    738), (-2610, 7038, 3459)),
    0, 5, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0195 : BasePool := (.node gPool6p42_pool42_part_0193
    gPool6p42_pool42_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0196 : BasePool := (.node gPool6p42_pool42_part_0192
    gPool6p42_pool42_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0197 : BasePool := (.leaf ⟨((45, -4026, 7218), (4410,
    -6093,
    -3426), (6990, 3870,
    2115)), 0, 6, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0198 : BasePool := (.leaf ⟨((2925, 6786, 3702), (4350,
    1827,
    -6786), (-6390, 4350,
    -2925)), 0, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0199 : BasePool := (.node gPool6p42_pool42_part_0197
    gPool6p42_pool42_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0200 : BasePool := (.leaf ⟨((-1485, -4950, -6450),
    (-3210,
    6381, -4158), (7470,
    1758, -3069)), 0, 6, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0201 : BasePool := (.leaf ⟨((-2825, -1400, -7640),
    (-7400,
    -1985, 3100), (-2360,
    7900, -575)), 1, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0202 : BasePool := (.node gPool6p42_pool42_part_0200
    gPool6p42_pool42_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0203 : BasePool := (.node gPool6p42_pool42_part_0199
    gPool6p42_pool42_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0204 : BasePool := (.node gPool6p42_pool42_part_0196
    gPool6p42_pool42_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0205 : BasePool := (.leaf ⟨((185, -1420, -8140), (-8260,
    185,
    -220), (220, 8140, -1415)), 1, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0206 : BasePool := (.leaf ⟨((3455, 7160, 2260), (6440,
    -4105, 3160),
    (3860, 440, -7295)), 2, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0207 : BasePool := (.node gPool6p42_pool42_part_0205
    gPool6p42_pool42_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0208 : BasePool := (.leaf ⟨((-1705, -6160, -5240),
    (-3760,
    5345,
    -5060), (7160, 1340, -3905)), 2, 0, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0209 : BasePool := (.leaf ⟨((5335, 2080, 5960), (-640,
    -7585, 3220),
    (6280, -2540, -4735)), 2, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0210 : BasePool := (.node gPool6p42_pool42_part_0208
    gPool6p42_pool42_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0211 : BasePool := (.node gPool6p42_pool42_part_0207
    gPool6p42_pool42_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0212 : BasePool := (.leaf ⟨((185, -6740, -4780), (-6020,
    -3385, 4540), (-5660, 3380, -4985)), 3, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0213 : BasePool := (.leaf ⟨((-4535, -640, -6880), (-5120,
    -5215, 3860), (-4640, 6380, 2465)), 4, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0214 : BasePool := (.node gPool6p42_pool42_part_0212
    gPool6p42_pool42_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0215 : BasePool := (.leaf ⟨((-2615, 80, -7840), (3760,
    7265, -1180), (6880, -3940, -2335)), 4, 0, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0216 : BasePool := (.leaf ⟨((-2135, -4720, 6440), (-6160,
    5215, 1780), (-5080, -4340, -4865)), 4, 0, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0217 : BasePool := (.node gPool6p42_pool42_part_0215
    gPool6p42_pool42_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0218 : BasePool := (.node gPool6p42_pool42_part_0214
    gPool6p42_pool42_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0219 : BasePool := (.node gPool6p42_pool42_part_0211
    gPool6p42_pool42_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0220 : BasePool := (.node gPool6p42_pool42_part_0204
    gPool6p42_pool42_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0221 : BasePool := (.leaf ⟨((1985, 4060, -6920), (3620,
    -6815, -2960), (-7160, -2320, -3415)), 4, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0222 : BasePool := (.leaf ⟨((5613, 90, 6066), (-666,
    -8205,
    738), (6030, -990, -5565)), 0, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0223 : BasePool := (.node gPool6p42_pool42_part_0221
    gPool6p42_pool42_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0224 : BasePool := (.leaf ⟨((-5619, 4410, -4158), (-4410,
    915, 6930), (4158, 6930, 1731)), 0, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0225 : BasePool := (.leaf ⟨((1245, -5310, -6210), (7326,
    3507, -1530), (3618, -5274, 5235)), 0, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0226 : BasePool := (.node gPool6p42_pool42_part_0224
    gPool6p42_pool42_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0227 : BasePool := (.node gPool6p42_pool42_part_0223
    gPool6p42_pool42_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0228 : BasePool := (.leaf ⟨((4131, -3858, -6030), (-6642,
    531, -4890), (2670, 7290, -2835)), 0, 4, 20,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0229 : BasePool := (.leaf ⟨((-5565, 4410, 4230), (4230,
    6909, -1638), (-4410, 1062, -6909)), 0, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0230 : BasePool := (.node gPool6p42_pool42_part_0228
    gPool6p42_pool42_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0231 : BasePool := (.leaf ⟨((2925, -5478, -5454), (-6390,
    -4995, 1590), (-4350, 3654, -6003)), 0, 5, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0232 : BasePool := (.leaf ⟨((-2925, -3702, -6786),
    (-6390,
    -2925, 4350), (-4350, 6786, -1827)), 0, 5, 10,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0233 : BasePool := (.node gPool6p42_pool42_part_0231
    gPool6p42_pool42_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0234 : BasePool := (.node gPool6p42_pool42_part_0230
    gPool6p42_pool42_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0235 : BasePool := (.node gPool6p42_pool42_part_0227
    gPool6p42_pool42_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0236 : BasePool := (.leaf ⟨((1485, 6450, 4950), (7470,
    -3069, 1758), (3210, 4158,
    -6381)), 0, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0237 : BasePool := (.leaf ⟨((5715, -4722, 3654), (2610,
    6525, 4350), (-5370, -1854,
    6003)), 0, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0238 : BasePool := (.node gPool6p42_pool42_part_0236
    gPool6p42_pool42_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0239 : BasePool := (.leaf ⟨((-1485, 1914, 7902), (7830,
    -1827, 1914), (2190, 7830,
    -1485)), 0, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0240 : BasePool := (.leaf ⟨((-3555, -4026, -6282), (7290,
    -3357, -1974), (-1590, -6390,
    4995)), 0, 6, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0241 : BasePool := (.node gPool6p42_pool42_part_0239
    gPool6p42_pool42_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0242 : BasePool := (.node gPool6p42_pool42_part_0238
    gPool6p42_pool42_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0243 : BasePool := (.leaf ⟨((2925, 3702, -6786), (6390,
    2925, 4350), (4350,
    -6786, -1827)), 0, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0244 : BasePool := (.leaf ⟨((-545, 340, -8240), (-1396,
    8135, 428), (8128, 1420,
    -479)), 1, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0245 : BasePool := (.node gPool6p42_pool42_part_0243
    gPool6p42_pool42_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0246 : BasePool := (.leaf ⟨((3487, 5380, -5216), (-2020,
    6215, 5060), (7216, -860,
    3937)), 1, 3, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0247 : BasePool := (.leaf ⟨((5687, -400, 5984), (2960,
    -6985, -3280), (5216, 4400, -4663)),
    1, 3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0248 : BasePool := (.node gPool6p42_pool42_part_0246
    gPool6p42_pool42_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0249 : BasePool := (.node gPool6p42_pool42_part_0245
    gPool6p42_pool42_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0250 : BasePool := (.node gPool6p42_pool42_part_0242
    gPool6p42_pool42_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0251 : BasePool := (.node gPool6p42_pool42_part_0235
    gPool6p42_pool42_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0252 : BasePool := (.node gPool6p42_pool42_part_0220
    gPool6p42_pool42_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0253 : BasePool := (.node gPool6p42_pool42_part_0189
    gPool6p42_pool42_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0254 : BasePool := (.node gPool6p42_pool42_part_0126
    gPool6p42_pool42_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0255 : BasePool := (.leaf ⟨((2183, 2540,
    7556), (-1420, -7585, 2960), (7844, -2080, -1567)), 1, 3, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0256 : BasePool := (.leaf ⟨((-55, -3760,
    -7360), (4432, 6199, -3200), (6976, -3968, 1975)), 1, 4, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0257 : BasePool := (.node gPool6p42_pool42_part_0255
    gPool6p42_pool42_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0258 : BasePool := (.leaf ⟨((-2311,
    -4252, -6700), (-7900, 575, 2360), (-748, 7064, -4225)), 1, 4, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0259 : BasePool := (.leaf ⟨((2401, -368,
    7900), (800, 8225, 140), (-7868, 724, 2425)), 1, 4, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0260 : BasePool := (.node gPool6p42_pool42_part_0258
    gPool6p42_pool42_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0261 : BasePool := (.node gPool6p42_pool42_part_0257
    gPool6p42_pool42_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0262 : BasePool := (.leaf ⟨((-1439,
    -5648, 5860), (-6880, -2335, -3940), (4348, -5564, -4295)), 1, 4, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0263 : BasePool := (.leaf ⟨((-1, -1432,
    -8140), (-2920, -7615, 1340), (-7732, 2876, -505)), 1, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0264 : BasePool := (.node gPool6p42_pool42_part_0262
    gPool6p42_pool42_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0265 : BasePool := (.leaf ⟨((-2311,
    2348, 7580), (-7820, -2015, -1760), (1348, -7664, 2785)), 1, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0266 : BasePool := (.leaf ⟨((-673, 1964,
    8000), (-6964, -4423, 500), (4400, -6700, 2015)), 1, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0267 : BasePool := (.node gPool6p42_pool42_part_0265
    gPool6p42_pool42_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0268 : BasePool := (.node gPool6p42_pool42_part_0264
    gPool6p42_pool42_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0269 : BasePool := (.node gPool6p42_pool42_part_0261
    gPool6p42_pool42_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0270 : BasePool := (.leaf ⟨((-6815, -32, -4676), (2320,
    -7199, -3332), (-4060, -4060, 5945)), 1, 5, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0271 : BasePool := (.leaf ⟨((4705, -764, -6752), (5660,
    4985, 3380), (3760, -6548, 3361)), 1, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0272 : BasePool := (.node gPool6p42_pool42_part_0270
    gPool6p42_pool42_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0273 : BasePool := (.leaf ⟨((-3455, 2488, 7084), (-6440,
    -4991, -1388), (3860, -6100, 4025)), 1, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0274 : BasePool := (.leaf ⟨((-65, 8260, 280), (-1540,
    263,
    -8116), (-8120, -116, 1537)), 1, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0275 : BasePool := (.node gPool6p42_pool42_part_0273
    gPool6p42_pool42_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0276 : BasePool := (.node gPool6p42_pool42_part_0272
    gPool6p42_pool42_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0277 : BasePool := (.leaf ⟨((-1535, 6580, -4760), (6580,
    3847, 3196), (4760, -3196, -5953)), 1, 5, 15,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0278 : BasePool := (.leaf ⟨((3335, 5060, -5620), (580,
    5953,
    5704), (7540, -2696, 2047)), 1, 5, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0279 : BasePool := (.node gPool6p42_pool42_part_0277
    gPool6p42_pool42_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0280 : BasePool := (.leaf ⟨((185, -7228, 4004), (-1820,
    3871, 7072), (-8060, -1040, -1505)), 1, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0281 : BasePool := (.leaf ⟨((185, -4780, 6740), (-1420,
    6623, 4736), (-8140, -1264, -673)), 1, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0282 : BasePool := (.node gPool6p42_pool42_part_0280
    gPool6p42_pool42_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0283 : BasePool := (.node gPool6p42_pool42_part_0279
    gPool6p42_pool42_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0284 : BasePool := (.node gPool6p42_pool42_part_0276
    gPool6p42_pool42_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0285 : BasePool := (.node gPool6p42_pool42_part_0269
    gPool6p42_pool42_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0286 : BasePool := (.leaf ⟨((1025, -4084, 7112), (140,
    7175,
    4100), (-8200, -388,
    959)), 1, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0287 : BasePool := (.leaf ⟨((2815, 3916, 6712), (-5260,
    6215, -1420), (-5720, -3788, 4609)),
    1, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0288 : BasePool := (.node gPool6p42_pool42_part_0286
    gPool6p42_pool42_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0289 : BasePool := (.leaf ⟨((55, -5456, 6208), (-3760,
    -5545, -4840), (7360, -2792,
    -2519)), 1, 6, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0290 : BasePool := (.leaf ⟨((-3625, -5800, -4640), (3928,
    -5879, 4280), (-6304, -328,
    5335)), 2, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0291 : BasePool := (.node gPool6p42_pool42_part_0289
    gPool6p42_pool42_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0292 : BasePool := (.node gPool6p42_pool42_part_0288
    gPool6p42_pool42_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0293 : BasePool := (.leaf ⟨((-505, 1340, 8140), (-8228,
    -671, -400), (596,
    -8128, 1375)), 2, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0294 : BasePool := (.leaf ⟨((-3335, 580, -7540), (2948,
    -7489, -1880), (-6964, -3448,
    2815)), 2, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0295 : BasePool := (.node gPool6p42_pool42_part_0293
    gPool6p42_pool42_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0296 : BasePool := (.leaf ⟨((223, 2836, 7760), (6836,
    -4423,
    1420), (4640, 6380,
    -2465)), 2, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0297 : BasePool := (.leaf ⟨((4729, 5428, -4060), (6580,
    -4865, 1160), (-1628, -3896,
    -7105)), 2, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0298 : BasePool := (.node gPool6p42_pool42_part_0296
    gPool6p42_pool42_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0299 : BasePool := (.node gPool6p42_pool42_part_0295
    gPool6p42_pool42_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0300 : BasePool := (.node gPool6p42_pool42_part_0292
    gPool6p42_pool42_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0301 : BasePool := (.leaf ⟨((1079, 6128, 5440), (-1040,
    5545,
    -6040), (-8128, 104, 1495)), 2, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0302 : BasePool := (.leaf ⟨((-6265, -1180, 5260), (4508,
    -5569,
    4120), (2956, 5992, 4865)), 2, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0303 : BasePool := (.node gPool6p42_pool42_part_0301
    gPool6p42_pool42_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0304 : BasePool := (.leaf ⟨((3335, 5684, -4988), (-1460,
    -4865, -6520), (-7420, 3512, -959)), 2, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0305 : BasePool := (.leaf ⟨((6535, -3020, -4060), (-4820,
    -1697, -6496), (1540, 7504, -3103)), 2, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0306 : BasePool := (.node gPool6p42_pool42_part_0304
    gPool6p42_pool42_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0307 : BasePool := (.node gPool6p42_pool42_part_0303
    gPool6p42_pool42_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0308 : BasePool := (.leaf ⟨((-1015, -5800,
    5800), (5080, -5033, -4144), (6440, 3056, 4183)), 2, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0309 : BasePool := (.leaf ⟨((-6265, -1180,
    5260), (4100, 4193, 5824), (-3500, 7024, -2593)), 2, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0310 : BasePool := (.node gPool6p42_pool42_part_0308
    gPool6p42_pool42_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0311 : BasePool := (.leaf ⟨((185, 5660,
    -6020), (-8260, 287, 16), (220, 6016, 5663)), 2, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0312 : BasePool := (.leaf ⟨((-6535, 20, -5060),
    (-4780, 2687, 6184), (1660, 7816, -2113)), 2, 6, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0313 : BasePool := (.node gPool6p42_pool42_part_0311
    gPool6p42_pool42_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0314 : BasePool := (.node gPool6p42_pool42_part_0310
    gPool6p42_pool42_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0315 : BasePool := (.node gPool6p42_pool42_part_0307
    gPool6p42_pool42_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0316 : BasePool := (.node gPool6p42_pool42_part_0300
    gPool6p42_pool42_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0317 : BasePool := (.node gPool6p42_pool42_part_0285
    gPool6p42_pool42_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0318 : BasePool := (.leaf ⟨((2135, -6160, 5080), (-2320,
    4553, 6496), (-7640, -3104, -553)), 2, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0319 : BasePool := (.leaf ⟨((2815, -3020, 7160), (-1420,
    -7687, -2684), (7640, -316, -3137)), 2, 6, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0320 : BasePool := (.node gPool6p42_pool42_part_0318
    gPool6p42_pool42_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0321 : BasePool := (.leaf ⟨((-2785, -5956, 5008), (-6940,
    -505, -4460), (3520, -5708, -4831)), 2, 6, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0322 : BasePool := (.leaf ⟨((4865, 1460, 6520), (-1780,
    8057, -476), (-6440, -1124, 5057)), 2, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0323 : BasePool := (.node gPool6p42_pool42_part_0321
    gPool6p42_pool42_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0324 : BasePool := (.node gPool6p42_pool42_part_0320
    gPool6p42_pool42_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0325 : BasePool := (.leaf ⟨((-5215, 1172, 6304), (-1780,
    -8071, 28), (6160, -1340, 5345)), 2, 6,
    20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0326 : BasePool := (.leaf ⟨((-5447, 500, 6196), (6100,
    2015,
    5200), (-1196, 8000, -1697)), 3, 3, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0327 : BasePool := (.node gPool6p42_pool42_part_0325
    gPool6p42_pool42_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0328 : BasePool := (.leaf ⟨((809, -8120, -1312), (-2488,
    1015, -7816), (7840, 1160, -2345)), 3, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0329 : BasePool := (.leaf ⟨((-1271, 7160, 3928), (-8072,
    -1705, 496), (1240, -3760, 7255)), 3, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0330 : BasePool := (.node gPool6p42_pool42_part_0328
    gPool6p42_pool42_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0331 : BasePool := (.node gPool6p42_pool42_part_0327
    gPool6p42_pool42_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0332 : BasePool := (.node gPool6p42_pool42_part_0324
    gPool6p42_pool42_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0333 : BasePool := (.leaf ⟨((-1247, -5104, -6380),
    (-8096,
    -97, 1660), (-1100, 6500,
    -4985)), 3, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0334 : BasePool := (.leaf ⟨((-545, -340, -8240), (-7412,
    3641, 340), (3616, 7412, -545)),
    3, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0335 : BasePool := (.node gPool6p42_pool42_part_0333
    gPool6p42_pool42_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0336 : BasePool := (.leaf ⟨((-1505, 1040, -8060), (7072,
    -3871, -1820), (-4004, -7228,
    -185)), 3, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0337 : BasePool := (.leaf ⟨((1799, 5668, -5740), (8060,
    -1505, 1040), (-332, -5824,
    -5855)), 3, 4, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0338 : BasePool := (.node gPool6p42_pool42_part_0336
    gPool6p42_pool42_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0339 : BasePool := (.node gPool6p42_pool42_part_0335
    gPool6p42_pool42_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0340 : BasePool := (.leaf ⟨((5191, 3812, -5180), (4060,
    -7105, -1160),
    (-4988, -1816, -6335)), 3, 4, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0341 : BasePool := (.leaf ⟨((-1663, 4984, 6380), (3416,
    6337, -4060),
    (-7340, 1820, -3335)), 3, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0342 : BasePool := (.node gPool6p42_pool42_part_0340
    gPool6p42_pool42_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0343 : BasePool := (.leaf ⟨((1025, 1000, -8140), (4808,
    -6719,
    -220), (-6644, -4708, -1415)), 3, 4, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0344 : BasePool := (.leaf ⟨((185, -3380, -7540), (6292,
    -4831,
    2320), (-5356, -5792, 2465)), 3, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0345 : BasePool := (.node gPool6p42_pool42_part_0343
    gPool6p42_pool42_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0346 : BasePool := (.node gPool6p42_pool42_part_0342
    gPool6p42_pool42_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0347 : BasePool := (.node gPool6p42_pool42_part_0339
    gPool6p42_pool42_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0348 : BasePool := (.node gPool6p42_pool42_part_0332
    gPool6p42_pool42_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0349 : BasePool := (.leaf ⟨((-809,
    -2488, 7840), (-8120, -1015, -1160), (1312, -7816, -2345)), 3, 4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0350 : BasePool := (.leaf ⟨((385,
    -7060, -4280), (-8020, -1337, 1484), (-1960, 4084, -6913)), 3, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0351 : BasePool := (.node gPool6p42_pool42_part_0349
    gPool6p42_pool42_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0352 : BasePool := (.leaf ⟨((-6815, -3760, -2780), (4640,
    -6047, -3196), (-580, -4196, 7097)), 3, 5, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0353 : BasePool := (.leaf ⟨((-3935, -3760, 6220), (-5440,
    -3167, -5356), (4820, -6644, -967)), 3, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0354 : BasePool := (.node gPool6p42_pool42_part_0352
    gPool6p42_pool42_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0355 : BasePool := (.node gPool6p42_pool42_part_0351
    gPool6p42_pool42_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0356 : BasePool := (.leaf ⟨((4225, 7064, 748), (-2360,
    575,
    7900), (6700, -4252, 2311)), 3, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0357 : BasePool := (.leaf ⟨((-2785, 5956, -5008), (6940,
    -505, -4460), (-3520, -5708, -4831)), 3, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0358 : BasePool := (.node gPool6p42_pool42_part_0356
    gPool6p42_pool42_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0359 : BasePool := (.leaf ⟨((-3745, -6092, -4144), (7340,
    -2681, -2692), (640, -4900, 6625)), 3, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0360 : BasePool := (.leaf ⟨((6185, 1504, -5272), (-160,
    -7895, -2440), (-5480, 1928, -5879)), 3, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0361 : BasePool := (.node gPool6p42_pool42_part_0359
    gPool6p42_pool42_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0362 : BasePool := (.node gPool6p42_pool42_part_0358
    gPool6p42_pool42_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0363 : BasePool := (.node gPool6p42_pool42_part_0355
    gPool6p42_pool42_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0364 : BasePool := (.leaf ⟨((4985, 4108, 5156), (-3020,
    7169, -2792), (-5860, -200, 5825)),
    3, 6, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0365 : BasePool := (.leaf ⟨((-1375, 8128, 596), (-400,
    -671,
    8228), (8140, 1340, 505)), 3, 6, 6,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0366 : BasePool := (.node gPool6p42_pool42_part_0364
    gPool6p42_pool42_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0367 : BasePool := (.leaf ⟨((545, 6388, 5216), (7340,
    -2759,
    2612), (3760, 4460, -5855)), 3, 6, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0368 : BasePool := (.leaf ⟨((575, -2852, 7736), (3100,
    -7111, -2852), (7640, 3100, 575)), 3, 6, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0369 : BasePool := (.node gPool6p42_pool42_part_0367
    gPool6p42_pool42_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0370 : BasePool := (.node gPool6p42_pool42_part_0366
    gPool6p42_pool42_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0371 : BasePool := (.leaf ⟨((385, -8248, 364), (4280,
    511,
    7052), (-7060, -140, 4295)), 3, 6, 19,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0372 : BasePool := (.leaf ⟨((7417, 140, 3644), (3020,
    -4865,
    -5960), (2044, 6680, -4417)), 4, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0373 : BasePool := (.node gPool6p42_pool42_part_0371
    gPool6p42_pool42_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0374 : BasePool := (.leaf ⟨((-841, 7120, -4112), (7888,
    1865, 1616), (2320, -3760, -6985)), 4, 3, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0375 : BasePool := (.leaf ⟨((1111, -1960, 7952), (-3752,
    -7255, -1264), (7280, -3440, -1865)), 4, 3, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0376 : BasePool := (.node gPool6p42_pool42_part_0374
    gPool6p42_pool42_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0377 : BasePool := (.node gPool6p42_pool42_part_0373
    gPool6p42_pool42_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0378 : BasePool := (.node gPool6p42_pool42_part_0370
    gPool6p42_pool42_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0379 : BasePool := (.node gPool6p42_pool42_part_0363
    gPool6p42_pool42_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0380 : BasePool := (.node gPool6p42_pool42_part_0348
    gPool6p42_pool42_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0381 : BasePool := (.node gPool6p42_pool42_part_0317
    gPool6p42_pool42_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0382 : BasePool := (.leaf ⟨((1889, 7120, 3748), (-7648,
    2785, -1436), (-2500, -3140, 7225)), 4, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0383 : BasePool := (.leaf ⟨((2297, -6740, -4196), (-1460,
    3935, -7120), (7804, 2720, -97)), 4, 3, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0384 : BasePool := (.node gPool6p42_pool42_part_0382
    gPool6p42_pool42_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0385 : BasePool := (.leaf ⟨((1537, -5800, 5684), (5960,
    4735, 3220), (-5516, 3500, 5063)), 4, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0386 : BasePool := (.leaf ⟨((-6943, -3440, -2876),
    (-1760,
    -2785, 7580), (-4124, 6980, 1607)), 4, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0387 : BasePool := (.node gPool6p42_pool42_part_0385
    gPool6p42_pool42_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0388 : BasePool := (.node gPool6p42_pool42_part_0384
    gPool6p42_pool42_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0389 : BasePool := (.leaf ⟨((3487, 2960,
    6884), (-4640, 6815, -580), (-5884, -3620, 4537)), 4, 3, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0390 : BasePool := (.leaf ⟨((-4735, 5800,
    -3500), (-4760, -5887, -3316), (-4820, 116, 6713)), 4, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0391 : BasePool := (.node gPool6p42_pool42_part_0389
    gPool6p42_pool42_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0392 : BasePool := (.leaf ⟨((-6905,
    2612, 3716), (2260, 7841, -1312), (-3940, -80, -7265)), 4, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0393 : BasePool := (.leaf ⟨((6815, -4304,
    1828), (4640, 6625, -1700), (-580, 2428, 7879)), 4, 5, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0394 : BasePool := (.node gPool6p42_pool42_part_0392
    gPool6p42_pool42_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0395 : BasePool := (.node gPool6p42_pool42_part_0391
    gPool6p42_pool42_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0396 : BasePool := (.node gPool6p42_pool42_part_0388
    gPool6p42_pool42_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0397 : BasePool := (.leaf ⟨((2465, 6880, -3860), (2320,
    3233, 7244), (7540, -3244, -967)), 4, 5, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0398 : BasePool := (.leaf ⟨((3335, -5060, 5620), (-580,
    5953, 5704), (-7540, -2696, 2047)), 4, 5, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0399 : BasePool := (.node gPool6p42_pool42_part_0397
    gPool6p42_pool42_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0400 : BasePool := (.leaf ⟨((5695, 3944, 4508), (-1960,
    7105, -3740), (-5660, 1508, 5831)), 4, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0401 : BasePool := (.leaf ⟨((-7175, -3196, -2572), (2140,
    1505, -7840), (3500, -7472, -479)), 4, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0402 : BasePool := (.node gPool6p42_pool42_part_0400
    gPool6p42_pool42_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0403 : BasePool := (.node gPool6p42_pool42_part_0399
    gPool6p42_pool42_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0404 : BasePool := (.leaf ⟨((185, 4780, -6740), (1420,
    6623,
    4736), (8140, -1264, -673)), 4, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0405 : BasePool := (.leaf ⟨((575, -7076, -4232), (5860,
    3335, -4780), (5800, -2668, 5249)), 4, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0406 : BasePool := (.node gPool6p42_pool42_part_0404
    gPool6p42_pool42_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0407 : BasePool := (.leaf ⟨((-4865, 5960, 3020), (-6680,
    -4417, -2044), (140, -3644, 7417)), 4, 6, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0408 : BasePool := (.leaf ⟨((2785, -6556, -4192), (4540,
    4985, -4780), (6320, -692, 5281)), 4, 6, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0409 : BasePool := (.node gPool6p42_pool42_part_0407
    gPool6p42_pool42_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0410 : BasePool := (.node gPool6p42_pool42_part_0406
    gPool6p42_pool42_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0411 : BasePool := (.node gPool6p42_pool42_part_0403
    gPool6p42_pool42_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0412 : BasePool := (.node gPool6p42_pool42_part_0396
    gPool6p42_pool42_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0413 : BasePool := (.leaf ⟨((-4105, -3944, 5992), (-6440,
    -1015, -5080), (3160, -7192,
    -2569)), 4, 6, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0414 : BasePool := (.leaf ⟨((2465, 2320, 7540), (3520,
    -7393, 1124), (7060, 2876, -3193)),
    4, 6, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0415 : BasePool := (.node gPool6p42_pool42_part_0413
    gPool6p42_pool42_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0416 : BasePool := (.leaf ⟨((5945, -812, -5684), (140,
    -8159, 1312), (-5740, -1040,
    -5855)), 4, 6, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0417 : BasePool := (.leaf ⟨((5795, -4598, -3686), (-5510,
    -6061, -1102), (-2090, 3230,
    -7315)), 4, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0418 : BasePool := (.node gPool6p42_pool42_part_0416
    gPool6p42_pool42_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0419 : BasePool := (.node gPool6p42_pool42_part_0415
    gPool6p42_pool42_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0420 : BasePool := (.leaf ⟨((-1805, 6346, 4978), (5510,
    -2755, 5510),
    (5890, 4522, -3629)), 1, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0421 : BasePool := (.leaf ⟨((-7725, -1278, 2646), (2610,
    435, 7830), (-1350,
    8154, -3)), 0, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0422 : BasePool := (.node gPool6p42_pool42_part_0420
    gPool6p42_pool42_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0423 : BasePool := (.leaf ⟨((7725, 1350, -2610), (-2610,
    6525, -4350), (1350,
    4890, 6525)), 0, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0424 : BasePool := (.leaf ⟨((-7725, 2646, 1278), (1350,
    3,
    8154), (2610, 7830,
    -435)), 0, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0425 : BasePool := (.node gPool6p42_pool42_part_0423
    gPool6p42_pool42_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0426 : BasePool := (.node gPool6p42_pool42_part_0422
    gPool6p42_pool42_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0427 : BasePool := (.node gPool6p42_pool42_part_0419
    gPool6p42_pool42_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0428 : BasePool := (.leaf ⟨((-7175, 3196, 2572), (-2140,
    1505,
    -7840), (-3500, -7472, -479)), 1, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0429 : BasePool := (.leaf ⟨((-5825, 3676, 4568), (-860,
    -6905, 4460),
    (5800, 2668, 5249)), 2, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0430 : BasePool := (.node gPool6p42_pool42_part_0428
    gPool6p42_pool42_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0431 : BasePool := (.leaf ⟨((-2785, -6128, 4796), (-5120,
    5279, 3772),
    (-5860, -1700, -5575)), 3, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0432 : BasePool := (.leaf ⟨((-6335, 56, -5308), (4840,
    3455,
    -5740), (2180,
    -7508, -2681)), 4, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0433 : BasePool := (.node gPool6p42_pool42_part_0431
    gPool6p42_pool42_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0434 : BasePool := (.node gPool6p42_pool42_part_0430
    gPool6p42_pool42_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0435 : BasePool := (.leaf ⟨((-2717, -494, 7790), (-6194,
    -4883,
    -2470), (4750, -6650, 1235)), 2, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0436 : BasePool := (.leaf ⟨((6403, -5054, -1330), (5054,
    5453, 3610),
    (-1330, -3610, 7315)), 2, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0437 : BasePool := (.node gPool6p42_pool42_part_0435
    gPool6p42_pool42_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0438 : BasePool := (.leaf ⟨((3935, -7120, 1460), (3760,
    3415, 6520),
    (-6220, -2440, 4865)), 1, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0439 : BasePool := (.leaf ⟨((4365, 5046, 4878), (-630,
    6003,
    -5646),
    (-6990, 2610, 3555)), 0, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0440 : BasePool := (.node gPool6p42_pool42_part_0438
    gPool6p42_pool42_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0441 : BasePool := (.node gPool6p42_pool42_part_0437
    gPool6p42_pool42_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0442 : BasePool := (.node gPool6p42_pool42_part_0434
    gPool6p42_pool42_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0443 : BasePool := (.node gPool6p42_pool42_part_0427
    gPool6p42_pool42_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0444 : BasePool := (.node gPool6p42_pool42_part_0412
    gPool6p42_pool42_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0445 : BasePool := (.leaf ⟨((-1485,
    -7050, 4050), (90, -4131, -7158), (8130, -1242, 819)), 0, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0446 : BasePool := (.leaf ⟨((-3335, -6380,
    -4060), (4060, 2233, -6844), (6380, -4756, 2233)), 2, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0447 : BasePool := (.node gPool6p42_pool42_part_0445
    gPool6p42_pool42_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0448 : BasePool := (.leaf ⟨((-6535,
    1540, 4820), (20, -7865, 2540), (5060, 2020, 6215)), 3, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0449 : BasePool := (.leaf ⟨((-1485, 7050,
    -4050), (-90, -4131, -7158), (-8130, -1242, 819)), 0, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0450 : BasePool := (.node gPool6p42_pool42_part_0448
    gPool6p42_pool42_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0451 : BasePool := (.node gPool6p42_pool42_part_0447
    gPool6p42_pool42_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0452 : BasePool := (.leaf ⟨((7735, -2320, -1760), (1040,
    -2465, 7820), (-2720, -7540, -2015)), 3, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0453 : BasePool := (.leaf ⟨((185, -8060, -1820), (-3380,
    -1735, 7340), (-7540, 580, -3335)), 4, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0454 : BasePool := (.node gPool6p42_pool42_part_0452
    gPool6p42_pool42_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0455 : BasePool := (.leaf ⟨((3455, 6040, -4460), (-4840,
    5545, 3760), (5740, 1040, 5855)), 4, 0, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0456 : BasePool := (.leaf ⟨((-6051, 4950, -2682), (1530,
    5235, 6210), (5418, 4050, -4749)), 0, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0457 : BasePool := (.node gPool6p42_pool42_part_0455
    gPool6p42_pool42_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0458 : BasePool := (.node gPool6p42_pool42_part_0454
    gPool6p42_pool42_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0459 : BasePool := (.node gPool6p42_pool42_part_0451
    gPool6p42_pool42_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0460 : BasePool := (.leaf ⟨((-861, 8190, -702), (8190,
    915,
    630), (702, -630, -8211)), 0, 3, 9,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0461 : BasePool := (.leaf ⟨((3357, 4350, 6174), (-4626,
    6525, -2082), (-5970, -2610, 5085)), 0, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0462 : BasePool := (.node gPool6p42_pool42_part_0460
    gPool6p42_pool42_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0463 : BasePool := (.leaf ⟨((-4995, -2190, 6210), (-4158,
    -4995, -5106), (5106, -6210, 1917)), 0, 3, 13,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0464 : BasePool := (.leaf ⟨((1347, 90, 8154), (3654,
    -7395,
    -522), (7290, 3690, -1245)), 0, 3, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0465 : BasePool := (.node gPool6p42_pool42_part_0463
    gPool6p42_pool42_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0466 : BasePool := (.node gPool6p42_pool42_part_0462
    gPool6p42_pool42_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0467 : BasePool := (.leaf ⟨((-2835, 7434, -2238), (7530,
    3213, 1134), (1890, -1650, -7875)), 0, 5,
    4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0468 : BasePool := (.leaf ⟨((-1725, -2502, -7686), (6390,
    -5235, 270), (-4950, -5886, 3027)), 0, 5, 15,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0469 : BasePool := (.node gPool6p42_pool42_part_0467
    gPool6p42_pool42_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0470 : BasePool := (.leaf ⟨((1485, -990, -8070), (6450,
    -4851, 1782), (-4950, -6618, -99)), 0, 5,
    17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0471 : BasePool := (.leaf ⟨((5715, 3510, -4830), (5370,
    -99,
    6282), (2610, -7482, -2349)), 0, 6, 5,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0472 : BasePool := (.node gPool6p42_pool42_part_0470
    gPool6p42_pool42_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0473 : BasePool := (.node gPool6p42_pool42_part_0469
    gPool6p42_pool42_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0474 : BasePool := (.node gPool6p42_pool42_part_0466
    gPool6p42_pool42_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0475 : BasePool := (.node gPool6p42_pool42_part_0459
    gPool6p42_pool42_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0476 : BasePool := (.leaf ⟨((3199, -6380, 4168), (7532,
    3335, -676), (-1160,
    4060, 7105)), 1, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0477 : BasePool := (.leaf ⟨((2785, -3440, -6980), (6784,
    4705, 388), (3812, -5860,
    4409)), 1, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0478 : BasePool := (.node gPool6p42_pool42_part_0476
    gPool6p42_pool42_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0479 : BasePool := (.leaf ⟨((-5855, -1040, 5740), (-5824,
    1505, -5668), (-332,
    -8060, -1799)), 1, 3, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0480 : BasePool := (.leaf ⟨((-3871, -7072, 1820), (-1040,
    -1505, -8060), (7228,
    -4004, -185)), 1, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0481 : BasePool := (.node gPool6p42_pool42_part_0479
    gPool6p42_pool42_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0482 : BasePool := (.node gPool6p42_pool42_part_0478
    gPool6p42_pool42_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0483 : BasePool := (.leaf ⟨((1015, -200, 8200), (8120,
    1193,
    -976),
    (-1160, 8176, 343)), 1, 5, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0484 : BasePool := (.leaf ⟨((6815, 4304, -1828), (-4640,
    6625, -1700), (580,
    2428, 7879)), 1, 5, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0485 : BasePool := (.node gPool6p42_pool42_part_0483
    gPool6p42_pool42_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0486 : BasePool := (.leaf ⟨((-575, -1208, -8156), (-8200,
    -769, 692), (-860,
    8140, -1145)), 1, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0487 : BasePool := (.leaf ⟨((5945, 812, 5684), (-5740,
    641,
    5912), (140, -8200,
    1025)), 1, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0488 : BasePool := (.node gPool6p42_pool42_part_0486
    gPool6p42_pool42_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0489 : BasePool := (.node gPool6p42_pool42_part_0485
    gPool6p42_pool42_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0490 : BasePool := (.node gPool6p42_pool42_part_0482
    gPool6p42_pool42_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0491 : BasePool := (.leaf ⟨((2825, 1400, -7640), (-6328,
    5129,
    -1400), (4504, 6328, 2825)), 2, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0492 : BasePool := (.leaf ⟨((2015, 7664, -2348), (1760,
    -2785, -7580),
    (-7820, 1348, -2311)), 2, 5, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0493 : BasePool := (.node gPool6p42_pool42_part_0491
    gPool6p42_pool42_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0494 : BasePool := (.leaf ⟨((-3935, -3104, 6572), (-3760,
    7265,
    1180), (-6220, -2428, -4871)), 2, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0495 : BasePool := (.leaf ⟨((6535, 2932, 4124), (20,
    -6751,
    4768),
    (5060, -3760, -5345)), 2, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0496 : BasePool := (.node gPool6p42_pool42_part_0494
    gPool6p42_pool42_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0497 : BasePool := (.node gPool6p42_pool42_part_0493
    gPool6p42_pool42_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0498 : BasePool := (.leaf ⟨((5545, -3760, 4840), (-4208,
    -7081, -680), (4456, -2008, -6665)), 3, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0499 : BasePool := (.leaf ⟨((-4295, -364, -7052), (7060,
    -385, -4280), (-140, -8248, 511)), 3, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0500 : BasePool := (.node gPool6p42_pool42_part_0498
    gPool6p42_pool42_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0501 : BasePool := (.leaf ⟨((-6335, 5180, -1160), (3140,
    5113, 5684), (4280, 3916, -5887)), 3, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0502 : BasePool := (.leaf ⟨((-545, -3616, -7412), (8240,
    -545,
    -340), (-340, -7412, 3641)), 3, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0503 : BasePool := (.node gPool6p42_pool42_part_0501
    gPool6p42_pool42_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0504 : BasePool := (.node gPool6p42_pool42_part_0500
    gPool6p42_pool42_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0505 : BasePool := (.node gPool6p42_pool42_part_0497
    gPool6p42_pool42_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0506 : BasePool := (.node gPool6p42_pool42_part_0490
    gPool6p42_pool42_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0507 : BasePool := (.node gPool6p42_pool42_part_0475
    gPool6p42_pool42_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0508 : BasePool := (.node gPool6p42_pool42_part_0444
    gPool6p42_pool42_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0509 : BasePool := (.node gPool6p42_pool42_part_0381
    gPool6p42_pool42_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p42_pool42_part_0510 : BasePool := (.node gPool6p42_pool42_part_0254
    gPool6p42_pool42_part_0509)

/-- Generated certificate root. -/
noncomputable def pool42 : BasePool := gPool6p42_pool42_part_0510

theorem pool42_ok : poolValid 19 29 dirs19 dirs29 pool42 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
