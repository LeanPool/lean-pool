/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p12 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool12` for the quad geo pool3p12 case. -/
noncomputable abbrev gPool3p12_pool12_part_0000 : BasePool := (.leaf ⟨((2575, -4550, 5230), (3878,
    -3679, -5110), (5746, 4522, 1105)), 1, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0001 : BasePool := (.leaf ⟨((2975, -5446, 4022), (-5270,
    895,
    5110), (-4250, -4922, -3521)), 1, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0002 : BasePool := (.node gPool3p12_pool12_part_0000
    gPool3p12_pool12_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0003 : BasePool := (.leaf ⟨((-4223, 5990, -986), (-4090,
    -3695, -4930), (-4486, -2270, 5423)), 3, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0004 : BasePool := (.leaf ⟨((-769, -3890, 6242), (5458,
    3905,
    3106), (-4930, 4930, 2465)), 3, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0005 : BasePool := (.node gPool3p12_pool12_part_0003
    gPool3p12_pool12_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0006 : BasePool := (.node gPool3p12_pool12_part_0002
    gPool3p12_pool12_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0007 : BasePool := (.leaf ⟨((-6545, 986, 3298), (-1670,
    -7105, -1190), (3010, -1798, 6511)), 3, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0008 : BasePool := (.leaf ⟨((2785, -5146, 4522), (5930,
    4255,
    1190), (-3430, 3178, 5729)), 3, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0009 : BasePool := (.node gPool3p12_pool12_part_0007
    gPool3p12_pool12_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0010 : BasePool := (.leaf ⟨((-2095, 7090, 170), (3890,
    1297,
    -6154), (-5930, -1654, -4097)), 3, 5, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0011 : BasePool := (.leaf ⟨((-6545, -1870, 2890), (290,
    5887,
    4466), (-3430, 4066, -5137)), 3, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0012 : BasePool := (.node gPool3p12_pool12_part_0010
    gPool3p12_pool12_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0013 : BasePool := (.node gPool3p12_pool12_part_0009
    gPool3p12_pool12_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0014 : BasePool := (.node gPool3p12_pool12_part_0006
    gPool3p12_pool12_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0015 : BasePool := (.leaf ⟨((2255, -4310,
    5570), (6970, 527, -2414), (1010, 5986, 4223)), 3, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0016 : BasePool := (.leaf ⟨((-5521, -2822, 4030),
    (4570, -5185, 2630), (1822, 4454, 5615)), 4, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0017 : BasePool := (.node gPool3p12_pool12_part_0015
    gPool3p12_pool12_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0018 : BasePool := (.leaf ⟨((1025, 3850, -6230),
    (7322, -671, 790), (-154, -6278, -3905)), 4, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0019 : BasePool := (.leaf ⟨((3857, 5974, -2030), (-6026,
    4193, 890), (1870, 1190, 7055)), 4, 4, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0020 : BasePool := (.node gPool3p12_pool12_part_0018
    gPool3p12_pool12_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0021 : BasePool := (.node gPool3p12_pool12_part_0017
    gPool3p12_pool12_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0022 : BasePool := (.leaf ⟨((1105, 7310, 170),
    (5378, -929, 4990), (4954, -622, -5455)), 4, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0023 : BasePool := (.leaf ⟨((2129, 3778, -5990), (-3950,
    5825, 2270), (5878, 2546, 3695)), 4, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0024 : BasePool := (.node gPool3p12_pool12_part_0022
    gPool3p12_pool12_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0025 : BasePool := (.leaf ⟨((1615, -6970, -1870),
    (-6698, -2161, 2270), (-2686, 1198, -6785)), 4, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0026 : BasePool := (.leaf ⟨((-2975, -1618, -6574),
    (-5950, -2801, 3382), (-3230, 6650, -175)), 4, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0027 : BasePool := (.node gPool3p12_pool12_part_0025
    gPool3p12_pool12_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0028 : BasePool := (.node gPool3p12_pool12_part_0024
    gPool3p12_pool12_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0029 : BasePool := (.node gPool3p12_pool12_part_0021
    gPool3p12_pool12_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0030 : BasePool := (.node gPool3p12_pool12_part_0014
    gPool3p12_pool12_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0031 : BasePool := (.leaf ⟨((7055, 1870, -1190), (1870,
    -7153, -154), (-1190, -154, -7297)), 4, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0032 : BasePool := (.leaf ⟨((2465, -986, 6902), (4930,
    5423,
    -986), (-4930, 4930, 2465)), 3, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0033 : BasePool := (.node gPool3p12_pool12_part_0031
    gPool3p12_pool12_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0034 : BasePool := (.leaf ⟨((-4437, 0, -5916), (2784,
    -6525,
    -2088), (-5220, -3480, 3915)), 0, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0035 : BasePool := (.leaf ⟨((435, 5220, -5220), (1044,
    5133,
    5220), (7308, -1044, -435)), 0, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0036 : BasePool := (.node gPool3p12_pool12_part_0034
    gPool3p12_pool12_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0037 : BasePool := (.node gPool3p12_pool12_part_0033
    gPool3p12_pool12_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0038 : BasePool := (.leaf ⟨((5355, 0, 5100), (-4080,
    -4437,
    4284), (3060, -5916, -3213)), 0, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0039 : BasePool := (.leaf ⟨((-5355, 4080, -3060), (0,
    -4437,
    -5916), (-5100, -4284, 3213)), 0, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0040 : BasePool := (.node gPool3p12_pool12_part_0038
    gPool3p12_pool12_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0041 : BasePool := (.leaf ⟨((-2465, -4930, 4930), (-5626,
    4495, 1682), (-4118, -3190, -5249)), 3, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0042 : BasePool := (.leaf ⟨((-3285, -6480, 1380), (4080,
    -765, 6120), (-5220, 3480, 3915)), 0, 0, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0043 : BasePool := (.node gPool3p12_pool12_part_0041
    gPool3p12_pool12_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0044 : BasePool := (.node gPool3p12_pool12_part_0040
    gPool3p12_pool12_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0045 : BasePool := (.node gPool3p12_pool12_part_0037
    gPool3p12_pool12_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0046 : BasePool := (.leaf ⟨((3723, 6120, -1836), (-6120,
    2805, -3060), (-1836, 3060, 6477)), 0, 2,
    0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0047 : BasePool := (.leaf ⟨((-435, 5220, -5220), (-7380,
    -435, 180), (-180, 5220, 5235)), 0, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0048 : BasePool := (.node gPool3p12_pool12_part_0046
    gPool3p12_pool12_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0049 : BasePool := (.leaf ⟨((5423, -2890, -4114), (986,
    6545, -3298), (4930, 1870, 5185)), 1, 3, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0050 : BasePool := (.leaf ⟨((1055, -370, 7310), (1370,
    7265,
    170), (-7190, 1330, 1105)), 1, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0051 : BasePool := (.node gPool3p12_pool12_part_0049
    gPool3p12_pool12_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0052 : BasePool := (.node gPool3p12_pool12_part_0048
    gPool3p12_pool12_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0053 : BasePool := (.leaf ⟨((-145, 3190, 6670), (7390,
    -145,
    230), (230, 6670, -3185)), 4, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0054 : BasePool := (.leaf ⟨((-435, -5220, -5220), (-6012,
    3285, -2784), (4284, 4080, -4437)), 0, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0055 : BasePool := (.node gPool3p12_pool12_part_0053
    gPool3p12_pool12_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0056 : BasePool := (.leaf ⟨((651, 5832, -4500), (-2232,
    -4149, -5700), (-7020, 1860, 1395)), 0, 4, 15,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0057 : BasePool := (.leaf ⟨((-1485, 348, 7236), (-6180,
    -3915, -1080), (3780, -6264, 1077)), 0, 6, 9,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0058 : BasePool := (.node gPool3p12_pool12_part_0056
    gPool3p12_pool12_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0059 : BasePool := (.node gPool3p12_pool12_part_0055
    gPool3p12_pool12_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0060 : BasePool := (.node gPool3p12_pool12_part_0052
    gPool3p12_pool12_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0061 : BasePool := (.node gPool3p12_pool12_part_0045
    gPool3p12_pool12_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0062 : BasePool := (.node gPool3p12_pool12_part_0030
    gPool3p12_pool12_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0063 : BasePool := (.leaf ⟨((-1825, 6770, -2350), (-2066,
    1825,
    6862), (6862, 2350, 1441)), 1, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0064 : BasePool := (.leaf ⟨((6545, 470, 3410), (1190,
    -7183,
    -1294),
    (3230, 1694, -6433)), 1, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0065 : BasePool := (.node gPool3p12_pool12_part_0063
    gPool3p12_pool12_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0066 : BasePool := (.leaf ⟨((-2465, 170, 6970), (6554,
    -2465, 2378),
    (2378, 6970, 671)), 3, 3, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0067 : BasePool := (.leaf ⟨((-2639, 3590, 5902), (6902,
    1105, 2414), (290,
    6370, -3745)), 3, 3, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0068 : BasePool := (.node gPool3p12_pool12_part_0066
    gPool3p12_pool12_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0069 : BasePool := (.node gPool3p12_pool12_part_0065
    gPool3p12_pool12_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0070 : BasePool := (.leaf ⟨((4625, -5270, 2350), (-4586,
    -5185,
    -2602), (3502, 170, -6511)), 4, 3, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0071 : BasePool := (.leaf ⟨((1105, 7310, 170), (-1118,
    -1,
    7310),
    (7226, -1118, 1105)), 4, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0072 : BasePool := (.node gPool3p12_pool12_part_0070
    gPool3p12_pool12_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0073 : BasePool := (.leaf ⟨((5423, -4814, 1450), (4114,
    3023, -5350),
    (2890, 4730, 4895)), 4, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0074 : BasePool := (.leaf ⟨((-4145, -1450, -5950), (4390,
    -5713, -1666),
    (-4270, -4466, 4063)), 4, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0075 : BasePool := (.node gPool3p12_pool12_part_0073
    gPool3p12_pool12_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0076 : BasePool := (.node gPool3p12_pool12_part_0072
    gPool3p12_pool12_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0077 : BasePool := (.node gPool3p12_pool12_part_0069
    gPool3p12_pool12_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0078 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-2378, -4321, 5510), (-6554, 3422, -145)), 4, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0079 : BasePool := (.leaf ⟨((-2805, -6120, -3060),
    (-6120, 765, 4080), (-3060, 4080, -5355)), 0, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0080 : BasePool := (.node gPool3p12_pool12_part_0078
    gPool3p12_pool12_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0081 : BasePool := (.leaf ⟨((6511, -170, 3502),
    (-1190, -7055, 1870), (3298, -2210, -6239)), 1, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0082 : BasePool := (.leaf ⟨((-4365, -5964, 252), (4620,
    -3573, -4536), (3780, -2520, 5835)), 0, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0083 : BasePool := (.node gPool3p12_pool12_part_0081
    gPool3p12_pool12_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0084 : BasePool := (.node gPool3p12_pool12_part_0080
    gPool3p12_pool12_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0085 : BasePool := (.leaf ⟨((-2207, -6490,
    -2774), (3130, -3505, 5710), (-6326, 530, 3793)), 3, 3, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0086 : BasePool := (.leaf ⟨((-2095, -5774,
    -4118), (6670, -145, -3190), (2410, -4618, 5249)), 4, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0087 : BasePool := (.node gPool3p12_pool12_part_0085
    gPool3p12_pool12_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0088 : BasePool := (.leaf ⟨((2465, 6902,
    -986), (-4930, 2465, 4930), (4930, -986, 5423)), 2, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0089 : BasePool := (.leaf ⟨((-6579, -3060, -1428),
    (-1428, 5355, -4896), (3060, -4080, -5355)), 0, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0090 : BasePool := (.node gPool3p12_pool12_part_0088
    gPool3p12_pool12_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0091 : BasePool := (.node gPool3p12_pool12_part_0087
    gPool3p12_pool12_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0092 : BasePool := (.node gPool3p12_pool12_part_0084
    gPool3p12_pool12_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0093 : BasePool := (.node gPool3p12_pool12_part_0077
    gPool3p12_pool12_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0094 : BasePool := (.leaf ⟨((-2975, -5270, 4250), (3230,
    2975, 5950), (-5950, 4250, 1105)), 2, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0095 : BasePool := (.leaf ⟨((-5185, -170, -5270), (4930,
    2465, -4930), (1870, -6970, -1615)), 4, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0096 : BasePool := (.node gPool3p12_pool12_part_0094
    gPool3p12_pool12_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0097 : BasePool := (.leaf ⟨((-3857, -5974, -2030),
    (-3074,
    3857, -5510), (5510, -2030, -4495)), 3, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0098 : BasePool := (.leaf ⟨((7245, 540, 1380), (-780,
    7245,
    1260), (-1260, -1380, 7155)), 0, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0099 : BasePool := (.node gPool3p12_pool12_part_0097
    gPool3p12_pool12_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0100 : BasePool := (.node gPool3p12_pool12_part_0096
    gPool3p12_pool12_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0101 : BasePool := (.leaf ⟨((895, -2690, -6830), (6490,
    3505, -530), (3430, -5930, 2785)), 1, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0102 : BasePool := (.leaf ⟨((-1825, -6770, -2350),
    (-4250,
    2975, -5270), (5770, 50, -4625)), 3, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0103 : BasePool := (.node gPool3p12_pool12_part_0101
    gPool3p12_pool12_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0104 : BasePool := (.leaf ⟨((-6525, 3480, 0), (-2520,
    -4725,
    -5100), (-2400, -4500, 5355)), 0, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0105 : BasePool := (.leaf ⟨((6895, 1870, 1910), (-2330,
    1615, 6830), (1310, -6970, 2095)), 2, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0106 : BasePool := (.node gPool3p12_pool12_part_0104
    gPool3p12_pool12_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0107 : BasePool := (.node gPool3p12_pool12_part_0103
    gPool3p12_pool12_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0108 : BasePool := (.node gPool3p12_pool12_part_0100
    gPool3p12_pool12_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0109 : BasePool := (.leaf ⟨((-5825, -4550, 230), (-2270,
    2575, -6550), (3950, -5230, -3425)), 2, 0,
    11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0110 : BasePool := (.leaf ⟨((-2785, -3430, -5930), (6830,
    -895, -2690), (530, -6490, 3505)), 2, 0, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0111 : BasePool := (.node gPool3p12_pool12_part_0109
    gPool3p12_pool12_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0112 : BasePool := (.leaf ⟨((-4221, -6072, 0), (-6072,
    4221,
    0), (0, 0, -7395)), 0, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0113 : BasePool := (.leaf ⟨((-5643, -3276, 3480), (180,
    5235, 5220), (-4776, 4068, -3915)), 0, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0114 : BasePool := (.node gPool3p12_pool12_part_0112
    gPool3p12_pool12_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0115 : BasePool := (.node gPool3p12_pool12_part_0111
    gPool3p12_pool12_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0116 : BasePool := (.leaf ⟨((-6315, -3780, -720), (-2844,
    5517, -4020), (2592, -3156, -6165)), 0, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0117 : BasePool := (.leaf ⟨((765, -4080, -6120), (6480,
    3285, -1380), (3480, -5220, 3915)), 0, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0118 : BasePool := (.node gPool3p12_pool12_part_0116
    gPool3p12_pool12_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0119 : BasePool := (.leaf ⟨((-5345, -1190, -4970), (3010,
    -6545, -1670), (-4130, -3230, 5215)), 1, 0, 2,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0120 : BasePool := (.leaf ⟨((-7055, -2210, -170), (-890,
    2305, 6970), (-2030, 6670, -2465)), 1, 0, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0121 : BasePool := (.node gPool3p12_pool12_part_0119
    gPool3p12_pool12_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0122 : BasePool := (.node gPool3p12_pool12_part_0118
    gPool3p12_pool12_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0123 : BasePool := (.node gPool3p12_pool12_part_0115
    gPool3p12_pool12_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0124 : BasePool := (.node gPool3p12_pool12_part_0108
    gPool3p12_pool12_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0125 : BasePool := (.node gPool3p12_pool12_part_0093
    gPool3p12_pool12_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0126 : BasePool := (.node gPool3p12_pool12_part_0062
    gPool3p12_pool12_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0127 : BasePool := (.leaf ⟨((4495, 4930, -3190), (5270,
    -1615, 4930), (2590, -5270, -4495)), 2, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0128 : BasePool := (.leaf ⟨((-4415, 1870, 5630), (-170,
    -7055,
    2210), (5930, 1190, 4255)), 2, 0, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0129 : BasePool := (.node gPool3p12_pool12_part_0127
    gPool3p12_pool12_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0130 : BasePool := (.leaf ⟨((-6335, 3230, 2030), (-3430,
    -6545,
    -290), (1670, -1190, 7105)), 4, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0131 : BasePool := (.leaf ⟨((6453, -1860, 3096), (1596,
    7155, 972),
    (-3240, -180, 6645)), 0, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0132 : BasePool := (.node gPool3p12_pool12_part_0130
    gPool3p12_pool12_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0133 : BasePool := (.node gPool3p12_pool12_part_0129
    gPool3p12_pool12_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0134 : BasePool := (.leaf ⟨((-483, 7344, -720), (720,
    765,
    7320), (7344, 408, -765)), 0, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0135 : BasePool := (.leaf ⟨((-4851, 4668, 3060), (132,
    4149,
    -6120),
    (-5580, -3960, -2805)), 0, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0136 : BasePool := (.node gPool3p12_pool12_part_0134
    gPool3p12_pool12_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0137 : BasePool := (.leaf ⟨((6909, -1512, -2160), (1512,
    -2691,
    6720), (-2160, -6720, -2205)), 0, 4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0138 : BasePool := (.leaf ⟨((-5235, 180, -5220), (-3276,
    5643,
    3480), (4068, 4776, -3915)), 0, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0139 : BasePool := (.node gPool3p12_pool12_part_0137
    gPool3p12_pool12_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0140 : BasePool := (.node gPool3p12_pool12_part_0136
    gPool3p12_pool12_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0141 : BasePool := (.node gPool3p12_pool12_part_0133
    gPool3p12_pool12_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0142 : BasePool := (.leaf ⟨((-3915, -348,
    6264), (-1380, -7155, -1260), (6120, -1836, 3723)), 0, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0143 : BasePool := (.leaf ⟨((-4365, -252,
    -5964), (3780, -5835, -2520), (-4620, -4536, 3573)), 0, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0144 : BasePool := (.node gPool3p12_pool12_part_0142
    gPool3p12_pool12_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0145 : BasePool := (.leaf ⟨((-3555,
    -240, -6480), (4080, 5661, -2448), (5040, -4752, -2589)), 0, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0146 : BasePool := (.leaf ⟨((-5983, 590,
    -4306), (-2290, -6655, 2270), (-3694, 3170, 5567)), 1, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0147 : BasePool := (.node gPool3p12_pool12_part_0145
    gPool3p12_pool12_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0148 : BasePool := (.node gPool3p12_pool12_part_0144
    gPool3p12_pool12_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0149 : BasePool := (.leaf ⟨((4321, -5510, -2378), (-922,
    -3505, 6446), (-5930, -3470, -2735)), 1, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0150 : BasePool := (.leaf ⟨((1247, 4730, -5546), (-3190,
    -4705, -4730), (-6554, 3190, 1247)), 2, 3, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0151 : BasePool := (.node gPool3p12_pool12_part_0149
    gPool3p12_pool12_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0152 : BasePool := (.leaf ⟨((-2815, -3670, 5770), (2294,
    -6385, -2942), (6442, 670, 3569)), 2, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0153 : BasePool := (.leaf ⟨((-4801, -1090, 5518), (-782,
    -7055, -2074), (5570, -1930, 4465)), 2, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0154 : BasePool := (.node gPool3p12_pool12_part_0152
    gPool3p12_pool12_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0155 : BasePool := (.node gPool3p12_pool12_part_0151
    gPool3p12_pool12_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0156 : BasePool := (.node gPool3p12_pool12_part_0148
    gPool3p12_pool12_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0157 : BasePool := (.node gPool3p12_pool12_part_0141
    gPool3p12_pool12_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0158 : BasePool := (.leaf ⟨((3793, -530, 6326), (5710,
    3505,
    -3130), (-2774, 6490, 2207)),
    2, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0159 : BasePool := (.leaf ⟨((5375, 2750, 4270), (-1358,
    6769, -2650), (-4894, 1142, 5425)), 2, 4,
    9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0160 : BasePool := (.node gPool3p12_pool12_part_0158
    gPool3p12_pool12_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0161 : BasePool := (.leaf ⟨((-5665, 470, -4730), (-4618,
    1199, 5650), (1126, 7282, -625)), 2, 4,
    9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0162 : BasePool := (.leaf ⟨((-4495, -1090, 5770), (1682,
    -7201, -50), (5626, 1282, 4625)), 2, 4, 10,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0163 : BasePool := (.node gPool3p12_pool12_part_0161
    gPool3p12_pool12_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0164 : BasePool := (.node gPool3p12_pool12_part_0160
    gPool3p12_pool12_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0165 : BasePool := (.leaf ⟨((-5137, -2434, -4730),
    (-5234,
    3487, 3890), (950, 6050, -4145)),
    2, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0166 : BasePool := (.leaf ⟨((271, -7390, 22), (3422, 145,
    6554), (-6550, -230, 3425)), 3, 3, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0167 : BasePool := (.node gPool3p12_pool12_part_0165
    gPool3p12_pool12_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0168 : BasePool := (.leaf ⟨((-335, 2270, 7030), (6914,
    2575,
    -502), (-2602, 6550, -2239)), 3, 3, 5,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0169 : BasePool := (.leaf ⟨((4255, -4030, 4510), (4786,
    5615, 502), (-3698, 2630, 5839)), 3, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0170 : BasePool := (.node gPool3p12_pool12_part_0168
    gPool3p12_pool12_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0171 : BasePool := (.node gPool3p12_pool12_part_0167
    gPool3p12_pool12_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0172 : BasePool := (.node gPool3p12_pool12_part_0164
    gPool3p12_pool12_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0173 : BasePool := (.leaf ⟨((4913, -2210, 5066), (-1010,
    6305, 3730), (-5434, -3170, 3887)),
    3, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0174 : BasePool := (.leaf ⟨((4607, -350, 5774), (-1870,
    6895, 1910), (-5474, -2650, 4207)), 3, 3,
    18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0175 : BasePool := (.node gPool3p12_pool12_part_0173
    gPool3p12_pool12_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0176 : BasePool := (.leaf ⟨((-4783, 1594, -5410), (-4006,
    4033, 4730), (3970, 5990, -1745)), 3,
    4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0177 : BasePool := (.leaf ⟨((-7009, 562, -2290), (2270,
    -335, -7030), (-638, -7366, 145)), 3, 4, 10,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0178 : BasePool := (.node gPool3p12_pool12_part_0176
    gPool3p12_pool12_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0179 : BasePool := (.node gPool3p12_pool12_part_0175
    gPool3p12_pool12_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0180 : BasePool := (.leaf ⟨((-6545, 3434, 238), (-2570,
    -5215, 4570), (2290, 3962, 5809)),
    3, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0181 : BasePool := (.leaf ⟨((-4255, 5830, 1610), (1190,
    2737, -6766), (-5930, -3634, -2513)), 3, 6,
    15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0182 : BasePool := (.node gPool3p12_pool12_part_0180
    gPool3p12_pool12_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0183 : BasePool := (.leaf ⟨((-6335, 1742, 3394), (2030,
    -4031, 5858), (3230, 5950, 2975)), 3, 6,
    16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0184 : BasePool := (.leaf ⟨((-2975, 5270, 4250), (-6374,
    -3745, 182), (2282, -3590, 6049)), 4, 3, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0185 : BasePool := (.node gPool3p12_pool12_part_0183
    gPool3p12_pool12_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0186 : BasePool := (.node gPool3p12_pool12_part_0182
    gPool3p12_pool12_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0187 : BasePool := (.node gPool3p12_pool12_part_0179
    gPool3p12_pool12_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0188 : BasePool := (.node gPool3p12_pool12_part_0172
    gPool3p12_pool12_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0189 : BasePool := (.node gPool3p12_pool12_part_0157
    gPool3p12_pool12_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0190 : BasePool := (.leaf ⟨((5423, -4250, 2686), (-3190,
    145, 6670),
    (-3886, -6050, -1727)), 4, 3, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0191 : BasePool := (.leaf ⟨((2785, 5930, -3430), (5146,
    -4255, -3178),
    (-4522, -1190, -5729)), 4, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0192 : BasePool := (.node gPool3p12_pool12_part_0190
    gPool3p12_pool12_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0193 : BasePool := (.leaf ⟨((6655, -2182, -2374), (3190,
    5249,
    4118), (470, -4730, 5665)), 4, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0194 : BasePool := (.leaf ⟨((3723, 1836, -6120), (1836,
    6477, 3060),
    (6120, -3060, 2805)), 0, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0195 : BasePool := (.node gPool3p12_pool12_part_0193
    gPool3p12_pool12_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0196 : BasePool := (.node gPool3p12_pool12_part_0192
    gPool3p12_pool12_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0197 : BasePool := (.leaf ⟨((2805, 6732, 1224), (-3060,
    51,
    6732), (6120, -3060, 2805)), 0, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0198 : BasePool := (.leaf ⟨((4495, -1682, 5626), (3190,
    -5249, -4118),
    (4930, 4930, -2465)), 1, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0199 : BasePool := (.node gPool3p12_pool12_part_0197
    gPool3p12_pool12_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0200 : BasePool := (.leaf ⟨((5423, -4930, 986), (1450,
    145,
    -7250),
    (4814, 5510, 1073)), 1, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0201 : BasePool := (.leaf ⟨((-6579, -1428, 3060), (3060,
    -5355, 4080), (1428,
    4896, 5355)), 0, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0202 : BasePool := (.node gPool3p12_pool12_part_0200
    gPool3p12_pool12_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0203 : BasePool := (.node gPool3p12_pool12_part_0199
    gPool3p12_pool12_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0204 : BasePool := (.node gPool3p12_pool12_part_0196
    gPool3p12_pool12_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0205 : BasePool := (.leaf ⟨((-1105, -5746, -4522), (2210,
    4097, -5746), (6970, -2210, 1105)), 1, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0206 : BasePool := (.leaf ⟨((-2465, -4930, 4930), (-4046,
    -3247, -5270), (5678, -4454, -1615)), 3, 4, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0207 : BasePool := (.node gPool3p12_pool12_part_0205
    gPool3p12_pool12_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0208 : BasePool := (.leaf ⟨((4145, -4730, 3890),
    (4270, -1135, -5930), (4390, 5570, 2095)), 3, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0209 : BasePool := (.leaf ⟨((-3915, -1380, -6120),
    (-5916, 3213, 3060), (2088, 6516, -2805)), 0, 4, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0210 : BasePool := (.node gPool3p12_pool12_part_0208
    gPool3p12_pool12_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0211 : BasePool := (.node gPool3p12_pool12_part_0207
    gPool3p12_pool12_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0212 : BasePool := (.leaf ⟨((-1245,
    -6120, -3960), (3960, 2805, -5580), (6120, -3060, 2805)), 0, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0213 : BasePool := (.leaf ⟨((-7155, 1860,
    -180), (-180, -1395, -7260), (-1860, -7020, 1395)), 0, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0214 : BasePool := (.node gPool3p12_pool12_part_0212
    gPool3p12_pool12_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0215 : BasePool := (.leaf ⟨((-3555,
    -6480, 240), (-240, 405, 7380), (-6480, 3540, -405)), 0, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0216 : BasePool := (.leaf ⟨((3505, -3470,
    -5510), (-3130, -6385, 2030), (-5710, 1370, -4495)), 1, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0217 : BasePool := (.node gPool3p12_pool12_part_0215
    gPool3p12_pool12_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0218 : BasePool := (.node gPool3p12_pool12_part_0214
    gPool3p12_pool12_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0219 : BasePool := (.node gPool3p12_pool12_part_0211
    gPool3p12_pool12_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0220 : BasePool := (.node gPool3p12_pool12_part_0204
    gPool3p12_pool12_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0221 : BasePool := (.leaf ⟨((-4145, -5950, 1450), (-950,
    -1105, -7250), (6050, -4250, -145)), 3, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0222 : BasePool := (.leaf ⟨((-895, -7310, -670), (-5110,
    1105, -5230), (5270, -170, -5185)), 3, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0223 : BasePool := (.node gPool3p12_pool12_part_0221
    gPool3p12_pool12_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0224 : BasePool := (.leaf ⟨((5455, -790, 4930), (3890,
    -3905, -4930), (3130, 6230, -2465)), 3, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0225 : BasePool := (.leaf ⟨((2781, -408, -6840), (-5592,
    4131, -2520), (3960, 6120, 1245)), 0, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0226 : BasePool := (.node gPool3p12_pool12_part_0224
    gPool3p12_pool12_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0227 : BasePool := (.node gPool3p12_pool12_part_0223
    gPool3p12_pool12_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0228 : BasePool := (.leaf ⟨((1485, -5580, -4620), (-684,
    4587, -5760), (7212, 1584, 405)), 0, 4, 7,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0229 : BasePool := (.leaf ⟨((-765, 6120, -4080), (-3816,
    -3837, -5040), (-6288, 1584, 3555)), 0, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0230 : BasePool := (.node gPool3p12_pool12_part_0228
    gPool3p12_pool12_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0231 : BasePool := (.leaf ⟨((1485, 6732, -2676), (5580,
    -2805, -3960), (-4620, -1224, -5643)), 0, 6, 2,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0232 : BasePool := (.leaf ⟨((-765, -6936, 2448), (-3480,
    -1827, -6264), (6480, -1800, -3075)), 0, 6, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0233 : BasePool := (.node gPool3p12_pool12_part_0231
    gPool3p12_pool12_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0234 : BasePool := (.node gPool3p12_pool12_part_0230
    gPool3p12_pool12_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0235 : BasePool := (.node gPool3p12_pool12_part_0227
    gPool3p12_pool12_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0236 : BasePool := (.leaf ⟨((-1395, -5700, 4500), (7260,
    -981, 1008), (-180, 4608,
    5781)), 0, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0237 : BasePool := (.leaf ⟨((-2465, -2030, 6670), (-5474,
    4945, -518), (-4318, -5110,
    -3151)), 1, 3, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0238 : BasePool := (.node gPool3p12_pool12_part_0236
    gPool3p12_pool12_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0239 : BasePool := (.leaf ⟨((-1217, 7006, 2030), (-7294,
    -1183, -290), (50,
    -2050, 7105)), 2, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0240 : BasePool := (.leaf ⟨((-607, 7226, 1450), (-26,
    -1457,
    7250), (7370, 590,
    145)), 2, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0241 : BasePool := (.node gPool3p12_pool12_part_0239
    gPool3p12_pool12_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0242 : BasePool := (.node gPool3p12_pool12_part_0238
    gPool3p12_pool12_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0243 : BasePool := (.leaf ⟨((-1681, 6610, 2858), (7058,
    2095, -694), (-1430,
    2570, -6785)), 3, 3, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0244 : BasePool := (.leaf ⟨((1615, 6970, -1870), (-4930,
    2465, 4930), (5270, 170,
    5185)), 2, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0245 : BasePool := (.node gPool3p12_pool12_part_0243
    gPool3p12_pool12_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0246 : BasePool := (.leaf ⟨((-4131, 408, 6120), (5208,
    4131,
    3240), (-3240, 6120,
    -2595)), 0, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0247 : BasePool := (.leaf ⟨((1105, -170, 7310), (5230,
    5185,
    -670), (-5110, 5270, 895)),
    2, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0248 : BasePool := (.node gPool3p12_pool12_part_0246
    gPool3p12_pool12_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0249 : BasePool := (.node gPool3p12_pool12_part_0245
    gPool3p12_pool12_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0250 : BasePool := (.node gPool3p12_pool12_part_0242
    gPool3p12_pool12_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0251 : BasePool := (.node gPool3p12_pool12_part_0235
    gPool3p12_pool12_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0252 : BasePool := (.node gPool3p12_pool12_part_0220
    gPool3p12_pool12_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0253 : BasePool := (.node gPool3p12_pool12_part_0189
    gPool3p12_pool12_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0254 : BasePool := (.node gPool3p12_pool12_part_0126
    gPool3p12_pool12_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0255 : BasePool := (.leaf ⟨((5425, 3230,
    -3850), (2650, 2975, 6230), (4270, -5950, 1025)), 4, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0256 : BasePool := (.leaf ⟨((3915, -6120, -1380),
    (-6264, -3723, -1260), (348, 1836, -7155)), 0, 4, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0257 : BasePool := (.node gPool3p12_pool12_part_0255
    gPool3p12_pool12_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0258 : BasePool := (.leaf ⟨((4975, -4730,
    -2750), (5434, 4705, 1738), (638, -3190, 6641)), 1, 3, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0259 : BasePool := (.leaf ⟨((-799, -5950, -4318),
    (6818, 1025, -2674), (2750, -4270, 5375)), 1, 3, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0260 : BasePool := (.node gPool3p12_pool12_part_0258
    gPool3p12_pool12_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0261 : BasePool := (.node gPool3p12_pool12_part_0257
    gPool3p12_pool12_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0262 : BasePool := (.leaf ⟨((-3505,
    -4318, 4874), (2690, -6001, -3382), (5930, 170, 4415)), 1, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0263 : BasePool := (.leaf ⟨((6335, 3230,
    -2030), (3394, -2975, 5858), (1742, -5950, -4031)), 2, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0264 : BasePool := (.node gPool3p12_pool12_part_0262
    gPool3p12_pool12_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0265 : BasePool := (.leaf ⟨((-1489,
    5510, 4702), (-6998, 145, -2386), (-1870, -4930, 5185)), 2, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0266 : BasePool := (.leaf ⟨((-5887, -3034,
    -3290), (-4234, 5537, 2470), (1450, 3850, -6145)), 2, 4, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0267 : BasePool := (.node gPool3p12_pool12_part_0265
    gPool3p12_pool12_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0268 : BasePool := (.node gPool3p12_pool12_part_0264
    gPool3p12_pool12_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0269 : BasePool := (.node gPool3p12_pool12_part_0261
    gPool3p12_pool12_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0270 : BasePool := (.leaf ⟨((145, -3950, 6250), (-1450,
    -6145, -3850), (7250, -1150, -895)), 1, 0, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0271 : BasePool := (.leaf ⟨((-1615, -5270, -4930),
    (-1630,
    -4655, 5510), (-7030, 2290, -145)), 3, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0272 : BasePool := (.node gPool3p12_pool12_part_0270
    gPool3p12_pool12_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0273 : BasePool := (.leaf ⟨((-819, -6660, -3108), (6660,
    -1995, 2520), (-3108, -2520, 6219)), 0, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0274 : BasePool := (.leaf ⟨((3453, 5760, 3096), (-2304,
    -2205, 6672), (6120, -4080, 765)), 0, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0275 : BasePool := (.node gPool3p12_pool12_part_0273
    gPool3p12_pool12_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0276 : BasePool := (.node gPool3p12_pool12_part_0272
    gPool3p12_pool12_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0277 : BasePool := (.leaf ⟨((1105, -5950, 4250), (-6530,
    -2737, -2134), (3290, -3434, -5663)), 4,
    6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0278 : BasePool := (.leaf ⟨((1855, -4570, 5510), (6650,
    -1007, -3074), (2650, 5726, 3857)), 4, 6, 9,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0279 : BasePool := (.node gPool3p12_pool12_part_0277
    gPool3p12_pool12_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0280 : BasePool := (.leaf ⟨((5423, 986, 4930), (-3886,
    5423,
    3190), (-3190, -4930, 4495)), 2, 4, 3,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0281 : BasePool := (.leaf ⟨((-5185, 5270, -170), (-1870,
    -1615, 6970), (4930, 4930, 2465)), 2, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0282 : BasePool := (.node gPool3p12_pool12_part_0280
    gPool3p12_pool12_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0283 : BasePool := (.node gPool3p12_pool12_part_0279
    gPool3p12_pool12_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0284 : BasePool := (.node gPool3p12_pool12_part_0276
    gPool3p12_pool12_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0285 : BasePool := (.node gPool3p12_pool12_part_0269
    gPool3p12_pool12_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0286 : BasePool := (.leaf ⟨((6545, -3230, 1190), (-238,
    -2975, -6766), (3434, 5950,
    -2737)), 3, 3, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0287 : BasePool := (.leaf ⟨((1615, -1870, 6970), (-6970,
    -2255, 1010), (1870, -6790,
    -2255)), 3, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0288 : BasePool := (.node gPool3p12_pool12_part_0286
    gPool3p12_pool12_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0289 : BasePool := (.leaf ⟨((5185, -3470, 3970), (-4114,
    -6145, 2), (3298, -2210,
    -6239)), 1, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0290 : BasePool := (.leaf ⟨((-5185, -1870, 4930), (638,
    6641, 3190), (-5234, 2662,
    -4495)), 2, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0291 : BasePool := (.node gPool3p12_pool12_part_0289
    gPool3p12_pool12_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0292 : BasePool := (.node gPool3p12_pool12_part_0288
    gPool3p12_pool12_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0293 : BasePool := (.leaf ⟨((-6511, 2350, -2602), (-3502,
    -4625, 4586),
    (-170, 5270, 5185)), 3, 3, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0294 : BasePool := (.leaf ⟨((4437, -5916, 0), (-5916,
    -4437,
    0), (0, 0,
    -7395)), 0, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0295 : BasePool := (.node gPool3p12_pool12_part_0293
    gPool3p12_pool12_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0296 : BasePool := (.leaf ⟨((-5355, -4080, 3060), (-4080,
    765, -6120), (3060,
    -6120, -2805)), 0, 0, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0297 : BasePool := (.leaf ⟨((7105, -2030, 290), (2030,
    6815,
    -2030), (290, 2030,
    7105)), 2, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0298 : BasePool := (.node gPool3p12_pool12_part_0296
    gPool3p12_pool12_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0299 : BasePool := (.node gPool3p12_pool12_part_0295
    gPool3p12_pool12_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0300 : BasePool := (.node gPool3p12_pool12_part_0292
    gPool3p12_pool12_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0301 : BasePool := (.leaf ⟨((145, -3190, -6670), (5510,
    4495,
    -2030), (4930, -4930, 2465)), 4, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0302 : BasePool := (.leaf ⟨((7105, 2030, 290), (-2030,
    6815,
    2030),
    (290, -2030, 7105)), 4, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0303 : BasePool := (.node gPool3p12_pool12_part_0301
    gPool3p12_pool12_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0304 : BasePool := (.leaf ⟨((435, -5220, -5220), (-1044,
    5133, -5220),
    (7308, 1044, -435)), 0, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0305 : BasePool := (.leaf ⟨((4437, -2784, 5220), (0,
    6525,
    3480), (-5916,
    -2088, 3915)), 0, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0306 : BasePool := (.node gPool3p12_pool12_part_0304
    gPool3p12_pool12_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0307 : BasePool := (.node gPool3p12_pool12_part_0303
    gPool3p12_pool12_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0308 : BasePool := (.leaf ⟨((-6525, -3480, 0), (-2088,
    3915,
    5916),
    (-2784, 5220, -4437)), 0, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0309 : BasePool := (.leaf ⟨((3915, -3480, 5220), (2088,
    6525, 2784), (-5916,
    0, 4437)), 0, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0310 : BasePool := (.node gPool3p12_pool12_part_0308
    gPool3p12_pool12_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0311 : BasePool := (.leaf ⟨((4437, -5220, -2784), (5916,
    3915, 2088), (0, -3480,
    6525)), 0, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0312 : BasePool := (.leaf ⟨((-5133, 5220, 1044), (1044,
    -435, 7308), (5220, 5220, -435)),
    0, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0313 : BasePool := (.node gPool3p12_pool12_part_0311
    gPool3p12_pool12_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0314 : BasePool := (.node gPool3p12_pool12_part_0310
    gPool3p12_pool12_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0315 : BasePool := (.node gPool3p12_pool12_part_0307
    gPool3p12_pool12_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0316 : BasePool := (.node gPool3p12_pool12_part_0300
    gPool3p12_pool12_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0317 : BasePool := (.node gPool3p12_pool12_part_0285
    gPool3p12_pool12_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0318 : BasePool := (.leaf ⟨((-1105, 6970, 2210), (7310,
    1105, 170), (-170, 2210, -7055)), 3, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0319 : BasePool := (.leaf ⟨((-7055, -2210, 170), (-170,
    1105,
    7310), (-2210, 6970, -1105)), 2, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0320 : BasePool := (.node gPool3p12_pool12_part_0318
    gPool3p12_pool12_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0321 : BasePool := (.leaf ⟨((1615, -6970, -1870), (4930,
    2465,
    -4930), (5270, -170, 5185)), 4, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0322 : BasePool := (.leaf ⟨((-2975, 5270, 4250), (-3230,
    2975, -5950),
    (-5950, -4250, 1105)), 4, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0323 : BasePool := (.node gPool3p12_pool12_part_0321
    gPool3p12_pool12_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0324 : BasePool := (.node gPool3p12_pool12_part_0320
    gPool3p12_pool12_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0325 : BasePool := (.leaf ⟨((-3915, 5220, -3480), (-348,
    3915, 6264), (6264, 3480, -1827)), 0, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0326 : BasePool := (.leaf ⟨((-3915, 3480, 5220), (-6264,
    -1827,
    -3480), (-348, -6264, 3915)), 0, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0327 : BasePool := (.node gPool3p12_pool12_part_0325
    gPool3p12_pool12_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0328 : BasePool := (.leaf ⟨((-6525, -2088, 2784), (3480,
    -3915, 5220), (0, 5916, 4437)), 0, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0329 : BasePool := (.leaf ⟨((-765, 2448, 6936), (4080,
    -5661,
    2448), (6120, 4080, -765)), 0, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0330 : BasePool := (.node gPool3p12_pool12_part_0328
    gPool3p12_pool12_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0331 : BasePool := (.node gPool3p12_pool12_part_0327
    gPool3p12_pool12_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0332 : BasePool := (.node gPool3p12_pool12_part_0324
    gPool3p12_pool12_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0333 : BasePool := (.leaf ⟨((-5355, 4080,
    3060), (0, -4437, 5916), (5100, 4284, 3213)), 0, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0334 : BasePool := (.leaf ⟨((-4437, 0, 5916), (4080,
    -5355, 3060), (4284, 5100, 3213)), 0, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0335 : BasePool := (.node gPool3p12_pool12_part_0333
    gPool3p12_pool12_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0336 : BasePool := (.leaf ⟨((3213, -5916, 3060), (4284,
    4437, 4080), (-5100, 0, 5355)), 0, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0337 : BasePool := (.leaf ⟨((5355, -3060, -4080), (1428,
    6579,
    -3060), (4896, 1428, 5355)), 0, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0338 : BasePool := (.node gPool3p12_pool12_part_0336
    gPool3p12_pool12_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0339 : BasePool := (.node gPool3p12_pool12_part_0335
    gPool3p12_pool12_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0340 : BasePool := (.leaf ⟨((7293, 0, 1224), (0, 7395,
    0), (-1224, 0, 7293)), 0, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0341 : BasePool := (.leaf ⟨((-6579, -3060, 1428), (-1428,
    5355, 4896),
    (-3060, 4080, -5355)), 0, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0342 : BasePool := (.node gPool3p12_pool12_part_0340
    gPool3p12_pool12_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0343 : BasePool := (.leaf ⟨((-5355, 3060, -4080), (-5100,
    -3213,
    4284), (0, 5916, 4437)), 0, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0344 : BasePool := (.leaf ⟨((2639, 290, -6902), (-1798,
    -7105, -986),
    (-6670, 2030, -2465)), 2, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0345 : BasePool := (.node gPool3p12_pool12_part_0343
    gPool3p12_pool12_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0346 : BasePool := (.node gPool3p12_pool12_part_0342
    gPool3p12_pool12_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0347 : BasePool := (.node gPool3p12_pool12_part_0339
    gPool3p12_pool12_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0348 : BasePool := (.node gPool3p12_pool12_part_0332
    gPool3p12_pool12_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0349 : BasePool := (.leaf ⟨((4495, -2030,
    5510), (-406, 6815, 2842), (-5858, -2030, 4031)), 2, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0350 : BasePool := (.leaf ⟨((-2465, 6670, 2030),
    (986, 2465, -6902), (-6902, -2030, -1711)), 2, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0351 : BasePool := (.node gPool3p12_pool12_part_0349
    gPool3p12_pool12_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0352 : BasePool := (.leaf ⟨((5887, 290, -4466),
    (-1450, 7105, -1450), (4234, 2030, 5713)), 3, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0353 : BasePool := (.leaf ⟨((4495, 4930, -3190), (3190,
    -5423, -3886), (-4930, 986, -5423)), 2, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0354 : BasePool := (.node gPool3p12_pool12_part_0352
    gPool3p12_pool12_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0355 : BasePool := (.node gPool3p12_pool12_part_0351
    gPool3p12_pool12_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0356 : BasePool := (.leaf ⟨((7105, 2030, -290),
    (1450, -5713, -4466), (-1450, 4234, -5887)), 3, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0357 : BasePool := (.leaf ⟨((-145, 6670, 3190), (7366,
    -145, 638), (638, 3190, -6641)), 4, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0358 : BasePool := (.node gPool3p12_pool12_part_0356
    gPool3p12_pool12_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0359 : BasePool := (.leaf ⟨((-5249, -3190, 4118), (1682,
    4495, 5626), (-4930, 4930, -2465)), 4, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0360 : BasePool := (.leaf ⟨((-5713, 4466, 1450), (4234,
    5887,
    -1450), (-2030, -290, -7105)), 2, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0361 : BasePool := (.node gPool3p12_pool12_part_0359
    gPool3p12_pool12_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0362 : BasePool := (.node gPool3p12_pool12_part_0358
    gPool3p12_pool12_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0363 : BasePool := (.node gPool3p12_pool12_part_0355
    gPool3p12_pool12_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0364 : BasePool := (.leaf ⟨((5887, -4234,
    1450), (-4466, -5713, 1450), (290, -2030, -7105)), 3, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0365 : BasePool := (.leaf ⟨((5887, 4466, -290),
    (-4234, 5713, 2030), (1450, -1450, 7105)), 3, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0366 : BasePool := (.node gPool3p12_pool12_part_0364
    gPool3p12_pool12_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0367 : BasePool := (.leaf ⟨((5355, -4896, 1428),
    (4080, 5355, 3060), (-3060, -1428, 6579)), 0, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0368 : BasePool := (.leaf ⟨((-2975, 3230, 5950), (6562,
    2975, 1666), (-1666, 5950, -4063)), 3, 2, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0369 : BasePool := (.node gPool3p12_pool12_part_0367
    gPool3p12_pool12_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0370 : BasePool := (.node gPool3p12_pool12_part_0366
    gPool3p12_pool12_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0371 : BasePool := (.leaf ⟨((1615, -1870,
    -6970), (782, -7055, 2074), (-7174, -1190, -1343)), 4, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0372 : BasePool := (.leaf ⟨((-4369, -2210,
    5542), (5950, -1105, 4250), (-442, 6970, 2431)), 4, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0373 : BasePool := (.node gPool3p12_pool12_part_0371
    gPool3p12_pool12_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0374 : BasePool := (.leaf ⟨((-4913, 5270,
    -1666), (5066, 5185, 1462), (2210, -170, -7055)), 4, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0375 : BasePool := (.leaf ⟨((-7055, -1870, 1190),
    (782, 1615, 7174), (-2074, 6970, -1343)), 4, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0376 : BasePool := (.node gPool3p12_pool12_part_0374
    gPool3p12_pool12_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0377 : BasePool := (.node gPool3p12_pool12_part_0373
    gPool3p12_pool12_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0378 : BasePool := (.node gPool3p12_pool12_part_0370
    gPool3p12_pool12_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0379 : BasePool := (.node gPool3p12_pool12_part_0363
    gPool3p12_pool12_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0380 : BasePool := (.node gPool3p12_pool12_part_0348
    gPool3p12_pool12_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0381 : BasePool := (.node gPool3p12_pool12_part_0317
    gPool3p12_pool12_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0382 : BasePool := (.leaf ⟨((1105, -6970, 2210), (4522,
    -1105, -5746), (5746, 2210, 4097)), 4, 3,
    0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0383 : BasePool := (.leaf ⟨((-6239, 2210, -3298), (1870,
    7055, 1190), (3502, 170, -6511)), 4, 3, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0384 : BasePool := (.node gPool3p12_pool12_part_0382
    gPool3p12_pool12_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0385 : BasePool := (.leaf ⟨((-2975, 6698, 986), (-5270,
    -1615, -4930), (-4250, -2686, 5423)), 4, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0386 : BasePool := (.leaf ⟨((7055, -1190, 1870), (-170,
    -6511, -3502), (2210, 3298, -6239)), 4, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0387 : BasePool := (.node gPool3p12_pool12_part_0385
    gPool3p12_pool12_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0388 : BasePool := (.node gPool3p12_pool12_part_0384
    gPool3p12_pool12_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0389 : BasePool := (.leaf ⟨((3247, -4454, -4930), (5270,
    -1615, 4930), (-4046, -5678, 2465)), 2, 1,
    0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0390 : BasePool := (.leaf ⟨((2737, -1190, -6766), (-3434,
    -6545, -238), (-5950, 3230, -2975)), 2, 3, 0,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0391 : BasePool := (.node gPool3p12_pool12_part_0389
    gPool3p12_pool12_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0392 : BasePool := (.leaf ⟨((2431, -5542, -4250), (-442,
    4369, -5950), (6970, 2210, 1105)), 3, 1, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0393 : BasePool := (.leaf ⟨((6915, 2520, 720), (-2520,
    5835,
    3780), (720, -3780, 6315)), 0, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0394 : BasePool := (.node gPool3p12_pool12_part_0392
    gPool3p12_pool12_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0395 : BasePool := (.node gPool3p12_pool12_part_0391
    gPool3p12_pool12_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0396 : BasePool := (.node gPool3p12_pool12_part_0388
    gPool3p12_pool12_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0397 : BasePool := (.leaf ⟨((-3285, 4080, 5220), (-6480,
    -765, -3480), (-1380, -6120,
    3915)), 0, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0398 : BasePool := (.leaf ⟨((4725, 5100, -2520), (-4500,
    5355, 2400), (3480, 0, 6525)), 0,
    0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0399 : BasePool := (.node gPool3p12_pool12_part_0397
    gPool3p12_pool12_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0400 : BasePool := (.leaf ⟨((-1035, 6120, 4020), (-7320,
    -765, -720), (-180, -4080, 6165)), 0,
    0, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0401 : BasePool := (.leaf ⟨((4725, -5100, -2520), (4500,
    5355, -2400), (3480, 0, 6525)), 0, 0, 3,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0402 : BasePool := (.node gPool3p12_pool12_part_0400
    gPool3p12_pool12_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0403 : BasePool := (.node gPool3p12_pool12_part_0399
    gPool3p12_pool12_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0404 : BasePool := (.leaf ⟨((-1485, 3780, 6180), (-4620,
    4365, -3780), (-5580, -4620,
    1485)), 0, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0405 : BasePool := (.leaf ⟨((2431, -4250, -5542), (6970,
    1105, 2210), (-442, -5950, 4369)),
    2, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0406 : BasePool := (.node gPool3p12_pool12_part_0404
    gPool3p12_pool12_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0407 : BasePool := (.leaf ⟨((6239, 1870, 3502), (-2210,
    7055, 170), (-3298, -1190, 6511)),
    4, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0408 : BasePool := (.leaf ⟨((-7155, -1860, -180), (180,
    -1395, 7260), (-1860, 7020, 1395)), 0, 0,
    7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0409 : BasePool := (.node gPool3p12_pool12_part_0407
    gPool3p12_pool12_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0410 : BasePool := (.node gPool3p12_pool12_part_0406
    gPool3p12_pool12_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0411 : BasePool := (.node gPool3p12_pool12_part_0403
    gPool3p12_pool12_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0412 : BasePool := (.node gPool3p12_pool12_part_0396
    gPool3p12_pool12_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0413 : BasePool := (.leaf ⟨((-2805, 6120, 3060), (6840,
    2595, 1080),
    (-180, 3240, -6645)), 0, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0414 : BasePool := (.leaf ⟨((-1245, 2520, 6840), (-6840,
    1995, -1980),
    (-2520, -6660, 1995)), 0, 0, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0415 : BasePool := (.node gPool3p12_pool12_part_0413
    gPool3p12_pool12_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0416 : BasePool := (.leaf ⟨((5355, -5100, 0), (4500,
    4725,
    3480),
    (-2400, -2520, 6525)), 0, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0417 : BasePool := (.leaf ⟨((1615, -5270, -4930), (6698,
    2975, -986), (2686,
    -4250, 5423)), 2, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0418 : BasePool := (.node gPool3p12_pool12_part_0416
    gPool3p12_pool12_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0419 : BasePool := (.node gPool3p12_pool12_part_0415
    gPool3p12_pool12_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0420 : BasePool := (.leaf ⟨((6511, -170, -3502), (-1190,
    -7055,
    -1870), (-3298, 2210, -6239)), 2, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0421 : BasePool := (.leaf ⟨((-7327, -170, -986), (-986,
    2465, 6902),
    (170, 6970, -2465)), 4, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0422 : BasePool := (.node gPool3p12_pool12_part_0420
    gPool3p12_pool12_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0423 : BasePool := (.leaf ⟨((-1035, 7320, -180), (6120,
    765,
    -4080),
    (-4020, -720, -6165)), 0, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0424 : BasePool := (.leaf ⟨((3915, -6180, -1080), (5220,
    3915, -3480),
    (3480, 1080, 6435)), 0, 0, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0425 : BasePool := (.node gPool3p12_pool12_part_0423
    gPool3p12_pool12_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0426 : BasePool := (.node gPool3p12_pool12_part_0422
    gPool3p12_pool12_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0427 : BasePool := (.node gPool3p12_pool12_part_0419
    gPool3p12_pool12_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0428 : BasePool := (.leaf ⟨((4275, -1980, -5700),
    (4020, -4275, 4500), (-4500, -5700, -1395)), 0, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0429 : BasePool := (.leaf ⟨((-5235, -5220, -180),
    (-180, 435, -7380), (5220, -5220, -435)), 0, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0430 : BasePool := (.node gPool3p12_pool12_part_0428
    gPool3p12_pool12_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0431 : BasePool := (.leaf ⟨((5355, 0, -5100),
    (2400, 6525, 2520), (4500, -3480, 4725)), 0, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0432 : BasePool := (.leaf ⟨((2805, -180, -6840), (-3060,
    -6645, -1080), (-6120, 3240, -2595)), 0, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0433 : BasePool := (.node gPool3p12_pool12_part_0431
    gPool3p12_pool12_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0434 : BasePool := (.node gPool3p12_pool12_part_0430
    gPool3p12_pool12_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0435 : BasePool := (.leaf ⟨((405, -6720,
    -3060), (5760, 2205, -4080), (4620, -2160, 5355)), 0, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0436 : BasePool := (.leaf ⟨((4725, 3480, -4500),
    (-2520, 6525, 2400), (5100, 0, 5355)), 0, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0437 : BasePool := (.node gPool3p12_pool12_part_0435
    gPool3p12_pool12_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0438 : BasePool := (.leaf ⟨((405, 240, 7380), (6480,
    -3555, -240), (3540, 6480, -405)), 0, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0439 : BasePool := (.leaf ⟨((-6435, 1080, 3480), (3480,
    3915,
    5220), (-1080, 6180, -3915)), 0, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0440 : BasePool := (.node gPool3p12_pool12_part_0438
    gPool3p12_pool12_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0441 : BasePool := (.node gPool3p12_pool12_part_0437
    gPool3p12_pool12_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0442 : BasePool := (.node gPool3p12_pool12_part_0434
    gPool3p12_pool12_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0443 : BasePool := (.node gPool3p12_pool12_part_0427
    gPool3p12_pool12_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0444 : BasePool := (.node gPool3p12_pool12_part_0412
    gPool3p12_pool12_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0445 : BasePool := (.leaf ⟨((5835, -2520, 3780), (2520,
    6915, 720), (-3780, 720, 6315)), 0, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0446 : BasePool := (.leaf ⟨((7155,
    1260, 1380), (-1380, 7245, 540), (-1260, -780, 7245)), 0, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0447 : BasePool := (.node gPool3p12_pool12_part_0445
    gPool3p12_pool12_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0448 : BasePool := (.leaf ⟨((-765,
    6480, 3480), (-4080, -3285, 5220), (6120, -1380, 3915)), 0, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0449 : BasePool := (.leaf ⟨((7125, -1980,
    0), (1980, 7125, 0), (0, 0, 7395)), 0, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0450 : BasePool := (.node gPool3p12_pool12_part_0448
    gPool3p12_pool12_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0451 : BasePool := (.node gPool3p12_pool12_part_0447
    gPool3p12_pool12_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0452 : BasePool := (.leaf ⟨((6315, -3780, -720),
    (3780, 5835, 2520), (-720, -2520, 6915)), 0, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0453 : BasePool := (.leaf ⟨((-5355, 2400, 4500), (0,
    -6525, 3480), (5100, 2520, 4725)), 0, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0454 : BasePool := (.node gPool3p12_pool12_part_0452
    gPool3p12_pool12_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0455 : BasePool := (.leaf ⟨((4275, -5700, 1980), (-4500,
    -1395, 5700), (-4020, -4500, -4275)), 0, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0456 : BasePool := (.leaf ⟨((3075, -6480, 1800), (-6480,
    -2325, 2700), (-1800, -2700, -6645)), 0, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0457 : BasePool := (.node gPool3p12_pool12_part_0455
    gPool3p12_pool12_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0458 : BasePool := (.node gPool3p12_pool12_part_0454
    gPool3p12_pool12_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0459 : BasePool := (.node gPool3p12_pool12_part_0451
    gPool3p12_pool12_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0460 : BasePool := (.leaf ⟨((5355,
    4620, -2160), (-3060, 405, -6720), (-4080, 5760, 2205)), 0, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0461 : BasePool := (.leaf ⟨((-5235, 180,
    -5220), (-5220, -435, 5220), (-180, 7380, 435)), 0, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0462 : BasePool := (.node gPool3p12_pool12_part_0460
    gPool3p12_pool12_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0463 : BasePool := (.leaf ⟨((5355, 2160,
    -4620), (-4080, -2205, -5760), (-3060, 6720, -405)), 0, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0464 : BasePool := (.leaf ⟨((-1395, -180,
    7260), (1860, -7155, 180), (7020, 1860, 1395)), 0, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0465 : BasePool := (.node gPool3p12_pool12_part_0463
    gPool3p12_pool12_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0466 : BasePool := (.node gPool3p12_pool12_part_0462
    gPool3p12_pool12_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0467 : BasePool := (.leaf ⟨((6915,
    -720, 2520), (-720, 6315, 3780), (-2520, -3780, 5835)), 0, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0468 : BasePool := (.leaf ⟨((-3295, 6530,
    1090), (3670, 2815, -5770), (-5510, -2030, -4495)), 2, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0469 : BasePool := (.node gPool3p12_pool12_part_0467
    gPool3p12_pool12_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0470 : BasePool := (.leaf ⟨((6385,
    -3470, 1370), (-3130, -3505, 5710), (-2030, -5510, -4495)), 2, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0471 : BasePool := (.leaf ⟨((-4625,
    5770, 50), (-2350, -1825, -6770), (-5270, -4250, 2975)), 2, 0, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0472 : BasePool := (.node gPool3p12_pool12_part_0470
    gPool3p12_pool12_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0473 : BasePool := (.node gPool3p12_pool12_part_0469
    gPool3p12_pool12_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0474 : BasePool := (.node gPool3p12_pool12_part_0466
    gPool3p12_pool12_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0475 : BasePool := (.node gPool3p12_pool12_part_0459
    gPool3p12_pool12_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0476 : BasePool := (.leaf ⟨((4495, -5510, 2030), (1090,
    3295, 6530), (-5770, -3670, 2815)), 2, 0,
    15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0477 : BasePool := (.leaf ⟨((-6895, -2330, 1310), (-1870,
    1615, -6970), (1910, -6830, -2095)), 3, 0, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0478 : BasePool := (.node gPool3p12_pool12_part_0476
    gPool3p12_pool12_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0479 : BasePool := (.leaf ⟨((-7105, -290, 2030), (-1190,
    6545, -3230), (-1670, -3430, -6335)), 3, 0,
    14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0480 : BasePool := (.leaf ⟨((5425, -4270, 2650), (-3850,
    -1025, 6230), (-3230, -5950, -2975)), 3, 0, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0481 : BasePool := (.node gPool3p12_pool12_part_0479
    gPool3p12_pool12_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0482 : BasePool := (.node gPool3p12_pool12_part_0478
    gPool3p12_pool12_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0483 : BasePool := (.leaf ⟨((6335, -1670, 3430), (-2030,
    -7105, 290), (3230, -1190, -6545)),
    4, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0484 : BasePool := (.leaf ⟨((-6895, -2330, -1310),
    (-1870,
    1615, 6970), (-1910, 6830, -2095)), 4,
    0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0485 : BasePool := (.node gPool3p12_pool12_part_0483
    gPool3p12_pool12_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0486 : BasePool := (.leaf ⟨((-4495, -1370, 5710), (-2030,
    -6385, -3130), (5510, -3470, 3505)),
    4, 0, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0487 : BasePool := (.leaf ⟨((6815, 70, -2870), (-2030,
    5345,
    -4690), (2030, 5110, 4945)), 4, 0,
    14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0488 : BasePool := (.node gPool3p12_pool12_part_0486
    gPool3p12_pool12_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0489 : BasePool := (.node gPool3p12_pool12_part_0485
    gPool3p12_pool12_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0490 : BasePool := (.node gPool3p12_pool12_part_0482
    gPool3p12_pool12_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0491 : BasePool := (.leaf ⟨((3075, 1800, -6480), (-1800,
    -6645, -2700), (-6480,
    2700, -2325)), 0, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0492 : BasePool := (.leaf ⟨((-6145, 2210, -3470), (3290,
    -1105, -6530), (-2470,
    -6970, -65)), 2, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0493 : BasePool := (.node gPool3p12_pool12_part_0491
    gPool3p12_pool12_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0494 : BasePool := (.leaf ⟨((5665, 1870, 4370), (-470,
    -6545, 3410), (4730,
    -2890, -4895)), 2, 0, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0495 : BasePool := (.leaf ⟨((2975, -5950, -3230), (-1270,
    2975, -6650), (6650,
    3230, 175)), 2, 0, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0496 : BasePool := (.node gPool3p12_pool12_part_0494
    gPool3p12_pool12_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0497 : BasePool := (.node gPool3p12_pool12_part_0493
    gPool3p12_pool12_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0498 : BasePool := (.leaf ⟨((-3695, 4090, -4930), (5410,
    -1055,
    -4930), (-3430, -6070, -2465)), 2, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0499 : BasePool := (.leaf ⟨((1105, -4250, -5950), (-3250,
    5105,
    -4250), (6550, 3250, -1105)), 2, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0500 : BasePool := (.node gPool3p12_pool12_part_0498
    gPool3p12_pool12_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0501 : BasePool := (.leaf ⟨((-5185, -4930, 1870), (-2630,
    145,
    -6910), (4570, -5510, -1855)), 2, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0502 : BasePool := (.leaf ⟨((-2575, 4550, 5230), (2270,
    5825, -3950),
    (-6550, 230, -3425)), 2, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0503 : BasePool := (.node gPool3p12_pool12_part_0501
    gPool3p12_pool12_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0504 : BasePool := (.node gPool3p12_pool12_part_0500
    gPool3p12_pool12_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0505 : BasePool := (.node gPool3p12_pool12_part_0497
    gPool3p12_pool12_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0506 : BasePool := (.node gPool3p12_pool12_part_0490
    gPool3p12_pool12_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0507 : BasePool := (.node gPool3p12_pool12_part_0475
    gPool3p12_pool12_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0508 : BasePool := (.node gPool3p12_pool12_part_0444
    gPool3p12_pool12_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0509 : BasePool := (.node gPool3p12_pool12_part_0381
    gPool3p12_pool12_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p12_pool12_part_0510 : BasePool := (.node gPool3p12_pool12_part_0254
    gPool3p12_pool12_part_0509)

/-- Generated certificate root. -/
noncomputable def pool12 : BasePool := gPool3p12_pool12_part_0510

theorem pool12_ok : poolValid 17 29 dirs17 dirs29 pool12 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
