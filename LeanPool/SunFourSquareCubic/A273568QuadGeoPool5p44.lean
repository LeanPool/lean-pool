/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p44 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool44` for the quad geo pool5p44 case. -/
noncomputable abbrev gPool5p44_pool44_part_0000 : BasePool := (.leaf ⟨((-1863, 6210, -966), (-2070,
    345, 6210), (5934, 2070, 1863)), 0, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0001 : BasePool := (.leaf ⟨((6365, -380, -1520), (-380,
    5795,
    -3040), (1520, 3040, 5605)), 4, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0002 : BasePool := (.node gPool5p44_pool44_part_0000
    gPool5p44_pool44_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0003 : BasePool := (.leaf ⟨((-5405, -3680, -460), (-1840,
    1955,
    5980), (-3220, 5060, -2645)), 2, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0004 : BasePool := (.leaf ⟨((-5175, -3450, 2070), (4002,
    -4761,
    2070), (414, 2898, 5865)), 0, 4, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0005 : BasePool := (.node gPool5p44_pool44_part_0003
    gPool5p44_pool44_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0006 : BasePool := (.node gPool5p44_pool44_part_0002
    gPool5p44_pool44_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0007 : BasePool := (.leaf ⟨((2645, -5980, -460), (-460,
    299, -6532), (5980, 2668, -299)), 1, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0008 : BasePool := (.leaf ⟨((4541, 4712, -380), (3800,
    -3325,
    4180), (2812, -3116, -5035)), 2, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0009 : BasePool := (.node gPool5p44_pool44_part_0007
    gPool5p44_pool44_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0010 : BasePool := (.leaf ⟨((4541, -380, 4712), (2812,
    -5035,
    -3116), (3800, 4180, -3325)), 3, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0011 : BasePool := (.leaf ⟨((3645, 3240, 4380), (-1080,
    5595, -3240),
    (-5340, 1080, 3645)), 0, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0012 : BasePool := (.node gPool5p44_pool44_part_0010
    gPool5p44_pool44_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0013 : BasePool := (.node gPool5p44_pool44_part_0009
    gPool5p44_pool44_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0014 : BasePool := (.node gPool5p44_pool44_part_0006
    gPool5p44_pool44_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0015 : BasePool := (.leaf ⟨((-931, 608, 6460),
    (-1520, -6365, 380), (6308, -1444, 1045)), 2, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0016 : BasePool := (.leaf ⟨((-2717, 4940, -3344), (4180,
    -1045, -4940), (-4256, -4180, -2717)), 3, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0017 : BasePool := (.node gPool5p44_pool44_part_0015
    gPool5p44_pool44_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0018 : BasePool := (.leaf ⟨((-323, 1064, 6460),
    (-6536, 323, -380), (-380, -6460, 1045)), 3, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0019 : BasePool := (.leaf ⟨((-1219, -4600, -4508),
    (-6440,
    805, 920), (-92, 4600, -4669)), 2, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0020 : BasePool := (.node gPool5p44_pool44_part_0018
    gPool5p44_pool44_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0021 : BasePool := (.node gPool5p44_pool44_part_0017
    gPool5p44_pool44_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0022 : BasePool := (.leaf ⟨((3645, -3240, -4380),
    (1080, 5595, -3240), (5340, 1080, 3645)), 0, 0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0023 : BasePool := (.leaf ⟨((1945, -5810, -2330),
    (-5210, -2855, 2770), (-3470, 1030, -5465)), 1, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0024 : BasePool := (.node gPool5p44_pool44_part_0022
    gPool5p44_pool44_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0025 : BasePool := (.leaf ⟨((-765, -2220,
    -6120), (-6420, -765, 1080), (-1080, 6120, -2085)), 0, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0026 : BasePool := (.leaf ⟨((-3865, 1930,
    -4930), (4270, 4745, -1490), (3130, -4090, -4055)), 3, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0027 : BasePool := (.node gPool5p44_pool44_part_0025
    gPool5p44_pool44_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0028 : BasePool := (.node gPool5p44_pool44_part_0024
    gPool5p44_pool44_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0029 : BasePool := (.node gPool5p44_pool44_part_0021
    gPool5p44_pool44_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0030 : BasePool := (.node gPool5p44_pool44_part_0014
    gPool5p44_pool44_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0031 : BasePool := (.leaf ⟨((-3045, 4176, -4032), (-5040,
    357, 4176), (2880, 5040, 3045)), 0, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0032 : BasePool := (.leaf ⟨((-805, -4600, -4600), (-6440,
    1219, -92), (920, 4508, -4669)), 1, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0033 : BasePool := (.node gPool5p44_pool44_part_0031
    gPool5p44_pool44_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0034 : BasePool := (.leaf ⟨((6265, -470, 1870), (1630,
    -2105, -5990), (1030, 6190, -1895)), 1, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0035 : BasePool := (.leaf ⟨((-5335, 3470, -1570), (-3130,
    -2455, 5210), (2170, 4990, 3655)), 1, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0036 : BasePool := (.node gPool5p44_pool44_part_0034
    gPool5p44_pool44_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0037 : BasePool := (.node gPool5p44_pool44_part_0033
    gPool5p44_pool44_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0038 : BasePool := (.leaf ⟨((-4745, 4090, -1930), (-1490,
    -4055, -4930), (-4270, -3130, 3865)), 2, 0, 1,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0039 : BasePool := (.leaf ⟨((-4105, -1190, -4970),
    (-4690,
    -1655, 4270), (-2030, 6230, 185)), 4, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0040 : BasePool := (.node gPool5p44_pool44_part_0038
    gPool5p44_pool44_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0041 : BasePool := (.leaf ⟨((-4105, -4970, -1190),
    (-2030,
    185, 6230), (-4690, 4270, -1655)), 4, 0, 19,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0042 : BasePool := (.leaf ⟨((-6435, -720, -1020), (1248,
    -3555, -5364), (36, -5460, 3627)), 0, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0043 : BasePool := (.node gPool5p44_pool44_part_0041
    gPool5p44_pool44_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0044 : BasePool := (.node gPool5p44_pool44_part_0040
    gPool5p44_pool44_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0045 : BasePool := (.node gPool5p44_pool44_part_0037
    gPool5p44_pool44_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0046 : BasePool := (.leaf ⟨((6435, 1020, 720), (-36,
    -3627,
    5460), (1248, -5364, -3555)), 0,
    4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0047 : BasePool := (.leaf ⟨((-747, -6204, -1980), (1980,
    -2115, 5880), (-6204, 72, 2115)), 0, 4, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0048 : BasePool := (.node gPool5p44_pool44_part_0046
    gPool5p44_pool44_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0049 : BasePool := (.leaf ⟨((765, -2988, -5784), (-2220,
    5355, -3060), (6120, 2316, -387)), 0, 5, 8,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0050 : BasePool := (.leaf ⟨((-195, 2340, 6120), (-6300,
    -1749, 468), (1800, -5868, 2301)), 0, 5, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0051 : BasePool := (.node gPool5p44_pool44_part_0049
    gPool5p44_pool44_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0052 : BasePool := (.node gPool5p44_pool44_part_0048
    gPool5p44_pool44_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0053 : BasePool := (.leaf ⟨((-2235, 4464, 4248), (-720,
    -4677, 4536), (6120, 1080, 2085)), 0, 6,
    18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0054 : BasePool := (.leaf ⟨((5575, -350, 3430), (-2338,
    4409, 4250), (-2534, -4838, 3625)), 1, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0055 : BasePool := (.node gPool5p44_pool44_part_0053
    gPool5p44_pool44_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0056 : BasePool := (.leaf ⟨((1289, 6398, -610), (-2030,
    -185, -6230), (-6098, 1414, 1945)), 1, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0057 : BasePool := (.leaf ⟨((-295, -4690, -4570), (-6530,
    553, -146), (490, 4546, -4697)), 1, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0058 : BasePool := (.node gPool5p44_pool44_part_0056
    gPool5p44_pool44_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0059 : BasePool := (.node gPool5p44_pool44_part_0055
    gPool5p44_pool44_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0060 : BasePool := (.node gPool5p44_pool44_part_0052
    gPool5p44_pool44_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0061 : BasePool := (.node gPool5p44_pool44_part_0045
    gPool5p44_pool44_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0062 : BasePool := (.node gPool5p44_pool44_part_0030
    gPool5p44_pool44_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0063 : BasePool := (.leaf ⟨((1945, -350, 6250), (610,
    -6503,
    -554), (6230,
    746, -1897)), 1, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0064 : BasePool := (.leaf ⟨((455, -658, 6506), (-6110,
    2281,
    658), (-2330, -6110,
    -455)), 1, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0065 : BasePool := (.node gPool5p44_pool44_part_0063
    gPool5p44_pool44_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0066 : BasePool := (.leaf ⟨((4825, 3694, 2458), (1570,
    1975,
    -6050), (-4150, 5042,
    569)), 1, 6, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0067 : BasePool := (.leaf ⟨((-455, -6506, 658), (-2330,
    -455, -6110), (6110, -658, -2281)),
    1, 6, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0068 : BasePool := (.node gPool5p44_pool44_part_0066
    gPool5p44_pool44_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0069 : BasePool := (.node gPool5p44_pool44_part_0065
    gPool5p44_pool44_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0070 : BasePool := (.leaf ⟨((3689, -5110, -1802), (5398,
    3655, 686), (470, -1870,
    6265)), 2, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0071 : BasePool := (.leaf ⟨((503, 5210, 3946), (-5350,
    -1945, 3250), (3754, -3470, 4103)),
    2, 3, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0072 : BasePool := (.node gPool5p44_pool44_part_0070
    gPool5p44_pool44_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0073 : BasePool := (.leaf ⟨((3143, 5426, -1910), (-5726,
    2743, -1630), (-550, 2450,
    6055)), 2, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0074 : BasePool := (.leaf ⟨((3481, 4642, 3050), (1790,
    -4345, 4570), (5258, -1594, -3575)),
    2, 4, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0075 : BasePool := (.node gPool5p44_pool44_part_0073
    gPool5p44_pool44_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0076 : BasePool := (.node gPool5p44_pool44_part_0072
    gPool5p44_pool44_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0077 : BasePool := (.node gPool5p44_pool44_part_0069
    gPool5p44_pool44_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0078 : BasePool := (.leaf ⟨((-2695, 2450, -5450), (5090,
    4073, -686),
    (3130, -4514, -3577)), 2, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0079 : BasePool := (.leaf ⟨((3065, 5546, 1678), (5770,
    -3095, -310), (530,
    1622, -6329)), 2, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0080 : BasePool := (.node gPool5p44_pool44_part_0078
    gPool5p44_pool44_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0081 : BasePool := (.leaf ⟨((3415, -926, -5518), (-5570,
    -1175, -3250),
    (-530, 6382, -1399)), 2, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0082 : BasePool := (.leaf ⟨((3143, -1910, 5426), (-550,
    6055, 2450), (-5726,
    -1630, 2743)), 3, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0083 : BasePool := (.node gPool5p44_pool44_part_0081
    gPool5p44_pool44_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0084 : BasePool := (.node gPool5p44_pool44_part_0080
    gPool5p44_pool44_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0085 : BasePool := (.leaf ⟨((-4937, -3250, -2834),
    (-4030,
    1945,
    4790), (-1534, 5350, -3463)), 3, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0086 : BasePool := (.leaf ⟨((3655, 5210, 1570), (1258,
    1031,
    -6350),
    (-5294, 3842, -425)), 3, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0087 : BasePool := (.node gPool5p44_pool44_part_0085
    gPool5p44_pool44_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0088 : BasePool := (.leaf ⟨((-2857, 3526, 4730), (-3526,
    3193,
    -4510), (-4730, -4510, 505)), 3, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0089 : BasePool := (.leaf ⟨((3065, 1678, 5546), (530,
    -6329,
    1622),
    (5770, -310, -3095)), 3, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0090 : BasePool := (.node gPool5p44_pool44_part_0088
    gPool5p44_pool44_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0091 : BasePool := (.node gPool5p44_pool44_part_0087
    gPool5p44_pool44_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0092 : BasePool := (.node gPool5p44_pool44_part_0084
    gPool5p44_pool44_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0093 : BasePool := (.node gPool5p44_pool44_part_0077
    gPool5p44_pool44_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0094 : BasePool := (.leaf ⟨((3415, -5518,
    -926), (-530, -1399, 6382), (-5570, -3250, -1175)), 3, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0095 : BasePool := (.leaf ⟨((6455, -1118, 226),
    (1010, 4999, -4118), (530, 4090, 5095)), 4, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0096 : BasePool := (.node gPool5p44_pool44_part_0094
    gPool5p44_pool44_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0097 : BasePool := (.leaf ⟨((4535, 3682, 2974),
    (-4670, 4151, 1982), (-770, -3490, 5495)), 4, 6, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0098 : BasePool := (.leaf ⟨((-5405, -1840, 3220),
    (3680, -1955, 5060), (-460, 5980, 2645)), 3, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0099 : BasePool := (.node gPool5p44_pool44_part_0097
    gPool5p44_pool44_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0100 : BasePool := (.node gPool5p44_pool44_part_0096
    gPool5p44_pool44_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0101 : BasePool := (.leaf ⟨((2205, -5760,
    -2220), (-2880, -3045, 5040), (-5460, -720, -3555)), 0, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0102 : BasePool := (.leaf ⟨((-4745, 1930,
    4090), (4270, 3865, 3130), (-1490, 4930, -4055)), 1, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0103 : BasePool := (.node gPool5p44_pool44_part_0101
    gPool5p44_pool44_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0104 : BasePool := (.leaf ⟨((2205, 5760,
    2220), (2880, -3045, 5040), (5460, -720, -3555)), 0, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0105 : BasePool := (.leaf ⟨((-2205, 5460,
    -2880), (2220, 3555, 5040), (5760, 720, -3045)), 0, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0106 : BasePool := (.node gPool5p44_pool44_part_0104
    gPool5p44_pool44_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0107 : BasePool := (.node gPool5p44_pool44_part_0103
    gPool5p44_pool44_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0108 : BasePool := (.node gPool5p44_pool44_part_0100
    gPool5p44_pool44_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0109 : BasePool := (.leaf ⟨((1155, 756, -6408), (5940,
    -2667, 756), (-2520, -5940, -1155)), 0, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0110 : BasePool := (.leaf ⟨((3095, 3710, 4430), (-2030,
    -4007, 4774), (5410, -3626, -743)), 1, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0111 : BasePool := (.node gPool5p44_pool44_part_0109
    gPool5p44_pool44_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0112 : BasePool := (.leaf ⟨((-3575, 1826, -5182), (4430,
    4615, -1430), (3250, -4282, -3751)), 4, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0113 : BasePool := (.leaf ⟨((-3095, -4870, 3110), (-310,
    -3383, -5606), (5770, -2794, 1367)), 4, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0114 : BasePool := (.node gPool5p44_pool44_part_0112
    gPool5p44_pool44_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0115 : BasePool := (.node gPool5p44_pool44_part_0111
    gPool5p44_pool44_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0116 : BasePool := (.leaf ⟨((-6555, 0, 0), (0, 3933,
    -5244),
    (0, -5244, -3933)), 0, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0117 : BasePool := (.leaf ⟨((2115, -6120, -1020), (4488,
    765, 4716), (-4284, -2220, 4437)), 0, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0118 : BasePool := (.node gPool5p44_pool44_part_0116
    gPool5p44_pool44_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0119 : BasePool := (.leaf ⟨((-195, -5220, 3960), (-3492,
    3435, 4356), (-5544, -1980, -2883)), 0, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0120 : BasePool := (.leaf ⟨((-5255, 1930, -3410), (3866,
    1625, -5038), (-638, -6050, -2441)), 1, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0121 : BasePool := (.node gPool5p44_pool44_part_0119
    gPool5p44_pool44_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0122 : BasePool := (.node gPool5p44_pool44_part_0118
    gPool5p44_pool44_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0123 : BasePool := (.node gPool5p44_pool44_part_0115
    gPool5p44_pool44_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0124 : BasePool := (.node gPool5p44_pool44_part_0108
    gPool5p44_pool44_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0125 : BasePool := (.node gPool5p44_pool44_part_0093
    gPool5p44_pool44_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0126 : BasePool := (.node gPool5p44_pool44_part_0062
    gPool5p44_pool44_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0127 : BasePool := (.leaf ⟨((-5255, -3410, 1930), (-638,
    -2441, -6050), (3866,
    -5038, 1625)), 1, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0128 : BasePool := (.leaf ⟨((-4541, -3800, -2812),
    (-4712,
    3325, 3116), (-380, 4180,
    -5035)), 2, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0129 : BasePool := (.node gPool5p44_pool44_part_0127
    gPool5p44_pool44_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0130 : BasePool := (.leaf ⟨((3645, -5340, 1080), (4380,
    3645, 3240), (-3240,
    -1080, 5595)), 0, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0131 : BasePool := (.leaf ⟨((-4105, 4690, 2030), (-1190,
    1655, -6230), (-4970,
    -4270, -185)), 3, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0132 : BasePool := (.node gPool5p44_pool44_part_0130
    gPool5p44_pool44_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0133 : BasePool := (.node gPool5p44_pool44_part_0129
    gPool5p44_pool44_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0134 : BasePool := (.leaf ⟨((5945, 250, -2750), (-2750,
    -55,
    -5950),
    (-250, 6550, 55)), 4, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0135 : BasePool := (.leaf ⟨((-195, -6552, 36), (-6120,
    195,
    2340), (-2340, 36,
    -6123)), 0, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0136 : BasePool := (.node gPool5p44_pool44_part_0134
    gPool5p44_pool44_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0137 : BasePool := (.leaf ⟨((4105, -2030, -4690), (4970,
    185, 4270), (-1190,
    -6230, 1655)), 2, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0138 : BasePool := (.leaf ⟨((-195, 36, -6552), (2340,
    6123,
    -36), (6120, -2340,
    -195)), 0, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0139 : BasePool := (.node gPool5p44_pool44_part_0137
    gPool5p44_pool44_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0140 : BasePool := (.node gPool5p44_pool44_part_0136
    gPool5p44_pool44_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0141 : BasePool := (.node gPool5p44_pool44_part_0133
    gPool5p44_pool44_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0142 : BasePool := (.leaf ⟨((5095, 3890, 1370), (-530,
    2777,
    -5914), (-4090, 4486, 2473)), 4, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0143 : BasePool := (.leaf ⟨((-5865, -2070, -2070), (2898,
    -4761,
    -3450), (-414, -4002, 5175)), 0, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0144 : BasePool := (.node gPool5p44_pool44_part_0142
    gPool5p44_pool44_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0145 : BasePool := (.leaf ⟨((-1863, 5934, -2070), (-966,
    1863, 6210), (6210, 2070, 345)), 0, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0146 : BasePool := (.leaf ⟨((-5529, 1710, 3078), (-1710,
    3705,
    -5130), (-3078, -5130, -2679)), 0, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0147 : BasePool := (.node gPool5p44_pool44_part_0145
    gPool5p44_pool44_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0148 : BasePool := (.node gPool5p44_pool44_part_0144
    gPool5p44_pool44_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0149 : BasePool := (.leaf ⟨((-5529, -1710, -3078),
    (1710, 3705, -5130), (3078, -5130, -2679)), 0, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0150 : BasePool := (.leaf ⟨((-4761, 3450, 2898), (-4002,
    -5175, -414), (2070, -2070, 5865)), 0, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0151 : BasePool := (.node gPool5p44_pool44_part_0149
    gPool5p44_pool44_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0152 : BasePool := (.leaf ⟨((4503, -4446, -1710), (1710,
    3705, -5130), (4446, 3078, 3705)), 0, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0153 : BasePool := (.leaf ⟨((3197, -5704, 460), (4600,
    2875,
    3680), (-3404, -1472, 5405)), 2, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0154 : BasePool := (.node gPool5p44_pool44_part_0152
    gPool5p44_pool44_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0155 : BasePool := (.node gPool5p44_pool44_part_0151
    gPool5p44_pool44_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0156 : BasePool := (.node gPool5p44_pool44_part_0148
    gPool5p44_pool44_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0157 : BasePool := (.node gPool5p44_pool44_part_0141
    gPool5p44_pool44_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0158 : BasePool := (.leaf ⟨((-2717,
    -4256, 4180), (-3344, -2717, -4940), (4940, -4180, -1045)), 1, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0159 : BasePool := (.leaf ⟨((4059,
    -5112, 600), (-4488, -3141, 3600), (-2520, -2640, -5445)), 0, 4, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0160 : BasePool := (.node gPool5p44_pool44_part_0158
    gPool5p44_pool44_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0161 : BasePool := (.leaf ⟨((3267, 1944, -5340), (4920,
    2115, 3780), (2844, -5892, -405)), 0, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0162 : BasePool := (.leaf ⟨((3305,
    5390, 1730), (3110, -55, -5770), (-4730, 3730, -2585)), 1, 0, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0163 : BasePool := (.node gPool5p44_pool44_part_0161
    gPool5p44_pool44_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0164 : BasePool := (.node gPool5p44_pool44_part_0160
    gPool5p44_pool44_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0165 : BasePool := (.leaf ⟨((-4055, 3130, -4090), (4930,
    3865, -1930), (1490, -4270, -4745)), 2, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0166 : BasePool := (.leaf ⟨((-1945, -5350, 3250), (-350,
    -3305, -5650), (6250, -1850, 695)), 2, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0167 : BasePool := (.node gPool5p44_pool44_part_0165
    gPool5p44_pool44_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0168 : BasePool := (.leaf ⟨((1989, 6120, -1248), (1560,
    -1755, -6120), (-6048, 1560, -1989)), 0, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0169 : BasePool := (.leaf ⟨((-2853, -5880, 504), (504,
    315,
    6528), (-5880, 2880, 315)), 0, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0170 : BasePool := (.node gPool5p44_pool44_part_0168
    gPool5p44_pool44_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0171 : BasePool := (.node gPool5p44_pool44_part_0167
    gPool5p44_pool44_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0172 : BasePool := (.node gPool5p44_pool44_part_0164
    gPool5p44_pool44_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0173 : BasePool := (.leaf ⟨((-3555, -5460, 720), (-2220,
    2205, 5760), (-5040, 2880, -3045)), 0, 0,
    3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0174 : BasePool := (.leaf ⟨((-3065, -1730, 5530), (1370,
    -6295, -1210), (5630, 590, 3305)), 1, 0, 11,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0175 : BasePool := (.node gPool5p44_pool44_part_0173
    gPool5p44_pool44_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0176 : BasePool := (.leaf ⟨((-5705, 3130, -790), (-3170,
    -5735, 170), (-610, 530, 6505)), 2, 0, 2,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0177 : BasePool := (.leaf ⟨((1895, 5570, 2890), (3670,
    1465,
    -5230), (-5090, 3130, -2695)), 2, 0, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0178 : BasePool := (.node gPool5p44_pool44_part_0176
    gPool5p44_pool44_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0179 : BasePool := (.node gPool5p44_pool44_part_0175
    gPool5p44_pool44_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0180 : BasePool := (.leaf ⟨((-5945, -1450, 2350), (-2050,
    6055, -1450), (-1850, -2050, -5945)), 3,
    0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0181 : BasePool := (.leaf ⟨((-5735, -3130, -530), (3170,
    -5705, -610), (-170, -790, 6505)), 3, 0, 18,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0182 : BasePool := (.node gPool5p44_pool44_part_0180
    gPool5p44_pool44_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0183 : BasePool := (.leaf ⟨((5379, -3528, -1260), (3528,
    4029, 3780), (-1260, -3780, 5205)), 0, 1,
    10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0184 : BasePool := (.leaf ⟨((-1899, -2868, -5580), (5868,
    1251, -2640), (2220, -5760, 2205)), 0, 4, 2,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0185 : BasePool := (.node gPool5p44_pool44_part_0183
    gPool5p44_pool44_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0186 : BasePool := (.node gPool5p44_pool44_part_0182
    gPool5p44_pool44_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0187 : BasePool := (.node gPool5p44_pool44_part_0179
    gPool5p44_pool44_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0188 : BasePool := (.node gPool5p44_pool44_part_0172
    gPool5p44_pool44_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0189 : BasePool := (.node gPool5p44_pool44_part_0157
    gPool5p44_pool44_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0190 : BasePool := (.leaf ⟨((3575, 3050, -4570), (-5258,
    3481,
    -1790), (1594, 4642, 4345)), 1, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0191 : BasePool := (.leaf ⟨((1129, 6022, -2330), (-6250,
    425, -1930),
    (-1622, 2554, 5815)), 1, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0192 : BasePool := (.node gPool5p44_pool44_part_0190
    gPool5p44_pool44_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0193 : BasePool := (.leaf ⟨((4121, -2722, 4310), (-5090,
    -1895,
    3670), (-278, -5654, -3305)), 1, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0194 : BasePool := (.leaf ⟨((-2473, -6070, 86), (5990,
    -2455,
    -1030), (986, -310, 6473)), 1, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0195 : BasePool := (.node gPool5p44_pool44_part_0193
    gPool5p44_pool44_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0196 : BasePool := (.node gPool5p44_pool44_part_0192
    gPool5p44_pool44_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0197 : BasePool := (.leaf ⟨((-4073, -2450, -4514),
    (5090, -2695, -3130), (-686, -5450, 3577)), 1, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0198 : BasePool := (.leaf ⟨((-3353, -2030, 5254),
    (2290, 5095, 3430), (-5146, 3590, -1897)), 1, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0199 : BasePool := (.node gPool5p44_pool44_part_0197
    gPool5p44_pool44_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0200 : BasePool := (.leaf ⟨((-3353, 5254,
    -2030), (-5146, -1897, 3590), (2290, 3430, 5095)), 1, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0201 : BasePool := (.leaf ⟨((-6025, -2050,
    -1570), (1342, 919, -6350), (2206, -6158, -425)), 1, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0202 : BasePool := (.node gPool5p44_pool44_part_0200
    gPool5p44_pool44_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0203 : BasePool := (.node gPool5p44_pool44_part_0199
    gPool5p44_pool44_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0204 : BasePool := (.node gPool5p44_pool44_part_0196
    gPool5p44_pool44_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0205 : BasePool := (.leaf ⟨((5335, 1570, -3470), (-1202,
    6361, 1030), (3614, -202, 5465)), 1, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0206 : BasePool := (.leaf ⟨((4871, -4222, -1190), (-4130,
    -3815, -3370), (1478, 3254, -5495)), 2, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0207 : BasePool := (.node gPool5p44_pool44_part_0205
    gPool5p44_pool44_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0208 : BasePool := (.leaf ⟨((3305, 590, -5630), (3698,
    -5161, 1630), (-4286, -3998, -2935)), 2, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0209 : BasePool := (.leaf ⟨((4583, -4306, -1850), (-3506,
    -1433, -5350), (3110, 4730, -3305)), 2, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0210 : BasePool := (.node gPool5p44_pool44_part_0208
    gPool5p44_pool44_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0211 : BasePool := (.node gPool5p44_pool44_part_0207
    gPool5p44_pool44_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0212 : BasePool := (.leaf ⟨((-5495, -3410, 1070), (-238,
    -1609, -6350), (3566, -5362, 1225)), 2, 1, 13,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0213 : BasePool := (.leaf ⟨((-2009, -4670, -4138), (3038,
    3065, -4934), (5450, -3430, 1225)), 2, 3, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0214 : BasePool := (.node gPool5p44_pool44_part_0212
    gPool5p44_pool44_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0215 : BasePool := (.leaf ⟨((4583, 3506, -3110), (-4306,
    1433, -4730), (-1850, 5350, 3305)), 2, 4,
    16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0216 : BasePool := (.leaf ⟨((3751, 4282, -3250), (-1430,
    4615, 4430), (5182, -1826, 3575)), 2, 4, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0217 : BasePool := (.node gPool5p44_pool44_part_0215
    gPool5p44_pool44_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0218 : BasePool := (.node gPool5p44_pool44_part_0214
    gPool5p44_pool44_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0219 : BasePool := (.node gPool5p44_pool44_part_0211
    gPool5p44_pool44_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0220 : BasePool := (.node gPool5p44_pool44_part_0204
    gPool5p44_pool44_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0221 : BasePool := (.leaf ⟨((4871, -1190, -4222), (-1478,
    5495, -3254),
    (4130, 3370, 3815)), 3, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0222 : BasePool := (.leaf ⟨((3305, -5630, 590), (4286,
    2935,
    3998), (-3698,
    -1630, 5161)), 3, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0223 : BasePool := (.node gPool5p44_pool44_part_0221
    gPool5p44_pool44_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0224 : BasePool := (.leaf ⟨((-4583, 1850, 4306), (-3110,
    3305, -4730),
    (-3506, -5350, -1433)), 3, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0225 : BasePool := (.leaf ⟨((4585, -4570, 1030), (2506,
    1175, -5942),
    (3958, 4550, 2569)), 3, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0226 : BasePool := (.node gPool5p44_pool44_part_0224
    gPool5p44_pool44_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0227 : BasePool := (.node gPool5p44_pool44_part_0223
    gPool5p44_pool44_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0228 : BasePool := (.leaf ⟨((-3751, 3250, -4282), (5182,
    3575, -1826), (1430, -4430, -4615)), 3, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0229 : BasePool := (.leaf ⟨((-4583, 3110, -3506), (-1850,
    3305, 5350), (4306, 4730, -1433)), 3, 3, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0230 : BasePool := (.node gPool5p44_pool44_part_0228
    gPool5p44_pool44_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0231 : BasePool := (.leaf ⟨((-2009, -4138, -4670),
    (-5450, -1225, 3430), (-3038, 4934, -3065)), 3, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0232 : BasePool := (.leaf ⟨((2441, 5038, -3410),
    (-6050, 1625, -1930), (-638, 3866, 5255)), 4, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0233 : BasePool := (.node gPool5p44_pool44_part_0231
    gPool5p44_pool44_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0234 : BasePool := (.node gPool5p44_pool44_part_0230
    gPool5p44_pool44_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0235 : BasePool := (.node gPool5p44_pool44_part_0227
    gPool5p44_pool44_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0236 : BasePool := (.leaf ⟨((-1703, -2854, -5650), (1654,
    5447, -3250), (6110, -2270, -695)), 4, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0237 : BasePool := (.leaf ⟨((-3065, -5770, 530), (58,
    569,
    6530), (-5794, 3058, -215)), 4, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0238 : BasePool := (.node gPool5p44_pool44_part_0236
    gPool5p44_pool44_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0239 : BasePool := (.leaf ⟨((-3415, -2570, -4970), (4138,
    2759, -4270), (3766, -5362, 185)), 4, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0240 : BasePool := (.leaf ⟨((-3305, -4690, 3170), (-5522,
    3479, -610), (-1246, -2978, -5705)), 4, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0241 : BasePool := (.node gPool5p44_pool44_part_0239
    gPool5p44_pool44_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0242 : BasePool := (.node gPool5p44_pool44_part_0238
    gPool5p44_pool44_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0243 : BasePool := (.leaf ⟨((-6455, 1010, 530), (1118,
    4999,
    4090), (226, 4118, -5095)), 4, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0244 : BasePool := (.leaf ⟨((-2951, -5530, -1918),
    (-2282,
    3065, -5326), (5390, -1730, -3305)), 4, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0245 : BasePool := (.node gPool5p44_pool44_part_0243
    gPool5p44_pool44_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0246 : BasePool := (.leaf ⟨((-3271, 4930, -2822), (-5678,
    -2935, 1454), (-170, 3170, 5735)), 4, 3, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0247 : BasePool := (.leaf ⟨((-4279, -2078, 4510), (-3730,
    -2585, -4730), (3278, -5654, 505)), 4, 4, 11,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0248 : BasePool := (.node gPool5p44_pool44_part_0246
    gPool5p44_pool44_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0249 : BasePool := (.node gPool5p44_pool44_part_0245
    gPool5p44_pool44_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0250 : BasePool := (.node gPool5p44_pool44_part_0242
    gPool5p44_pool44_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0251 : BasePool := (.node gPool5p44_pool44_part_0235
    gPool5p44_pool44_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0252 : BasePool := (.node gPool5p44_pool44_part_0220
    gPool5p44_pool44_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0253 : BasePool := (.node gPool5p44_pool44_part_0189
    gPool5p44_pool44_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0254 : BasePool := (.node gPool5p44_pool44_part_0126
    gPool5p44_pool44_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0255 : BasePool := (.leaf ⟨((3929, -1622, 4990),
    (-5210, -1945, 3470), (622, -6046, -2455)), 4, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0256 : BasePool := (.leaf ⟨((-1045, 6460, 380), (4940,
    1045, -4180), (-4180, -380, -5035)), 3, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0257 : BasePool := (.node gPool5p44_pool44_part_0255
    gPool5p44_pool44_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0258 : BasePool := (.leaf ⟨((-1557, 3276, 5460),
    (5460, -2205, 2880), (3276, 5232, -2205)), 0, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0259 : BasePool := (.leaf ⟨((-505, -4730, -4510), (-770,
    4535, -4670), (6490, 170, -905)), 3, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0260 : BasePool := (.node gPool5p44_pool44_part_0258
    gPool5p44_pool44_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0261 : BasePool := (.node gPool5p44_pool44_part_0257
    gPool5p44_pool44_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0262 : BasePool := (.leaf ⟨((1225, 6350, -1070),
    (6070, -775, 2350), (2150, -1430, -6025)), 3, 0, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0263 : BasePool := (.leaf ⟨((-4601, -3890, -2582),
    (-4418, 2455, 4174), (-1510, 4670, -4345)), 1, 3, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0264 : BasePool := (.node gPool5p44_pool44_part_0262
    gPool5p44_pool44_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0265 : BasePool := (.leaf ⟨((2855, 5810,
    -1030), (5342, -3031, -2290), (-2506, 158, -6055)), 1, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0266 : BasePool := (.leaf ⟨((-5431, 3050,
    -2042), (-58, 3575, 5494), (3670, 4570, -2935)), 2, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0267 : BasePool := (.node gPool5p44_pool44_part_0265
    gPool5p44_pool44_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0268 : BasePool := (.node gPool5p44_pool44_part_0264
    gPool5p44_pool44_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0269 : BasePool := (.node gPool5p44_pool44_part_0261
    gPool5p44_pool44_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0270 : BasePool := (.leaf ⟨((-5035, -380, -4180), (-4180,
    1045, 4940), (380, 6460, -1045)), 3, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0271 : BasePool := (.leaf ⟨((5595,
    3240, 1080), (-1080, 3645, -5340), (-3240, 4380, 3645)), 0, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0272 : BasePool := (.node gPool5p44_pool44_part_0270
    gPool5p44_pool44_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0273 : BasePool := (.leaf ⟨((-4745,
    -1930, -4090), (-4270, 3865, 3130), (1490, 4930, -4055)), 4, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0274 : BasePool := (.leaf ⟨((3305, -4690,
    -3170), (4310, -295, 4930), (-3670, -4570, 2935)), 2, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0275 : BasePool := (.node gPool5p44_pool44_part_0273
    gPool5p44_pool44_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0276 : BasePool := (.node gPool5p44_pool44_part_0272
    gPool5p44_pool44_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0277 : BasePool := (.leaf ⟨((-4535, 170, 4730), (4670,
    -905,
    4510), (770, 6490, 505)), 4, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0278 : BasePool := (.leaf ⟨((-5335,
    -3470, 1570), (3130, -2455, 5210), (-2170, 4990, 3655)), 4, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0279 : BasePool := (.node gPool5p44_pool44_part_0277
    gPool5p44_pool44_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0280 : BasePool := (.leaf ⟨((-2717, -4256, -4180),
    (-3344,
    -2717, 4940), (-4940, 4180, -1045)), 2, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0281 : BasePool := (.leaf ⟨((-6455, -1010, -530), (490,
    295,
    -6530), (1030, -6470, -215)), 1, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0282 : BasePool := (.node gPool5p44_pool44_part_0280
    gPool5p44_pool44_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0283 : BasePool := (.node gPool5p44_pool44_part_0279
    gPool5p44_pool44_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0284 : BasePool := (.node gPool5p44_pool44_part_0276
    gPool5p44_pool44_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0285 : BasePool := (.node gPool5p44_pool44_part_0269
    gPool5p44_pool44_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0286 : BasePool := (.leaf ⟨((3645, -5220, 1560), (-2532,
    -3285, -5076), (4824, 2220,
    -3843)), 0, 2, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0287 : BasePool := (.leaf ⟨((-5157, 3240, -2424), (-3624,
    -5445, 432), (-1800, 1680,
    6075)), 0, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0288 : BasePool := (.node gPool5p44_pool44_part_0286
    gPool5p44_pool44_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0289 : BasePool := (.leaf ⟨((-6165, -2220, -180), (972,
    -2205, -6096), (2004,
    -5760, 2403)), 0, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0290 : BasePool := (.leaf ⟨((-6525, -600, 180), (-504,
    6147,
    2220), (-372, 2196,
    -6165)), 0, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0291 : BasePool := (.node gPool5p44_pool44_part_0289
    gPool5p44_pool44_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0292 : BasePool := (.node gPool5p44_pool44_part_0288
    gPool5p44_pool44_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0293 : BasePool := (.leaf ⟨((5379, 3528, 1260), (-3528,
    4029, 3780), (1260,
    -3780, 5205)), 0, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0294 : BasePool := (.leaf ⟨((1177, -6314, -1310), (-2486,
    -1673, 5830), (-5950,
    -550, -2695)), 1, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0295 : BasePool := (.node gPool5p44_pool44_part_0293
    gPool5p44_pool44_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0296 : BasePool := (.leaf ⟨((3625, -4250, 3430), (-4838,
    -4409, -350),
    (2534, -2338, -5575)), 1, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0297 : BasePool := (.leaf ⟨((1177, -1310, -6314), (5950,
    2695, 550), (2486,
    -5830, 1673)), 1, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0298 : BasePool := (.node gPool5p44_pool44_part_0296
    gPool5p44_pool44_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0299 : BasePool := (.node gPool5p44_pool44_part_0295
    gPool5p44_pool44_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0300 : BasePool := (.node gPool5p44_pool44_part_0292
    gPool5p44_pool44_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0301 : BasePool := (.leaf ⟨((1799, -3718, -5090), (2170,
    5335, -3130), (5918, -826, 2695)), 2, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0302 : BasePool := (.leaf ⟨((-2665, 4430, 4030), (3842,
    -2119,
    4870), (4594, 4342, -1735)), 2, 1, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0303 : BasePool := (.node gPool5p44_pool44_part_0301
    gPool5p44_pool44_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0304 : BasePool := (.leaf ⟨((1799, -5090, -3718), (-5918,
    -2695, 826), (-2170, 3130, -5335)), 3, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0305 : BasePool := (.leaf ⟨((-5959, 610, -2662), (338,
    6505,
    734), (2710, 530, -5945)), 3, 2, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0306 : BasePool := (.node gPool5p44_pool44_part_0304
    gPool5p44_pool44_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0307 : BasePool := (.node gPool5p44_pool44_part_0303
    gPool5p44_pool44_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0308 : BasePool := (.leaf ⟨((2665, -4030, -4430),
    (4594, -1735, 4342), (-3842, -4870, 2119)), 3, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0309 : BasePool := (.leaf ⟨((1399, -5518, -3250),
    (-530, -3415, 5570), (-6382, -926, -1175)), 4, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0310 : BasePool := (.node gPool5p44_pool44_part_0308
    gPool5p44_pool44_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0311 : BasePool := (.leaf ⟨((-4121, 4622,
    2150), (4430, 4615, -1430), (-2522, 554, -6025)), 4, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0312 : BasePool := (.leaf ⟨((2857, -5074,
    -3010), (-5074, -407, -4130), (3010, 4130, -4105)), 4, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0313 : BasePool := (.node gPool5p44_pool44_part_0311
    gPool5p44_pool44_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0314 : BasePool := (.node gPool5p44_pool44_part_0310
    gPool5p44_pool44_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0315 : BasePool := (.node gPool5p44_pool44_part_0307
    gPool5p44_pool44_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0316 : BasePool := (.node gPool5p44_pool44_part_0300
    gPool5p44_pool44_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0317 : BasePool := (.node gPool5p44_pool44_part_0285
    gPool5p44_pool44_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0318 : BasePool := (.leaf ⟨((-4121, 2150, 4622), (-2522,
    -6025, 554), (4430, -1430, 4615)), 4, 2,
    19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0319 : BasePool := (.leaf ⟨((-3817, 4810, -2294), (-4810,
    -1895, 4030), (2294, 4030, 4633)), 4, 3, 19,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0320 : BasePool := (.node gPool5p44_pool44_part_0318
    gPool5p44_pool44_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0321 : BasePool := (.leaf ⟨((3817, 2294, -4810), (-2294,
    -4633, -4030), (-4810, 4030, -1895)), 4, 4,
    16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0322 : BasePool := (.leaf ⟨((2935, -1030, -5770), (-5482,
    1801, -3110), (2074, 6218, -55)), 4, 4, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0323 : BasePool := (.node gPool5p44_pool44_part_0321
    gPool5p44_pool44_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0324 : BasePool := (.node gPool5p44_pool44_part_0320
    gPool5p44_pool44_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0325 : BasePool := (.leaf ⟨((805, -6440, 920), (5704,
    253,
    -3220), (3128, 1196, 5635)), 2,
    4, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0326 : BasePool := (.leaf ⟨((-6455, 1010, 530), (-490,
    295,
    -6530), (-1030, -6470, -215)), 4, 0, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0327 : BasePool := (.node gPool5p44_pool44_part_0325
    gPool5p44_pool44_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0328 : BasePool := (.leaf ⟨((-3271, 170, 5678), (-2822,
    -5735, -1454), (4930, -3170, 2935)), 1, 3, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0329 : BasePool := (.leaf ⟨((-1015, -5530, 3370), (4474,
    -3065, -3682), (4682, 1730, 4249)), 2, 3, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0330 : BasePool := (.node gPool5p44_pool44_part_0328
    gPool5p44_pool44_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0331 : BasePool := (.node gPool5p44_pool44_part_0327
    gPool5p44_pool44_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0332 : BasePool := (.node gPool5p44_pool44_part_0324
    gPool5p44_pool44_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0333 : BasePool := (.leaf ⟨((4745, 1930, 4090), (-3754,
    -1625, 5122), (2522, -6050,
    -71)), 4, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0334 : BasePool := (.leaf ⟨((3271, -5678, -170), (-4930,
    -2935, 3170), (-2822, -1454,
    -5735)), 1, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0335 : BasePool := (.node gPool5p44_pool44_part_0333
    gPool5p44_pool44_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0336 : BasePool := (.leaf ⟨((-1015, 3370, -5530), (-4682,
    -4249, -1730), (-4474,
    3682, 3065)), 3, 4, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0337 : BasePool := (.leaf ⟨((4123, -1520, -4864), (1520,
    -5605, 3040), (-4864,
    -3040, -3173)), 2, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0338 : BasePool := (.node gPool5p44_pool44_part_0336
    gPool5p44_pool44_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0339 : BasePool := (.node gPool5p44_pool44_part_0335
    gPool5p44_pool44_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0340 : BasePool := (.leaf ⟨((-4693, 2660, 3724), (-2660,
    2755,
    -5320), (-3724, -5320, -893)), 2, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0341 : BasePool := (.leaf ⟨((3285, -5220, -2220), (5580,
    3435, 180),
    (1020, -1980, 6165)), 0, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0342 : BasePool := (.node gPool5p44_pool44_part_0340
    gPool5p44_pool44_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0343 : BasePool := (.leaf ⟨((6505, 530, -610), (170,
    -5735,
    -3170),
    (-790, 3130, -5705)), 4, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0344 : BasePool := (.leaf ⟨((4131, 2592, -4380), (-3408,
    -2781, -4860),
    (-3780, 5340, -405)), 0, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0345 : BasePool := (.node gPool5p44_pool44_part_0343
    gPool5p44_pool44_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0346 : BasePool := (.node gPool5p44_pool44_part_0342
    gPool5p44_pool44_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0347 : BasePool := (.node gPool5p44_pool44_part_0339
    gPool5p44_pool44_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0348 : BasePool := (.node gPool5p44_pool44_part_0332
    gPool5p44_pool44_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0349 : BasePool := (.leaf ⟨((3747, 3204,
    -4320), (5220, -3435, 1980), (-1296, -4572, -4515)), 0, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0350 : BasePool := (.leaf ⟨((775, -1430,
    -6350), (-3446, 5335, -1622), (5522, 3530, -121)), 1, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0351 : BasePool := (.node gPool5p44_pool44_part_0349
    gPool5p44_pool44_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0352 : BasePool := (.leaf ⟨((-3449,
    -1010, 5482), (5518, 295, 3526), (-790, 6470, 695)), 1, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0353 : BasePool := (.leaf ⟨((5305, 2350,
    -3050), (-2350, -2137, -5734), (-3050, 5734, -887)), 1, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0354 : BasePool := (.node gPool5p44_pool44_part_0352
    gPool5p44_pool44_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0355 : BasePool := (.node gPool5p44_pool44_part_0351
    gPool5p44_pool44_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0356 : BasePool := (.leaf ⟨((103, -4054, -5150), (6554,
    103,
    50), (50, -5150, 4055)), 3, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0357 : BasePool := (.leaf ⟨((905,
    -6410, 1030), (-170, -1063, -6466), (6490, 866, -313)), 4, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0358 : BasePool := (.node gPool5p44_pool44_part_0356
    gPool5p44_pool44_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0359 : BasePool := (.leaf ⟨((-4345,
    2434, -4262), (1070, 6025, 2350), (4790, 862, -4391)), 4, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0360 : BasePool := (.leaf ⟨((-4345, -4010,
    2830), (4570, -1927, 4286), (-1790, 4814, 4073)), 4, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0361 : BasePool := (.node gPool5p44_pool44_part_0359
    gPool5p44_pool44_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0362 : BasePool := (.node gPool5p44_pool44_part_0358
    gPool5p44_pool44_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0363 : BasePool := (.node gPool5p44_pool44_part_0355
    gPool5p44_pool44_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0364 : BasePool := (.leaf ⟨((5735, 2434, 2038), (-530,
    -3415, 5570), (3130, -5038, -2791)), 4, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0365 : BasePool := (.leaf ⟨((345,
    -5382, 3726), (6210, 1449, 1518), (-2070, 3450, 5175)), 0, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0366 : BasePool := (.node gPool5p44_pool44_part_0364
    gPool5p44_pool44_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0367 : BasePool := (.leaf ⟨((679,
    6430, 1078), (622, 1015, -6446), (-6490, 770, -505)), 1, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0368 : BasePool := (.leaf ⟨((-887, 6190,
    1966), (5090, 1895, -3670), (-4034, 1030, -5063)), 1, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0369 : BasePool := (.node gPool5p44_pool44_part_0367
    gPool5p44_pool44_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0370 : BasePool := (.node gPool5p44_pool44_part_0366
    gPool5p44_pool44_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0371 : BasePool := (.leaf ⟨((1735, -5626, -2882), (4870,
    3095, -3110), (4030, -1318, 4999)), 3, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0372 : BasePool := (.leaf ⟨((3261, 4860, 2952), (-3780,
    4395, -3060), (-4248, -180, 4989)), 0, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0373 : BasePool := (.node gPool5p44_pool44_part_0371
    gPool5p44_pool44_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0374 : BasePool := (.leaf ⟨((3325, 5396, 1672), (4180,
    -1045, -4940), (-3800, 3572, -3971)), 3, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0375 : BasePool := (.leaf ⟨((-3555, 5460, -720), (2220,
    2205, 5760), (5040, 2880, -3045)), 0, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0376 : BasePool := (.node gPool5p44_pool44_part_0374
    gPool5p44_pool44_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0377 : BasePool := (.node gPool5p44_pool44_part_0373
    gPool5p44_pool44_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0378 : BasePool := (.node gPool5p44_pool44_part_0370
    gPool5p44_pool44_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0379 : BasePool := (.node gPool5p44_pool44_part_0363
    gPool5p44_pool44_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0380 : BasePool := (.node gPool5p44_pool44_part_0348
    gPool5p44_pool44_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0381 : BasePool := (.node gPool5p44_pool44_part_0317
    gPool5p44_pool44_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0382 : BasePool := (.leaf ⟨((3305, -3670, 4310), (-3170,
    2935, 4930), (-4690,
    -4570, -295)), 1, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0383 : BasePool := (.leaf ⟨((-4345, -2018, 4474), (-610,
    6151, 2182), (-4870, 1030,
    -4265)), 4, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0384 : BasePool := (.node gPool5p44_pool44_part_0382
    gPool5p44_pool44_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0385 : BasePool := (.leaf ⟨((4123, -4864, -1520), (4864,
    3173, 3040), (-1520,
    -3040, 5605)), 3, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0386 : BasePool := (.leaf ⟨((6505, -610, 530), (-790,
    -5705,
    3130), (170, -3170,
    -5735)), 4, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0387 : BasePool := (.node gPool5p44_pool44_part_0385
    gPool5p44_pool44_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0388 : BasePool := (.node gPool5p44_pool44_part_0384
    gPool5p44_pool44_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0389 : BasePool := (.leaf ⟨((-2455, -1910, 5770), (-2290,
    6055, 1030),
    (-5630, -1630, -2935)), 4, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0390 : BasePool := (.leaf ⟨((-4055, -3050, -4150), (-50,
    5305, -3850),
    (5150, -2350, -3305)), 2, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0391 : BasePool := (.node gPool5p44_pool44_part_0389
    gPool5p44_pool44_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0392 : BasePool := (.leaf ⟨((2855, -1030, -5810), (-2770,
    5465,
    -2330), (5210, 3470, 1945)), 2, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0393 : BasePool := (.leaf ⟨((3843, -4824, 2220), (-1560,
    -3645,
    -5220), (5076, 2532, -3285)), 0, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0394 : BasePool := (.node gPool5p44_pool44_part_0392
    gPool5p44_pool44_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0395 : BasePool := (.node gPool5p44_pool44_part_0391
    gPool5p44_pool44_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0396 : BasePool := (.node gPool5p44_pool44_part_0388
    gPool5p44_pool44_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0397 : BasePool := (.leaf ⟨((315, -6528,
    -504), (2880, -315, 5880), (-5880, -504, 2853)), 0, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0398 : BasePool := (.leaf ⟨((775, -6350, -1430),
    (5522, -121, 3530), (-3446, -1622, 5335)), 1, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0399 : BasePool := (.node gPool5p44_pool44_part_0397
    gPool5p44_pool44_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0400 : BasePool := (.leaf ⟨((-3449, 5482, -1010),
    (-790, 695, 6470), (5518, 3526, 295)), 1, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0401 : BasePool := (.leaf ⟨((-2681, -5090, -3142),
    (-4942,
    -55, 4306), (-3370, 4130, -3815)), 2, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0402 : BasePool := (.node gPool5p44_pool44_part_0400
    gPool5p44_pool44_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0403 : BasePool := (.node gPool5p44_pool44_part_0399
    gPool5p44_pool44_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0404 : BasePool := (.leaf ⟨((-103, 5150, 4054),
    (50, 4055, -5150), (-6554, -50, -103)), 2, 3, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0405 : BasePool := (.leaf ⟨((5735, 1766, 2638), (-3130,
    4055, 4090), (-530, -4838, 4391)), 2, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0406 : BasePool := (.node gPool5p44_pool44_part_0404
    gPool5p44_pool44_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0407 : BasePool := (.leaf ⟨((215, 4706, 4558), (6530,
    215, -530), (-530, 4558, -4681)), 2, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0408 : BasePool := (.leaf ⟨((905, 1030, -6410), (6490,
    -313,
    866), (-170, -6466, -1063)), 4, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0409 : BasePool := (.node gPool5p44_pool44_part_0407
    gPool5p44_pool44_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0410 : BasePool := (.node gPool5p44_pool44_part_0406
    gPool5p44_pool44_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0411 : BasePool := (.node gPool5p44_pool44_part_0403
    gPool5p44_pool44_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0412 : BasePool := (.node gPool5p44_pool44_part_0396
    gPool5p44_pool44_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0413 : BasePool := (.leaf ⟨((4345,
    4262, -2434), (-4790, 4391, -862), (1070, 2350, 6025)), 4, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0414 : BasePool := (.leaf ⟨((2935, -3526,
    4682), (1030, 5465, 3470), (-5770, -818, 3001)), 4, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0415 : BasePool := (.node gPool5p44_pool44_part_0413
    gPool5p44_pool44_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0416 : BasePool := (.leaf ⟨((5735, 2038,
    2434), (3130, -2791, -5038), (-530, 5570, -3415)), 4, 5, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0417 : BasePool := (.leaf ⟨((5405, 3404, 1472),
    (460, -3197, 5704), (3680, -4600, -2875)), 1, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0418 : BasePool := (.node gPool5p44_pool44_part_0416
    gPool5p44_pool44_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0419 : BasePool := (.node gPool5p44_pool44_part_0415
    gPool5p44_pool44_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0420 : BasePool := (.leaf ⟨((-215, -6530,
    -530), (6470, -295, 1010), (-1030, -490, 6455)), 1, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0421 : BasePool := (.leaf ⟨((315, -4320, -4920),
    (2976, -4293, 3960), (-5832, -2424, 1755)), 0, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0422 : BasePool := (.node gPool5p44_pool44_part_0420
    gPool5p44_pool44_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0423 : BasePool := (.leaf ⟨((-4677, 4536,
    720), (1080, 2085, -6120), (-4464, -4248, -2235)), 0, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0424 : BasePool := (.leaf ⟨((2679, 3078, 5130),
    (-3078, 5529, -1710), (-5130, -1710, 3705)), 0, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0425 : BasePool := (.node gPool5p44_pool44_part_0423
    gPool5p44_pool44_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0426 : BasePool := (.node gPool5p44_pool44_part_0422
    gPool5p44_pool44_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0427 : BasePool := (.node gPool5p44_pool44_part_0419
    gPool5p44_pool44_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0428 : BasePool := (.leaf ⟨((-6365, -1444, 608), (380,
    1045,
    6460), (-1520, 6308, -931)), 4, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0429 : BasePool := (.leaf ⟨((3197,
    3404, -4600), (-460, 5405, 3680), (5704, -1472, 2875)), 1, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0430 : BasePool := (.node gPool5p44_pool44_part_0428
    gPool5p44_pool44_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0431 : BasePool := (.leaf ⟨((-4693,
    3724, -2660), (3724, 893, -5320), (-2660, -5320, -2755)), 4, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0432 : BasePool := (.leaf ⟨((-4345, 4474,
    -2018), (-4870, -4265, 1030), (-610, 2182, 6151)), 4, 5, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0433 : BasePool := (.node gPool5p44_pool44_part_0431
    gPool5p44_pool44_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0434 : BasePool := (.node gPool5p44_pool44_part_0430
    gPool5p44_pool44_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0435 : BasePool := (.leaf ⟨((3045, -5760, -720), (2880,
    2205, -5460), (5040, 2220, 3555)), 0, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0436 : BasePool := (.leaf ⟨((-6187, -460, -2116), (-2116,
    2645, 5612), (460, 5980, -2645)), 1, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0437 : BasePool := (.node gPool5p44_pool44_part_0435
    gPool5p44_pool44_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0438 : BasePool := (.leaf ⟨((805, -920, -6440), (-4600,
    -4669, 92), (-4600, 4508, -1219)), 1, 6, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0439 : BasePool := (.leaf ⟨((-2875, 3680, 4600), (1472,
    5405, -3404), (-5704, -460, -3197)), 2, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0440 : BasePool := (.node gPool5p44_pool44_part_0438
    gPool5p44_pool44_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0441 : BasePool := (.node gPool5p44_pool44_part_0437
    gPool5p44_pool44_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0442 : BasePool := (.node gPool5p44_pool44_part_0434
    gPool5p44_pool44_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0443 : BasePool := (.node gPool5p44_pool44_part_0427
    gPool5p44_pool44_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0444 : BasePool := (.node gPool5p44_pool44_part_0412
    gPool5p44_pool44_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0445 : BasePool := (.leaf ⟨((1219, 92, -6440), (4508,
    4669,
    920), (4600, -4600,
    805)), 3, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0446 : BasePool := (.leaf ⟨((-1771, 3220, 5428), (5060,
    -2645, 3220), (3772, 5060, -1771)),
    4, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0447 : BasePool := (.node gPool5p44_pool44_part_0445
    gPool5p44_pool44_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0448 : BasePool := (.leaf ⟨((5445, -1680, 3240), (-2640,
    2205, 5580), (-2520, -5940,
    1155)), 0, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0449 : BasePool := (.leaf ⟨((-3325, 532, 5624), (-1900,
    -6251, -532), (5320, -1900, 3325)),
    3, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0450 : BasePool := (.node gPool5p44_pool44_part_0448
    gPool5p44_pool44_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0451 : BasePool := (.node gPool5p44_pool44_part_0447
    gPool5p44_pool44_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0452 : BasePool := (.leaf ⟨((5795, 3040, 380), (1520,
    -2147,
    -6004), (-2660, 5396,
    -2603)), 3, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0453 : BasePool := (.leaf ⟨((-475, -5320, -3800), (6536,
    -475, -152), (-152, -3800,
    5339)), 2, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0454 : BasePool := (.node gPool5p44_pool44_part_0452
    gPool5p44_pool44_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0455 : BasePool := (.leaf ⟨((-5909, 2660, -988), (2812,
    5795, -1216), (380, -1520,
    -6365)), 4, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0456 : BasePool := (.leaf ⟨((3971, -3572, -3800), (-4940,
    -1045, -4180), (1672, 5396,
    -3325)), 4, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0457 : BasePool := (.node gPool5p44_pool44_part_0455
    gPool5p44_pool44_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0458 : BasePool := (.node gPool5p44_pool44_part_0454
    gPool5p44_pool44_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0459 : BasePool := (.node gPool5p44_pool44_part_0451
    gPool5p44_pool44_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0460 : BasePool := (.leaf ⟨((-3325, 4180, 3800), (-5396,
    -1045,
    -3572), (-1672, -4940, 3971)), 3, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0461 : BasePool := (.leaf ⟨((-2717, 4940, 3344), (4180,
    -1045,
    4940), (4256, 4180, -2717)), 4, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0462 : BasePool := (.node gPool5p44_pool44_part_0460
    gPool5p44_pool44_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0463 : BasePool := (.leaf ⟨((-3305, 5350, -1850), (-350,
    1945,
    6250), (5650, 3250, -695)), 1, 0, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0464 : BasePool := (.leaf ⟨((2855, 1030, -5810), (2770,
    5465, 2330),
    (5210, -3470, 1945)), 4, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0465 : BasePool := (.node gPool5p44_pool44_part_0463
    gPool5p44_pool44_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0466 : BasePool := (.node gPool5p44_pool44_part_0462
    gPool5p44_pool44_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0467 : BasePool := (.leaf ⟨((-2695, 2450, 5450), (-550,
    -6055, 2450), (5950, 550, 2695)), 1, 0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0468 : BasePool := (.leaf ⟨((-1655, 4270, 4690), (6230,
    185,
    2030), (1190, 4970, -4105)), 1, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0469 : BasePool := (.node gPool5p44_pool44_part_0467
    gPool5p44_pool44_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0470 : BasePool := (.leaf ⟨((-1655, 4690, 4270), (1190,
    -4105, 4970), (6230, 2030, 185)), 1, 0, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0471 : BasePool := (.leaf ⟨((6055, -770, 2390), (-70,
    6185,
    2170), (-2510, -2030, 5705)), 2, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0472 : BasePool := (.node gPool5p44_pool44_part_0470
    gPool5p44_pool44_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0473 : BasePool := (.node gPool5p44_pool44_part_0469
    gPool5p44_pool44_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0474 : BasePool := (.node gPool5p44_pool44_part_0466
    gPool5p44_pool44_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0475 : BasePool := (.node gPool5p44_pool44_part_0459
    gPool5p44_pool44_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0476 : BasePool := (.leaf ⟨((6055,
    2390, -770), (-2510, 5705, -2030), (-70, 2170, 6185)), 3, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0477 : BasePool := (.leaf ⟨((4345, 3530,
    -3410), (-3730, 5335, 770), (3190, 1430, 5545)), 3, 0, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0478 : BasePool := (.node gPool5p44_pool44_part_0476
    gPool5p44_pool44_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0479 : BasePool := (.leaf ⟨((1625, -6350,
    70), (-1930, -425, 6250), (-6050, -1570, -1975)), 4, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0480 : BasePool := (.leaf ⟨((-6055, -1910, 1630),
    (-2290, 2455, -5630), (1030, -5770, -2935)), 4, 0, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0481 : BasePool := (.node gPool5p44_pool44_part_0479
    gPool5p44_pool44_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0482 : BasePool := (.node gPool5p44_pool44_part_0478
    gPool5p44_pool44_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0483 : BasePool := (.leaf ⟨((6055,
    1450, 2050), (2050, -5945, -1850), (1450, 2350, -5945)), 1, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0484 : BasePool := (.leaf ⟨((6505, -530,
    610), (-170, -5735, -3170), (790, 3130, -5705)), 1, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0485 : BasePool := (.node gPool5p44_pool44_part_0483
    gPool5p44_pool44_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0486 : BasePool := (.leaf ⟨((6505, 610,
    -530), (790, -5705, 3130), (-170, -3170, -5735)), 1, 0, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0487 : BasePool := (.leaf ⟨((-6055, 2450, -550),
    (550, 2695, 5950), (2450, 5450, -2695)), 1, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0488 : BasePool := (.node gPool5p44_pool44_part_0486
    gPool5p44_pool44_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0489 : BasePool := (.node gPool5p44_pool44_part_0485
    gPool5p44_pool44_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0490 : BasePool := (.node gPool5p44_pool44_part_0482
    gPool5p44_pool44_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0491 : BasePool := (.leaf ⟨((-5095, 530, -4090), (3430,
    -3065, -4670), (-2290, -5770, 2105)), 1, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0492 : BasePool := (.leaf ⟨((-4345, -4570, 1790), (4670,
    -4585, -370), (1510, 1030, 6295)), 1, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0493 : BasePool := (.node gPool5p44_pool44_part_0491
    gPool5p44_pool44_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0494 : BasePool := (.leaf ⟨((-2455, 5210, 3130), (-4990,
    -3655, 2170), (3470, -1570, 5335)), 2, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0495 : BasePool := (.leaf ⟨((-3305, 5350, 1850), (-350,
    1945, -6250), (-5650, -3250, -695)), 2, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0496 : BasePool := (.node gPool5p44_pool44_part_0494
    gPool5p44_pool44_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0497 : BasePool := (.node gPool5p44_pool44_part_0493
    gPool5p44_pool44_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0498 : BasePool := (.leaf ⟨((-6055, -2510, -70), (-2390,
    5705, 2170), (-770, 2030, -6185)), 3, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0499 : BasePool := (.leaf ⟨((-5095, 2290, -3430), (4090,
    2105, -4670), (-530, -5770, -3065)), 3, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0500 : BasePool := (.node gPool5p44_pool44_part_0498
    gPool5p44_pool44_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0501 : BasePool := (.leaf ⟨((2883, -4356, -3960), (1980,
    -3435, 5220), (-5544, -3492, -195)), 0, 1, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0502 : BasePool := (.leaf ⟨((3645, -5340, -1080), (36,
    1323,
    -6420), (5448, 3564, 765)), 0, 1, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0503 : BasePool := (.node gPool5p44_pool44_part_0501
    gPool5p44_pool44_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0504 : BasePool := (.node gPool5p44_pool44_part_0500
    gPool5p44_pool44_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0505 : BasePool := (.node gPool5p44_pool44_part_0497
    gPool5p44_pool44_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0506 : BasePool := (.node gPool5p44_pool44_part_0490
    gPool5p44_pool44_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0507 : BasePool := (.node gPool5p44_pool44_part_0475
    gPool5p44_pool44_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0508 : BasePool := (.node gPool5p44_pool44_part_0444
    gPool5p44_pool44_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0509 : BasePool := (.node gPool5p44_pool44_part_0381
    gPool5p44_pool44_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p44_pool44_part_0510 : BasePool := (.node gPool5p44_pool44_part_0254
    gPool5p44_pool44_part_0509)

/-- Generated certificate root. -/
noncomputable def pool44 : BasePool := gPool5p44_pool44_part_0510

theorem pool44_ok : poolValid 19 23 dirs19 dirs23 pool44 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
