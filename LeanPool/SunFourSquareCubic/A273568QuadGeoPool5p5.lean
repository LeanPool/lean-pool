/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p5 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool5` for the quad geo pool5p5 case. -/
noncomputable abbrev gPool5p5_pool5Part0000 : BasePool := (.leaf ⟨((6055, -2050, 1450), (-1450,
    -5945, -2350), (2050, 1850, -5945)), 3, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0001 : BasePool := (.leaf ⟨((-5335, 1570, 3470), (-2170,
    3655,
    -4990), (-3130, -5210, -2455)), 3, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0002 : BasePool := (.node gPool5p5_pool5Part0000
    gPool5p5_pool5Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0003 : BasePool := (.leaf ⟨((985, 2270, 6070), (6470, -695,
    -790), (370, 6110, -2345)), 3, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0004 : BasePool := (.leaf ⟨((1015, -5530, 3370), (-6430,
    -455,
    1190),
    (-770, -3490, -5495)), 3, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0005 : BasePool := (.node gPool5p5_pool5Part0003
    gPool5p5_pool5Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0006 : BasePool := (.node gPool5p5_pool5Part0002
    gPool5p5_pool5Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0007 : BasePool := (.leaf ⟨((-6215, 470, -2030), (-1570,
    -5255, 3590), (-1370, 3890, 5095)), 3, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0008 : BasePool := (.leaf ⟨((-425, -1930, 6250), (-6350,
    1625,
    70), (-1570, -6050, -1975)), 3, 0, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0009 : BasePool := (.node gPool5p5_pool5Part0007
    gPool5p5_pool5Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0010 : BasePool := (.leaf ⟨((2345, 6070, 790), (370, -985,
    6470), (6110, -2270, -695)), 4, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0011 : BasePool := (.leaf ⟨((-6185, 770, 2030), (70, -6055,
    2510),
    (2170, 2390, 5705)), 4, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0012 : BasePool := (.node gPool5p5_pool5Part0010
    gPool5p5_pool5Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0013 : BasePool := (.node gPool5p5_pool5Part0009
    gPool5p5_pool5Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0014 : BasePool := (.node gPool5p5_pool5Part0006
    gPool5p5_pool5Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0015 : BasePool := (.leaf ⟨((3815, 3370, -4130),
    (-5330, 2345, -3010), (-70, 5110, 4105)), 4, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0016 : BasePool := (.leaf ⟨((-5495, 770, -3490), (-3370,
    1015, 5530), (1190, 6430, -455)), 4, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0017 : BasePool := (.node gPool5p5_pool5Part0015
    gPool5p5_pool5Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0018 : BasePool := (.leaf ⟨((-2935, 1630, -5630), (-1030,
    6055, 2290), (5770, 1910, -2455)), 4, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0019 : BasePool := (.leaf ⟨((-5255, -2830, -2710), (1930,
    -5815, 2330), (-3410, 1070, 5495)), 4, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0020 : BasePool := (.node gPool5p5_pool5Part0018
    gPool5p5_pool5Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0021 : BasePool := (.node gPool5p5_pool5Part0017
    gPool5p5_pool5Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0022 : BasePool := (.leaf ⟨((-99, -432,
    -6540), (6432, 1251, -180), (1260, -6420, 405)), 0, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0023 : BasePool := (.leaf ⟨((3435, -5220, -1980),
    (-3204, -3747, 4320), (-4572, -1296, -4515)), 0, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0024 : BasePool := (.node gPool5p5_pool5Part0022
    gPool5p5_pool5Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0025 : BasePool := (.leaf ⟨((3843, 4824,
    2220), (1560, -3645, 5220), (5076, -2532, -3285)), 0, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0026 : BasePool := (.leaf ⟨((-1707, 3780,
    5076), (5724, 3165, -432), (-2700, 4320, -4125)), 0, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0027 : BasePool := (.node gPool5p5_pool5Part0025
    gPool5p5_pool5Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0028 : BasePool := (.node gPool5p5_pool5Part0024
    gPool5p5_pool5Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0029 : BasePool := (.node gPool5p5_pool5Part0021
    gPool5p5_pool5Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0030 : BasePool := (.node gPool5p5_pool5Part0014
    gPool5p5_pool5Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0031 : BasePool := (.leaf ⟨((2781, -4860, -3408), (5340,
    405,
    3780), (-2592, -4380, 4131)), 0, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0032 : BasePool := (.leaf ⟨((4125, -4320, -2700), (432,
    -3165,
    5724), (-5076, -3780, -1707)), 0, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0033 : BasePool := (.node gPool5p5_pool5Part0031
    gPool5p5_pool5Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0034 : BasePool := (.leaf ⟨((387, 6540, -216), (6516, -405,
    -588), (-600, -180, -6525)), 0, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0035 : BasePool := (.leaf ⟨((-2301, 6120, 468), (-1800,
    -195,
    -6300), (-5868, -2340, 1749)), 0, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0036 : BasePool := (.node gPool5p5_pool5Part0034
    gPool5p5_pool5Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0037 : BasePool := (.node gPool5p5_pool5Part0033
    gPool5p5_pool5Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0038 : BasePool := (.leaf ⟨((-4029, -3780, -3528), (-3780,
    5205, -1260), (3528, 1260, -5379)), 0, 3, 7,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0039 : BasePool := (.leaf ⟨((-4893, -2880, -3276), (4176,
    -4515, -2268), (-1260, -3780, 5205)), 0, 3, 10,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0040 : BasePool := (.node gPool5p5_pool5Part0038
    gPool5p5_pool5Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0041 : BasePool := (.leaf ⟨((675, -1680, -6300), (6048,
    -2205,
    1236), (-2436, -5940, 1323)), 0, 3,
    10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0042 : BasePool := (.leaf ⟨((-3165, -4320, -3780), (432,
    4125,
    -5076), (5724, -2700, -1707)), 0, 3, 19,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0043 : BasePool := (.node gPool5p5_pool5Part0041
    gPool5p5_pool5Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0044 : BasePool := (.node gPool5p5_pool5Part0040
    gPool5p5_pool5Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0045 : BasePool := (.node gPool5p5_pool5Part0037
    gPool5p5_pool5Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0046 : BasePool := (.leaf ⟨((4515, -4320, -1980), (-1296,
    -3747, 5220), (-4572,
    -3204, -3435)), 0, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0047 : BasePool := (.leaf ⟨((3429, -4272, -3600), (-5328,
    -3771, -600), (-1680,
    3240, -5445)), 0, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0048 : BasePool := (.node gPool5p5_pool5Part0046
    gPool5p5_pool5Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0049 : BasePool := (.leaf ⟨((-2403, -6096, -180), (5760,
    -2205, -2220),
    (2004, -972, 6165)), 0, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0050 : BasePool := (.leaf ⟨((3627, -36, -5460), (-1020,
    6435,
    -720), (5364,
    1248, 3555)), 0, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0051 : BasePool := (.node gPool5p5_pool5Part0049
    gPool5p5_pool5Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0052 : BasePool := (.node gPool5p5_pool5Part0048
    gPool5p5_pool5Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0053 : BasePool := (.leaf ⟨((5475, 3600, 180), (2304,
    -3747,
    4860),
    (2772, -3996, -4395)), 0, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0054 : BasePool := (.leaf ⟨((3285, 1020, 5580), (2844,
    5283,
    -2640), (-4908,
    3744, 2205)), 0, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0055 : BasePool := (.node gPool5p5_pool5Part0053
    gPool5p5_pool5Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0056 : BasePool := (.leaf ⟨((-3645, 2340, 4920), (4380,
    4779,
    972), (-3240,
    3828, -4221)), 0, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0057 : BasePool := (.leaf ⟨((-4635, -1248, -4464), (-4320,
    -1125, 4800), (-1680,
    6336, -27)), 0, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0058 : BasePool := (.node gPool5p5_pool5Part0056
    gPool5p5_pool5Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0059 : BasePool := (.node gPool5p5_pool5Part0055
    gPool5p5_pool5Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0060 : BasePool := (.node gPool5p5_pool5Part0052
    gPool5p5_pool5Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0061 : BasePool := (.node gPool5p5_pool5Part0045
    gPool5p5_pool5Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0062 : BasePool := (.node gPool5p5_pool5Part0030
    gPool5p5_pool5Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0063 : BasePool := (.leaf ⟨((2205, -3744,
    4908), (2640, 5283, 2844), (-5580, 1020, 3285)), 0, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0064 : BasePool := (.leaf ⟨((3435, -4572, 3204),
    (1980, 4515, 4320), (-5220, -1296, 3747)), 0, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0065 : BasePool := (.node gPool5p5_pool5Part0063
    gPool5p5_pool5Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0066 : BasePool := (.leaf ⟨((2115, -6204, -72),
    (-1980, -747, 6204), (-5880, -1980, -2115)), 0, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0067 : BasePool := (.leaf ⟨((-3645, 5220, 1560),
    (5340, 3051, 2268), (1080, 2532, -5949)), 0, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0068 : BasePool := (.node gPool5p5_pool5Part0066
    gPool5p5_pool5Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0069 : BasePool := (.node gPool5p5_pool5Part0065
    gPool5p5_pool5Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0070 : BasePool := (.leaf ⟨((5355, -2316,
    -2988), (3060, -387, 5784), (-2220, -6120, 765)), 0, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0071 : BasePool := (.leaf ⟨((5205, -2268, 3276),
    (3780, 4515, -2880), (-1260, 4176, 4893)), 0, 5, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0072 : BasePool := (.node gPool5p5_pool5Part0070
    gPool5p5_pool5Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0073 : BasePool := (.leaf ⟨((-4515, -4644,
    1008), (-3780, 2667, -4644), (2880, -3780, -4515)), 0, 5, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0074 : BasePool := (.leaf ⟨((-3435, -4716,
    2988), (-5580, 2787, -2016), (180, -3600, -5475)), 0, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0075 : BasePool := (.node gPool5p5_pool5Part0073
    gPool5p5_pool5Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0076 : BasePool := (.node gPool5p5_pool5Part0072
    gPool5p5_pool5Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0077 : BasePool := (.node gPool5p5_pool5Part0069
    gPool5p5_pool5Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0078 : BasePool := (.leaf ⟨((5205, -3780, -1260), (-3780,
    -4029, -3528), (1260, 3528, -5379)), 0, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0079 : BasePool := (.leaf ⟨((315, -6408, 1344), (-5880,
    315,
    2880), (-2880, -1344, -5733)), 0, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0080 : BasePool := (.node gPool5p5_pool5Part0078
    gPool5p5_pool5Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0081 : BasePool := (.leaf ⟨((-3285, 2532, -5076), (5220,
    3645,
    -1560), (2220, -4824, -3843)), 0, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0082 : BasePool := (.leaf ⟨((2115, 5976, -1668), (5880,
    -2493,
    -1476), (-1980, -1020, -6165)), 0, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0083 : BasePool := (.node gPool5p5_pool5Part0081
    gPool5p5_pool5Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0084 : BasePool := (.node gPool5p5_pool5Part0080
    gPool5p5_pool5Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0085 : BasePool := (.leaf ⟨((6165, -2220, -180), (1020,
    3285,
    -5580), (1980, 5220, 3435)), 0, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0086 : BasePool := (.leaf ⟨((4515, -1980, -4320), (3780,
    -2115, 4920), (-2880, -5880, -315)), 0, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0087 : BasePool := (.node gPool5p5_pool5Part0085
    gPool5p5_pool5Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0088 : BasePool := (.leaf ⟨((4635, -1680, -4320), (-1680,
    5085, -3780), (4320, 3780, 3165)), 0, 0, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0089 : BasePool := (.leaf ⟨((-3415, 2570, 4970), (-530,
    -5945,
    2710), (5570, 1010, 3305)), 1, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0090 : BasePool := (.node gPool5p5_pool5Part0088
    gPool5p5_pool5Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0091 : BasePool := (.node gPool5p5_pool5Part0087
    gPool5p5_pool5Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0092 : BasePool := (.node gPool5p5_pool5Part0084
    gPool5p5_pool5Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0093 : BasePool := (.node gPool5p5_pool5Part0077
    gPool5p5_pool5Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0094 : BasePool := (.leaf ⟨((-5495, -1070, -3410), (-2330,
    5815, 1930), (2710, 2830,
    -5255)), 1, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0095 : BasePool := (.leaf ⟨((-4135, 4730, -1870), (1870,
    3655,
    5110), (4730, 2690,
    -3655)), 1, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0096 : BasePool := (.node gPool5p5_pool5Part0094
    gPool5p5_pool5Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0097 : BasePool := (.leaf ⟨((5335, -3470, -1570), (3130,
    2455,
    5210), (-2170,
    -4990, 3655)), 2, 0, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0098 : BasePool := (.leaf ⟨((-5335, -1570, -3470), (2170,
    3655, -4990), (3130,
    -5210, -2455)), 2, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0099 : BasePool := (.node gPool5p5_pool5Part0097
    gPool5p5_pool5Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0100 : BasePool := (.node gPool5p5_pool5Part0096
    gPool5p5_pool5Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0101 : BasePool := (.leaf ⟨((-3815, 3370, 4130), (5330,
    2345,
    3010), (70, 5110, -4105)), 2, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0102 : BasePool := (.leaf ⟨((-4615, 1430, -4430), (4030,
    -1895, -4810),
    (-2330, -6110, 455)), 2, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0103 : BasePool := (.node gPool5p5_pool5Part0101
    gPool5p5_pool5Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0104 : BasePool := (.leaf ⟨((1225, 2150, 6070), (-1070,
    -6025,
    2350), (6350, -1430, -775)), 3, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0105 : BasePool := (.leaf ⟨((3655, 5210, 1570), (-4990,
    2455,
    3470),
    (2170, -3130, 5335)), 3, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0106 : BasePool := (.node gPool5p5_pool5Part0104
    gPool5p5_pool5Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0107 : BasePool := (.node gPool5p5_pool5Part0103
    gPool5p5_pool5Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0108 : BasePool := (.node gPool5p5_pool5Part0100
    gPool5p5_pool5Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0109 : BasePool := (.leaf ⟨((-695, 6110, -2270),
    (790, 2345, 6070), (6470, 370, -985)), 3, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0110 : BasePool := (.leaf ⟨((6265, -1030, 1630), (-1870,
    -1895, 5990), (-470, -6190, -2105)), 3, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0111 : BasePool := (.node gPool5p5_pool5Part0109
    gPool5p5_pool5Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0112 : BasePool := (.leaf ⟨((-4985, 1370, 4030),
    (4130, 55, 5090), (1030, 6410, -905)), 3, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0113 : BasePool := (.leaf ⟨((5545, -3190, -1430), (3410,
    4345, 3530), (-770, -3730, 5335)), 3, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0114 : BasePool := (.node gPool5p5_pool5Part0112
    gPool5p5_pool5Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0115 : BasePool := (.node gPool5p5_pool5Part0111
    gPool5p5_pool5Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0116 : BasePool := (.leaf ⟨((3865, -1930,
    -4930), (-4270, -4745, -1490), (-3130, 4090, -4055)), 4, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0117 : BasePool := (.leaf ⟨((2455, 5210,
    -3130), (-4990, 3655, 2170), (3470, 1570, 5335)), 4, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0118 : BasePool := (.node gPool5p5_pool5Part0116
    gPool5p5_pool5Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0119 : BasePool := (.leaf ⟨((3655, -1570,
    5210), (-2170, 5335, 3130), (-4990, -3470, 2455)), 4, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0120 : BasePool := (.leaf ⟨((3305, -4310, 3670),
    (4690, -295, -4570), (3170, 4930, 2935)), 4, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0121 : BasePool := (.node gPool5p5_pool5Part0119
    gPool5p5_pool5Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0122 : BasePool := (.node gPool5p5_pool5Part0118
    gPool5p5_pool5Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0123 : BasePool := (.node gPool5p5_pool5Part0115
    gPool5p5_pool5Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0124 : BasePool := (.node gPool5p5_pool5Part0108
    gPool5p5_pool5Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0125 : BasePool := (.node gPool5p5_pool5Part0093
    gPool5p5_pool5Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0126 : BasePool := (.node gPool5p5_pool5Part0062
    gPool5p5_pool5Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0127 : BasePool := (.leaf ⟨((-5255, 3590, -1570), (3890,
    5095,
    -1370), (470, -2030, -6215)), 4, 0,
    13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0128 : BasePool := (.leaf ⟨((-2781, 3492, 4800), (-5892,
    -981,
    -2700), (-720, -5460, 3555)), 0, 1, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0129 : BasePool := (.node gPool5p5_pool5Part0127
    gPool5p5_pool5Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0130 : BasePool := (.leaf ⟨((-5205, 1260, 3780), (3276,
    4893,
    2880), (-2268, 4176, -4515)), 0, 1, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0131 : BasePool := (.leaf ⟨((-3045, 5040, 2880), (-4176,
    357,
    -5040), (-4032, -4176, 3045)), 0, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0132 : BasePool := (.node gPool5p5_pool5Part0130
    gPool5p5_pool5Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0133 : BasePool := (.node gPool5p5_pool5Part0129
    gPool5p5_pool5Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0134 : BasePool := (.leaf ⟨((-4989, -3852, -1800), (-1548,
    -939, 6300), (-3960, 5220, -195)), 0, 1,
    9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0135 : BasePool := (.leaf ⟨((-1899, 5868, 2220), (2868,
    -1251,
    5760), (5580, 2640, -2205)), 0, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0136 : BasePool := (.node gPool5p5_pool5Part0134
    gPool5p5_pool5Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0137 : BasePool := (.leaf ⟨((3555, 5040, 2220), (3936,
    -477,
    -5220), (-3852, 4164, -3285)), 0, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0138 : BasePool := (.leaf ⟨((-4131, -3408, -3780), (2592,
    2781, -5340), (4380, -4860, -405)), 0, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0139 : BasePool := (.node gPool5p5_pool5Part0137
    gPool5p5_pool5Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0140 : BasePool := (.node gPool5p5_pool5Part0136
    gPool5p5_pool5Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0141 : BasePool := (.node gPool5p5_pool5Part0133
    gPool5p5_pool5Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0142 : BasePool := (.leaf ⟨((4515, 1980, -4320), (4572,
    -3435,
    3204), (-1296, -5220,
    -3747)), 0, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0143 : BasePool := (.leaf ⟨((-4131, 4380, -2592), (-3780,
    -405, 5340), (3408, 4860, 2781)),
    0, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0144 : BasePool := (.node gPool5p5_pool5Part0142
    gPool5p5_pool5Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0145 : BasePool := (.leaf ⟨((-1899, 5580, -2868), (-2220,
    2205, 5760), (5868, 2640, 1251)),
    0, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0146 : BasePool := (.leaf ⟨((3429, -3600, -4272), (-1680,
    -5445, 3240), (-5328, -600, -3771)), 0,
    3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0147 : BasePool := (.node gPool5p5_pool5Part0145
    gPool5p5_pool5Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0148 : BasePool := (.node gPool5p5_pool5Part0144
    gPool5p5_pool5Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0149 : BasePool := (.leaf ⟨((6435, -1020, 720), (-1188,
    -6165,
    1884), (384, -1980,
    -6237)), 0, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0150 : BasePool := (.leaf ⟨((-1323, 5940, -2436), (1236,
    -2205, -6048), (-6300, -1680,
    -675)), 0, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0151 : BasePool := (.node gPool5p5_pool5Part0149
    gPool5p5_pool5Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0152 : BasePool := (.leaf ⟨((-5949, 1560, -2268), (1080,
    -3645, -5340), (-2532,
    -5220, 3051)), 0, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0153 : BasePool := (.leaf ⟨((-3285, -1020, 5580), (-5508,
    2115, -2856), (-1356,
    -6120, -1917)), 0, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0154 : BasePool := (.node gPool5p5_pool5Part0152
    gPool5p5_pool5Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0155 : BasePool := (.node gPool5p5_pool5Part0151
    gPool5p5_pool5Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0156 : BasePool := (.node gPool5p5_pool5Part0148
    gPool5p5_pool5Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0157 : BasePool := (.node gPool5p5_pool5Part0141
    gPool5p5_pool5Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0158 : BasePool := (.leaf ⟨((3627, 1020, 5364),
    (36, 6435, -1248), (-5460, 720, 3555)), 0, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0159 : BasePool := (.leaf ⟨((4221, -3240, -3828), (-4920,
    -3645, -2340), (-972, 4380, -4779)), 0, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0160 : BasePool := (.node gPool5p5_pool5Part0158
    gPool5p5_pool5Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0161 : BasePool := (.leaf ⟨((-5661, 2220, 2448),
    (3060, 5355, 2220), (-1248, 3060, -5661)), 0, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0162 : BasePool := (.leaf ⟨((3051, -5340, -2268),
    (-5220, -3645, 1560), (-2532, 1080, -5949)), 0, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0163 : BasePool := (.node gPool5p5_pool5Part0161
    gPool5p5_pool5Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0164 : BasePool := (.node gPool5p5_pool5Part0160
    gPool5p5_pool5Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0165 : BasePool := (.leaf ⟨((-2205,
    -1680, 5940), (6048, 675, 2436), (-1236, 6300, 1323)), 0, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0166 : BasePool := (.leaf ⟨((1755, -4920,
    3960), (-5832, 315, 2976), (-2424, -4320, -4293)), 0, 3, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0167 : BasePool := (.node gPool5p5_pool5Part0165
    gPool5p5_pool5Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0168 : BasePool := (.leaf ⟨((6237, 720,
    1884), (-384, 6435, -1188), (-1980, 1020, 6165)), 0, 3, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0169 : BasePool := (.leaf ⟨((4293, -4320,
    -2424), (-2976, 315, -5832), (3960, 4920, -1755)), 0, 3, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0170 : BasePool := (.node gPool5p5_pool5Part0168
    gPool5p5_pool5Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0171 : BasePool := (.node gPool5p5_pool5Part0167
    gPool5p5_pool5Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0172 : BasePool := (.node gPool5p5_pool5Part0164
    gPool5p5_pool5Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0173 : BasePool := (.leaf ⟨((-6363, -216, -1560), (-1560,
    1755, 6120), (216, 6312, -1755)), 0, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0174 : BasePool := (.leaf ⟨((-3747, 1296, -5220), (-4320,
    -4515, 1980), (-3204, 4572, 3435)), 0, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0175 : BasePool := (.node gPool5p5_pool5Part0173
    gPool5p5_pool5Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0176 : BasePool := (.leaf ⟨((-3045, 5760, 720), (2304, 453,
    6120), (5328, 3096, -2235)), 0, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0177 : BasePool := (.leaf ⟨((3555, -720, -5460), (4800,
    -2781,
    3492), (-2700, -5892, -981)), 0, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0178 : BasePool := (.node gPool5p5_pool5Part0176
    gPool5p5_pool5Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0179 : BasePool := (.node gPool5p5_pool5Part0175
    gPool5p5_pool5Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0180 : BasePool := (.leaf ⟨((5355, 3780, -60), (60, -189,
    -6552), (-3780, 5352, -189)), 0, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0181 : BasePool := (.leaf ⟨((4125, -1836, 4752), (-2700,
    -5973, 36), (4320, -1980, -4515)), 0, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0182 : BasePool := (.node gPool5p5_pool5Part0180
    gPool5p5_pool5Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0183 : BasePool := (.leaf ⟨((-3645, 5340, -1080), (-5220,
    -3051, 2532), (1560, 2268, 5949)), 0, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0184 : BasePool := (.leaf ⟨((5355, -2220, -3060), (3060,
    5661,
    1248), (2220, -2448, 5661)), 0, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0185 : BasePool := (.node gPool5p5_pool5Part0183
    gPool5p5_pool5Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0186 : BasePool := (.node gPool5p5_pool5Part0182
    gPool5p5_pool5Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0187 : BasePool := (.node gPool5p5_pool5Part0179
    gPool5p5_pool5Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0188 : BasePool := (.node gPool5p5_pool5Part0172
    gPool5p5_pool5Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0189 : BasePool := (.node gPool5p5_pool5Part0157
    gPool5p5_pool5Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0190 : BasePool := (.leaf ⟨((-3645, -1884, -5112), (2340,
    5013, -3516), (4920, -3780,
    -2115)), 0, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0191 : BasePool := (.leaf ⟨((-4395, -180, 4860), (-3060,
    -4989, -2952), (3780, -4248,
    3261)), 0, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0192 : BasePool := (.node gPool5p5_pool5Part0190
    gPool5p5_pool5Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0193 : BasePool := (.leaf ⟨((2115, -4488, -4284), (6120,
    765,
    2220), (-1020,
    -4716, 4437)), 0, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0194 : BasePool := (.leaf ⟨((-195, 6120, -2340), (-1800,
    -2301, -5868), (-6300, 468,
    1749)), 0, 5, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0195 : BasePool := (.node gPool5p5_pool5Part0193
    gPool5p5_pool5Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0196 : BasePool := (.node gPool5p5_pool5Part0192
    gPool5p5_pool5Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0197 : BasePool := (.leaf ⟨((-5445, -1584, 3288), (-2640,
    5787, -1584),
    (-2520, -2640, -5445)), 0, 5, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0198 : BasePool := (.leaf ⟨((-4515, 1008, 4644), (-2880,
    4515,
    -3780),
    (-3780, -4644, -2667)), 0, 5, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0199 : BasePool := (.node gPool5p5_pool5Part0197
    gPool5p5_pool5Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0200 : BasePool := (.leaf ⟨((6075, -2448, -264), (1680,
    4635,
    -4320), (1800, 3936, 4923)), 0, 5, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0201 : BasePool := (.leaf ⟨((5445, 600, 3600), (3240,
    -3771,
    -4272),
    (1680, 5328, -3429)), 0, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0202 : BasePool := (.node gPool5p5_pool5Part0200
    gPool5p5_pool5Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0203 : BasePool := (.node gPool5p5_pool5Part0199
    gPool5p5_pool5Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0204 : BasePool := (.node gPool5p5_pool5Part0196
    gPool5p5_pool5Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0205 : BasePool := (.leaf ⟨((2205, 5580, -2640),
    (-2220, -1899, -5868), (-5760, 2868, 1251)), 0, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0206 : BasePool := (.leaf ⟨((3645, -5112, -1884),
    (-4920, -2115, -3780), (2340, 3516, -5013)), 0, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0207 : BasePool := (.node gPool5p5_pool5Part0205
    gPool5p5_pool5Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0208 : BasePool := (.leaf ⟨((4125, -1836,
    -4752), (-2700, -5973, -36), (-4320, 1980, -4515)), 0, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0209 : BasePool := (.leaf ⟨((-6525, -372,
    -504), (-180, 6165, -2220), (600, -2196, -6147)), 0, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0210 : BasePool := (.node gPool5p5_pool5Part0208
    gPool5p5_pool5Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0211 : BasePool := (.node gPool5p5_pool5Part0207
    gPool5p5_pool5Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0212 : BasePool := (.leaf ⟨((-3645, -2340, 4920), (-4380,
    4779, -972), (-3240, -3828, -4221)), 0, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0213 : BasePool := (.leaf ⟨((3285, 2844, 4908), (1020,
    5283,
    -3744), (-5580, 2640, 2205)), 0, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0214 : BasePool := (.node gPool5p5_pool5Part0212
    gPool5p5_pool5Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0215 : BasePool := (.leaf ⟨((3045, -5760, -720), (5760,
    3099,
    -432), (720, -432, 6501)), 0, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0216 : BasePool := (.leaf ⟨((-2205,
    5940, 1680), (-5460, -2709, 2412), (2880, -588, 5859)), 0, 6, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0217 : BasePool := (.node gPool5p5_pool5Part0215
    gPool5p5_pool5Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0218 : BasePool := (.node gPool5p5_pool5Part0214
    gPool5p5_pool5Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0219 : BasePool := (.node gPool5p5_pool5Part0211
    gPool5p5_pool5Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0220 : BasePool := (.node gPool5p5_pool5Part0204
    gPool5p5_pool5Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0221 : BasePool := (.leaf ⟨((569, -58, 6530), (5770, -3065,
    -530), (3058, 5794, -215)), 1, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0222 : BasePool := (.leaf ⟨((-4121, -278, -5090), (-4310,
    -3305, 3670), (-2722, 5654, 1895)), 1, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0223 : BasePool := (.node gPool5p5_pool5Part0221
    gPool5p5_pool5Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0224 : BasePool := (.leaf ⟨((6185, 2030, 770), (-1358,
    5431,
    -3410), (-1694, 3058, 5545)), 1, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0225 : BasePool := (.leaf ⟨((4601, 4418, -1510), (-3890,
    2455,
    -4670), (-2582, 4174, 4345)), 1, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0226 : BasePool := (.node gPool5p5_pool5Part0224
    gPool5p5_pool5Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0227 : BasePool := (.node gPool5p5_pool5Part0223
    gPool5p5_pool5Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0228 : BasePool := (.leaf ⟨((5255, -2710, -2830), (-502,
    -5161, 4010), (-3886, -2998, -4345)), 1,
    1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0229 : BasePool := (.leaf ⟨((-4375, -2050, 4430), (-4862,
    2359, -3710), (-434, -5762, -3095)), 1, 1,
    15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0230 : BasePool := (.node gPool5p5_pool5Part0228
    gPool5p5_pool5Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0231 : BasePool := (.leaf ⟨((-3991, -4438, -2710), (1190,
    -4105, 4970), (-5062, 2534, 3305)), 1,
    1, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0232 : BasePool := (.leaf ⟨((5705, -790, -3130), (-2902,
    -4039, -4270), (-1414, 5102, -3865)), 1, 4,
    3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0233 : BasePool := (.node gPool5p5_pool5Part0231
    gPool5p5_pool5Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0234 : BasePool := (.node gPool5p5_pool5Part0230
    gPool5p5_pool5Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0235 : BasePool := (.node gPool5p5_pool5Part0227
    gPool5p5_pool5Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0236 : BasePool := (.leaf ⟨((1801, -6218, 1030), (-3110,
    55,
    5770), (-5482,
    -2074, -2935)), 1, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0237 : BasePool := (.leaf ⟨((-1031, -3842, -5210), (6350,
    425,
    -1570), (1258,
    -5294, 3655)), 1, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0238 : BasePool := (.node gPool5p5_pool5Part0236
    gPool5p5_pool5Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0239 : BasePool := (.leaf ⟨((6263, 1766, -790), (-566,
    -887,
    -6470),
    (-1850, 6250, -695)), 1, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0240 : BasePool := (.leaf ⟨((2855, 4310, -4030), (4118,
    1751,
    4790), (4226,
    -4618, -1945)), 1, 4, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0241 : BasePool := (.node gPool5p5_pool5Part0239
    gPool5p5_pool5Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0242 : BasePool := (.node gPool5p5_pool5Part0238
    gPool5p5_pool5Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0243 : BasePool := (.leaf ⟨((-5815, 842, 2906), (1930,
    5881,
    2158),
    (-2330, 2770, -5465)), 1, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0244 : BasePool := (.leaf ⟨((4745, 3998, 2114), (1490,
    1511,
    -6202), (-4270,
    4970, 185)), 1, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0245 : BasePool := (.node gPool5p5_pool5Part0243
    gPool5p5_pool5Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0246 : BasePool := (.leaf ⟨((6295, -1730, -590), (1790,
    6263,
    734), (370,
    -866, 6487)), 1, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0247 : BasePool := (.leaf ⟨((4615, 4402, -1514), (-4030,
    2711,
    -4402), (-2330, 4030,
    4615)), 1, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0248 : BasePool := (.node gPool5p5_pool5Part0246
    gPool5p5_pool5Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0249 : BasePool := (.node gPool5p5_pool5Part0245
    gPool5p5_pool5Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0250 : BasePool := (.node gPool5p5_pool5Part0242
    gPool5p5_pool5Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0251 : BasePool := (.node gPool5p5_pool5Part0235
    gPool5p5_pool5Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0252 : BasePool := (.node gPool5p5_pool5Part0220
    gPool5p5_pool5Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0253 : BasePool := (.node gPool5p5_pool5Part0189
    gPool5p5_pool5Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0254 : BasePool := (.node gPool5p5_pool5Part0126
    gPool5p5_pool5Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0255 : BasePool := (.leaf ⟨((-5735, 2302, -2186), (3170,
    3911,
    -4198), (-170, -4730, -4535)), 1, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0256 : BasePool := (.leaf ⟨((-4345, -610, -4870), (-3730,
    -3817, 3806), (-3190, 5294, 2183)), 1, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0257 : BasePool := (.node gPool5p5_pool5Part0255
    gPool5p5_pool5Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0258 : BasePool := (.leaf ⟨((-2345, 370, -6110), (-3010,
    -5767, 806), (-5330, 3094, 2233)), 1, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0259 : BasePool := (.leaf ⟨((6025, -1742, 1906), (2050,
    6169,
    -842), (-1570, 1370, 6215)), 1, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0260 : BasePool := (.node gPool5p5_pool5Part0258
    gPool5p5_pool5Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0261 : BasePool := (.node gPool5p5_pool5Part0257
    gPool5p5_pool5Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0262 : BasePool := (.leaf ⟨((6215, 842, -1906), (1370,
    -6169,
    1742), (-1570, -2050, -6025)), 1, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0263 : BasePool := (.leaf ⟨((-3655, 2966, 4562), (-4730,
    985,
    -4430), (-2690, -5762, 1591)), 1, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0264 : BasePool := (.node gPool5p5_pool5Part0262
    gPool5p5_pool5Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0265 : BasePool := (.leaf ⟨((905, -6442, 806), (-6490,
    -919,
    -58), (170, -790, -6505)), 1, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0266 : BasePool := (.leaf ⟨((3095, -5410, 2030), (4430,
    743,
    -4774), (3710, 3626, 4007)), 1, 6, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0267 : BasePool := (.node gPool5p5_pool5Part0265
    gPool5p5_pool5Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0268 : BasePool := (.node gPool5p5_pool5Part0264
    gPool5p5_pool5Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0269 : BasePool := (.node gPool5p5_pool5Part0261
    gPool5p5_pool5Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0270 : BasePool := (.leaf ⟨((4375, 4150, 2570), (-1018,
    4151,
    -4970), (-4774, 2918, 3415)),
    2, 1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0271 : BasePool := (.leaf ⟨((3479, 5522, 610), (4690,
    -3305,
    3170), (2978, -1246, -5705)), 2, 1, 5,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0272 : BasePool := (.node gPool5p5_pool5Part0270
    gPool5p5_pool5Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0273 : BasePool := (.leaf ⟨((-1511, 5602, 3050), (-1010,
    -3305, 5570), (6298, 814, 1625)), 2, 1, 6,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0274 : BasePool := (.leaf ⟨((-5705, -2390, -2170), (118,
    4249,
    -4990), (3226, -4382, -3655)), 2, 1, 10,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0275 : BasePool := (.node gPool5p5_pool5Part0273
    gPool5p5_pool5Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0276 : BasePool := (.node gPool5p5_pool5Part0272
    gPool5p5_pool5Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0277 : BasePool := (.leaf ⟨((-6055, -2290, 1030), (-158,
    3031,
    5810), (-2506, 5342, -2855)),
    2, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0278 : BasePool := (.leaf ⟨((-2953, 3446, -4730), (5654,
    3047,
    -1310), (1510, -4670, -4345)), 2, 1,
    15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0279 : BasePool := (.node gPool5p5_pool5Part0277
    gPool5p5_pool5Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0280 : BasePool := (.leaf ⟨((2519, -2458, 5530), (5110,
    -2345,
    -3370), (3242, 5606, 1015)), 2,
    1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0281 : BasePool := (.leaf ⟨((5431, 3670, -58), (2042,
    -2935,
    5494), (3050, -4570, -3575)), 2, 3, 7,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0282 : BasePool := (.node gPool5p5_pool5Part0280
    gPool5p5_pool5Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0283 : BasePool := (.node gPool5p5_pool5Part0279
    gPool5p5_pool5Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0284 : BasePool := (.node gPool5p5_pool5Part0276
    gPool5p5_pool5Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0285 : BasePool := (.node gPool5p5_pool5Part0269
    gPool5p5_pool5Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0286 : BasePool := (.leaf ⟨((-1559, -4730, 4262), (6362,
    -985,
    1234), (-250,
    4430, 4825)), 2, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0287 : BasePool := (.leaf ⟨((-4327, 2030, 4486), (610,
    -5705,
    3170), (4886, 2510,
    3577)), 2, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0288 : BasePool := (.node gPool5p5_pool5Part0286
    gPool5p5_pool5Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0289 : BasePool := (.leaf ⟨((-4375, 4430, 2050), (434,
    3095,
    -5762), (-4862, -3710,
    -2359)), 2, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0290 : BasePool := (.leaf ⟨((4585, 370, 4670), (-4274,
    -2345,
    4382), (1918, -6110,
    -1399)), 2, 3, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0291 : BasePool := (.node gPool5p5_pool5Part0289
    gPool5p5_pool5Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0292 : BasePool := (.node gPool5p5_pool5Part0288
    gPool5p5_pool5Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0293 : BasePool := (.leaf ⟨((5465, -2770, -2330), (2158,
    5881,
    -1930),
    (2906, 842, 5815)), 2, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0294 : BasePool := (.leaf ⟨((-4745, -1490, -4270), (-3998,
    -1511, 4970),
    (-2114, 6202, 185)), 2, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0295 : BasePool := (.node gPool5p5_pool5Part0293
    gPool5p5_pool5Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0296 : BasePool := (.leaf ⟨((5575, -350, -3430), (-2338,
    4409,
    -4250),
    (2534, 4838, 3625)), 2, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0297 : BasePool := (.leaf ⟨((-4615, -4030, -2330), (-4402,
    2711, 4030),
    (-1514, 4402, -4615)), 2, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0298 : BasePool := (.node gPool5p5_pool5Part0296
    gPool5p5_pool5Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0299 : BasePool := (.node gPool5p5_pool5Part0295
    gPool5p5_pool5Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0300 : BasePool := (.node gPool5p5_pool5Part0292
    gPool5p5_pool5Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0301 : BasePool := (.leaf ⟨((-6265, -1030, 1630),
    (1498, -6089, 1910), (1214, 2198, 6055)), 2, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0302 : BasePool := (.leaf ⟨((-3305, 4690, 3170), (5522,
    3479, 610), (-1246, 2978, -5705)), 2, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0303 : BasePool := (.node gPool5p5_pool5Part0301
    gPool5p5_pool5Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0304 : BasePool := (.leaf ⟨((-5735, 3130, 530), (2038,
    2791, 5570), (2434, 5038, -3415)), 2, 4, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0305 : BasePool := (.leaf ⟨((3305, -2350, -5150), (-5630,
    -743,
    -3274), (590, 6074, -2393)), 2, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0306 : BasePool := (.node gPool5p5_pool5Part0304
    gPool5p5_pool5Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0307 : BasePool := (.node gPool5p5_pool5Part0303
    gPool5p5_pool5Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0308 : BasePool := (.leaf ⟨((5095, 1654, -3778), (1370,
    4985, 4030), (3890, -3922, 3529)), 2, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0309 : BasePool := (.leaf ⟨((4135, 4906, -1342), (-4730,
    4345,
    1310), (1870, 142, 6281)), 2, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0310 : BasePool := (.node gPool5p5_pool5Part0308
    gPool5p5_pool5Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0311 : BasePool := (.leaf ⟨((-4345, -610, 4870), (-3730,
    -3817,
    -3806), (3190, -5294, 2183)), 2, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0312 : BasePool := (.leaf ⟨((4345, -1790, -4570), (-2830,
    4073,
    -4286), (4010, 4814, 1927)), 2, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0313 : BasePool := (.node gPool5p5_pool5Part0311
    gPool5p5_pool5Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0314 : BasePool := (.node gPool5p5_pool5Part0310
    gPool5p5_pool5Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0315 : BasePool := (.node gPool5p5_pool5Part0307
    gPool5p5_pool5Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0316 : BasePool := (.node gPool5p5_pool5Part0300
    gPool5p5_pool5Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0317 : BasePool := (.node gPool5p5_pool5Part0285
    gPool5p5_pool5Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0318 : BasePool := (.leaf ⟨((-1895, -4334, 4538), (1870,
    4135,
    4730), (-5990, 2662, 41)), 2, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0319 : BasePool := (.leaf ⟨((-6295, 1790, 370), (1730,
    6263,
    -866), (-590, -734, -6487)), 2, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0320 : BasePool := (.node gPool5p5_pool5Part0318
    gPool5p5_pool5Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0321 : BasePool := (.leaf ⟨((3305, 350, 5650), (-1730,
    -6167,
    1394), (5390, -2194, -3017)), 2, 5, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0322 : BasePool := (.leaf ⟨((5705, -2170, -2390), (790,
    -3767,
    5306), (-3130, -4906, -3017)), 2, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0323 : BasePool := (.node gPool5p5_pool5Part0321
    gPool5p5_pool5Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0324 : BasePool := (.node gPool5p5_pool5Part0320
    gPool5p5_pool5Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0325 : BasePool := (.leaf ⟨((3305, -5650, -350), (-5390,
    -3017, -2194), (1730, 1394, -6167)), 2, 6, 13,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0326 : BasePool := (.leaf ⟨((3305, 1850, 5350), (3670,
    -5417,
    -394), (4310, 3194, -3767)), 2, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0327 : BasePool := (.node gPool5p5_pool5Part0325
    gPool5p5_pool5Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0328 : BasePool := (.leaf ⟨((-3305, 5062, 2534), (-2710,
    -3991, 4438), (4970, 1190, 4105)), 2, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0329 : BasePool := (.leaf ⟨((-3865, 5066, -1538), (-1930,
    425,
    6250), (4930, 4138, 1241)), 2, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0330 : BasePool := (.node gPool5p5_pool5Part0328
    gPool5p5_pool5Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0331 : BasePool := (.node gPool5p5_pool5Part0327
    gPool5p5_pool5Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0332 : BasePool := (.node gPool5p5_pool5Part0324
    gPool5p5_pool5Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0333 : BasePool := (.leaf ⟨((-3991, -1190, -5062), (4438,
    -4105, -2534), (-2710, -4970,
    3305)), 3, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0334 : BasePool := (.leaf ⟨((3577, 5450, -686), (-3130,
    2695,
    5090), (4514, -2450, 4073)),
    3, 3, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0335 : BasePool := (.node gPool5p5_pool5Part0333
    gPool5p5_pool5Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0336 : BasePool := (.leaf ⟨((5465, 1030, 3470), (-202,
    6361,
    -1570), (-3614, 1202, 5335)),
    3, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0337 : BasePool := (.leaf ⟨((-2585, 1730, 5770), (-5822,
    -2329, -1910), (1546, -5878, 2455)), 3, 4,
    8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0338 : BasePool := (.node gPool5p5_pool5Part0336
    gPool5p5_pool5Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0339 : BasePool := (.node gPool5p5_pool5Part0335
    gPool5p5_pool5Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0340 : BasePool := (.leaf ⟨((4745, 4090, -1930), (-2522,
    71,
    -6050), (-3754, 5122, 1625)),
    3, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0341 : BasePool := (.leaf ⟨((-4007, -4774, -2030), (3626,
    -743, -5410), (3710, -4430, 3095)), 3, 4,
    20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0342 : BasePool := (.node gPool5p5_pool5Part0340
    gPool5p5_pool5Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0343 : BasePool := (.leaf ⟨((2935, -2638, -5234), (-5630,
    359,
    -3338), (1630, 5990, -2105)), 3,
    5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0344 : BasePool := (.leaf ⟨((-295, -4310, -4930), (-6470,
    953,
    -446), (1010, 4846, -4297)), 3, 5, 4,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0345 : BasePool := (.node gPool5p5_pool5Part0343
    gPool5p5_pool5Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0346 : BasePool := (.node gPool5p5_pool5Part0342
    gPool5p5_pool5Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0347 : BasePool := (.node gPool5p5_pool5Part0339
    gPool5p5_pool5Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0348 : BasePool := (.node gPool5p5_pool5Part0332
    gPool5p5_pool5Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0349 : BasePool := (.leaf ⟨((5255, -638, 3866), (3410,
    -2441,
    -5038), (1930,
    6050, -1625)), 3, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0350 : BasePool := (.leaf ⟨((5495, 2710, 2330), (-1190,
    5417,
    -3494), (-3370, 2506,
    5033)), 3, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0351 : BasePool := (.node gPool5p5_pool5Part0349
    gPool5p5_pool5Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0352 : BasePool := (.leaf ⟨((-5945, -2350, 1450), (2750,
    -4727, 3614), (-250, 3886,
    5273)), 3, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0353 : BasePool := (.leaf ⟨((2935, 4682, 3526), (-5770,
    3001,
    818), (-1030, -3470, 5465)),
    3, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0354 : BasePool := (.node gPool5p5_pool5Part0352
    gPool5p5_pool5Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0355 : BasePool := (.node gPool5p5_pool5Part0351
    gPool5p5_pool5Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0356 : BasePool := (.leaf ⟨((6025, 2522, -554), (-2150,
    4121,
    -4622), (-1430,
    4430, 4615)), 3, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0357 : BasePool := (.leaf ⟨((-2695, 2890, -5230), (550,
    -5593,
    -3374), (-5950,
    -1826, 2057)), 3, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0358 : BasePool := (.node gPool5p5_pool5Part0356
    gPool5p5_pool5Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0359 : BasePool := (.leaf ⟨((-6025, 1342, -2206), (2050,
    -919,
    -6158),
    (-1570, -6350, 425)), 3, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0360 : BasePool := (.leaf ⟨((2345, 790, -6070), (-3370,
    5593,
    -574), (5110,
    3326, 2407)), 3, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0361 : BasePool := (.node gPool5p5_pool5Part0359
    gPool5p5_pool5Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0362 : BasePool := (.node gPool5p5_pool5Part0358
    gPool5p5_pool5Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0363 : BasePool := (.node gPool5p5_pool5Part0355
    gPool5p5_pool5Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0364 : BasePool := (.leaf ⟨((-3065, 5630, 1370), (1934,
    2455,
    -5762), (-5462, -2290, -2809)), 4, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0365 : BasePool := (.leaf ⟨((-6025, -2570, 250), (-26, 695,
    6518),
    (-2582, 5990, -649)), 4, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0366 : BasePool := (.node gPool5p5_pool5Part0364
    gPool5p5_pool5Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0367 : BasePool := (.leaf ⟨((5753, -770, 3046), (-1070,
    5495,
    3410),
    (-2954, -3490, 4697)), 4, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0368 : BasePool := (.leaf ⟨((-4585, 4570, 1030), (-2506,
    -1175, -5942),
    (-3958, -4550, 2569)), 4, 3, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0369 : BasePool := (.node gPool5p5_pool5Part0367
    gPool5p5_pool5Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0370 : BasePool := (.node gPool5p5_pool5Part0366
    gPool5p5_pool5Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0371 : BasePool := (.leaf ⟨((-4265, -4870, -1030), (4474,
    -4345, 2018), (-2182, 610, 6151)), 4, 3, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0372 : BasePool := (.leaf ⟨((-2473, -1370, 5914), (-4090,
    5095,
    -530), (-4486, -3890, -2777)), 4, 3, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0373 : BasePool := (.node gPool5p5_pool5Part0371
    gPool5p5_pool5Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0374 : BasePool := (.leaf ⟨((-6263, 1934, 50), (-1234,
    -3863, -5150), (-1490, -4930, 4055)), 4, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0375 : BasePool := (.leaf ⟨((4103, 3946, 3250), (-3754,
    -503,
    5350), (3470, -5210, 1945)), 4, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0376 : BasePool := (.node gPool5p5_pool5Part0374
    gPool5p5_pool5Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0377 : BasePool := (.node gPool5p5_pool5Part0373
    gPool5p5_pool5Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0378 : BasePool := (.node gPool5p5_pool5Part0370
    gPool5p5_pool5Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0379 : BasePool := (.node gPool5p5_pool5Part0363
    gPool5p5_pool5Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0380 : BasePool := (.node gPool5p5_pool5Part0348
    gPool5p5_pool5Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0381 : BasePool := (.node gPool5p5_pool5Part0317
    gPool5p5_pool5Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0382 : BasePool := (.leaf ⟨((5095, 3590, 2030), (1238,
    -4409,
    4690), (3934, -3262, -4105)), 4, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0383 : BasePool := (.leaf ⟨((4649, 4618, -170), (-3110,
    3305,
    4730), (3418, -3274, 4535)), 4, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0384 : BasePool := (.node gPool5p5_pool5Part0382
    gPool5p5_pool5Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0385 : BasePool := (.leaf ⟨((-4105, 4690, -2030), (-3262,
    -4409, -3590), (-3934, -1238, 5095)), 4, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0386 : BasePool := (.leaf ⟨((-6055, -1910, 1630), (2198,
    -6089, 1030), (1214, 1498, 6265)), 4, 4, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0387 : BasePool := (.node gPool5p5_pool5Part0385
    gPool5p5_pool5Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0388 : BasePool := (.node gPool5p5_pool5Part0384
    gPool5p5_pool5Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0389 : BasePool := (.leaf ⟨((6025, 2150, 1430), (-2522,
    4121,
    4430), (554, -4622, 4615)), 4, 4, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0390 : BasePool := (.leaf ⟨((-5929, -2078, 1870), (2030,
    -6215, -470), (1922, 154, 6265)), 4, 4, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0391 : BasePool := (.node gPool5p5_pool5Part0389
    gPool5p5_pool5Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0392 : BasePool := (.leaf ⟨((-3865, -5102, 1414), (4270,
    -4039, -2902), (3130, -790, 5705)), 4, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0393 : BasePool := (.leaf ⟨((-5545, -1694, 3058), (-770,
    6185,
    2030), (-3410, 1358, -5431)), 4, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0394 : BasePool := (.node gPool5p5_pool5Part0392
    gPool5p5_pool5Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0395 : BasePool := (.node gPool5p5_pool5Part0391
    gPool5p5_pool5Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0396 : BasePool := (.node gPool5p5_pool5Part0388
    gPool5p5_pool5Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0397 : BasePool := (.leaf ⟨((-3305, -814, -5602), (-5570,
    1625, 3050), (1010, 6298, -1511)), 4, 5,
    9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0398 : BasePool := (.leaf ⟨((5095, 4118, -226), (-4090,
    4999,
    -1118), (-530, 1010, 6455)), 4, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0399 : BasePool := (.node gPool5p5_pool5Part0397
    gPool5p5_pool5Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0400 : BasePool := (.leaf ⟨((-3865, -5294, 58), (4930,
    -3625,
    -2350), (1930, -1342, 6119)), 4, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0401 : BasePool := (.leaf ⟨((2855, 910, 5830), (-5810,
    -697,
    2954), (1030, -6454, 503)), 4, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0402 : BasePool := (.node gPool5p5_pool5Part0400
    gPool5p5_pool5Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0403 : BasePool := (.node gPool5p5_pool5Part0399
    gPool5p5_pool5Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0404 : BasePool := (.leaf ⟨((6055, 2390, 770), (1450,
    -1687,
    -6166), (-2050, 5866, -2087)), 4, 5, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0405 : BasePool := (.leaf ⟨((5255, 3886, 502), (-2830,
    4345,
    -4010), (-2710, 2998, 5161)), 4, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0406 : BasePool := (.node gPool5p5_pool5Part0404
    gPool5p5_pool5Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0407 : BasePool := (.leaf ⟨((-2935, 5494, -2042), (-4570,
    -3575, -3050), (-3670, 58, 5431)), 4, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0408 : BasePool := (.leaf ⟨((-5095, 2290, 3430), (-2030,
    3353,
    -5254), (-3590, -5146, -1897)), 4, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0409 : BasePool := (.node gPool5p5_pool5Part0407
    gPool5p5_pool5Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0410 : BasePool := (.node gPool5p5_pool5Part0406
    gPool5p5_pool5Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0411 : BasePool := (.node gPool5p5_pool5Part0403
    gPool5p5_pool5Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0412 : BasePool := (.node gPool5p5_pool5Part0396
    gPool5p5_pool5Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0413 : BasePool := (.leaf ⟨((3655, 686, -5398), (-1870,
    6265,
    -470), (5110, 1802, 3689)), 4,
    6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0414 : BasePool := (.leaf ⟨((-6505, 790, -170), (790, 5927,
    -2686), (-170, -2686, -5977)), 4, 6, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0415 : BasePool := (.node gPool5p5_pool5Part0413
    gPool5p5_pool5Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0416 : BasePool := (.leaf ⟨((1175, -6386, 898), (-5570,
    -1465,
    -3130), (3250, -202, -5689)), 4, 6,
    20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0417 : BasePool := (.leaf ⟨((-5175, -3450, 2070), (-2070,
    5175, 3450), (-3450, 2070, -5175)), 0, 0, 20,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0418 : BasePool := (.node gPool5p5_pool5Part0416
    gPool5p5_pool5Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0419 : BasePool := (.node gPool5p5_pool5Part0415
    gPool5p5_pool5Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0420 : BasePool := (.leaf ⟨((2185, 6118, 874), (-4370,
    2185,
    -4370), (-4370, 874, 4807)), 1,
    5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0421 : BasePool := (.leaf ⟨((-5175, 3450, -2070), (2070,
    5175,
    3450), (3450, 2070, -5175)), 0, 0, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0422 : BasePool := (.node gPool5p5_pool5Part0420
    gPool5p5_pool5Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0423 : BasePool := (.leaf ⟨((-3705, 1710, 5130), (5130,
    -855,
    3990), (1710, 6270, -855)), 0, 0, 0,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0424 : BasePool := (.leaf ⟨((-855, -5130, 3990), (-1710,
    -3705, -5130), (6270, -1710, -855)), 0, 0, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0425 : BasePool := (.node gPool5p5_pool5Part0423
    gPool5p5_pool5Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0426 : BasePool := (.node gPool5p5_pool5Part0422
    gPool5p5_pool5Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0427 : BasePool := (.node gPool5p5_pool5Part0419
    gPool5p5_pool5Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0428 : BasePool := (.leaf ⟨((-345, 2070, -6210), (2070,
    -5865,
    -2070), (-6210,
    -2070, -345)), 0, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0429 : BasePool := (.leaf ⟨((-2645, -5060, -3220), (-5980,
    1955, 1840), (-460, 3680,
    -5405)), 2, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0430 : BasePool := (.node gPool5p5_pool5Part0428
    gPool5p5_pool5Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0431 : BasePool := (.leaf ⟨((-3705, -1710, 5130), (-5130,
    -855, -3990), (1710,
    -6270, -855)), 0, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0432 : BasePool := (.leaf ⟨((4761, -2898, -3450), (2070,
    5865,
    -2070), (4002, 414,
    5175)), 0, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0433 : BasePool := (.node gPool5p5_pool5Part0431
    gPool5p5_pool5Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0434 : BasePool := (.node gPool5p5_pool5Part0430
    gPool5p5_pool5Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0435 : BasePool := (.leaf ⟨((-6327, -114, 1710), (1710,
    -855,
    6270), (114,
    6498, 855)), 0, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0436 : BasePool := (.leaf ⟨((-855, -3990, -5130), (-6270,
    -855, 1710), (-1710, 5130,
    -3705)), 0, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0437 : BasePool := (.node gPool5p5_pool5Part0435
    gPool5p5_pool5Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0438 : BasePool := (.leaf ⟨((855, -6498, 114), (6270, 855,
    1710), (-1710, -114,
    6327)), 0, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0439 : BasePool := (.leaf ⟨((-4617, -2394, 3990), (3990,
    855,
    5130), (-2394, 6042, 855)), 0,
    4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0440 : BasePool := (.node gPool5p5_pool5Part0438
    gPool5p5_pool5Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0441 : BasePool := (.node gPool5p5_pool5Part0437
    gPool5p5_pool5Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0442 : BasePool := (.node gPool5p5_pool5Part0434
    gPool5p5_pool5Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0443 : BasePool := (.node gPool5p5_pool5Part0427
    gPool5p5_pool5Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0444 : BasePool := (.node gPool5p5_pool5Part0412
    gPool5p5_pool5Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0445 : BasePool := (.leaf ⟨((6365, 380, -1520), (380, 5795,
    3040), (1520, -3040, 5605)), 2, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0446 : BasePool := (.leaf ⟨((-5175, 2070, 3450), (3726,
    345,
    5382),
    (1518, 6210, -1449)), 0, 3, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0447 : BasePool := (.node gPool5p5_pool5Part0445
    gPool5p5_pool5Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0448 : BasePool := (.leaf ⟨((2645, -5980, -460), (5060,
    1955,
    3680),
    (-3220, -1840, 5405)), 1, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0449 : BasePool := (.leaf ⟨((855, -5130, 3990), (3990,
    3591,
    3762), (-5130,
    1938, 3591)), 0, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0450 : BasePool := (.node gPool5p5_pool5Part0448
    gPool5p5_pool5Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0451 : BasePool := (.node gPool5p5_pool5Part0447
    gPool5p5_pool5Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0452 : BasePool := (.leaf ⟨((855, -5130, -3990), (3990,
    3591,
    -3762),
    (5130, -1938, 3591)), 0, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0453 : BasePool := (.leaf ⟨((-5175, -414, 4002), (2070,
    -5865,
    2070), (3450,
    2898, 4761)), 0, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0454 : BasePool := (.node gPool5p5_pool5Part0452
    gPool5p5_pool5Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0455 : BasePool := (.leaf ⟨((1045, -4940, -4180), (-6460,
    -1045, -380), (-380,
    4180, -5035)), 2, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0456 : BasePool := (.leaf ⟨((-2645, -4508, 3956), (3220,
    -4715, -3220), (5060, 644,
    4117)), 2, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0457 : BasePool := (.node gPool5p5_pool5Part0455
    gPool5p5_pool5Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0458 : BasePool := (.node gPool5p5_pool5Part0454
    gPool5p5_pool5Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0459 : BasePool := (.node gPool5p5_pool5Part0451
    gPool5p5_pool5Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0460 : BasePool := (.leaf ⟨((-3705, -1710, -5130), (4446,
    -4503,
    -1710), (-3078, -4446, 3705)), 0, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0461 : BasePool := (.leaf ⟨((-3045, 5040, 2880), (-720,
    -3555,
    5460), (5760, 2220, 2205)), 0, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0462 : BasePool := (.node gPool5p5_pool5Part0460
    gPool5p5_pool5Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0463 : BasePool := (.leaf ⟨((-2115, -3780, -4920), (1980,
    4515,
    -4320), (5880, -2880, -315)), 0, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0464 : BasePool := (.leaf ⟨((-1219, -6440, 92), (-4600,
    805,
    -4600),
    (4508, -920, -4669)), 3, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0465 : BasePool := (.node gPool5p5_pool5Part0463
    gPool5p5_pool5Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0466 : BasePool := (.node gPool5p5_pool5Part0462
    gPool5p5_pool5Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0467 : BasePool := (.leaf ⟨((1045, -6460, 380), (6308, 931,
    -1520), (1444, 608, 6365)), 4, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0468 : BasePool := (.leaf ⟨((195, 5220, -3960), (2340,
    3645,
    4920),
    (6120, -1560, -1755)), 0, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0469 : BasePool := (.node gPool5p5_pool5Part0467
    gPool5p5_pool5Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0470 : BasePool := (.leaf ⟨((-253, 1196, 6440), (-3220,
    -5635,
    920),
    (5704, -3128, 805)), 1, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0471 : BasePool := (.leaf ⟨((-299, 6532, 460), (2668, -299,
    5980), (5980, 460,
    -2645)), 1, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0472 : BasePool := (.node gPool5p5_pool5Part0470
    gPool5p5_pool5Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0473 : BasePool := (.node gPool5p5_pool5Part0469
    gPool5p5_pool5Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0474 : BasePool := (.node gPool5p5_pool5Part0466
    gPool5p5_pool5Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0475 : BasePool := (.node gPool5p5_pool5Part0459
    gPool5p5_pool5Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0476 : BasePool := (.leaf ⟨((-5635, 3128, -1196), (920,
    -805, -6440), (-3220, -5704, 253)), 2, 5, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0477 : BasePool := (.leaf ⟨((-5605, 608, -3344), (3040,
    3781,
    -4408), (1520, -5320, -3515)), 2, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0478 : BasePool := (.node gPool5p5_pool5Part0476
    gPool5p5_pool5Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0479 : BasePool := (.leaf ⟨((-3325, 1900, -5320), (-4180,
    3325, 3800), (3800, 5320, -475)), 3, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0480 : BasePool := (.leaf ⟨((1045, 4940, -4180), (6460,
    -1045,
    380), (-380, -4180, -5035)), 4, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0481 : BasePool := (.node gPool5p5_pool5Part0479
    gPool5p5_pool5Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0482 : BasePool := (.node gPool5p5_pool5Part0478
    gPool5p5_pool5Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0483 : BasePool := (.leaf ⟨((315, -4920, -4320), (5880,
    2115, -1980), (2880, -3780, 4515)), 0, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0484 : BasePool := (.leaf ⟨((-3045, 720, 5760), (5040,
    3555,
    2220), (-2880, 5460, -2205)), 0, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0485 : BasePool := (.node gPool5p5_pool5Part0483
    gPool5p5_pool5Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0486 : BasePool := (.leaf ⟨((-1955, 5060, 3680), (-5060,
    989, -4048), (-3680, -4048, 3611)), 4, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0487 : BasePool := (.leaf ⟨((475, -6536, -152), (5320, 475,
    -3800), (3800, 152, 5339)), 1, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0488 : BasePool := (.node gPool5p5_pool5Part0486
    gPool5p5_pool5Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0489 : BasePool := (.node gPool5p5_pool5Part0485
    gPool5p5_pool5Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0490 : BasePool := (.node gPool5p5_pool5Part0482
    gPool5p5_pool5Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0491 : BasePool := (.leaf ⟨((5035, -380,
    -4180), (2812, -4541, 3800), (-3116, -4712, -3325)), 2, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0492 : BasePool := (.leaf ⟨((2603, -6004,
    -380), (5396, 2147, 3040), (-2660, -1520, 5795)), 2, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0493 : BasePool := (.node gPool5p5_pool5Part0491
    gPool5p5_pool5Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0494 : BasePool := (.leaf ⟨((2755, -5320,
    2660), (-5320, -893, 3724), (-2660, -3724, -4693)), 4, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0495 : BasePool := (.leaf ⟨((-1863, -5934,
    -2070), (966, 1863, -6210), (6210, -2070, 345)), 0, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0496 : BasePool := (.node gPool5p5_pool5Part0494
    gPool5p5_pool5Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0497 : BasePool := (.node gPool5p5_pool5Part0493
    gPool5p5_pool5Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0498 : BasePool := (.leaf ⟨((-855,
    5130, 3990), (-6042, 855, -2394), (-2394, -3990, 4617)), 0, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0499 : BasePool := (.leaf ⟨((-4125, -4320,
    -2700), (-4320, 1125, 4800), (-2700, 4800, -3555)), 0, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0500 : BasePool := (.node gPool5p5_pool5Part0498
    gPool5p5_pool5Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0501 : BasePool := (.leaf ⟨((6525, 600,
    -180), (-600, 5445, -3600), (-180, 3600, 5475)), 0, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0502 : BasePool := (.leaf ⟨((-1755, 1560, 6120),
    (-4920, 3645, -2340), (-3960, -5220, 195)), 0, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0503 : BasePool := (.node gPool5p5_pool5Part0501
    gPool5p5_pool5Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0504 : BasePool := (.node gPool5p5_pool5Part0500
    gPool5p5_pool5Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0505 : BasePool := (.node gPool5p5_pool5Part0497
    gPool5p5_pool5Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0506 : BasePool := (.node gPool5p5_pool5Part0490
    gPool5p5_pool5Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0507 : BasePool := (.node gPool5p5_pool5Part0475
    gPool5p5_pool5Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0508 : BasePool := (.node gPool5p5_pool5Part0444
    gPool5p5_pool5Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0509 : BasePool := (.node gPool5p5_pool5Part0381
    gPool5p5_pool5Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p5_pool5Part0510 : BasePool := (.node gPool5p5_pool5Part0254
    gPool5p5_pool5Part0509)

/-- Generated certificate root. -/
noncomputable def pool5 : BasePool := gPool5p5_pool5Part0510

theorem pool5_ok : poolValid 19 23 dirs19 dirs23 pool5 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
