/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p24 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool24` for the quad geo pool5p24 case. -/
noncomputable abbrev gPool5p24_pool24Part0000 : BasePool := (.leaf ⟨((887, -1766, 6250), (566,
    -6263, -1850), (6470, 790, -695)), 4, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0001 : BasePool := (.leaf ⟨((377, -6386, -1430), (-5714,
    377,
    -3190), (3190, 1430, -5545)), 4, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0002 : BasePool := (.node gPool5p24_pool24Part0000
    gPool5p24_pool24Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0003 : BasePool := (.leaf ⟨((1001, 3682, -5330), (-6350,
    1625, -70), (1282, 5174, 3815)), 4, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0004 : BasePool := (.leaf ⟨((887, 5734, -3050), (-5734,
    2137,
    2350), (3050, 2350, 5305)), 4, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0005 : BasePool := (.node gPool5p24_pool24Part0003
    gPool5p24_pool24Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0006 : BasePool := (.node gPool5p24_pool24Part0002
    gPool5p24_pool24Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0007 : BasePool := (.leaf ⟨((4007, 4774, -2030),
    (3626, -743, 5410), (3710, -4430, -3095)), 4, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0008 : BasePool := (.leaf ⟨((-7, -1274, 6430), (-2374,
    -5993, -1190), (6110, -2330, -455)), 4, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0009 : BasePool := (.node gPool5p24_pool24Part0007
    gPool5p24_pool24Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0010 : BasePool := (.leaf ⟨((4793, -3974, 2050),
    (-3526, -5207, -1850), (2750, 250, -5945)), 4, 4, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0011 : BasePool := (.leaf ⟨((-3065, -5326, 2282),
    (1730, -3305, -5390), (5530, -1918, 2951)), 4, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0012 : BasePool := (.node gPool5p24_pool24Part0010
    gPool5p24_pool24Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0013 : BasePool := (.node gPool5p24_pool24Part0009
    gPool5p24_pool24Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0014 : BasePool := (.node gPool5p24_pool24Part0006
    gPool5p24_pool24Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0015 : BasePool := (.leaf ⟨((3575, 58, 5494), (-3050,
    -5431,
    2042), (4570, -3670, -2935)), 4, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0016 : BasePool := (.leaf ⟨((-985,
    6442, 706), (-5830, -569, -2942), (-2830, -1070, 5815)), 4, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0017 : BasePool := (.node gPool5p24_pool24Part0015
    gPool5p24_pool24Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0018 : BasePool := (.leaf ⟨((425,
    4138, -5066), (-6250, -1241, -1538), (-1930, 4930, 3865)), 4, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0019 : BasePool := (.leaf ⟨((4055,
    -3050, 4150), (4090, -1303, -4954), (3130, 5654, 1097)), 4, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0020 : BasePool := (.node gPool5p24_pool24Part0018
    gPool5p24_pool24Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0021 : BasePool := (.node gPool5p24_pool24Part0017
    gPool5p24_pool24Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0022 : BasePool := (.leaf ⟨((2695, 3878, -4546), (4010,
    -4871, -1778), (-4430, -2050, -4375)), 4, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0023 : BasePool := (.leaf ⟨((-1015, 4474, -4682), (5530,
    3065, 1730), (3370, -3682, -4249)), 4, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0024 : BasePool := (.node gPool5p24_pool24Part0022
    gPool5p24_pool24Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0025 : BasePool := (.leaf ⟨((-985, 1234, -6362), (4430,
    4825, 250), (4730, -4262, -1559)), 4, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0026 : BasePool := (.leaf ⟨((3305, 5530, 1210), (3850,
    -3223, 4214), (4150, -1414, -4873)), 4, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0027 : BasePool := (.node gPool5p24_pool24Part0025
    gPool5p24_pool24Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0028 : BasePool := (.node gPool5p24_pool24Part0024
    gPool5p24_pool24Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0029 : BasePool := (.node gPool5p24_pool24Part0021
    gPool5p24_pool24Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0030 : BasePool := (.node gPool5p24_pool24Part0014
    gPool5p24_pool24Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0031 : BasePool := (.leaf ⟨((-1465, -5846, 2578), (3670,
    -2935, -4570), (5230, 422, 3929)),
    4, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0032 : BasePool := (.leaf ⟨((295, 6530, -490), (-4690,
    553,
    4546), (4570, 146, 4697)), 4, 6, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0033 : BasePool := (.node gPool5p24_pool24Part0031
    gPool5p24_pool24Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0034 : BasePool := (.leaf ⟨((695, 5650, 3250), (-6110,
    1703,
    -1654), (-2270, -2854, 5447)), 4, 6,
    15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0035 : BasePool := (.leaf ⟨((2935, 194, 5858), (-4930,
    3625,
    2350), (-3170, -5458, 1769)), 4, 6, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0036 : BasePool := (.node gPool5p24_pool24Part0034
    gPool5p24_pool24Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0037 : BasePool := (.node gPool5p24_pool24Part0033
    gPool5p24_pool24Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0038 : BasePool := (.leaf ⟨((-3305, 5654, 278), (3670,
    1895,
    5090), (4310, 2722, -4121)), 4,
    6, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0039 : BasePool := (.leaf ⟨((-5635, 2024, -2668), (920,
    5957, 2576), (3220, 1840, -5405)), 1, 5, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0040 : BasePool := (.node gPool5p24_pool24Part0038
    gPool5p24_pool24Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0041 : BasePool := (.leaf ⟨((4669, 4600, -92), (920,
    -805,
    6440), (4508, -4600, -1219)), 1, 3, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0042 : BasePool := (.leaf ⟨((893, 5320, 3724), (5320,
    -2755,
    2660), (3724, 2660, -4693)), 4, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0043 : BasePool := (.node gPool5p24_pool24Part0041
    gPool5p24_pool24Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0044 : BasePool := (.node gPool5p24_pool24Part0040
    gPool5p24_pool24Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0045 : BasePool := (.node gPool5p24_pool24Part0037
    gPool5p24_pool24Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0046 : BasePool := (.leaf ⟨((5795, -3040, 380), (-1520,
    -2147, 6004), (-2660, -5396,
    -2603)), 1, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0047 : BasePool := (.leaf ⟨((5795, -2660, -1520), (2812,
    5909, 380), (1216, -988, 6365)),
    4, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0048 : BasePool := (.node gPool5p24_pool24Part0046
    gPool5p24_pool24Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0049 : BasePool := (.leaf ⟨((1225, -350, 6430), (3430,
    5575,
    -350), (-5450, 3430, 1225)), 1,
    0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0050 : BasePool := (.leaf ⟨((-55, 5390, -3730), (-3110,
    -3305, -4730), (-5770, 1730, 2585)), 1, 0, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0051 : BasePool := (.node gPool5p24_pool24Part0049
    gPool5p24_pool24Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0052 : BasePool := (.node gPool5p24_pool24Part0048
    gPool5p24_pool24Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0053 : BasePool := (.leaf ⟨((-3655, 2690, 4730), (5110,
    3655, 1870), (-1870, 4730, -4135)),
    1, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0054 : BasePool := (.leaf ⟨((-695, -6110, -2270), (-790,
    2345, -6070), (6470, -370, -985)), 1, 0,
    2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0055 : BasePool := (.node gPool5p24_pool24Part0053
    gPool5p24_pool24Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0056 : BasePool := (.leaf ⟨((505, 4730, -4510), (770,
    -4535,
    -4670), (-6490, -170, -905)), 4, 0,
    17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0057 : BasePool := (.leaf ⟨((1323, -5340, 3564), (-36,
    -3645, -5448), (6420, 1080, -765)), 0, 2, 19,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0058 : BasePool := (.node gPool5p24_pool24Part0056
    gPool5p24_pool24Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0059 : BasePool := (.node gPool5p24_pool24Part0055
    gPool5p24_pool24Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0060 : BasePool := (.node gPool5p24_pool24Part0052
    gPool5p24_pool24Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0061 : BasePool := (.node gPool5p24_pool24Part0045
    gPool5p24_pool24Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0062 : BasePool := (.node gPool5p24_pool24Part0030
    gPool5p24_pool24Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0063 : BasePool := (.leaf ⟨((1755, -5832, 2424), (-4920,
    315, 4320),
    (-3960, -2976, -4293)), 0, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0064 : BasePool := (.leaf ⟨((3555, -3852, -3936), (2220,
    -3285, 5220),
    (-5040, -4164, -477)), 0, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0065 : BasePool := (.node gPool5p24_pool24Part0063
    gPool5p24_pool24Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0066 : BasePool := (.leaf ⟨((5355, -1116, 3612), (60,
    -6237,
    -2016),
    (3780, 1680, -5085)), 0, 5, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0067 : BasePool := (.leaf ⟨((-405, -180, 6540), (6420,
    1251,
    432), (-1260,
    6432, 99)), 0, 6, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0068 : BasePool := (.node gPool5p24_pool24Part0066
    gPool5p24_pool24Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0069 : BasePool := (.node gPool5p24_pool24Part0065
    gPool5p24_pool24Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0070 : BasePool := (.leaf ⟨((-3815, -4130, 3370), (-70,
    -4105, -5110),
    (5330, -3010, 2345)), 1, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0071 : BasePool := (.leaf ⟨((-55, -3730, 5390), (-5770,
    2585, 1730), (-3110,
    -4730, -3305)), 1, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0072 : BasePool := (.node gPool5p24_pool24Part0070
    gPool5p24_pool24Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0073 : BasePool := (.leaf ⟨((-2115, 3780, 4920), (3516,
    5013, -2340),
    (-5112, 1884, -3645)), 0, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0074 : BasePool := (.leaf ⟨((-1317, 5544, -3240), (6120,
    2085, 1080), (1944,
    -2808, -5595)), 0, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0075 : BasePool := (.node gPool5p24_pool24Part0073
    gPool5p24_pool24Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0076 : BasePool := (.node gPool5p24_pool24Part0072
    gPool5p24_pool24Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0077 : BasePool := (.node gPool5p24_pool24Part0069
    gPool5p24_pool24Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0078 : BasePool := (.leaf ⟨((21, -5940, -2772), (-5940,
    1155, -2520), (2772, 2520, -5379)), 0, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0079 : BasePool := (.leaf ⟨((-3645, -4920, 2340), (-5112,
    2115,
    -3516), (1884, -3780, -5013)), 0, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0080 : BasePool := (.node gPool5p24_pool24Part0078
    gPool5p24_pool24Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0081 : BasePool := (.leaf ⟨((-6165, 1020, 1980), (1188,
    6435, 384), (-1884, 720, -6237)), 0, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0082 : BasePool := (.leaf ⟨((-99, 1260, -6432), (6540,
    -405,
    -180), (-432, -6420, -1251)), 0, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0083 : BasePool := (.node gPool5p24_pool24Part0081
    gPool5p24_pool24Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0084 : BasePool := (.node gPool5p24_pool24Part0080
    gPool5p24_pool24Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0085 : BasePool := (.leaf ⟨((5085, 3780, 1680),
    (-3612, 5355, -1116), (-2016, -60, 6237)), 0, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0086 : BasePool := (.leaf ⟨((1707, 2700, -5724),
    (-5076, 4125, 432), (3780, 4320, 3165)), 0, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0087 : BasePool := (.node gPool5p24_pool24Part0085
    gPool5p24_pool24Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0088 : BasePool := (.leaf ⟨((-1557, -3780, -5124),
    (-924, -5085, 4032), (-6300, 1680, 675)), 0, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0089 : BasePool := (.leaf ⟨((6147, 1080, 2004), (-1896,
    -765, 6228), (1260, -6420, -405)), 0, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0090 : BasePool := (.node gPool5p24_pool24Part0088
    gPool5p24_pool24Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0091 : BasePool := (.node gPool5p24_pool24Part0087
    gPool5p24_pool24Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0092 : BasePool := (.node gPool5p24_pool24Part0084
    gPool5p24_pool24Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0093 : BasePool := (.node gPool5p24_pool24Part0077
    gPool5p24_pool24Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0094 : BasePool := (.leaf ⟨((3099, -5760, -432), (5760,
    3045, 720), (-432, -720, 6501)), 0, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0095 : BasePool := (.leaf ⟨((-5859,
    2880, -588), (-1680, -2205, 5940), (2412, 5460, 2709)), 0, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0096 : BasePool := (.node gPool5p24_pool24Part0094
    gPool5p24_pool24Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0097 : BasePool := (.leaf ⟨((6123,
    -2340, 36), (-36, -195, -6552), (2340, 6120, -195)), 0, 3, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0098 : BasePool := (.leaf ⟨((-315, 4920,
    4320), (1224, 4293, -4800), (-6432, 576, -1125)), 0, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0099 : BasePool := (.node gPool5p24_pool24Part0097
    gPool5p24_pool24Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0100 : BasePool := (.node gPool5p24_pool24Part0096
    gPool5p24_pool24Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0101 : BasePool := (.leaf ⟨((3747, -3996, -3600), (-4860,
    -4395, -180), (-2304, 2772, -5475)), 0, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0102 : BasePool := (.leaf ⟨((4515, 2880, -3780), (-4176,
    4893, -1260), (2268, 3276, 5205)), 0, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0103 : BasePool := (.node gPool5p24_pool24Part0101
    gPool5p24_pool24Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0104 : BasePool := (.leaf ⟨((4395, -4860, 180), (-3996,
    -3747, -3600), (2772, 2304, -5475)), 0, 4, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0105 : BasePool := (.leaf ⟨((-3285, 4908, 2844), (5580,
    2205, 2640), (1020, 3744, -5283)), 0, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0106 : BasePool := (.node gPool5p24_pool24Part0104
    gPool5p24_pool24Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0107 : BasePool := (.node gPool5p24_pool24Part0103
    gPool5p24_pool24Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0108 : BasePool := (.node gPool5p24_pool24Part0100
    gPool5p24_pool24Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0109 : BasePool := (.leaf ⟨((315, -5832, -2976), (-4920,
    1755, -3960), (4320, 2424, -4293)), 0, 5,
    20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0110 : BasePool := (.leaf ⟨((3435, -4356, -3492), (-1980,
    2883, -5544), (5220, 3960, 195)), 0, 6, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0111 : BasePool := (.node gPool5p24_pool24Part0109
    gPool5p24_pool24Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0112 : BasePool := (.leaf ⟨((4515, -1296, -4572), (4320,
    3747, 3204), (1980, -5220, 3435)), 0, 6, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0113 : BasePool := (.leaf ⟨((5355, 2316, -2988), (-3060,
    -387, -5784), (-2220, 6120, 765)), 0, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0114 : BasePool := (.node gPool5p24_pool24Part0112
    gPool5p24_pool24Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0115 : BasePool := (.node gPool5p24_pool24Part0111
    gPool5p24_pool24Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0116 : BasePool := (.leaf ⟨((-3645, 5220, -1560), (5340,
    3051, -2268), (-1080, -2532, -5949)), 0,
    6, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0117 : BasePool := (.leaf ⟨((55, -3110, 5770), (-6218,
    1801,
    1030), (-2074, -5482, -2935)), 1, 1, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0118 : BasePool := (.node gPool5p24_pool24Part0116
    gPool5p24_pool24Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0119 : BasePool := (.leaf ⟨((-5335, -3730, 770), (-3262,
    5159, 2390), (-1966, 1562, -6055)), 1, 1,
    14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0120 : BasePool := (.leaf ⟨((-4889, -2702, 3430), (770,
    4535, 4670), (-4298, 3886, -3065)), 1, 1, 20,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0121 : BasePool := (.node gPool5p24_pool24Part0119
    gPool5p24_pool24Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0122 : BasePool := (.node gPool5p24_pool24Part0118
    gPool5p24_pool24Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0123 : BasePool := (.node gPool5p24_pool24Part0115
    gPool5p24_pool24Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0124 : BasePool := (.node gPool5p24_pool24Part0108
    gPool5p24_pool24Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0125 : BasePool := (.node gPool5p24_pool24Part0093
    gPool5p24_pool24Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0126 : BasePool := (.node gPool5p24_pool24Part0062
    gPool5p24_pool24Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0127 : BasePool := (.leaf ⟨((-985, -370, 6470), (1826,
    -6295, -82), (6218, 1790, 1049)), 1, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0128 : BasePool := (.leaf ⟨((-1175, 4570, -4550), (2506,
    4585,
    3958), (5942, -1030, -2569)), 1, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0129 : BasePool := (.node gPool5p24_pool24Part0127
    gPool5p24_pool24Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0130 : BasePool := (.leaf ⟨((2519, -5530, -2458), (3242,
    -1015, 5606), (-5110, -3370, 2345)), 1, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0131 : BasePool := (.leaf ⟨((5321, -2830, -2578), (3022,
    5815,
    -146), (2350, -1070, 6025)), 1, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0132 : BasePool := (.node gPool5p24_pool24Part0130
    gPool5p24_pool24Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0133 : BasePool := (.node gPool5p24_pool24Part0129
    gPool5p24_pool24Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0134 : BasePool := (.leaf ⟨((-1225, -6070, 2150),
    (-2954, -1415, -5678), (5722, -2030, -2471)), 1, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0135 : BasePool := (.leaf ⟨((4105, -4130, 3010),
    (-4046, -4985, -1322), (3122, -1030, -5671)), 1, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0136 : BasePool := (.node gPool5p24_pool24Part0134
    gPool5p24_pool24Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0137 : BasePool := (.leaf ⟨((-1591, -1762,
    6110), (-6350, 775, -1430), (-338, -6266, -1895)), 1, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0138 : BasePool := (.leaf ⟨((3767, -4606, 2750),
    (-1694, 2167, 5950), (-5090, -4130, 55)), 1, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0139 : BasePool := (.node gPool5p24_pool24Part0137
    gPool5p24_pool24Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0140 : BasePool := (.node gPool5p24_pool24Part0136
    gPool5p24_pool24Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0141 : BasePool := (.node gPool5p24_pool24Part0133
    gPool5p24_pool24Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0142 : BasePool := (.leaf ⟨((-2951, 1918, 5530), (-5390,
    -3305, -1730), (2282, -5326, 3065)), 1, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0143 : BasePool := (.leaf ⟨((-1625, -6050, 1930), (-5122,
    71, -4090), (3754, -2522, -4745)), 1, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0144 : BasePool := (.node gPool5p24_pool24Part0142
    gPool5p24_pool24Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0145 : BasePool := (.leaf ⟨((-2695, 5090, -3130), (2450,
    4073, 4514), (5450, 686, -3577)), 1, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0146 : BasePool := (.leaf ⟨((905, 806, -6442), (170,
    -6505,
    -790), (-6490, -58, -919)), 1, 5, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0147 : BasePool := (.node gPool5p24_pool24Part0145
    gPool5p24_pool24Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0148 : BasePool := (.node gPool5p24_pool24Part0144
    gPool5p24_pool24Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0149 : BasePool := (.leaf ⟨((455, -526, 6518), (-6430,
    -1225, 350), (1190, -6418, -601)), 1, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0150 : BasePool := (.leaf ⟨((4055, -4090, -3130), (-3050,
    1303, -5654), (4150, 4954, -1097)), 1, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0151 : BasePool := (.node gPool5p24_pool24Part0149
    gPool5p24_pool24Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0152 : BasePool := (.leaf ⟨((-3575, -5486, -302), (-4430,
    2665, 4030), (-3250, 2402, -5161)), 1, 6, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0153 : BasePool := (.leaf ⟨((3305, -5350, 1850), (-4310,
    -3767, -3194), (3670, 394, -5417)), 1, 6, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0154 : BasePool := (.node gPool5p24_pool24Part0152
    gPool5p24_pool24Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0155 : BasePool := (.node gPool5p24_pool24Part0151
    gPool5p24_pool24Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0156 : BasePool := (.node gPool5p24_pool24Part0148
    gPool5p24_pool24Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0157 : BasePool := (.node gPool5p24_pool24Part0141
    gPool5p24_pool24Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0158 : BasePool := (.leaf ⟨((-1735, -6230, -1070), (1478,
    679, -6350), (6146, -1922,
    1225)), 4, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0159 : BasePool := (.leaf ⟨((-2633, -5794, -1570), (5294,
    -1433, -3590), (2830, -2710,
    5255)), 4, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0160 : BasePool := (.node gPool5p24_pool24Part0158
    gPool5p24_pool24Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0161 : BasePool := (.leaf ⟨((-5575, 3430, -350), (2954,
    5095, 2878), (1778, 2290,
    -5879)), 4, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0162 : BasePool := (.leaf ⟨((-1097, -4954, -4150),
    (-5654,
    -1303, 3050), (-3130, 4090,
    -4055)), 4, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0163 : BasePool := (.node gPool5p24_pool24Part0161
    gPool5p24_pool24Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0164 : BasePool := (.node gPool5p24_pool24Part0160
    gPool5p24_pool24Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0165 : BasePool := (.leaf ⟨((-5335, -3470, 1570), (142,
    2519, 6050),
    (-3806, 4958, -1975)), 4, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0166 : BasePool := (.leaf ⟨((-55, -4130, -5090), (-5950,
    2167, -1694),
    (2750, 4606, -3767)), 4, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0167 : BasePool := (.node gPool5p24_pool24Part0165
    gPool5p24_pool24Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0168 : BasePool := (.leaf ⟨((3655, 4730, 2690), (5210,
    -3977, -86),
    (1570, 2186, -5977)), 4, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0169 : BasePool := (.leaf ⟨((3815, 4858, 2194), (1030,
    -3319, 5558), (5230,
    -2890, -2695)), 4, 5, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0170 : BasePool := (.node gPool5p24_pool24Part0168
    gPool5p24_pool24Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0171 : BasePool := (.node gPool5p24_pool24Part0167
    gPool5p24_pool24Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0172 : BasePool := (.node gPool5p24_pool24Part0164
    gPool5p24_pool24Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0173 : BasePool := (.leaf ⟨((3655, -2170, -4990), (5110,
    -697, 4046), (-1870, -6146, 1303)), 4, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0174 : BasePool := (.leaf ⟨((-675, 6300, 1680), (6300,
    195,
    1800), (1680, 1800, -6075)), 0, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0175 : BasePool := (.node gPool5p24_pool24Part0173
    gPool5p24_pool24Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0176 : BasePool := (.leaf ⟨((-5795, 2128, -2204), (-3040,
    -4579, 3572), (-380, 4180, 5035)), 1, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0177 : BasePool := (.leaf ⟨((-3141, -5112, 2640), (-4488,
    4059,
    2520), (-3600, -600, -5445)), 0, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0178 : BasePool := (.node gPool5p24_pool24Part0176
    gPool5p24_pool24Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0179 : BasePool := (.node gPool5p24_pool24Part0175
    gPool5p24_pool24Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0180 : BasePool := (.leaf ⟨((-3065, -1730, 5530),
    (-3682, -4249, -3370), (4474, -4682, 1015)), 1, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0181 : BasePool := (.leaf ⟨((3843, -5076, 1560),
    (-2220, -3285, -5220), (4824, 2532, -3645)), 0, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0182 : BasePool := (.node gPool5p24_pool24Part0180
    gPool5p24_pool24Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0183 : BasePool := (.leaf ⟨((3285, -2220,
    5220), (-5076, -3843, 1560), (2532, -4824, -3645)), 0, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0184 : BasePool := (.leaf ⟨((4923, 4320, 264),
    (3936, -4635, 2448), (1800, -1680, -6075)), 0, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0185 : BasePool := (.node gPool5p24_pool24Part0183
    gPool5p24_pool24Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0186 : BasePool := (.node gPool5p24_pool24Part0182
    gPool5p24_pool24Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0187 : BasePool := (.node gPool5p24_pool24Part0179
    gPool5p24_pool24Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0188 : BasePool := (.node gPool5p24_pool24Part0172
    gPool5p24_pool24Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0189 : BasePool := (.node gPool5p24_pool24Part0157
    gPool5p24_pool24Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0190 : BasePool := (.leaf ⟨((-3747, -3204, -4320),
    (-5220,
    3435, 1980), (1296, 4572, -4515)), 0, 4, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0191 : BasePool := (.leaf ⟨((1323, 36, -6420), (5340,
    -3645,
    1080), (-3564, -5448, -765)), 0, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0192 : BasePool := (.node gPool5p24_pool24Part0190
    gPool5p24_pool24Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0193 : BasePool := (.leaf ⟨((3645, 1884, -5112), (2340,
    5013, 3516), (4920, -3780, 2115)), 0, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0194 : BasePool := (.leaf ⟨((695, -790, 6470), (5482,
    -3449,
    -1010), (3526, 5518, 295)), 1, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0195 : BasePool := (.node gPool5p24_pool24Part0193
    gPool5p24_pool24Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0196 : BasePool := (.node gPool5p24_pool24Part0192
    gPool5p24_pool24Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0197 : BasePool := (.leaf ⟨((-1129, -1510, 6278), (-778,
    -6295, -1654), (6410, -1030, 905)), 1, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0198 : BasePool := (.leaf ⟨((3305, 4970, -2710), (2534,
    -4105, -4438), (-5062, 1190, -3991)), 1, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0199 : BasePool := (.node gPool5p24_pool24Part0197
    gPool5p24_pool24Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0200 : BasePool := (.leaf ⟨((-6119, 1930, 1342), (58,
    3865,
    -5294), (-2350, -4930, -3625)), 1, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0201 : BasePool := (.leaf ⟨((-4583, 394, -4670), (-4394,
    -2633, 4090), (-1630, 5990, 2105)), 1, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0202 : BasePool := (.node gPool5p24_pool24Part0200
    gPool5p24_pool24Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0203 : BasePool := (.node gPool5p24_pool24Part0199
    gPool5p24_pool24Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0204 : BasePool := (.node gPool5p24_pool24Part0196
    gPool5p24_pool24Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0205 : BasePool := (.leaf ⟨((4151, -1018, 4970), (4150,
    4375, -2570), (-2918, 4774, 3415)),
    1, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0206 : BasePool := (.leaf ⟨((3415, -5570, -530), (-5038,
    -2791, -3130), (2434, 2038, -5735)), 1,
    4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0207 : BasePool := (.node gPool5p24_pool24Part0205
    gPool5p24_pool24Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0208 : BasePool := (.leaf ⟨((-41, 2038, -6230), (470,
    6215,
    2030), (6538, -434, -185)), 1, 4,
    19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0209 : BasePool := (.leaf ⟨((1735, -1478, -6146), (-6230,
    679, -1922), (1070, 6350, -1225)), 1, 6, 13,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0210 : BasePool := (.node gPool5p24_pool24Part0208
    gPool5p24_pool24Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0211 : BasePool := (.node gPool5p24_pool24Part0207
    gPool5p24_pool24Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0212 : BasePool := (.leaf ⟨((-4345, 314, 4898), (-3530,
    4345, -3410), (-3410, -4898,
    -2711)), 1, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0213 : BasePool := (.leaf ⟨((-4375, -2570, 4150), (-2314,
    -3815, -4802), (4298, -4670,
    1639)), 4, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0214 : BasePool := (.node gPool5p24_pool24Part0212
    gPool5p24_pool24Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0215 : BasePool := (.leaf ⟨((425, 1930, 6250), (-5066,
    -3865, 1538), (4138, -4930,
    1241)), 4, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0216 : BasePool := (.leaf ⟨((-985, -2270, 6070), (-4178,
    -4471, -2350), (4954, -4222,
    -775)), 4, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0217 : BasePool := (.node gPool5p24_pool24Part0215
    gPool5p24_pool24Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0218 : BasePool := (.node gPool5p24_pool24Part0214
    gPool5p24_pool24Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0219 : BasePool := (.node gPool5p24_pool24Part0211
    gPool5p24_pool24Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0220 : BasePool := (.node gPool5p24_pool24Part0204
    gPool5p24_pool24Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0221 : BasePool := (.leaf ⟨((3285, -1020, -5580), (2220,
    6165, 180), (5220, -1980, 3435)), 0, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0222 : BasePool := (.leaf ⟨((4327, 610, -4886), (-2030,
    -5705,
    -2510), (-4486, 3170, -3577)), 1, 3, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0223 : BasePool := (.node gPool5p24_pool24Part0221
    gPool5p24_pool24Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0224 : BasePool := (.leaf ⟨((3771, 600, 5328), (3240,
    -5445, -1680), (4272, 3600, -3429)), 0, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0225 : BasePool := (.leaf ⟨((-1337, 6334, 1030), (-5134,
    -1687, 3710), (3850, -50, 5305)), 1, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0226 : BasePool := (.node gPool5p24_pool24Part0224
    gPool5p24_pool24Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0227 : BasePool := (.node gPool5p24_pool24Part0223
    gPool5p24_pool24Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0228 : BasePool := (.leaf ⟨((3481, 1030, 5458),
    (5542, -215, -3494), (-370, 6470, -985)), 1, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0229 : BasePool := (.leaf ⟨((4759, 4438, 790), (2150,
    -1225, -6070), (-3962, 4666, -2345)), 1, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0230 : BasePool := (.node gPool5p24_pool24Part0228
    gPool5p24_pool24Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0231 : BasePool := (.leaf ⟨((-5465, 202, -3614),
    (1030, 6361, -1202), (3470, -1570, -5335)), 1, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0232 : BasePool := (.leaf ⟨((5767, -250, -3106), (3110,
    55, 5770), (-194, -6550, 167)), 4, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0233 : BasePool := (.node gPool5p24_pool24Part0231
    gPool5p24_pool24Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0234 : BasePool := (.node gPool5p24_pool24Part0230
    gPool5p24_pool24Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0235 : BasePool := (.node gPool5p24_pool24Part0227
    gPool5p24_pool24Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0236 : BasePool := (.leaf ⟨((-4163, 2116,
    4600), (-5060, -1955, -3680), (184, -5888, 2875)), 1, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0237 : BasePool := (.leaf ⟨((2755, -5320, 2660),
    (-1064, -3325, -5548), (5852, 1900, -2261)), 4, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0238 : BasePool := (.node gPool5p24_pool24Part0236
    gPool5p24_pool24Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0239 : BasePool := (.leaf ⟨((2853, 5880, 504),
    (504, 315, -6528), (-5880, 2880, -315)), 0, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0240 : BasePool := (.leaf ⟨((315, 1344, 6408), (2880,
    5733, -1344), (-5880, 2880, -315)), 0, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0241 : BasePool := (.node gPool5p24_pool24Part0239
    gPool5p24_pool24Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0242 : BasePool := (.node gPool5p24_pool24Part0238
    gPool5p24_pool24Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0243 : BasePool := (.leaf ⟨((-5635, 920,
    -3220), (-3128, 805, 5704), (1196, 6440, -253)), 1, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0244 : BasePool := (.leaf ⟨((2667, 3780, 4644),
    (4644, -4515, 1008), (3780, 2880, -4515)), 0, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0245 : BasePool := (.node gPool5p24_pool24Part0243
    gPool5p24_pool24Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0246 : BasePool := (.leaf ⟨((-6237, -60, 2016),
    (1116, 5355, 3612), (-1680, 3780, -5085)), 0, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0247 : BasePool := (.leaf ⟨((-6089, 2302, -770), (350,
    -1225, -6430), (-2402, -6014, 1015)), 1, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0248 : BasePool := (.node gPool5p24_pool24Part0246
    gPool5p24_pool24Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0249 : BasePool := (.node gPool5p24_pool24Part0245
    gPool5p24_pool24Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0250 : BasePool := (.node gPool5p24_pool24Part0242
    gPool5p24_pool24Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0251 : BasePool := (.node gPool5p24_pool24Part0235
    gPool5p24_pool24Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0252 : BasePool := (.node gPool5p24_pool24Part0220
    gPool5p24_pool24Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0253 : BasePool := (.node gPool5p24_pool24Part0189
    gPool5p24_pool24Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0254 : BasePool := (.node gPool5p24_pool24Part0126
    gPool5p24_pool24Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0255 : BasePool := (.leaf ⟨((-6265, -1030, -1630), (1498,
    -6089, -1910), (-1214, -2198, 6055)), 1,
    4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0256 : BasePool := (.leaf ⟨((-6265, 1214, -1498), (-1630,
    -6055, 1910), (-1030, 2198, 6089)), 1, 5,
    19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0257 : BasePool := (.node gPool5p24_pool24Part0255
    gPool5p24_pool24Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0258 : BasePool := (.leaf ⟨((-5929, -2030, -1922), (2078,
    -6215, 154), (-1870, -470, 6265)), 4,
    2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0259 : BasePool := (.leaf ⟨((3065, -3386, 4702), (1370,
    -4745, -4310), (5630, 2998, -1511)), 4, 5,
    16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0260 : BasePool := (.node gPool5p24_pool24Part0258
    gPool5p24_pool24Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0261 : BasePool := (.node gPool5p24_pool24Part0257
    gPool5p24_pool24Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0262 : BasePool := (.leaf ⟨((1449, -1518, 6210), (-3450,
    5175, 2070), (-5382, -3726,
    345)), 0, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0263 : BasePool := (.leaf ⟨((-1449, -3450, 5382), (-1518,
    -5175, -3726), (6210, -2070,
    345)), 0, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0264 : BasePool := (.node gPool5p24_pool24Part0262
    gPool5p24_pool24Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0265 : BasePool := (.leaf ⟨((1449, 6210, 1518), (-5382,
    345,
    3726), (3450, -2070,
    5175)), 0, 3, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0266 : BasePool := (.leaf ⟨((-1863, -966, -6210), (5934,
    1863, -2070), (2070, -6210, 345)),
    0, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0267 : BasePool := (.node gPool5p24_pool24Part0265
    gPool5p24_pool24Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0268 : BasePool := (.node gPool5p24_pool24Part0264
    gPool5p24_pool24Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0269 : BasePool := (.node gPool5p24_pool24Part0261
    gPool5p24_pool24Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0270 : BasePool := (.leaf ⟨((345, -2070, 6210), (3726,
    5175,
    1518), (-5382,
    3450, 1449)), 0, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0271 : BasePool := (.leaf ⟨((345, 2070, -6210), (-3726,
    5175, 1518), (5382, 3450,
    1449)), 0, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0272 : BasePool := (.node gPool5p24_pool24Part0270
    gPool5p24_pool24Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0273 : BasePool := (.leaf ⟨((-1863, -2070, 5934), (6210,
    345, 2070), (-966, 6210,
    1863)), 0, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0274 : BasePool := (.leaf ⟨((2645, 5980, -460), (5612,
    -2645, -2116), (-2116, 460, -6187)),
    3, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0275 : BasePool := (.node gPool5p24_pool24Part0273
    gPool5p24_pool24Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0276 : BasePool := (.node gPool5p24_pool24Part0272
    gPool5p24_pool24Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0277 : BasePool := (.leaf ⟨((1219, -2392, 5980), (2392,
    5819, 1840), (-5980, 1840,
    1955)), 3, 4, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0278 : BasePool := (.leaf ⟨((4761, -3450, 2898), (4002,
    5175, -414), (-2070, 2070, 5865)),
    0, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0279 : BasePool := (.node gPool5p24_pool24Part0277
    gPool5p24_pool24Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0280 : BasePool := (.leaf ⟨((-4117, 644, -5060), (3220,
    -4715, -3220), (-3956, -4508,
    2645)), 2, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0281 : BasePool := (.leaf ⟨((2645, -5980, 460), (-5612,
    -2645, -2116), (2116, 460, -6187)),
    2, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0282 : BasePool := (.node gPool5p24_pool24Part0280
    gPool5p24_pool24Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0283 : BasePool := (.node gPool5p24_pool24Part0279
    gPool5p24_pool24Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0284 : BasePool := (.node gPool5p24_pool24Part0276
    gPool5p24_pool24Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0285 : BasePool := (.node gPool5p24_pool24Part0269
    gPool5p24_pool24Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0286 : BasePool := (.leaf ⟨((-4715, 3220, -3220), (4508,
    2645,
    -3956), (-644, -5060, -4117)), 2, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0287 : BasePool := (.leaf ⟨((3197, -4600, -3404), (5704,
    2875,
    1472), (460, -3680, 5405)), 2, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0288 : BasePool := (.node gPool5p24_pool24Part0286
    gPool5p24_pool24Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0289 : BasePool := (.leaf ⟨((4117, 5060, -644), (3956,
    -2645,
    4508), (3220, -3220, -4715)), 3, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0290 : BasePool := (.leaf ⟨((-2261, -5548, 2660), (-1900,
    3325, 5320),
    (-5852, 1064, -2755)), 4, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0291 : BasePool := (.node gPool5p24_pool24Part0289
    gPool5p24_pool24Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0292 : BasePool := (.node gPool5p24_pool24Part0288
    gPool5p24_pool24Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0293 : BasePool := (.leaf ⟨((-3325, -3800, 4180), (1672,
    3971, 4940), (-5396, 3572, -1045)), 4, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0294 : BasePool := (.leaf ⟨((-405, -6540, 180), (4380,
    -405,
    -4860), (4860, -180, 4395)), 0, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0295 : BasePool := (.node gPool5p24_pool24Part0293
    gPool5p24_pool24Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0296 : BasePool := (.leaf ⟨((805, 4600, -4600), (6440,
    -1219,
    -92), (-920, -4508, -4669)), 2, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0297 : BasePool := (.leaf ⟨((5035, 4180, 380), (-3572,
    4579,
    -3040),
    (-2204, 2128, 5795)), 2, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0298 : BasePool := (.node gPool5p24_pool24Part0296
    gPool5p24_pool24Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0299 : BasePool := (.node gPool5p24_pool24Part0295
    gPool5p24_pool24Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0300 : BasePool := (.node gPool5p24_pool24Part0292
    gPool5p24_pool24Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0301 : BasePool := (.leaf ⟨((323, 6536, -380),
    (-1064, -323, -6460), (-6460, 380, 1045)), 2, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0302 : BasePool := (.leaf ⟨((805, -920, 6440), (-4600,
    -4669, -92), (4600, -4508, -1219)), 2, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0303 : BasePool := (.node gPool5p24_pool24Part0301
    gPool5p24_pool24Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0304 : BasePool := (.leaf ⟨((-315, -2880, 5880),
    (-4320, 4515, 1980), (-4920, -3780, -2115)), 0, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0305 : BasePool := (.leaf ⟨((-5085, 3780, 1680),
    (-3780, -3165, -4320), (-1680, -4320, 4635)), 0, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0306 : BasePool := (.node gPool5p24_pool24Part0304
    gPool5p24_pool24Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0307 : BasePool := (.node gPool5p24_pool24Part0303
    gPool5p24_pool24Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0308 : BasePool := (.leaf ⟨((-3045,
    -5760, 720), (2880, -2205, -5460), (5040, -2220, 3555)), 0, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0309 : BasePool := (.leaf ⟨((5635, -3220,
    920), (-1196, -253, 6440), (-3128, -5704, -805)), 4, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0310 : BasePool := (.node gPool5p24_pool24Part0308
    gPool5p24_pool24Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0311 : BasePool := (.leaf ⟨((475, 5320,
    3800), (-1976, -3515, 5168), (6232, -1520, 1349)), 2, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0312 : BasePool := (.leaf ⟨((475, -5320, -3800),
    (1976, -3515, 5168), (-6232, -1520, 1349)), 3, 2, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0313 : BasePool := (.node gPool5p24_pool24Part0311
    gPool5p24_pool24Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0314 : BasePool := (.node gPool5p24_pool24Part0310
    gPool5p24_pool24Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0315 : BasePool := (.node gPool5p24_pool24Part0307
    gPool5p24_pool24Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0316 : BasePool := (.node gPool5p24_pool24Part0300
    gPool5p24_pool24Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0317 : BasePool := (.node gPool5p24_pool24Part0285
    gPool5p24_pool24Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0318 : BasePool := (.leaf ⟨((195, -6300, -1800), (-6300,
    -675, 1680), (-1800, 1680, -6075)), 0, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0319 : BasePool := (.leaf ⟨((3285, -2220, 5220), (1020,
    6165, 1980), (-5580, -180, 3435)), 0, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0320 : BasePool := (.node gPool5p24_pool24Part0318
    gPool5p24_pool24Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0321 : BasePool := (.leaf ⟨((765, 2220, -6120), (6420,
    765,
    1080), (1080, -6120, -2085)), 0, 0, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0322 : BasePool := (.leaf ⟨((-2115, -6120, -1020),
    (-6120,
    2235, -720), (1020, 720, -6435)), 0, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0323 : BasePool := (.node gPool5p24_pool24Part0321
    gPool5p24_pool24Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0324 : BasePool := (.node gPool5p24_pool24Part0320
    gPool5p24_pool24Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0325 : BasePool := (.leaf ⟨((-1155, -3240, 5580), (-2520,
    5445, 2640), (-5940, -1680, -2205)), 0, 0, 13,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0326 : BasePool := (.leaf ⟨((2235, 6120, -720), (6120,
    -2115, 1020), (720, -1020, -6435)), 0, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0327 : BasePool := (.node gPool5p24_pool24Part0325
    gPool5p24_pool24Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0328 : BasePool := (.leaf ⟨((-6165, 1980, -1020), (180,
    3435, 5580), (2220, 5220, -3285)), 0, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0329 : BasePool := (.leaf ⟨((3555, -5040, -2220), (720,
    3045, -5760), (5460, 2880, 2205)), 0, 0, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0330 : BasePool := (.node gPool5p24_pool24Part0328
    gPool5p24_pool24Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0331 : BasePool := (.node gPool5p24_pool24Part0327
    gPool5p24_pool24Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0332 : BasePool := (.node gPool5p24_pool24Part0324
    gPool5p24_pool24Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0333 : BasePool := (.leaf ⟨((4635, -4320, 1680), (4320,
    3165, -3780), (1680, 3780, 5085)),
    0, 0, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0334 : BasePool := (.leaf ⟨((-425, 6350, 1570), (1930,
    1625,
    -6050), (-6250, 70, -1975)), 3, 0, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0335 : BasePool := (.node gPool5p24_pool24Part0333
    gPool5p24_pool24Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0336 : BasePool := (.leaf ⟨((1895, 1030, -6190), (1870,
    -6265, -470), (-5990, -1630, -2105)), 3, 0,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0337 : BasePool := (.leaf ⟨((-1655, -4690, 4270), (-1190,
    -4105, -4970), (6230, -2030, 185)), 3, 0, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0338 : BasePool := (.node gPool5p24_pool24Part0336
    gPool5p24_pool24Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0339 : BasePool := (.node gPool5p24_pool24Part0335
    gPool5p24_pool24Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0340 : BasePool := (.leaf ⟨((3435, 5220, -1980), (-5580,
    3285, -1020), (180, 2220, 6165)),
    0, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0341 : BasePool := (.leaf ⟨((-2695, -5830, -1310),
    (-4430,
    985, 4730), (-4010, 2830, -4345)), 2, 0,
    1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0342 : BasePool := (.node gPool5p24_pool24Part0340
    gPool5p24_pool24Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0343 : BasePool := (.leaf ⟨((3065, 5630, -1370), (5530,
    -3305, -1210), (-1730, -590, -6295)), 2,
    0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0344 : BasePool := (.leaf ⟨((985, 2830, -5830), (4730,
    -4345, -1310), (-4430, -4010, -2695)), 2, 0, 4,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0345 : BasePool := (.node gPool5p24_pool24Part0343
    gPool5p24_pool24Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0346 : BasePool := (.node gPool5p24_pool24Part0342
    gPool5p24_pool24Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0347 : BasePool := (.node gPool5p24_pool24Part0339
    gPool5p24_pool24Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0348 : BasePool := (.node gPool5p24_pool24Part0332
    gPool5p24_pool24Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0349 : BasePool := (.leaf ⟨((2455, 2770, -5410), (6070,
    -1415, 2030), (-310,
    -5770, -3095)), 2, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0350 : BasePool := (.leaf ⟨((695, 5990, -2570), (3890,
    -2455, -4670), (-5230, -1030,
    -3815)), 2, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0351 : BasePool := (.node gPool5p24_pool24Part0349
    gPool5p24_pool24Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0352 : BasePool := (.leaf ⟨((-775, -6070, 2350), (-6350,
    1225, 1070), (-1430,
    -2150, -6025)), 2, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0353 : BasePool := (.leaf ⟨((295, -6530, -490), (-6470,
    -215, -1030), (1010, 530,
    -6455)), 2, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0354 : BasePool := (.node gPool5p24_pool24Part0352
    gPool5p24_pool24Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0355 : BasePool := (.node gPool5p24_pool24Part0351
    gPool5p24_pool24Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0356 : BasePool := (.leaf ⟨((2455, -2770, 5410), (-6070,
    -1415, 2030),
    (310, -5770, -3095)), 3, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0357 : BasePool := (.leaf ⟨((1415, 6070, 2030), (-2770,
    2455, -5410), (-5770,
    310, 3095)), 3, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0358 : BasePool := (.node gPool5p24_pool24Part0356
    gPool5p24_pool24Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0359 : BasePool := (.leaf ⟨((5305, -3850, -50), (2350,
    3305,
    -5150), (3050,
    4150, 4055)), 3, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0360 : BasePool := (.leaf ⟨((6055, -2290, 1030), (-1910,
    -2455, 5770), (-1630,
    -5630, -2935)), 3, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0361 : BasePool := (.node gPool5p24_pool24Part0359
    gPool5p24_pool24Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0362 : BasePool := (.node gPool5p24_pool24Part0358
    gPool5p24_pool24Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0363 : BasePool := (.node gPool5p24_pool24Part0355
    gPool5p24_pool24Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0364 : BasePool := (.leaf ⟨((1945, 350, 6250), (-5350,
    -3305, 1850), (3250, -5650, -695)), 3, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0365 : BasePool := (.leaf ⟨((1225, -5450, -3430), (6430,
    1225,
    350), (350, -3430, 5575)), 2, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0366 : BasePool := (.node gPool5p24_pool24Part0364
    gPool5p24_pool24Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0367 : BasePool := (.leaf ⟨((-2455, -5410, 2770), (310,
    -3095,
    -5770), (6070, -2030, 1415)), 2, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0368 : BasePool := (.leaf ⟨((-4825, 4430, 250), (4150,
    4375,
    2570),
    (1570, 2050, -6025)), 2, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0369 : BasePool := (.node gPool5p24_pool24Part0367
    gPool5p24_pool24Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0370 : BasePool := (.node gPool5p24_pool24Part0366
    gPool5p24_pool24Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0371 : BasePool := (.leaf ⟨((1625, 6050, 1930), (-70,
    -1975,
    6250), (6350, -1570, -425)), 2, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0372 : BasePool := (.leaf ⟨((-5815, 2330, 1930), (1070,
    5495, -3410),
    (-2830, -2710, -5255)), 2, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0373 : BasePool := (.node gPool5p24_pool24Part0371
    gPool5p24_pool24Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0374 : BasePool := (.leaf ⟨((3305, -1010, 5570), (-2710,
    -5945,
    530), (4970, -2570, -3415)), 3, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0375 : BasePool := (.leaf ⟨((3865, -3130, 4270), (-4930,
    -4055, 1490),
    (1930, -4090, -4745)), 3, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0376 : BasePool := (.node gPool5p24_pool24Part0374
    gPool5p24_pool24Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0377 : BasePool := (.node gPool5p24_pool24Part0373
    gPool5p24_pool24Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0378 : BasePool := (.node gPool5p24_pool24Part0370
    gPool5p24_pool24Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0379 : BasePool := (.node gPool5p24_pool24Part0363
    gPool5p24_pool24Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0380 : BasePool := (.node gPool5p24_pool24Part0348
    gPool5p24_pool24Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0381 : BasePool := (.node gPool5p24_pool24Part0317
    gPool5p24_pool24Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0382 : BasePool := (.leaf ⟨((5705, -2510, 2030), (2390,
    6055, 770), (-2170, 70, 6185)), 3, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0383 : BasePool := (.leaf ⟨((6295,
    -1510, 1030), (1790, 4345, -4570), (370, 4670, 4585)), 3, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0384 : BasePool := (.node gPool5p24_pool24Part0382
    gPool5p24_pool24Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0385 : BasePool := (.leaf ⟨((-5335,
    2170, 3130), (1570, -3655, 5210), (3470, 4990, 2455)), 4, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0386 : BasePool := (.leaf ⟨((-425, -6350,
    -1570), (-1930, 1625, -6050), (6250, 70, -1975)), 2, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0387 : BasePool := (.node gPool5p24_pool24Part0385
    gPool5p24_pool24Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0388 : BasePool := (.node gPool5p24_pool24Part0384
    gPool5p24_pool24Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0389 : BasePool := (.leaf ⟨((3625, 2350, -4930), (3430,
    3625, 4250), (4250, -4930, 775)), 2, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0390 : BasePool := (.leaf ⟨((1945,
    3250, -5350), (-6250, 695, -1850), (-350, 5650, 3305)), 2, 0, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0391 : BasePool := (.node gPool5p24_pool24Part0389
    gPool5p24_pool24Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0392 : BasePool := (.leaf ⟨((4375,
    -4150, -2570), (-4430, -4825, 250), (-2050, 1570, -6025)), 3, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0393 : BasePool := (.leaf ⟨((2855, -5810,
    -1030), (5210, 1945, 3470), (-2770, -2330, 5465)), 3, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0394 : BasePool := (.node gPool5p24_pool24Part0392
    gPool5p24_pool24Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0395 : BasePool := (.node gPool5p24_pool24Part0391
    gPool5p24_pool24Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0396 : BasePool := (.node gPool5p24_pool24Part0388
    gPool5p24_pool24Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0397 : BasePool := (.leaf ⟨((-4055, 5150, -50), (4150,
    3305,
    3850), (3050, 2350, -5305)), 3, 0, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0398 : BasePool := (.leaf ⟨((4105, -5110, -70), (3010,
    2345,
    5330), (-4130, -3370, 3815)), 4, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0399 : BasePool := (.node gPool5p24_pool24Part0397
    gPool5p24_pool24Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0400 : BasePool := (.leaf ⟨((-6265, 1870, -470), (1030,
    1895, -6190), (-1630, -5990, -2105)), 4, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0401 : BasePool := (.leaf ⟨((695, -6470, 790), (2270,
    985,
    6070), (-6110, -370, 2345)), 4, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0402 : BasePool := (.node gPool5p24_pool24Part0400
    gPool5p24_pool24Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0403 : BasePool := (.node gPool5p24_pool24Part0399
    gPool5p24_pool24Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0404 : BasePool := (.leaf ⟨((-1175, 4550, -4570), (5570,
    -1625, -3050), (-3250, -4430, -3575)), 4, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0405 : BasePool := (.leaf ⟨((-1945, -6230, 610), (4030,
    -1735, -4870), (4790, -1070, 4345)), 4, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0406 : BasePool := (.node gPool5p24_pool24Part0404
    gPool5p24_pool24Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0407 : BasePool := (.leaf ⟨((-905, -6490, 170), (4510,
    -505,
    4730), (-4670, 770, 4535)), 4, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0408 : BasePool := (.leaf ⟨((-5305, 2350, -3050), (3850,
    3305, -4150), (50, -5150, -4055)), 4, 0, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0409 : BasePool := (.node gPool5p24_pool24Part0407
    gPool5p24_pool24Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0410 : BasePool := (.node gPool5p24_pool24Part0406
    gPool5p24_pool24Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0411 : BasePool := (.node gPool5p24_pool24Part0403
    gPool5p24_pool24Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0412 : BasePool := (.node gPool5p24_pool24Part0396
    gPool5p24_pool24Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0413 : BasePool := (.leaf ⟨((2455, -2290, 5630), (-1910,
    -6055, -1630), (5770, -1030,
    -2935)), 4, 0, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0414 : BasePool := (.leaf ⟨((1251, 2868, -5760), (5868,
    1899, 2220), (2640, -5580,
    -2205)), 0, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0415 : BasePool := (.node gPool5p24_pool24Part0413
    gPool5p24_pool24Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0416 : BasePool := (.leaf ⟨((-4893, 3276, 2880), (1260,
    5205, -3780), (-4176,
    -2268, -4515)), 0, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0417 : BasePool := (.leaf ⟨((-2493, 1476, -5880), (1020,
    -6165, -1980), (-5976,
    -1668, 2115)), 0, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0418 : BasePool := (.node gPool5p24_pool24Part0416
    gPool5p24_pool24Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0419 : BasePool := (.node gPool5p24_pool24Part0415
    gPool5p24_pool24Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0420 : BasePool := (.leaf ⟨((-2667, -5940, 756), (-756,
    1155, 6408),
    (-5940, 2520, -1155)), 0, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0421 : BasePool := (.leaf ⟨((1323, 6420, 36), (3564,
    -765,
    5448), (5340,
    -1080, -3645)), 0, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0422 : BasePool := (.node gPool5p24_pool24Part0420
    gPool5p24_pool24Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0423 : BasePool := (.leaf ⟨((1251, -180, 6432), (-6420,
    405,
    1260), (-432,
    -6540, -99)), 0, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0424 : BasePool := (.leaf ⟨((981, -2700, 5892), (5460,
    3555,
    720), (-3492, 4800,
    2781)), 0, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0425 : BasePool := (.node gPool5p24_pool24Part0423
    gPool5p24_pool24Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0426 : BasePool := (.node gPool5p24_pool24Part0422
    gPool5p24_pool24Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0427 : BasePool := (.node gPool5p24_pool24Part0419
    gPool5p24_pool24Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0428 : BasePool := (.leaf ⟨((1917, -5580, -2856), (1356,
    3285,
    -5508), (6120, 1020, 2115)), 0, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0429 : BasePool := (.leaf ⟨((-789, -5580, -3348), (-5580,
    -1155,
    3240), (-3348, 3240, -4611)), 0, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0430 : BasePool := (.node gPool5p24_pool24Part0428
    gPool5p24_pool24Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0431 : BasePool := (.leaf ⟨((-1317, -1944, 6120), (3240,
    -5595, -1080), (5544, 2808, 2085)), 0, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0432 : BasePool := (.leaf ⟨((2205, 5460, -2880), (3276,
    1557,
    5460), (5232, -3276, -2205)), 0, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0433 : BasePool := (.node gPool5p24_pool24Part0431
    gPool5p24_pool24Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0434 : BasePool := (.node gPool5p24_pool24Part0430
    gPool5p24_pool24Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0435 : BasePool := (.leaf ⟨((-4635, 1680, -4320),
    (4464, -27, -4800), (-1248, -6336, -1125)), 0, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0436 : BasePool := (.leaf ⟨((387, -6516, 600), (-6540,
    -405, -180), (216, -588, -6525)), 0, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0437 : BasePool := (.node gPool5p24_pool24Part0435
    gPool5p24_pool24Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0438 : BasePool := (.leaf ⟨((-3285, -5220, 2220), (4164,
    -477, 5040), (-3852, 3936, 3555)), 0, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0439 : BasePool := (.leaf ⟨((5445, -3600, 600), (1680,
    3429,
    5328), (-3240, -4272, 3771)), 0, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0440 : BasePool := (.node gPool5p24_pool24Part0438
    gPool5p24_pool24Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0441 : BasePool := (.node gPool5p24_pool24Part0437
    gPool5p24_pool24Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0442 : BasePool := (.node gPool5p24_pool24Part0434
    gPool5p24_pool24Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0443 : BasePool := (.node gPool5p24_pool24Part0427
    gPool5p24_pool24Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0444 : BasePool := (.node gPool5p24_pool24Part0412
    gPool5p24_pool24Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0445 : BasePool := (.leaf ⟨((-195, -6120, -2340), (1800,
    -2301, 5868), (-6300, -468, 1749)), 0, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0446 : BasePool := (.leaf ⟨((-4515, 1008, -4644), (-2880,
    4515, 3780), (3780, 4644, -2667)), 0, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0447 : BasePool := (.node gPool5p24_pool24Part0445
    gPool5p24_pool24Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0448 : BasePool := (.leaf ⟨((675, -6048, -2436), (1680,
    -2205, 5940), (-6300, -1236, 1323)), 0, 6, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0449 : BasePool := (.leaf ⟨((-4055, 4930, 1490), (3130,
    3865, -4270), (-4090, -1930, -4745)), 2, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0450 : BasePool := (.node gPool5p24_pool24Part0448
    gPool5p24_pool24Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0451 : BasePool := (.node gPool5p24_pool24Part0447
    gPool5p24_pool24Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0452 : BasePool := (.leaf ⟨((985, -4730, 4430), (-2830,
    -4345, -4010), (5830, -1310, -2695)), 2, 0, 6,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0453 : BasePool := (.leaf ⟨((-695, -5650, 3250), (1850,
    -3305, -5350), (6250, 350, 1945)), 3, 0, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0454 : BasePool := (.node gPool5p24_pool24Part0452
    gPool5p24_pool24Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0455 : BasePool := (.leaf ⟨((3415, 530, 5570), (-2570,
    5945,
    1010), (-4970, -2710, 3305)), 4, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0456 : BasePool := (.leaf ⟨((1015, -5530, -3370), (-6430,
    -455, -1190), (770, 3490, -5495)), 4, 0, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0457 : BasePool := (.node gPool5p24_pool24Part0455
    gPool5p24_pool24Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0458 : BasePool := (.node gPool5p24_pool24Part0454
    gPool5p24_pool24Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0459 : BasePool := (.node gPool5p24_pool24Part0451
    gPool5p24_pool24Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0460 : BasePool := (.leaf ⟨((-453, 3096, -5760), (-6120,
    -2235, -720), (-2304, 5328, 3045)),
    0, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0461 : BasePool := (.leaf ⟨((1755, -1560, 6120), (-216,
    -6363, -1560), (6312, 216, -1755)), 0, 1,
    11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0462 : BasePool := (.node gPool5p24_pool24Part0460
    gPool5p24_pool24Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0463 : BasePool := (.leaf ⟨((-4131, -3408, 3780), (2592,
    2781, 5340), (-4380, 4860, -405)), 0,
    1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0464 : BasePool := (.leaf ⟨((2493, 5124, 3240), (4860,
    405,
    -4380), (-3624, 4068, -3645)), 0, 1, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0465 : BasePool := (.node gPool5p24_pool24Part0463
    gPool5p24_pool24Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0466 : BasePool := (.node gPool5p24_pool24Part0462
    gPool5p24_pool24Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0467 : BasePool := (.leaf ⟨((1251, -432, 6420), (-6432,
    99,
    1260), (-180, -6540, -405)), 0,
    1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0468 : BasePool := (.leaf ⟨((-789, 3348, -5580), (3348,
    -4611, -3240), (-5580, -3240, -1155)), 0, 1,
    15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0469 : BasePool := (.node gPool5p24_pool24Part0467
    gPool5p24_pool24Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0470 : BasePool := (.leaf ⟨((-2085, -1080, 6120), (-4536,
    4677, -720), (-4248, -4464, -2235)),
    0, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0471 : BasePool := (.leaf ⟨((3267, -5340, -1944), (2844,
    -405, 5892), (-4920, -3780, 2115)), 0, 2,
    2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0472 : BasePool := (.node gPool5p24_pool24Part0470
    gPool5p24_pool24Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0473 : BasePool := (.node gPool5p24_pool24Part0469
    gPool5p24_pool24Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0474 : BasePool := (.node gPool5p24_pool24Part0466
    gPool5p24_pool24Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0475 : BasePool := (.node gPool5p24_pool24Part0459
    gPool5p24_pool24Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0476 : BasePool := (.leaf ⟨((-3747, -4320, 3204), (1296,
    -4515, -4572),
    (5220, -1980, 3435)), 0, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0477 : BasePool := (.leaf ⟨((1323, -6420, -36), (-3564,
    -765, 5448), (-5340,
    -1080, -3645)), 0, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0478 : BasePool := (.node gPool5p24_pool24Part0476
    gPool5p24_pool24Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0479 : BasePool := (.leaf ⟨((4293, -4320, 2424), (-2976,
    315, 5832),
    (-3960, -4920, -1755)), 0, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0480 : BasePool := (.leaf ⟨((-2781, 5340, 2592), (-4860,
    -405, -4380),
    (-3408, -3780, 4131)), 0, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0481 : BasePool := (.node gPool5p24_pool24Part0479
    gPool5p24_pool24Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0482 : BasePool := (.node gPool5p24_pool24Part0478
    gPool5p24_pool24Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0483 : BasePool := (.leaf ⟨((-3165, 3780, -4320), (1188,
    -4395, -4716), (-5616, -3060, 1437)), 0, 2, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0484 : BasePool := (.leaf ⟨((-1323, -5940, -2436),
    (-1236,
    -2205, 6048), (-6300, 1680, -675)), 0, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0485 : BasePool := (.node gPool5p24_pool24Part0483
    gPool5p24_pool24Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0486 : BasePool := (.leaf ⟨((3435, -1980, 5220),
    (-4572, -4515, 1296), (3204, -4320, -3747)), 0, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0487 : BasePool := (.leaf ⟨((2403, 5760, -2004),
    (6096, -2205, 972), (180, -2220, -6165)), 0, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0488 : BasePool := (.node gPool5p24_pool24Part0486
    gPool5p24_pool24Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0489 : BasePool := (.node gPool5p24_pool24Part0485
    gPool5p24_pool24Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0490 : BasePool := (.node gPool5p24_pool24Part0482
    gPool5p24_pool24Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0491 : BasePool := (.leaf ⟨((-1251, -2640, 5868), (5760,
    2205, 2220), (-2868, 5580, 1899)), 0, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0492 : BasePool := (.leaf ⟨((-1251, -5760, 2868), (2640,
    2205, 5580), (-5868, 2220, 1899)), 0, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0493 : BasePool := (.node gPool5p24_pool24Part0491
    gPool5p24_pool24Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0494 : BasePool := (.leaf ⟨((1155, -5580, -3240), (-1548,
    -3435, 5364), (-6264, -180, -1923)), 0, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0495 : BasePool := (.leaf ⟨((-1557, -5460, 3276), (-3276,
    -2205, -5232), (5460, -2880, -2205)), 0, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0496 : BasePool := (.node gPool5p24_pool24Part0494
    gPool5p24_pool24Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0497 : BasePool := (.node gPool5p24_pool24Part0493
    gPool5p24_pool24Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0498 : BasePool := (.leaf ⟨((-2781, -5340, -2592), (4860,
    -405, -4380), (3408, -3780, 4131)), 0, 3, 19,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0499 : BasePool := (.leaf ⟨((-4293, -576, -4920), (-4800,
    -1125, 4320), (-1224, 6432, 315)), 0, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0500 : BasePool := (.node gPool5p24_pool24Part0498
    gPool5p24_pool24Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0501 : BasePool := (.leaf ⟨((-5283, 2844, -2640), (1020,
    -3285, -5580), (-3744, -4908, 2205)), 0, 4, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0502 : BasePool := (.leaf ⟨((4125, -2700, 4320), (-5076,
    -1707, 3780), (-432, -5724, -3165)), 0, 4, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0503 : BasePool := (.node gPool5p24_pool24Part0501
    gPool5p24_pool24Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0504 : BasePool := (.node gPool5p24_pool24Part0500
    gPool5p24_pool24Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0505 : BasePool := (.node gPool5p24_pool24Part0497
    gPool5p24_pool24Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0506 : BasePool := (.node gPool5p24_pool24Part0490
    gPool5p24_pool24Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0507 : BasePool := (.node gPool5p24_pool24Part0475
    gPool5p24_pool24Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0508 : BasePool := (.node gPool5p24_pool24Part0444
    gPool5p24_pool24Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0509 : BasePool := (.node gPool5p24_pool24Part0381
    gPool5p24_pool24Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p24_pool24Part0510 : BasePool := (.node gPool5p24_pool24Part0254
    gPool5p24_pool24Part0509)

/-- Generated certificate root. -/
noncomputable def pool24 : BasePool := gPool5p24_pool24Part0510

theorem pool24_ok : poolValid 19 23 dirs19 dirs23 pool24 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
