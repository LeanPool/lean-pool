/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p23 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool23` for the quad geo pool5p23 case. -/
noncomputable abbrev gPool5p23_pool23_part_0000 : BasePool := (.leaf ⟨((1399, 3250, 5518), (6382,
    -1175, -926), (530, 5570, -3415)), 1, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0001 : BasePool := (.leaf ⟨((4759, -4438, -790), (-2150,
    -1225,
    -6070), (3962, 4666, -2345)), 4, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0002 : BasePool := (.node gPool5p23_pool23_part_0000
    gPool5p23_pool23_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0003 : BasePool := (.leaf ⟨((3481, -1030, -5458), (-5542,
    -215, -3494), (370, 6470, -985)), 4, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0004 : BasePool := (.leaf ⟨((-1337, -6334, -1030), (5134,
    -1687,
    3710), (-3850, -50, 5305)), 4, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0005 : BasePool := (.node gPool5p23_pool23_part_0003
    gPool5p23_pool23_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0006 : BasePool := (.node gPool5p23_pool23_part_0002
    gPool5p23_pool23_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0007 : BasePool := (.leaf ⟨((-5465, -202, 3614), (-1030,
    6361, -1202), (-3470, -1570, -5335)), 4, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0008 : BasePool := (.leaf ⟨((455, 4810, -4430), (5530,
    2087,
    2834), (3490, -3934, -3913)), 4, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0009 : BasePool := (.node gPool5p23_pool23_part_0007
    gPool5p23_pool23_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0010 : BasePool := (.leaf ⟨((5405, -3220, -1840), (2668,
    5635, -2024), (2576, 920, 5957)), 1, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0011 : BasePool := (.leaf ⟨((-4515, -2880, -3780), (4320,
    -315,
    -4920), (1980, -5880, 2115)), 0, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0012 : BasePool := (.node gPool5p23_pool23_part_0010
    gPool5p23_pool23_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0013 : BasePool := (.node gPool5p23_pool23_part_0009
    gPool5p23_pool23_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0014 : BasePool := (.node gPool5p23_pool23_part_0006
    gPool5p23_pool23_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0015 : BasePool := (.leaf ⟨((4395, -3780,
    -3060), (-3060, -5355, 2220), (-3780, -60, -5355)), 0, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0016 : BasePool := (.leaf ⟨((4635, -4320,
    -1680), (3936, 4923, -1800), (2448, 264, 6075)), 0, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0017 : BasePool := (.node gPool5p23_pool23_part_0015
    gPool5p23_pool23_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0018 : BasePool := (.leaf ⟨((3747, 3996,
    3600), (4860, -4395, -180), (2304, 2772, -5475)), 0, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0019 : BasePool := (.leaf ⟨((-1557, 3780, 5124),
    (924, -5085, 4032), (6300, 1680, 675)), 0, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0020 : BasePool := (.node gPool5p23_pool23_part_0018
    gPool5p23_pool23_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0021 : BasePool := (.node gPool5p23_pool23_part_0017
    gPool5p23_pool23_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0022 : BasePool := (.leaf ⟨((3285, 5580,
    -1020), (-4908, 2205, -3744), (-2844, 2640, 5283)), 0, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0023 : BasePool := (.leaf ⟨((3285, -5580,
    1020), (4908, 2205, -3744), (2844, 2640, 5283)), 0, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0024 : BasePool := (.node gPool5p23_pool23_part_0022
    gPool5p23_pool23_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0025 : BasePool := (.leaf ⟨((-2115,
    -3780, -4920), (-3516, 5013, -2340), (5112, 1884, -3645)), 0, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0026 : BasePool := (.leaf ⟨((-3141,
    -5112, -2640), (-4488, 4059, -2520), (3600, 600, -5445)), 0, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0027 : BasePool := (.node gPool5p23_pool23_part_0025
    gPool5p23_pool23_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0028 : BasePool := (.node gPool5p23_pool23_part_0024
    gPool5p23_pool23_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0029 : BasePool := (.node gPool5p23_pool23_part_0021
    gPool5p23_pool23_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0030 : BasePool := (.node gPool5p23_pool23_part_0014
    gPool5p23_pool23_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0031 : BasePool := (.leaf ⟨((5355, 1116, -3612), (-60,
    -6237, -2016), (-3780, 1680, -5085)), 0, 5,
    18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0032 : BasePool := (.leaf ⟨((-195, 2340, -6120), (-6300,
    -1749, -468), (-1800, 5868, 2301)), 0, 6, 13,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0033 : BasePool := (.node gPool5p23_pool23_part_0031
    gPool5p23_pool23_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0034 : BasePool := (.leaf ⟨((-5595, 2808, -1944), (1080,
    -2085, -6120), (-3240, -5544, 1317)), 0, 6,
    15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0035 : BasePool := (.leaf ⟨((4297, -446, 4930), (4846,
    -953,
    -4310), (1010, 6470, -295)), 1, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0036 : BasePool := (.node gPool5p23_pool23_part_0034
    gPool5p23_pool23_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0037 : BasePool := (.node gPool5p23_pool23_part_0033
    gPool5p23_pool23_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0038 : BasePool := (.leaf ⟨((-1895, -4538, -4334), (5990,
    41, -2662), (1870, -4730, 4135)), 1, 5,
    16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0039 : BasePool := (.leaf ⟨((1895, 5090, -3670), (-6190,
    887, -1966), (-1030, 4034, 5063)), 1, 6, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0040 : BasePool := (.node gPool5p23_pool23_part_0038
    gPool5p23_pool23_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0041 : BasePool := (.leaf ⟨((1639, 4670, 4298), (-4802,
    3815, -2314), (-4150, -2570, 4375)), 4, 3,
    10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0042 : BasePool := (.leaf ⟨((4825, -3394, 2858), (-1570,
    -5255, -3590), (4150, 1958, -4681)), 4, 5, 16,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0043 : BasePool := (.node gPool5p23_pool23_part_0041
    gPool5p23_pool23_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0044 : BasePool := (.node gPool5p23_pool23_part_0040
    gPool5p23_pool23_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0045 : BasePool := (.node gPool5p23_pool23_part_0037
    gPool5p23_pool23_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0046 : BasePool := (.leaf ⟨((855, -6270, -1710), (1710,
    1881, -6042), (6270, 342,
    1881)), 0, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0047 : BasePool := (.leaf ⟨((-5635, -2024, 2668), (-920,
    5957, 2576), (-3220, 1840, -5405)),
    4, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0048 : BasePool := (.node gPool5p23_pool23_part_0046
    gPool5p23_pool23_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0049 : BasePool := (.leaf ⟨((1955, 5980, 1840), (-5980,
    1219, 2392), (1840, -2392, 5819)),
    4, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0050 : BasePool := (.leaf ⟨((4669, -4600, 92), (-920,
    -805,
    6440), (-4508, -4600, -1219)), 4, 2,
    14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0051 : BasePool := (.node gPool5p23_pool23_part_0049
    gPool5p23_pool23_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0052 : BasePool := (.node gPool5p23_pool23_part_0048
    gPool5p23_pool23_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0053 : BasePool := (.leaf ⟨((-4515, 2880, 3780), (-4320,
    -315, -4920), (-1980, -5880,
    2115)), 0, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0054 : BasePool := (.leaf ⟨((1955, -5980, -1840), (5980,
    1219, 2392), (-1840, -2392,
    5819)), 1, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0055 : BasePool := (.node gPool5p23_pool23_part_0053
    gPool5p23_pool23_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0056 : BasePool := (.leaf ⟨((893, -5320, -3724), (-5320,
    -2755, 2660), (-3724,
    2660, -4693)), 1, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0057 : BasePool := (.leaf ⟨((1755, -3960, -4920), (6120,
    -195, 2340), (-1560, -5220,
    3645)), 0, 0, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0058 : BasePool := (.node gPool5p23_pool23_part_0056
    gPool5p23_pool23_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0059 : BasePool := (.node gPool5p23_pool23_part_0055
    gPool5p23_pool23_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0060 : BasePool := (.node gPool5p23_pool23_part_0052
    gPool5p23_pool23_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0061 : BasePool := (.node gPool5p23_pool23_part_0045
    gPool5p23_pool23_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0062 : BasePool := (.node gPool5p23_pool23_part_0030
    gPool5p23_pool23_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0063 : BasePool := (.leaf ⟨((5795, 2660, 1520),
    (-2812, 5909, 380), (-1216, -988, 6365)), 1, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0064 : BasePool := (.leaf ⟨((5795, 3040, -380), (1520,
    -2147, 6004), (2660, -5396, -2603)), 4, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0065 : BasePool := (.node gPool5p23_pool23_part_0063
    gPool5p23_pool23_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0066 : BasePool := (.leaf ⟨((3095, -5410, 2030),
    (-310, -2455, -6070), (5770, 2770, -1415)), 1, 0, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0067 : BasePool := (.leaf ⟨((-295, 4310, -4930),
    (-4690, 3305, 3170), (4570, 3670, 2935)), 1, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0068 : BasePool := (.node gPool5p23_pool23_part_0066
    gPool5p23_pool23_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0069 : BasePool := (.node gPool5p23_pool23_part_0065
    gPool5p23_pool23_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0070 : BasePool := (.leaf ⟨((1945, -350,
    6250), (5350, -3305, -1850), (3250, 5650, -695)), 1, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0071 : BasePool := (.leaf ⟨((1225, 350, -6430),
    (-3430, 5575, -350), (5450, 3430, 1225)), 4, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0072 : BasePool := (.node gPool5p23_pool23_part_0070
    gPool5p23_pool23_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0073 : BasePool := (.leaf ⟨((-3655, -2690,
    -4730), (-5110, 3655, 1870), (1870, 4730, -4135)), 4, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0074 : BasePool := (.leaf ⟨((3095, 5410,
    -2030), (310, -2455, -6070), (-5770, 2770, -1415)), 4, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0075 : BasePool := (.node gPool5p23_pool23_part_0073
    gPool5p23_pool23_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0076 : BasePool := (.node gPool5p23_pool23_part_0072
    gPool5p23_pool23_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0077 : BasePool := (.node gPool5p23_pool23_part_0069
    gPool5p23_pool23_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0078 : BasePool := (.leaf ⟨((4395, 3780, 3060), (3060,
    -5355, 2220), (3780, -60, -5355)), 0, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0079 : BasePool := (.leaf ⟨((-2455, -5770, 1910), (5630,
    -2935, -1630), (2290, 1030, 6055)), 1, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0080 : BasePool := (.node gPool5p23_pool23_part_0078
    gPool5p23_pool23_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0081 : BasePool := (.leaf ⟨((505, -4730, 4510), (-770,
    -4535, -4670), (6490, -170, -905)), 1, 0, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0082 : BasePool := (.leaf ⟨((-695, 6110, 2270), (790,
    2345,
    -6070), (-6470, -370, -985)), 4, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0083 : BasePool := (.node gPool5p23_pool23_part_0081
    gPool5p23_pool23_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0084 : BasePool := (.node gPool5p23_pool23_part_0080
    gPool5p23_pool23_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0085 : BasePool := (.leaf ⟨((1323, 5340, -3564), (36,
    -3645,
    -5448), (-6420, 1080, -765)), 0, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0086 : BasePool := (.leaf ⟨((-1437, 5616, 3060), (4320,
    3165, -3780), (-4716, 1188, -4395)), 0, 4, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0087 : BasePool := (.node gPool5p23_pool23_part_0085
    gPool5p23_pool23_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0088 : BasePool := (.leaf ⟨((1755, 5832, -2424), (4920,
    315,
    4320), (3960, -2976, -4293)), 0, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0089 : BasePool := (.leaf ⟨((3555, 3852, 3936), (-2220,
    -3285, 5220), (5040, -4164, -477)), 0, 5, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0090 : BasePool := (.node gPool5p23_pool23_part_0088
    gPool5p23_pool23_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0091 : BasePool := (.node gPool5p23_pool23_part_0087
    gPool5p23_pool23_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0092 : BasePool := (.node gPool5p23_pool23_part_0084
    gPool5p23_pool23_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0093 : BasePool := (.node gPool5p23_pool23_part_0077
    gPool5p23_pool23_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0094 : BasePool := (.leaf ⟨((-405, 180, -6540), (-6420,
    1251, 432), (1260, 6432, 99)), 0, 6,
    18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0095 : BasePool := (.leaf ⟨((-3815, 4130, -3370), (70,
    -4105, -5110), (-5330, -3010, 2345)), 4, 0, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0096 : BasePool := (.node gPool5p23_pool23_part_0094
    gPool5p23_pool23_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0097 : BasePool := (.leaf ⟨((-3285, -5580, 1020), (1356,
    -1917, -6120), (5508, -2856, 2115)), 0, 1,
    10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0098 : BasePool := (.leaf ⟨((-315, -4920, -4320), (-1224,
    4293, -4800), (6432, 576, -1125)), 0, 1, 16,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0099 : BasePool := (.node gPool5p23_pool23_part_0097
    gPool5p23_pool23_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0100 : BasePool := (.node gPool5p23_pool23_part_0096
    gPool5p23_pool23_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0101 : BasePool := (.leaf ⟨((4395, 4860, -180), (3996,
    -3747, -3600), (-2772, 2304, -5475)),
    0, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0102 : BasePool := (.leaf ⟨((-1437, -5616, -3060),
    (-4320,
    3165, -3780), (4716, 1188, -4395)), 0,
    1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0103 : BasePool := (.node gPool5p23_pool23_part_0101
    gPool5p23_pool23_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0104 : BasePool := (.leaf ⟨((4515, -2880, 3780), (4176,
    4893, -1260), (-2268, 3276, 5205)),
    0, 1, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0105 : BasePool := (.leaf ⟨((-4125, 4320, -2700), (-432,
    3165, 5724), (5076, 3780, -1707)), 0, 2,
    5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0106 : BasePool := (.node gPool5p23_pool23_part_0104
    gPool5p23_pool23_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0107 : BasePool := (.node gPool5p23_pool23_part_0103
    gPool5p23_pool23_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0108 : BasePool := (.node gPool5p23_pool23_part_0100
    gPool5p23_pool23_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0109 : BasePool := (.leaf ⟨((3099, 5760, 432), (-5760,
    3045,
    720), (432, -720,
    6501)), 0, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0110 : BasePool := (.leaf ⟨((6123, 2340, -36), (36, -195,
    -6552), (-2340, 6120, -195)), 0,
    2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0111 : BasePool := (.node gPool5p23_pool23_part_0109
    gPool5p23_pool23_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0112 : BasePool := (.leaf ⟨((-5859, -2880, 588), (1680,
    -2205, 5940), (-2412, 5460, 2709)),
    0, 2, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0113 : BasePool := (.leaf ⟨((1989, -1560, 6048), (-6120,
    -1755, 1560), (1248, -6120, -1989)), 0, 3,
    4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0114 : BasePool := (.node gPool5p23_pool23_part_0112
    gPool5p23_pool23_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0115 : BasePool := (.node gPool5p23_pool23_part_0111
    gPool5p23_pool23_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0116 : BasePool := (.leaf ⟨((-4125, -4320, 2700), (432,
    3165, 5724), (-5076, 3780,
    -1707)), 0, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0117 : BasePool := (.leaf ⟨((21, 5940, 2772), (5940,
    1155,
    -2520), (-2772, 2520, -5379)),
    0, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0118 : BasePool := (.node gPool5p23_pool23_part_0116
    gPool5p23_pool23_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0119 : BasePool := (.leaf ⟨((-3645, 4920, -2340), (5112,
    2115, -3516), (-1884, -3780,
    -5013)), 0, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0120 : BasePool := (.leaf ⟨((5085, -3780, -1680), (3612,
    5355, -1116), (2016, -60, 6237)),
    0, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0121 : BasePool := (.node gPool5p23_pool23_part_0119
    gPool5p23_pool23_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0122 : BasePool := (.node gPool5p23_pool23_part_0118
    gPool5p23_pool23_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0123 : BasePool := (.node gPool5p23_pool23_part_0115
    gPool5p23_pool23_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0124 : BasePool := (.node gPool5p23_pool23_part_0108
    gPool5p23_pool23_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0125 : BasePool := (.node gPool5p23_pool23_part_0093
    gPool5p23_pool23_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0126 : BasePool := (.node gPool5p23_pool23_part_0062
    gPool5p23_pool23_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0127 : BasePool := (.leaf ⟨((-2709, -5460, 2412),
    (5940, -2205, 1680), (-588, 2880, 5859)), 0, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0128 : BasePool := (.leaf ⟨((-99, -1260, 6432), (-6540,
    -405, -180), (432, -6420, -1251)), 0, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0129 : BasePool := (.node gPool5p23_pool23_part_0127
    gPool5p23_pool23_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0130 : BasePool := (.leaf ⟨((1707, -2700, 5724), (5076,
    4125, 432), (-3780, 4320, 3165)), 0, 3, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0131 : BasePool := (.leaf ⟨((-1317, -5544, 3240), (-6120,
    2085,
    1080), (-1944, -2808, -5595)), 0, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0132 : BasePool := (.node gPool5p23_pool23_part_0130
    gPool5p23_pool23_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0133 : BasePool := (.node gPool5p23_pool23_part_0129
    gPool5p23_pool23_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0134 : BasePool := (.leaf ⟨((315, 5832, 2976),
    (4920, 1755, -3960), (-4320, 2424, -4293)), 0, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0135 : BasePool := (.leaf ⟨((4515, 1296, 4572),
    (-4320, 3747, 3204), (-1980, -5220, 3435)), 0, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0136 : BasePool := (.node gPool5p23_pool23_part_0134
    gPool5p23_pool23_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0137 : BasePool := (.leaf ⟨((3435, 4356, 3492),
    (1980, 2883, -5544), (-5220, 3960, 195)), 0, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0138 : BasePool := (.leaf ⟨((-195, -3960, -5220), (-1800,
    -4989, 3852), (-6300, 1548, -939)), 0, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0139 : BasePool := (.node gPool5p23_pool23_part_0137
    gPool5p23_pool23_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0140 : BasePool := (.node gPool5p23_pool23_part_0136
    gPool5p23_pool23_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0141 : BasePool := (.node gPool5p23_pool23_part_0133
    gPool5p23_pool23_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0142 : BasePool := (.leaf ⟨((-3645,
    -4824, 2532), (-1560, 3843, 5076), (-5220, 2220, -3285)), 0, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0143 : BasePool := (.leaf ⟨((-3435,
    -5364, -1548), (-180, 1923, -6264), (5580, -3240, -1155)), 0, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0144 : BasePool := (.node gPool5p23_pool23_part_0142
    gPool5p23_pool23_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0145 : BasePool := (.leaf ⟨((5355, -2316, 2988), (3060,
    -387, -5784), (2220, 6120, 765)), 0, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0146 : BasePool := (.leaf ⟨((-3645, -5220, 1560), (-5340,
    3051, -2268), (1080, -2532, -5949)), 0, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0147 : BasePool := (.node gPool5p23_pool23_part_0145
    gPool5p23_pool23_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0148 : BasePool := (.node gPool5p23_pool23_part_0144
    gPool5p23_pool23_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0149 : BasePool := (.leaf ⟨((-1097, 4954, 4150), (5654,
    -1303, 3050), (3130, 4090, -4055)), 1, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0150 : BasePool := (.leaf ⟨((-5335, 3470, -1570), (-142,
    2519, 6050), (3806, 4958, -1975)), 1, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0151 : BasePool := (.node gPool5p23_pool23_part_0149
    gPool5p23_pool23_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0152 : BasePool := (.leaf ⟨((-5575, -3430, 350), (-2954,
    5095, 2878), (-1778, 2290, -5879)), 1, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0153 : BasePool := (.leaf ⟨((-1735, 6230, 1070), (-1478,
    679, -6350), (-6146, -1922, 1225)), 1, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0154 : BasePool := (.node gPool5p23_pool23_part_0152
    gPool5p23_pool23_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0155 : BasePool := (.node gPool5p23_pool23_part_0151
    gPool5p23_pool23_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0156 : BasePool := (.node gPool5p23_pool23_part_0148
    gPool5p23_pool23_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0157 : BasePool := (.node gPool5p23_pool23_part_0141
    gPool5p23_pool23_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0158 : BasePool := (.leaf ⟨((-2633, 5794, 1570), (-5294,
    -1433, -3590), (-2830, -2710,
    5255)), 1, 4, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0159 : BasePool := (.leaf ⟨((-55, 4130, 5090), (5950,
    2167,
    -1694), (-2750, 4606, -3767)),
    1, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0160 : BasePool := (.node gPool5p23_pool23_part_0158
    gPool5p23_pool23_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0161 : BasePool := (.leaf ⟨((3815, -4858, -2194), (-1030,
    -3319, 5558), (-5230, -2890,
    -2695)), 1, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0162 : BasePool := (.leaf ⟨((3655, -4730, -2690), (-5210,
    -3977, -86), (-1570, 2186,
    -5977)), 1, 5, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0163 : BasePool := (.node gPool5p23_pool23_part_0161
    gPool5p23_pool23_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0164 : BasePool := (.node gPool5p23_pool23_part_0160
    gPool5p23_pool23_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0165 : BasePool := (.leaf ⟨((3415, 5038, 2434), (-5570,
    2791, 2038),
    (530, -3130, 5735)), 1, 5, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0166 : BasePool := (.leaf ⟨((3655, 2170, 4990), (-5110,
    -697, 4046), (1870,
    -6146, 1303)), 1, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0167 : BasePool := (.node gPool5p23_pool23_part_0165
    gPool5p23_pool23_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0168 : BasePool := (.leaf ⟨((3767, 4606, -2750), (1694,
    2167, 5950), (5090,
    -4130, 55)), 4, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0169 : BasePool := (.leaf ⟨((-1591, 1762, -6110), (6350,
    775, -1430), (338, -6266,
    -1895)), 4, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0170 : BasePool := (.node gPool5p23_pool23_part_0168
    gPool5p23_pool23_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0171 : BasePool := (.node gPool5p23_pool23_part_0167
    gPool5p23_pool23_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0172 : BasePool := (.node gPool5p23_pool23_part_0164
    gPool5p23_pool23_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0173 : BasePool := (.leaf ⟨((-1625, 6050, -1930), (5122,
    71,
    -4090), (-3754, -2522, -4745)), 4, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0174 : BasePool := (.leaf ⟨((-2951, -1918, -5530), (5390,
    -3305,
    -1730), (-2282, -5326, 3065)), 4, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0175 : BasePool := (.node gPool5p23_pool23_part_0173
    gPool5p23_pool23_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0176 : BasePool := (.leaf ⟨((2233, -4906, -3730), (1606,
    -3367, 5390), (-5950, -2750, 55)), 4, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0177 : BasePool := (.leaf ⟨((-1225, 6070, -2150), (2954,
    -1415,
    -5678), (-5722, -2030, -2471)), 4, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0178 : BasePool := (.node gPool5p23_pool23_part_0176
    gPool5p23_pool23_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0179 : BasePool := (.node gPool5p23_pool23_part_0175
    gPool5p23_pool23_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0180 : BasePool := (.leaf ⟨((5321, 2830, 2578),
    (-3022, 5815, -146), (-2350, -1070, 6025)), 4, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0181 : BasePool := (.leaf ⟨((4105, 4130, -3010), (4046,
    -4985, -1322), (-3122, -1030, -5671)), 4, 2, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0182 : BasePool := (.node gPool5p23_pool23_part_0180
    gPool5p23_pool23_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0183 : BasePool := (.leaf ⟨((-985, 370, -6470),
    (-1826, -6295, -82), (-6218, 1790, 1049)), 4, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0184 : BasePool := (.leaf ⟨((601, -2830, 5882), (6382,
    -985, -1126), (1370, 5830, 2665)), 4, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0185 : BasePool := (.node gPool5p23_pool23_part_0183
    gPool5p23_pool23_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0186 : BasePool := (.node gPool5p23_pool23_part_0182
    gPool5p23_pool23_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0187 : BasePool := (.node gPool5p23_pool23_part_0179
    gPool5p23_pool23_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0188 : BasePool := (.node gPool5p23_pool23_part_0172
    gPool5p23_pool23_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0189 : BasePool := (.node gPool5p23_pool23_part_0157
    gPool5p23_pool23_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0190 : BasePool := (.leaf ⟨((2519, 5530, 2458), (-3242,
    -1015, 5606), (5110, -3370, 2345)), 4, 3, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0191 : BasePool := (.leaf ⟨((55, 3110, -5770), (6218,
    1801,
    1030), (2074, -5482, -2935)), 4, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0192 : BasePool := (.node gPool5p23_pool23_part_0190
    gPool5p23_pool23_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0193 : BasePool := (.leaf ⟨((-5335, 3730, -770), (3262,
    5159, 2390), (1966, 1562, -6055)), 4, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0194 : BasePool := (.leaf ⟨((-4889, 2702, -3430), (-770,
    4535, 4670), (4298, 3886, -3065)), 4, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0195 : BasePool := (.node gPool5p23_pool23_part_0193
    gPool5p23_pool23_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0196 : BasePool := (.node gPool5p23_pool23_part_0192
    gPool5p23_pool23_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0197 : BasePool := (.leaf ⟨((215, 4558, -4706), (-530,
    -4681, -4558), (-6530, 530, 215)), 4, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0198 : BasePool := (.leaf ⟨((905, -806, 6442), (-170,
    -6505,
    -790), (6490, -58, -919)), 4, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0199 : BasePool := (.node gPool5p23_pool23_part_0197
    gPool5p23_pool23_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0200 : BasePool := (.leaf ⟨((3415, -5038, -2434), (5570,
    2791, 2038), (-530, -3130, 5735)), 4, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0201 : BasePool := (.leaf ⟨((-2695, -5090, 3130), (-2450,
    4073, 4514), (-5450, 686, -3577)), 4, 5, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0202 : BasePool := (.node gPool5p23_pool23_part_0200
    gPool5p23_pool23_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0203 : BasePool := (.node gPool5p23_pool23_part_0199
    gPool5p23_pool23_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0204 : BasePool := (.node gPool5p23_pool23_part_0196
    gPool5p23_pool23_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0205 : BasePool := (.leaf ⟨((455, 526, -6518), (6430,
    -1225,
    350), (-1190, -6418, -601)), 4, 6, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0206 : BasePool := (.leaf ⟨((4055, 4090, 3130), (3050,
    1303,
    -5654), (-4150, 4954, -1097)), 4, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0207 : BasePool := (.node gPool5p23_pool23_part_0205
    gPool5p23_pool23_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0208 : BasePool := (.leaf ⟨((695, -1850, 6250), (-790,
    -6263, -1766), (6470, -566, -887)), 4, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0209 : BasePool := (.leaf ⟨((3305, 5350, -1850), (4310,
    -3767, -3194), (-3670, 394, -5417)), 4, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0210 : BasePool := (.node gPool5p23_pool23_part_0208
    gPool5p23_pool23_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0211 : BasePool := (.node gPool5p23_pool23_part_0207
    gPool5p23_pool23_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0212 : BasePool := (.leaf ⟨((-3575, 5486, 302), (4430,
    2665,
    4030), (3250, 2402, -5161)), 4, 6, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0213 : BasePool := (.leaf ⟨((-5175, -3450, -2070),
    (-1518,
    -1449, 6210), (-3726, 5382, 345)), 0, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0214 : BasePool := (.node gPool5p23_pool23_part_0212
    gPool5p23_pool23_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0215 : BasePool := (.leaf ⟨((-5175, 3450, 2070), (1518,
    -1449, 6210), (3726, 5382, 345)), 0, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0216 : BasePool := (.leaf ⟨((985, 6070, -2270), (370,
    -2345,
    -6110), (-6470, 790, -695)), 1, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0217 : BasePool := (.node gPool5p23_pool23_part_0215
    gPool5p23_pool23_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0218 : BasePool := (.node gPool5p23_pool23_part_0214
    gPool5p23_pool23_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0219 : BasePool := (.node gPool5p23_pool23_part_0211
    gPool5p23_pool23_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0220 : BasePool := (.node gPool5p23_pool23_part_0204
    gPool5p23_pool23_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0221 : BasePool := (.leaf ⟨((855, 6270, 1710), (-1710,
    1881,
    -6042), (-6270, 342,
    1881)), 0, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0222 : BasePool := (.leaf ⟨((-675, -6300, -1680), (-6300,
    195, 1800), (-1680, 1800, -6075)),
    0, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0223 : BasePool := (.node gPool5p23_pool23_part_0221
    gPool5p23_pool23_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0224 : BasePool := (.leaf ⟨((-195, 3960, 5220), (1800,
    -4989, 3852), (6300, 1548, -939)),
    0, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0225 : BasePool := (.leaf ⟨((5273, 250, 3886), (-1450,
    -5945, 2350), (3614, -2750, -4727)), 4, 3, 5,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0226 : BasePool := (.node gPool5p23_pool23_part_0224
    gPool5p23_pool23_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0227 : BasePool := (.node gPool5p23_pool23_part_0223
    gPool5p23_pool23_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0228 : BasePool := (.leaf ⟨((5175, -3726, 1518), (2070,
    345,
    -6210), (3450, 5382, 1449)), 0,
    6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0229 : BasePool := (.leaf ⟨((4715, -3220, -3220), (-4508,
    -2645, -3956), (644, 5060, -4117)), 1, 3,
    12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0230 : BasePool := (.node gPool5p23_pool23_part_0228
    gPool5p23_pool23_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0231 : BasePool := (.leaf ⟨((-2147, 1520, -6004), (3040,
    5795, 380), (5396, -2660, -2603)), 4, 3,
    0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0232 : BasePool := (.leaf ⟨((-3305, -5630, -590), (5530,
    -3065, -1730), (1210, -1370, 6295)), 1, 0, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0233 : BasePool := (.node gPool5p23_pool23_part_0231
    gPool5p23_pool23_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0234 : BasePool := (.node gPool5p23_pool23_part_0230
    gPool5p23_pool23_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0235 : BasePool := (.node gPool5p23_pool23_part_0227
    gPool5p23_pool23_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0236 : BasePool := (.leaf ⟨((1895, -1870, 5990), (1030,
    6265, 1630), (-6190, 470,
    2105)), 1, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0237 : BasePool := (.leaf ⟨((195, 6120, -2340), (3960,
    1755,
    4920), (5220, -1560, -3645)),
    0, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0238 : BasePool := (.node gPool5p23_pool23_part_0236
    gPool5p23_pool23_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0239 : BasePool := (.leaf ⟨((-4375, -4150, 2570), (4430,
    -4825, -250), (2050, 1570,
    6025)), 1, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0240 : BasePool := (.leaf ⟨((455, 4430, -4810), (2330,
    -4615, -4030), (-6110, -1430,
    -1895)), 1, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0241 : BasePool := (.node gPool5p23_pool23_part_0239
    gPool5p23_pool23_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0242 : BasePool := (.node gPool5p23_pool23_part_0238
    gPool5p23_pool23_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0243 : BasePool := (.leaf ⟨((-3305, -2350, 5150), (-3850,
    5305, -50),
    (-4150, -3050, -4055)), 4, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0244 : BasePool := (.leaf ⟨((-2855, -5210, 2770), (-5810,
    1945, -2330),
    (1030, -3470, -5465)), 1, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0245 : BasePool := (.node gPool5p23_pool23_part_0243
    gPool5p23_pool23_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0246 : BasePool := (.leaf ⟨((-3815, 4670, 2570), (-1030,
    2455,
    -5990), (-5230, -3890, -695)), 4, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0247 : BasePool := (.leaf ⟨((-5205, 1260, -3780), (3276,
    4893,
    -2880), (2268, -4176, -4515)), 0, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0248 : BasePool := (.node gPool5p23_pool23_part_0246
    gPool5p23_pool23_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0249 : BasePool := (.node gPool5p23_pool23_part_0245
    gPool5p23_pool23_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0250 : BasePool := (.node gPool5p23_pool23_part_0242
    gPool5p23_pool23_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0251 : BasePool := (.node gPool5p23_pool23_part_0235
    gPool5p23_pool23_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0252 : BasePool := (.node gPool5p23_pool23_part_0220
    gPool5p23_pool23_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0253 : BasePool := (.node gPool5p23_pool23_part_0189
    gPool5p23_pool23_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0254 : BasePool := (.node gPool5p23_pool23_part_0126
    gPool5p23_pool23_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0255 : BasePool := (.leaf ⟨((3771, 5328, 600), (4272,
    -3429,
    3600), (3240, -1680, -5445)), 0, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0256 : BasePool := (.leaf ⟨((-3261, -4248, 3780), (-2952,
    4989, 3060), (-4860, -180, -4395)), 0, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0257 : BasePool := (.node gPool5p23_pool23_part_0255
    gPool5p23_pool23_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0258 : BasePool := (.leaf ⟨((-3045, -5760, 720), (-2304,
    453, -6120), (5328, -3096, -2235)), 0, 1, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0259 : BasePool := (.leaf ⟨((5445, -2640, -2520), (-1584,
    -5787, 2640), (-3288, -1584, -5445)), 0, 1, 20,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0260 : BasePool := (.node gPool5p23_pool23_part_0258
    gPool5p23_pool23_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0261 : BasePool := (.node gPool5p23_pool23_part_0257
    gPool5p23_pool23_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0262 : BasePool := (.leaf ⟨((-21, -5940, 2772), (-5940,
    -1155, -2520), (2772, -2520, -5379)),
    0, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0263 : BasePool := (.leaf ⟨((-4989, 1800, -3852), (3960,
    -195, -5220), (-1548, -6300, -939)), 0, 2,
    11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0264 : BasePool := (.node gPool5p23_pool23_part_0262
    gPool5p23_pool23_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0265 : BasePool := (.leaf ⟨((4293, -3960, -2976), (-2424,
    1755, -5832), (4320, 4920, -315)), 0,
    2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0266 : BasePool := (.leaf ⟨((-2781, -5340, 2592), (4860,
    -405, 4380), (-3408, 3780, 4131)), 0, 2, 15,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0267 : BasePool := (.node gPool5p23_pool23_part_0265
    gPool5p23_pool23_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0268 : BasePool := (.node gPool5p23_pool23_part_0264
    gPool5p23_pool23_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0269 : BasePool := (.node gPool5p23_pool23_part_0261
    gPool5p23_pool23_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0270 : BasePool := (.leaf ⟨((-4131, 3780, -3408), (-4380,
    -405, 4860), (2592, 5340,
    2781)), 0, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0271 : BasePool := (.leaf ⟨((5085, -3780, 1680), (3612,
    5355, 1116), (-2016, 60, 6237)), 0,
    2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0272 : BasePool := (.node gPool5p23_pool23_part_0270
    gPool5p23_pool23_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0273 : BasePool := (.leaf ⟨((-405, -4380, 4860), (-4068,
    -3645, -3624), (5124, -3240,
    -2493)), 0, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0274 : BasePool := (.leaf ⟨((4059, 4920, 1512), (-3960,
    1755, 4920), (3288, -3960,
    4059)), 0, 2, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0275 : BasePool := (.node gPool5p23_pool23_part_0273
    gPool5p23_pool23_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0276 : BasePool := (.node gPool5p23_pool23_part_0272
    gPool5p23_pool23_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0277 : BasePool := (.leaf ⟨((1251, 6420, -432), (-180,
    -405,
    -6540),
    (-6432, 1260, 99)), 0, 2, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0278 : BasePool := (.leaf ⟨((-4221, -4920, -972), (3240,
    -3645, 4380), (-3828,
    2340, 4779)), 0, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0279 : BasePool := (.node gPool5p23_pool23_part_0277
    gPool5p23_pool23_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0280 : BasePool := (.leaf ⟨((-3261, -3780, 4248), (4860,
    -4395, -180), (2952,
    3060, 4989)), 0, 3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0281 : BasePool := (.leaf ⟨((-4989, 3060, 2952), (180,
    -4395, 4860), (4248, 3780,
    3261)), 0, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0282 : BasePool := (.node gPool5p23_pool23_part_0280
    gPool5p23_pool23_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0283 : BasePool := (.node gPool5p23_pool23_part_0279
    gPool5p23_pool23_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0284 : BasePool := (.node gPool5p23_pool23_part_0276
    gPool5p23_pool23_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0285 : BasePool := (.node gPool5p23_pool23_part_0269
    gPool5p23_pool23_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0286 : BasePool := (.leaf ⟨((27, -4800, 4464), (6336,
    -1125, -1248), (1680, 4320, 4635)), 0, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0287 : BasePool := (.leaf ⟨((387, 600, -6516), (216,
    -6525,
    -588), (-6540, -180, -405)), 0, 3, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0288 : BasePool := (.node gPool5p23_pool23_part_0286
    gPool5p23_pool23_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0289 : BasePool := (.leaf ⟨((-315, -5880, -2880), (-504,
    -2853, 5880), (-6528, 504, -315)), 0, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0290 : BasePool := (.leaf ⟨((-3627, 36, -5460), (-1020,
    6435,
    720), (5364, 1248, -3555)), 0, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0291 : BasePool := (.node gPool5p23_pool23_part_0289
    gPool5p23_pool23_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0292 : BasePool := (.node gPool5p23_pool23_part_0288
    gPool5p23_pool23_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0293 : BasePool := (.leaf ⟨((6075, -432, 2424), (-1680,
    -5445, 3240), (1800, -3624, -5157)), 0, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0294 : BasePool := (.leaf ⟨((4125, -4752, -1836), (4320,
    4515,
    -1980), (2700, 36, 5973)), 0, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0295 : BasePool := (.node gPool5p23_pool23_part_0293
    gPool5p23_pool23_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0296 : BasePool := (.leaf ⟨((-3555, 2700, -4800), (-5460,
    -981,
    3492), (720, 5892, 2781)), 0, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0297 : BasePool := (.leaf ⟨((-5475, 2772, -2304), (180,
    4395, 4860),
    (3600, 3996, -3747)), 0, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0298 : BasePool := (.node gPool5p23_pool23_part_0296
    gPool5p23_pool23_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0299 : BasePool := (.node gPool5p23_pool23_part_0295
    gPool5p23_pool23_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0300 : BasePool := (.node gPool5p23_pool23_part_0292
    gPool5p23_pool23_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0301 : BasePool := (.leaf ⟨((-5445, 3240, 1680),
    (600, 3771, -5328), (-3600, -4272, -3429)), 0, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0302 : BasePool := (.leaf ⟨((-4677, 4464, 1080), (-720,
    -2235, 6120), (4536, 4248, 2085)), 0, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0303 : BasePool := (.node gPool5p23_pool23_part_0301
    gPool5p23_pool23_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0304 : BasePool := (.leaf ⟨((1557, -5124, -3780), (6300,
    675, 1680), (-924, -4032, 5085)), 0, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0305 : BasePool := (.leaf ⟨((1125, -4800, 4320), (-6336,
    27,
    1680), (-1248, -4464, -4635)), 0, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0306 : BasePool := (.node gPool5p23_pool23_part_0304
    gPool5p23_pool23_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0307 : BasePool := (.node gPool5p23_pool23_part_0303
    gPool5p23_pool23_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0308 : BasePool := (.leaf ⟨((-387, 5784, -3060),
    (-6120, 765, 2220), (2316, 2988, 5355)), 0, 1, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0309 : BasePool := (.leaf ⟨((-6147, 2220, 504), (-2196,
    -6165, 372), (600, 180, 6525)), 0, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0310 : BasePool := (.node gPool5p23_pool23_part_0308
    gPool5p23_pool23_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0311 : BasePool := (.leaf ⟨((-99, 6540, -432), (-1260,
    405,
    6420), (6432, 180, 1251)), 0, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0312 : BasePool := (.leaf ⟨((939, 6300, -1548), (-5220,
    -195, -3960),
    (-3852, 1800, 4989)), 0, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0313 : BasePool := (.node gPool5p23_pool23_part_0311
    gPool5p23_pool23_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0314 : BasePool := (.node gPool5p23_pool23_part_0310
    gPool5p23_pool23_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0315 : BasePool := (.node gPool5p23_pool23_part_0307
    gPool5p23_pool23_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0316 : BasePool := (.node gPool5p23_pool23_part_0300
    gPool5p23_pool23_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0317 : BasePool := (.node gPool5p23_pool23_part_0285
    gPool5p23_pool23_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0318 : BasePool := (.leaf ⟨((-1755,
    -6120, 1560), (6312, -1755, 216), (216, 1560, 6363)), 0, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0319 : BasePool := (.leaf ⟨((675, 1680,
    -6300), (4032, -5085, -924), (-5124, -3780, -1557)), 0, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0320 : BasePool := (.node gPool5p23_pool23_part_0318
    gPool5p23_pool23_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0321 : BasePool := (.leaf ⟨((-3285,
    5580, 1020), (4908, 2205, 3744), (2844, 2640, -5283)), 0, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0322 : BasePool := (.leaf ⟨((-5013, 3780,
    1884), (-3516, -2115, -5112), (-2340, -4920, 3645)), 0, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0323 : BasePool := (.node gPool5p23_pool23_part_0321
    gPool5p23_pool23_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0324 : BasePool := (.node gPool5p23_pool23_part_0320
    gPool5p23_pool23_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0325 : BasePool := (.leaf ⟨((3429, -1680, 5328), (-3600,
    -5445, 600), (4272, -3240, -3771)), 0, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0326 : BasePool := (.leaf ⟨((1707, -5076, -3780), (2700,
    4125, -4320), (5724, -432, 3165)), 0, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0327 : BasePool := (.node gPool5p23_pool23_part_0325
    gPool5p23_pool23_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0328 : BasePool := (.leaf ⟨((6165, -2220, -180), (-2196,
    -6147, 600), (-372, -504, -6525)), 0, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0329 : BasePool := (.leaf ⟨((5661, -1248, 3060), (2448,
    5661, -2220), (-2220, 3060, 5355)), 0, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0330 : BasePool := (.node gPool5p23_pool23_part_0328
    gPool5p23_pool23_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0331 : BasePool := (.node gPool5p23_pool23_part_0327
    gPool5p23_pool23_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0332 : BasePool := (.node gPool5p23_pool23_part_0324
    gPool5p23_pool23_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0333 : BasePool := (.leaf ⟨((-3285, 5580, 1020), (-1356,
    -1917, 6120), (5508, 2856, 2115)), 0, 4,
    12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0334 : BasePool := (.leaf ⟨((-6147, 1896, -1260), (-1080,
    765, 6420), (2004, 6228, -405)), 0, 4, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0335 : BasePool := (.node gPool5p23_pool23_part_0333
    gPool5p23_pool23_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0336 : BasePool := (.leaf ⟨((3435, -5580, -180), (-4716,
    -2787, -3600), (2988, 2016, -5475)), 0, 4,
    18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0337 : BasePool := (.leaf ⟨((6165, -2196, 372), (-2220,
    -6147, 504), (180, -600, -6525)), 0, 5, 10,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0338 : BasePool := (.node gPool5p23_pool23_part_0336
    gPool5p23_pool23_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0339 : BasePool := (.node gPool5p23_pool23_part_0335
    gPool5p23_pool23_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0340 : BasePool := (.leaf ⟨((5085, -2016, 3612), (1680,
    6237, 1116), (-3780, 60, 5355)), 0,
    5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0341 : BasePool := (.leaf ⟨((4395, -3780, 3060), (4860,
    3261, -2952), (180, 4248, 4989)), 0, 5, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0342 : BasePool := (.node gPool5p23_pool23_part_0340
    gPool5p23_pool23_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0343 : BasePool := (.leaf ⟨((405, 5340, -3780), (-4860,
    2781, 3408), (4380, 2592, 4131)), 0, 5, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0344 : BasePool := (.leaf ⟨((1155, 5940, 2520), (5940,
    21,
    -2772), (-2520, 2772, -5379)), 0, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0345 : BasePool := (.node gPool5p23_pool23_part_0343
    gPool5p23_pool23_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0346 : BasePool := (.node gPool5p23_pool23_part_0342
    gPool5p23_pool23_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0347 : BasePool := (.node gPool5p23_pool23_part_0339
    gPool5p23_pool23_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0348 : BasePool := (.node gPool5p23_pool23_part_0332
    gPool5p23_pool23_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0349 : BasePool := (.leaf ⟨((1755, -3960, 4920), (4920,
    4059, 1512), (-3960, 3288,
    4059)), 0, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0350 : BasePool := (.leaf ⟨((-3435, -5364, 1548), (-180,
    1923, 6264), (-5580, 3240,
    -1155)), 0, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0351 : BasePool := (.node gPool5p23_pool23_part_0349
    gPool5p23_pool23_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0352 : BasePool := (.leaf ⟨((-2205, -4908, 3744), (-5580,
    3285, 1020), (-2640,
    -2844, -5283)), 0, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0353 : BasePool := (.leaf ⟨((3575, -3250, 4430), (-5182,
    -3751, 1430), (1826,
    -4282, -4615)), 1, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0354 : BasePool := (.node gPool5p23_pool23_part_0352
    gPool5p23_pool23_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0355 : BasePool := (.node gPool5p23_pool23_part_0351
    gPool5p23_pool23_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0356 : BasePool := (.leaf ⟨((-2455, -4990, 3470), (622,
    -3929,
    -5210), (6046, -1622, 1945)), 1, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0357 : BasePool := (.leaf ⟨((1895, -6190, -1030), (-2098,
    -1639,
    5990), (-5914, -1402, -2455)), 1, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0358 : BasePool := (.node gPool5p23_pool23_part_0356
    gPool5p23_pool23_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0359 : BasePool := (.leaf ⟨((2455, 2290, -5630), (5762,
    -2809, 1370), (-1934, -5462, -3065)), 1, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0360 : BasePool := (.leaf ⟨((-5161, 2402, -3250), (-4030,
    -2665, 4430), (302, 5486, 3575)), 1, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0361 : BasePool := (.node gPool5p23_pool23_part_0359
    gPool5p23_pool23_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0362 : BasePool := (.node gPool5p23_pool23_part_0358
    gPool5p23_pool23_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0363 : BasePool := (.node gPool5p23_pool23_part_0355
    gPool5p23_pool23_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0364 : BasePool := (.leaf ⟨((-2633,
    -5294, 2830), (-5794, 1433, -2710), (1570, -3590, -5255)), 1, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0365 : BasePool := (.leaf ⟨((-4391,
    -4790, 862), (-4262, 4345, 2434), (-2350, 1070, -6025)), 1, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0366 : BasePool := (.node gPool5p23_pool23_part_0364
    gPool5p23_pool23_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0367 : BasePool := (.leaf ⟨((1673,
    -550, 6314), (5830, 2695, -1310), (-2486, 5950, 1177)), 1, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0368 : BasePool := (.leaf ⟨((4055, -4930,
    1490), (1394, -775, -6358), (4958, 4250, 569)), 1, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0369 : BasePool := (.node gPool5p23_pool23_part_0367
    gPool5p23_pool23_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0370 : BasePool := (.node gPool5p23_pool23_part_0366
    gPool5p23_pool23_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0371 : BasePool := (.leaf ⟨((-743,
    2350, -6074), (-5630, -3305, -590), (-3274, 5150, 2393)), 1, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0372 : BasePool := (.leaf ⟨((-6025, 1070,
    -2350), (146, -5815, -3022), (-2578, -2830, 5321)), 1, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0373 : BasePool := (.node gPool5p23_pool23_part_0371
    gPool5p23_pool23_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0374 : BasePool := (.leaf ⟨((2519,
    -5110, 3242), (2458, -2345, -5606), (5530, 3370, 1015)), 1, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0375 : BasePool := (.leaf ⟨((-1975,
    -1570, 6050), (3806, -5335, -142), (4958, 3470, 2519)), 1, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0376 : BasePool := (.node gPool5p23_pool23_part_0374
    gPool5p23_pool23_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0377 : BasePool := (.node gPool5p23_pool23_part_0373
    gPool5p23_pool23_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0378 : BasePool := (.node gPool5p23_pool23_part_0370
    gPool5p23_pool23_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0379 : BasePool := (.node gPool5p23_pool23_part_0363
    gPool5p23_pool23_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0380 : BasePool := (.node gPool5p23_pool23_part_0348
    gPool5p23_pool23_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0381 : BasePool := (.node gPool5p23_pool23_part_0317
    gPool5p23_pool23_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0382 : BasePool := (.leaf ⟨((-185, -6230, -2030), (1414,
    1945, -6098), (6398, -610,
    1289)), 1, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0383 : BasePool := (.leaf ⟨((-5591, 3190, -1238), (2662,
    5545, 2266), (2150, 1430,
    -6025)), 1, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0384 : BasePool := (.node gPool5p23_pool23_part_0382
    gPool5p23_pool23_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0385 : BasePool := (.leaf ⟨((-569, -6050, 2458), (-5042,
    1975, 3694), (-4150,
    -1570, -4825)), 1, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0386 : BasePool := (.leaf ⟨((-1129, 2330, -6022), (-1622,
    5815, 2554), (6250,
    1930, -425)), 1, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0387 : BasePool := (.node gPool5p23_pool23_part_0385
    gPool5p23_pool23_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0388 : BasePool := (.node gPool5p23_pool23_part_0384
    gPool5p23_pool23_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0389 : BasePool := (.leaf ⟨((313, 6190, 2134), (-2290,
    2105,
    -5770),
    (-6134, -470, 2263)), 1, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0390 : BasePool := (.leaf ⟨((1063, 6250, 1666), (-2330,
    1945, -5810),
    (-6034, 350, 2537)), 1, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0391 : BasePool := (.node gPool5p23_pool23_part_0389
    gPool5p23_pool23_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0392 : BasePool := (.leaf ⟨((3383, -4870, -2794), (-310,
    3095, -5770),
    (5606, 3110, 1367)), 1, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0393 : BasePool := (.leaf ⟨((-3415, 4970, 2570), (-3766,
    185, -5362), (-4138,
    -4270, 2759)), 1, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0394 : BasePool := (.node gPool5p23_pool23_part_0392
    gPool5p23_pool23_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0395 : BasePool := (.node gPool5p23_pool23_part_0391
    gPool5p23_pool23_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0396 : BasePool := (.node gPool5p23_pool23_part_0388
    gPool5p23_pool23_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0397 : BasePool := (.leaf ⟨((-2665, 1370, -5830), (566,
    -6295, -1738), (-5962, -1210, 2441)), 1, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0398 : BasePool := (.leaf ⟨((-1241, 4930, 4138), (-1538,
    3865, -5066), (-6250, -1930, 425)), 1, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0399 : BasePool := (.node gPool5p23_pool23_part_0397
    gPool5p23_pool23_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0400 : BasePool := (.leaf ⟨((-2329, 5822, 1910),
    (-1730, -2585, 5770), (5878, 1546, 2455)), 1, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0401 : BasePool := (.leaf ⟨((5447, -3646, -70), (3346,
    5047, -2510), (1450, 2050, 6055)), 1, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0402 : BasePool := (.node gPool5p23_pool23_part_0400
    gPool5p23_pool23_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0403 : BasePool := (.node gPool5p23_pool23_part_0399
    gPool5p23_pool23_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0404 : BasePool := (.leaf ⟨((4249, -4382, -2390),
    (4990, 3655, 2170), (-118, -3226, 5705)), 1, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0405 : BasePool := (.leaf ⟨((3449, 218, 5570), (-5210,
    2455, 3130), (-1982, -6074, 1465)), 1, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0406 : BasePool := (.node gPool5p23_pool23_part_0404
    gPool5p23_pool23_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0407 : BasePool := (.leaf ⟨((6343, -674, 1510), (926,
    6407, -1030), (-1370, 1210, 6295)), 1, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0408 : BasePool := (.leaf ⟨((-1177, 2486, -5950), (6314,
    1673,
    -550), (1310, -5830, -2695)), 1, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0409 : BasePool := (.node gPool5p23_pool23_part_0407
    gPool5p23_pool23_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0410 : BasePool := (.node gPool5p23_pool23_part_0406
    gPool5p23_pool23_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0411 : BasePool := (.node gPool5p23_pool23_part_0403
    gPool5p23_pool23_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0412 : BasePool := (.node gPool5p23_pool23_part_0396
    gPool5p23_pool23_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0413 : BasePool := (.leaf ⟨((-743,
    -3626, 5410), (-4774, 4007, 2030), (-4430, -3710, -3095)), 1, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0414 : BasePool := (.leaf ⟨((3481,
    4642, -3050), (1790, -4345, -4570), (-5258, 1594, -3575)), 1, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0415 : BasePool := (.node gPool5p23_pool23_part_0413
    gPool5p23_pool23_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0416 : BasePool := (.leaf ⟨((2537, -1666, 5810), (6034,
    1063, -2330), (-350, 6250, 1945)), 1, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0417 : BasePool := (.leaf ⟨((1433,
    -5794, -2710), (5294, 2633, -2830), (3590, -1570, 5255)), 1, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0418 : BasePool := (.node gPool5p23_pool23_part_0416
    gPool5p23_pool23_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0419 : BasePool := (.node gPool5p23_pool23_part_0415
    gPool5p23_pool23_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0420 : BasePool := (.leaf ⟨((-4073, -4286, 2830), (-4814,
    1927, -4010), (1790, -4570, -4345)), 1, 4, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0421 : BasePool := (.leaf ⟨((-5927, 2686, 790), (-2686,
    -5977, 170), (790, -170, 6505)), 1, 4, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0422 : BasePool := (.node gPool5p23_pool23_part_0420
    gPool5p23_pool23_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0423 : BasePool := (.leaf ⟨((2345, -4666, 3962), (6070,
    1225, -2150), (790, 4438, 4759)), 1, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0424 : BasePool := (.leaf ⟨((3305,
    5150, -2350), (-590, -2393, -6074), (-5630, 3274, -743)), 1, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0425 : BasePool := (.node gPool5p23_pool23_part_0423
    gPool5p23_pool23_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0426 : BasePool := (.node gPool5p23_pool23_part_0422
    gPool5p23_pool23_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0427 : BasePool := (.node gPool5p23_pool23_part_0419
    gPool5p23_pool23_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0428 : BasePool := (.leaf ⟨((4055, -4150, 3050), (-3050,
    -5063, -2834), (4150, 334, -5063)), 1, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0429 : BasePool := (.leaf ⟨((-2455, 1910, -5770), (-3130,
    4937, 2966), (5210, 3866, -937)), 1, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0430 : BasePool := (.node gPool5p23_pool23_part_0428
    gPool5p23_pool23_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0431 : BasePool := (.leaf ⟨((-5305, 3050, -2350), (-3050,
    -887, 5734), (2350, 5734, 2137)), 1, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0432 : BasePool := (.leaf ⟨((-3865, 5066, 1538), (-1930,
    425, -6250), (-4930, -4138, 1241)), 1, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0433 : BasePool := (.node gPool5p23_pool23_part_0431
    gPool5p23_pool23_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0434 : BasePool := (.node gPool5p23_pool23_part_0430
    gPool5p23_pool23_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0435 : BasePool := (.leaf ⟨((4535, -3886, 2702), (4670,
    3065, -3430), (770, 4298, 4889)), 1, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0436 : BasePool := (.leaf ⟨((695, 26, 6518), (2570,
    -6025,
    -250), (5990, 2582, -649)), 1, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0437 : BasePool := (.node gPool5p23_pool23_part_0435
    gPool5p23_pool23_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0438 : BasePool := (.leaf ⟨((295, 5782, -3074), (490,
    3049,
    5782), (6530, -490, -295)), 1, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0439 : BasePool := (.leaf ⟨((5465, -2158, 2906), (-2770,
    -5881, 842), (2330, -1930, -5815)), 1, 5, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0440 : BasePool := (.node gPool5p23_pool23_part_0438
    gPool5p23_pool23_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0441 : BasePool := (.node gPool5p23_pool23_part_0437
    gPool5p23_pool23_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0442 : BasePool := (.node gPool5p23_pool23_part_0434
    gPool5p23_pool23_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0443 : BasePool := (.node gPool5p23_pool23_part_0427
    gPool5p23_pool23_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0444 : BasePool := (.node gPool5p23_pool23_part_0412
    gPool5p23_pool23_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0445 : BasePool := (.leaf ⟨((1655, 2786, -5698), (-4270,
    -3865, -3130), (-4690, 4502,
    839)), 1, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0446 : BasePool := (.leaf ⟨((-295, -6406, 1358), (-4570,
    1175, 4550), (-4690, -742, -4519)),
    1, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0447 : BasePool := (.node gPool5p23_pool23_part_0445
    gPool5p23_pool23_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0448 : BasePool := (.leaf ⟨((-505, 5654, 3278), (4730,
    2585,
    -3730), (-4510, 2078, -4279)),
    1, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0449 : BasePool := (.leaf ⟨((4135, -4334, 2662), (-1870,
    1895, 5990), (-4730, -4538, -41)), 1, 6,
    10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0450 : BasePool := (.node gPool5p23_pool23_part_0448
    gPool5p23_pool23_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0451 : BasePool := (.node gPool5p23_pool23_part_0447
    gPool5p23_pool23_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0452 : BasePool := (.leaf ⟨((-2105, 5770, 2290), (-470,
    2263, -6134), (-6190, -2134,
    -313)), 1, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0453 : BasePool := (.leaf ⟨((-985, -5458, 3494), (-370,
    -3481, -5542), (6470, -1030, 215)),
    1, 6, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0454 : BasePool := (.node gPool5p23_pool23_part_0452
    gPool5p23_pool23_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0455 : BasePool := (.leaf ⟨((3065, 5462, 1934), (-1370,
    2809, -5762), (-5630, 2290,
    2455)), 1, 6, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0456 : BasePool := (.leaf ⟨((-3865, 4930, 1930), (1538,
    -1241, 6250), (5066, 4138, -425)),
    4, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0457 : BasePool := (.node gPool5p23_pool23_part_0455
    gPool5p23_pool23_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0458 : BasePool := (.node gPool5p23_pool23_part_0454
    gPool5p23_pool23_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0459 : BasePool := (.node gPool5p23_pool23_part_0451
    gPool5p23_pool23_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0460 : BasePool := (.leaf ⟨((1511, 6298, -1010), (-3050,
    1625, 5570), (5602,
    -814, 3305)), 4, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0461 : BasePool := (.leaf ⟨((6167, -1394, -1730), (-2194,
    -3017, -5390), (350, 5650,
    -3305)), 4, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0462 : BasePool := (.node gPool5p23_pool23_part_0460
    gPool5p23_pool23_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0463 : BasePool := (.leaf ⟨((-2441, -5830, -1738), (5962,
    -2665, 566), (-1210,
    -1370, 6295)), 4, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0464 : BasePool := (.leaf ⟨((5767, -3010, 806), (370,
    2345,
    6110), (-3094, -5330,
    2233)), 4, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0465 : BasePool := (.node gPool5p23_pool23_part_0463
    gPool5p23_pool23_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0466 : BasePool := (.node gPool5p23_pool23_part_0462
    gPool5p23_pool23_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0467 : BasePool := (.leaf ⟨((-1513, -6230, 1366), (1190,
    -1655, -6230),
    (6266, -1190, 1513)), 4, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0468 : BasePool := (.leaf ⟨((-3305, 3170, -4690), (-1246,
    -5705, -2978),
    (-5522, -610, 3479)), 4, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0469 : BasePool := (.node gPool5p23_pool23_part_0467
    gPool5p23_pool23_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0470 : BasePool := (.leaf ⟨((-4873, 1210, -4214), (-4150,
    -3305,
    3850), (-1414, 5530, 3223)), 4, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0471 : BasePool := (.leaf ⟨((-2935, 1630, -5630), (5234,
    -2105,
    -3338), (-2638, -5990, -359)), 4, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0472 : BasePool := (.node gPool5p23_pool23_part_0470
    gPool5p23_pool23_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0473 : BasePool := (.node gPool5p23_pool23_part_0469
    gPool5p23_pool23_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0474 : BasePool := (.node gPool5p23_pool23_part_0466
    gPool5p23_pool23_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0475 : BasePool := (.node gPool5p23_pool23_part_0459
    gPool5p23_pool23_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0476 : BasePool := (.leaf ⟨((505,
    4730, -4510), (-5654, 2585, 2078), (3278, 3730, 4279)), 4, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0477 : BasePool := (.leaf ⟨((3767, -5090,
    -1694), (2750, 55, 5950), (-4606, -4130, 2167)), 4, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0478 : BasePool := (.node gPool5p23_pool23_part_0476
    gPool5p23_pool23_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0479 : BasePool := (.leaf ⟨((3031, 5810,
    158), (5342, -2855, 2506), (2290, -1030, -6055)), 4, 2, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0480 : BasePool := (.leaf ⟨((-1049, 6470, -82),
    (6218, 985, -1826), (-1790, -370, -6295)), 4, 2, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0481 : BasePool := (.node gPool5p23_pool23_part_0479
    gPool5p23_pool23_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0482 : BasePool := (.node gPool5p23_pool23_part_0478
    gPool5p23_pool23_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0483 : BasePool := (.leaf ⟨((-2009,
    5450, 3038), (-4138, 1225, -4934), (-4670, -3430, 3065)), 4, 2, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0484 : BasePool := (.leaf ⟨((2183, 3190,
    -5294), (4870, -4345, -610), (-3806, -3730, -3817)), 4, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0485 : BasePool := (.node gPool5p23_pool23_part_0483
    gPool5p23_pool23_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0486 : BasePool := (.leaf ⟨((3929,
    5230, -422), (2578, -1465, 5846), (4570, -3670, -2935)), 4, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0487 : BasePool := (.leaf ⟨((-4121, 5090,
    278), (-2722, -1895, -5654), (-4310, -3670, 3305)), 4, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0488 : BasePool := (.node gPool5p23_pool23_part_0486
    gPool5p23_pool23_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0489 : BasePool := (.node gPool5p23_pool23_part_0485
    gPool5p23_pool23_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0490 : BasePool := (.node gPool5p23_pool23_part_0482
    gPool5p23_pool23_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0491 : BasePool := (.leaf ⟨((-5305, 1030, -3710), (1126,
    6455, 182), (3682, -490, -5401)), 4, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0492 : BasePool := (.leaf ⟨((2791, 5570, -2038), (-5038,
    3415, 2434), (3130, 530, 5735)), 4, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0493 : BasePool := (.node gPool5p23_pool23_part_0491
    gPool5p23_pool23_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0494 : BasePool := (.leaf ⟨((-2857, -4730, 3526), (-4730,
    -505, -4510), (3526, -4510, -3193)), 4, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0495 : BasePool := (.leaf ⟨((-233, 1370, -6406), (-6550,
    55,
    250), (106, 6410, 1367)), 4, 3, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0496 : BasePool := (.node gPool5p23_pool23_part_0494
    gPool5p23_pool23_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0497 : BasePool := (.node gPool5p23_pool23_part_0493
    gPool5p23_pool23_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0498 : BasePool := (.leaf ⟨((-3577, -4514, 3130), (686,
    -4073, -5090), (5450, -2450, 2695)), 4, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0499 : BasePool := (.leaf ⟨((1975, -6250, -70), (5782,
    1799,
    2510), (-2374, -818, 6055)), 4, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0500 : BasePool := (.node gPool5p23_pool23_part_0498
    gPool5p23_pool23_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0501 : BasePool := (.leaf ⟨((-1721, 1778, -6070), (-770,
    6185, 2030), (6278, 1246, -1415)), 4, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0502 : BasePool := (.leaf ⟨((985,
    -5830, -2830), (6442, 569, 1070), (-706, -2942, 5815)), 4, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0503 : BasePool := (.node gPool5p23_pool23_part_0501
    gPool5p23_pool23_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0504 : BasePool := (.node gPool5p23_pool23_part_0500
    gPool5p23_pool23_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0505 : BasePool := (.node gPool5p23_pool23_part_0497
    gPool5p23_pool23_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0506 : BasePool := (.node gPool5p23_pool23_part_0490
    gPool5p23_pool23_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0507 : BasePool := (.node gPool5p23_pool23_part_0475
    gPool5p23_pool23_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0508 : BasePool := (.node gPool5p23_pool23_part_0444
    gPool5p23_pool23_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0509 : BasePool := (.node gPool5p23_pool23_part_0381
    gPool5p23_pool23_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p23_pool23_part_0510 : BasePool := (.node gPool5p23_pool23_part_0254
    gPool5p23_pool23_part_0509)

/-- Generated certificate root. -/
noncomputable def pool23 : BasePool := gPool5p23_pool23_part_0510

theorem pool23_ok : poolValid 19 23 dirs19 dirs23 pool23 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
