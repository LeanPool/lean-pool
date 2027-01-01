/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p12 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool12` for the quad geo pool5p12 case. -/
noncomputable abbrev gPool5p12_pool12_part_0000 : BasePool := (.leaf ⟨((4375, 2570, -4150), (2050,
    -6025, -1570), (-4430, -250, -4825)), 4, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0001 : BasePool := (.leaf ⟨((-2345, -370, 6110), (6070,
    -985,
    2270), (790, 6470, 695)), 4, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0002 : BasePool := (.node gPool5p12_pool12_part_0000
    gPool5p12_pool12_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0003 : BasePool := (.leaf ⟨((-6295, -1370, 1210), (-1730,
    3065,
    -5530), (590, -5630, -3305)), 4, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0004 : BasePool := (.leaf ⟨((2935, 3170, -4930), (3670,
    3305, 4310),
    (4570, -4690, -295)), 4, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0005 : BasePool := (.node gPool5p12_pool12_part_0003
    gPool5p12_pool12_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0006 : BasePool := (.node gPool5p12_pool12_part_0002
    gPool5p12_pool12_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0007 : BasePool := (.leaf ⟨((-455, -5530, -3490), (-6430,
    1015, -770), (1190, 3370, -5495)), 4, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0008 : BasePool := (.leaf ⟨((5705, 2170, -2390), (2030,
    -6185,
    -770), (-2510, -70, -6055)), 4, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0009 : BasePool := (.node gPool5p12_pool12_part_0007
    gPool5p12_pool12_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0010 : BasePool := (.leaf ⟨((6505, 170, -790), (530,
    -5735,
    3130), (-610, -3170, -5705)), 4, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0011 : BasePool := (.leaf ⟨((4535, -4670, -770), (-170,
    905,
    -6490),
    (4730, 4510, 505)), 4, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0012 : BasePool := (.node gPool5p12_pool12_part_0010
    gPool5p12_pool12_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0013 : BasePool := (.node gPool5p12_pool12_part_0009
    gPool5p12_pool12_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0014 : BasePool := (.node gPool5p12_pool12_part_0006
    gPool5p12_pool12_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0015 : BasePool := (.leaf ⟨((1945, -6250, 350), (-3250,
    -695, 5650), (-5350, -1850, -3305)), 4, 0, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0016 : BasePool := (.leaf ⟨((-21, 2772, 5940), (2772,
    -5379,
    2520), (5940, 2520, -1155)), 0, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0017 : BasePool := (.node gPool5p12_pool12_part_0015
    gPool5p12_pool12_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0018 : BasePool := (.leaf ⟨((5157, -2424, 3240), (1800,
    6075,
    1680), (-3624, -432, 5445)), 0, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0019 : BasePool := (.leaf ⟨((-3267, 2844, -4920), (5340,
    -405, -3780),
    (-1944, -5892, -2115)), 0, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0020 : BasePool := (.node gPool5p12_pool12_part_0018
    gPool5p12_pool12_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0021 : BasePool := (.node gPool5p12_pool12_part_0017
    gPool5p12_pool12_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0022 : BasePool := (.leaf ⟨((-4989, 4248, 180), (2952,
    3261,
    4860), (3060, 3780, -4395)), 0, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0023 : BasePool := (.leaf ⟨((6165, -180, -2220), (2004,
    -2403, 5760),
    (-972, -6096, -2205)), 0, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0024 : BasePool := (.node gPool5p12_pool12_part_0022
    gPool5p12_pool12_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0025 : BasePool := (.leaf ⟨((-4125, 2700, -4320), (1836,
    5973,
    1980), (4752, 36, -4515)), 0, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0026 : BasePool := (.leaf ⟨((-189, -6552, 60), (5352,
    -189,
    -3780),
    (3780, -60, 5355)), 0, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0027 : BasePool := (.node gPool5p12_pool12_part_0025
    gPool5p12_pool12_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0028 : BasePool := (.node gPool5p12_pool12_part_0024
    gPool5p12_pool12_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0029 : BasePool := (.node gPool5p12_pool12_part_0021
    gPool5p12_pool12_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0030 : BasePool := (.node gPool5p12_pool12_part_0014
    gPool5p12_pool12_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0031 : BasePool := (.leaf ⟨((-4989, -3852,
    1800), (-1548, -939, -6300), (3960, -5220, -195)), 0, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0032 : BasePool := (.leaf ⟨((-4131, -708,
    5040), (-1692, -5931, -2220), (4800, -2700, 3555)), 0, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0033 : BasePool := (.node gPool5p12_pool12_part_0031
    gPool5p12_pool12_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0034 : BasePool := (.leaf ⟨((6459,
    -288, -1080), (288, -5691, 3240), (-1080, -3240, -5595)), 0, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0035 : BasePool := (.leaf ⟨((-1125,
    4800, 4320), (6336, -27, 1680), (1248, 4464, -4635)), 0, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0036 : BasePool := (.node gPool5p12_pool12_part_0034
    gPool5p12_pool12_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0037 : BasePool := (.node gPool5p12_pool12_part_0033
    gPool5p12_pool12_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0038 : BasePool := (.leaf ⟨((-6501, 432, -720), (432,
    -3099,
    -5760), (-720, -5760, 3045)), 0, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0039 : BasePool := (.leaf ⟨((6165, 1020, 1980), (1476,
    2493,
    -5880), (-1668, 5976, 2115)), 0, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0040 : BasePool := (.node gPool5p12_pool12_part_0038
    gPool5p12_pool12_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0041 : BasePool := (.leaf ⟨((-4293, 4920, 576), (1224,
    315,
    6432), (4800, 4320, -1125)), 0, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0042 : BasePool := (.leaf ⟨((2781,
    -720, -5892), (4800, -3555, 2700), (-3492, -5460, -981)), 0, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0043 : BasePool := (.node gPool5p12_pool12_part_0041
    gPool5p12_pool12_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0044 : BasePool := (.node gPool5p12_pool12_part_0040
    gPool5p12_pool12_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0045 : BasePool := (.node gPool5p12_pool12_part_0037
    gPool5p12_pool12_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0046 : BasePool := (.leaf ⟨((3435, -5580, 180), (-1548,
    -1155, -6264), (5364, 3240, -1923)), 0, 2, 14,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0047 : BasePool := (.leaf ⟨((-4437, 1020, -4716), (-4284,
    2115, 4488), (2220, 6120, -765)), 0, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0048 : BasePool := (.node gPool5p12_pool12_part_0046
    gPool5p12_pool12_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0049 : BasePool := (.leaf ⟨((-4029, 3780, -3528), (3780,
    5205, 1260), (3528, -1260, -5379)), 0, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0050 : BasePool := (.leaf ⟨((-2115, 1020, 6120), (5508,
    3285, 1356), (-2856, 5580, -1917)), 0, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0051 : BasePool := (.node gPool5p12_pool12_part_0049
    gPool5p12_pool12_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0052 : BasePool := (.node gPool5p12_pool12_part_0048
    gPool5p12_pool12_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0053 : BasePool := (.leaf ⟨((2115, 1020, -6120), (5508,
    -3285, 1356), (-2856, -5580, -1917)), 0, 3,
    8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0054 : BasePool := (.leaf ⟨((6363, 1560, 216), (-216,
    1755,
    -6312), (-1560, 6120, 1755)), 0, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0055 : BasePool := (.node gPool5p12_pool12_part_0053
    gPool5p12_pool12_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0056 : BasePool := (.leaf ⟨((5355, -2220, 3060), (2988,
    -765, -5784), (2316, 6120, 387)), 0, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0057 : BasePool := (.leaf ⟨((3645, -4380, 3240), (4068,
    -405, -5124), (3624, 4860, 2493)), 0, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0058 : BasePool := (.node gPool5p12_pool12_part_0056
    gPool5p12_pool12_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0059 : BasePool := (.node gPool5p12_pool12_part_0055
    gPool5p12_pool12_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0060 : BasePool := (.node gPool5p12_pool12_part_0052
    gPool5p12_pool12_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0061 : BasePool := (.node gPool5p12_pool12_part_0045
    gPool5p12_pool12_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0062 : BasePool := (.node gPool5p12_pool12_part_0030
    gPool5p12_pool12_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0063 : BasePool := (.leaf ⟨((-4923, 1800, -3936), (264,
    6075, 2448), (4320,
    1680, -4635)), 0, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0064 : BasePool := (.leaf ⟨((5859, 1680, -2412), (2880,
    -2205, 5460), (588, -5940,
    -2709)), 0, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0065 : BasePool := (.node gPool5p12_pool12_part_0063
    gPool5p12_pool12_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0066 : BasePool := (.leaf ⟨((3435, 180, -5580), (-2988,
    -5475, -2016), (-4716,
    3600, -2787)), 0, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0067 : BasePool := (.leaf ⟨((-1437, -3060, 5616), (4716,
    -4395, -1188), (4320,
    3780, 3165)), 0, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0068 : BasePool := (.node gPool5p12_pool12_part_0066
    gPool5p12_pool12_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0069 : BasePool := (.node gPool5p12_pool12_part_0065
    gPool5p12_pool12_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0070 : BasePool := (.leaf ⟨((-1155, 3240, 5580), (-3240,
    4611,
    -3348), (-5580, -3348, 789)), 0, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0071 : BasePool := (.leaf ⟨((2115, -6204, 72), (-1980,
    -747,
    -6204),
    (5880, 1980, -2115)), 0, 6, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0072 : BasePool := (.node gPool5p12_pool12_part_0070
    gPool5p12_pool12_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0073 : BasePool := (.leaf ⟨((-3645, -36, 5448), (-5340,
    1323,
    -3564), (-1080, -6420, -765)), 0, 6, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0074 : BasePool := (.leaf ⟨((4105, 70, -5110), (4130,
    3815,
    3370),
    (3010, -5330, 2345)), 2, 0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0075 : BasePool := (.node gPool5p12_pool12_part_0073
    gPool5p12_pool12_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0076 : BasePool := (.node gPool5p12_pool12_part_0072
    gPool5p12_pool12_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0077 : BasePool := (.node gPool5p12_pool12_part_0069
    gPool5p12_pool12_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0078 : BasePool := (.leaf ⟨((6455, -490, 1030),
    (-1010, 295, 6470), (-530, -6530, 215)), 2, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0079 : BasePool := (.leaf ⟨((-1945, 6230, 610), (-4030,
    -1735, 4870), (4790, 1070, 4345)), 2, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0080 : BasePool := (.node gPool5p12_pool12_part_0078
    gPool5p12_pool12_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0081 : BasePool := (.leaf ⟨((3305, -3850, 4150),
    (-2350, -5305, -3050), (5150, 50, -4055)), 2, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0082 : BasePool := (.leaf ⟨((4105, -4130, -3010), (-70,
    3815, -5330), (5110, 3370, 2345)), 2, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0083 : BasePool := (.node gPool5p12_pool12_part_0081
    gPool5p12_pool12_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0084 : BasePool := (.node gPool5p12_pool12_part_0080
    gPool5p12_pool12_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0085 : BasePool := (.leaf ⟨((-4585, -370,
    -4670), (1030, 6295, -1510), (4570, -1790, -4345)), 2, 0, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0086 : BasePool := (.leaf ⟨((2105, -5990,
    -1630), (-6190, -1895, -1030), (470, 1870, -6265)), 3, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0087 : BasePool := (.node gPool5p12_pool12_part_0085
    gPool5p12_pool12_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0088 : BasePool := (.leaf ⟨((-5945, 530,
    2710), (-2570, -3415, -4970), (1010, -5570, 3305)), 3, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0089 : BasePool := (.leaf ⟨((3305, -5570,
    1010), (-4970, -3415, -2570), (2710, 530, -5945)), 3, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0090 : BasePool := (.node gPool5p12_pool12_part_0088
    gPool5p12_pool12_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0091 : BasePool := (.node gPool5p12_pool12_part_0087
    gPool5p12_pool12_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0092 : BasePool := (.node gPool5p12_pool12_part_0084
    gPool5p12_pool12_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0093 : BasePool := (.node gPool5p12_pool12_part_0077
    gPool5p12_pool12_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0094 : BasePool := (.leaf ⟨((-4615, -4430, 1430), (-2330,
    455, -6110), (4030, -4810, -1895)), 3, 0, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0095 : BasePool := (.leaf ⟨((-55, -2750, -5950), (250,
    5945,
    -2750), (6550, -250, 55)), 3, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0096 : BasePool := (.node gPool5p12_pool12_part_0094
    gPool5p12_pool12_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0097 : BasePool := (.leaf ⟨((-3305, 350, 5650), (-5350,
    1945, -3250), (-1850, -6250, -695)), 3, 0, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0098 : BasePool := (.leaf ⟨((-1945, 3250, 5350), (6250,
    695,
    1850), (350, 5650, -3305)), 4, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0099 : BasePool := (.node gPool5p12_pool12_part_0097
    gPool5p12_pool12_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0100 : BasePool := (.node gPool5p12_pool12_part_0096
    gPool5p12_pool12_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0101 : BasePool := (.leaf ⟨((2855, 4030, -4310), (5830,
    -2665, 1370), (-910, -4430, -4745)), 4, 0,
    14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0102 : BasePool := (.leaf ⟨((-4745, 4430, -910), (1370,
    2665, 5830), (4310, 4030, -2855)), 4, 0, 17,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0103 : BasePool := (.node gPool5p12_pool12_part_0101
    gPool5p12_pool12_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0104 : BasePool := (.leaf ⟨((-3261, 2952, 4860), (4248,
    4989, -180), (-3780, 3060, -4395)), 0, 1, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0105 : BasePool := (.leaf ⟨((6075, 1800, 1680), (-264,
    4923,
    -4320), (-2448, 3936, 4635)), 0, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0106 : BasePool := (.node gPool5p12_pool12_part_0104
    gPool5p12_pool12_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0107 : BasePool := (.node gPool5p12_pool12_part_0103
    gPool5p12_pool12_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0108 : BasePool := (.node gPool5p12_pool12_part_0100
    gPool5p12_pool12_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0109 : BasePool := (.leaf ⟨((1917, 1356, -6120), (-5580,
    3285, -1020), (2856, 5508, 2115)),
    0, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0110 : BasePool := (.leaf ⟨((4125, -2700, -4320), (-1836,
    -5973, 1980), (-4752, -36, -4515)), 0, 1,
    8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0111 : BasePool := (.node gPool5p12_pool12_part_0109
    gPool5p12_pool12_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0112 : BasePool := (.leaf ⟨((4395, 3060, -3780), (-4716,
    1437, -4320), (-1188, 5616, 3165)), 0,
    1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0113 : BasePool := (.leaf ⟨((-3285, 5220, 2220), (-4164,
    -477, -5040), (-3852, -3936, 3555)), 0, 1,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0114 : BasePool := (.node gPool5p12_pool12_part_0112
    gPool5p12_pool12_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0115 : BasePool := (.node gPool5p12_pool12_part_0111
    gPool5p12_pool12_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0116 : BasePool := (.leaf ⟨((-4923, 3936, 1800), (-4320,
    -4635, -1680), (264, -2448,
    6075)), 0, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0117 : BasePool := (.leaf ⟨((3435, 180, -5580), (5364,
    -1923, 3240), (-1548, -6264,
    -1155)), 0, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0118 : BasePool := (.node gPool5p12_pool12_part_0116
    gPool5p12_pool12_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0119 : BasePool := (.leaf ⟨((2205, -5460, -2880), (-3276,
    1557, -5460), (5232,
    3276, -2205)), 0, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0120 : BasePool := (.leaf ⟨((-2493, 1476, 5880), (1020,
    -6165, 1980), (5976, 1668,
    2115)), 0, 1, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0121 : BasePool := (.node gPool5p12_pool12_part_0119
    gPool5p12_pool12_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0122 : BasePool := (.node gPool5p12_pool12_part_0118
    gPool5p12_pool12_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0123 : BasePool := (.node gPool5p12_pool12_part_0115
    gPool5p12_pool12_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0124 : BasePool := (.node gPool5p12_pool12_part_0108
    gPool5p12_pool12_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0125 : BasePool := (.node gPool5p12_pool12_part_0093
    gPool5p12_pool12_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0126 : BasePool := (.node gPool5p12_pool12_part_0062
    gPool5p12_pool12_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0127 : BasePool := (.leaf ⟨((-1317, 5544,
    3240), (6120, 2085, -1080), (-1944, 2808, -5595)), 0, 1, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0128 : BasePool := (.leaf ⟨((4989, -180,
    -4248), (3060, -4395, 3780), (-2952, -4860, -3261)), 0, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0129 : BasePool := (.node gPool5p12_pool12_part_0127
    gPool5p12_pool12_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0130 : BasePool := (.leaf ⟨((6165,
    2220, -180), (972, -2205, 6096), (2004, -5760, -2403)), 0, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0131 : BasePool := (.leaf ⟨((-4677, -1080,
    4464), (-4536, 2085, -4248), (-720, -6120, -2235)), 0, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0132 : BasePool := (.node gPool5p12_pool12_part_0130
    gPool5p12_pool12_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0133 : BasePool := (.node gPool5p12_pool12_part_0129
    gPool5p12_pool12_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0134 : BasePool := (.leaf ⟨((5691, 2880, -1512), (-2880,
    3045, -5040), (-1512, 5040, 3909)), 0, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0135 : BasePool := (.leaf ⟨((5157, 1800, -3624), (-2424,
    6075, -432), (3240, 1680, 5445)), 0, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0136 : BasePool := (.node gPool5p12_pool12_part_0134
    gPool5p12_pool12_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0137 : BasePool := (.leaf ⟨((6237, 1980, -384), (1884,
    -6165, -1188), (-720, 1020, -6435)), 0, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0138 : BasePool := (.leaf ⟨((2115, -5880, -1980), (72,
    2115,
    -6204), (6204, 1980, 747)), 0, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0139 : BasePool := (.node gPool5p12_pool12_part_0137
    gPool5p12_pool12_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0140 : BasePool := (.node gPool5p12_pool12_part_0136
    gPool5p12_pool12_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0141 : BasePool := (.node gPool5p12_pool12_part_0133
    gPool5p12_pool12_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0142 : BasePool := (.leaf ⟨((315, 4920, 4320), (5832,
    1755,
    -2424), (-2976, 3960, -4293)), 0, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0143 : BasePool := (.leaf ⟨((5859, 1680, 2412), (2880,
    -2205, -5460), (-588, 5940, -2709)), 0, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0144 : BasePool := (.node gPool5p12_pool12_part_0142
    gPool5p12_pool12_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0145 : BasePool := (.leaf ⟨((-6237, -60, -2016), (1116,
    5355, -3612), (1680, -3780, -5085)), 0, 2, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0146 : BasePool := (.leaf ⟨((3099, -5760, 432), (5760,
    3045,
    -720), (432, 720, 6501)), 0, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0147 : BasePool := (.node gPool5p12_pool12_part_0145
    gPool5p12_pool12_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0148 : BasePool := (.node gPool5p12_pool12_part_0144
    gPool5p12_pool12_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0149 : BasePool := (.leaf ⟨((-5085, -1680, -3780),
    (-4032,
    675, 5124), (-924, 6300, -1557)), 0, 2,
    20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0150 : BasePool := (.leaf ⟨((-4635, 4320, -1680), (1248,
    -1125, -6336), (-4464, -4800, -27)), 0, 2, 20,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0151 : BasePool := (.node gPool5p12_pool12_part_0149
    gPool5p12_pool12_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0152 : BasePool := (.leaf ⟨((-4515, 1980, 4320), (-4572,
    -3435, -3204), (1296, -5220, 3747)), 0, 3,
    5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0153 : BasePool := (.leaf ⟨((5661, 3060, -1248), (-2220,
    5355, 3060), (2448, -2220, 5661)), 0, 3, 7,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0154 : BasePool := (.node gPool5p12_pool12_part_0152
    gPool5p12_pool12_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0155 : BasePool := (.node gPool5p12_pool12_part_0151
    gPool5p12_pool12_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0156 : BasePool := (.node gPool5p12_pool12_part_0148
    gPool5p12_pool12_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0157 : BasePool := (.node gPool5p12_pool12_part_0141
    gPool5p12_pool12_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0158 : BasePool := (.leaf ⟨((5475, 180, -3600), (-2988,
    -3435, -4716),
    (-2016, 5580, -2787)), 0, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0159 : BasePool := (.leaf ⟨((-6147, -1260, 1896), (2004,
    -405, 6228),
    (-1080, 6420, 765)), 0, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0160 : BasePool := (.node gPool5p12_pool12_part_0158
    gPool5p12_pool12_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0161 : BasePool := (.leaf ⟨((4293, -3960, 2976), (-2424,
    1755, 5832),
    (-4320, -4920, -315)), 0, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0162 : BasePool := (.leaf ⟨((6435, -36, 1248), (-1020,
    3627,
    5364), (-720,
    -5460, 3555)), 0, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0163 : BasePool := (.node gPool5p12_pool12_part_0161
    gPool5p12_pool12_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0164 : BasePool := (.node gPool5p12_pool12_part_0160
    gPool5p12_pool12_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0165 : BasePool := (.leaf ⟨((4395, -3996, -2772), (-4860,
    -3747,
    -2304), (-180, 3600, -5475)), 0, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0166 : BasePool := (.leaf ⟨((-2205, 6096, 972), (-5760,
    -2403, 2004),
    (2220, -180, 6165)), 0, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0167 : BasePool := (.node gPool5p12_pool12_part_0165
    gPool5p12_pool12_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0168 : BasePool := (.leaf ⟨((4125, 432, -5076), (-4320,
    -3165,
    -3780), (-2700, 5724, -1707)), 0, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0169 : BasePool := (.leaf ⟨((-3435, -1548, 5364), (-5580,
    1155,
    -3240), (-180, -6264, -1923)), 0, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0170 : BasePool := (.node gPool5p12_pool12_part_0168
    gPool5p12_pool12_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0171 : BasePool := (.node gPool5p12_pool12_part_0167
    gPool5p12_pool12_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0172 : BasePool := (.node gPool5p12_pool12_part_0164
    gPool5p12_pool12_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0173 : BasePool := (.leaf ⟨((-5475, 2016,
    -2988), (3600, 2787, -4716), (-180, -5580, -3435)), 0, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0174 : BasePool := (.leaf ⟨((-1125, 1248,
    6336), (4320, -4635, 1680), (4800, 4464, -27)), 0, 6, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0175 : BasePool := (.node gPool5p12_pool12_part_0173
    gPool5p12_pool12_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0176 : BasePool := (.leaf ⟨((5283, 2844,
    2640), (-1020, -3285, 5580), (3744, -4908, -2205)), 0, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0177 : BasePool := (.leaf ⟨((-1323, 2436,
    5940), (6300, -675, 1680), (1236, 6048, -2205)), 0, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0178 : BasePool := (.node gPool5p12_pool12_part_0176
    gPool5p12_pool12_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0179 : BasePool := (.node gPool5p12_pool12_part_0175
    gPool5p12_pool12_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0180 : BasePool := (.leaf ⟨((5931,
    -1692, 2220), (-708, 4131, 5040), (-2700, -4800, 3555)), 0, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0181 : BasePool := (.leaf ⟨((3099, 432,
    -5760), (432, 6501, 720), (5760, -720, 3045)), 0, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0182 : BasePool := (.node gPool5p12_pool12_part_0180
    gPool5p12_pool12_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0183 : BasePool := (.leaf ⟨((-5355, -3780,
    60), (-3612, 5085, -2016), (1116, -1680, -6237)), 0, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0184 : BasePool := (.leaf ⟨((-5595, 1080, 3240),
    (2808, -2085, 5544), (1944, 6120, 1317)), 0, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0185 : BasePool := (.node gPool5p12_pool12_part_0183
    gPool5p12_pool12_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0186 : BasePool := (.node gPool5p12_pool12_part_0182
    gPool5p12_pool12_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0187 : BasePool := (.node gPool5p12_pool12_part_0179
    gPool5p12_pool12_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0188 : BasePool := (.node gPool5p12_pool12_part_0172
    gPool5p12_pool12_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0189 : BasePool := (.node gPool5p12_pool12_part_0157
    gPool5p12_pool12_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0190 : BasePool := (.leaf ⟨((-3435, 5220, -1980), (-3492,
    -195, 5544), (4356, 3960, 2883)), 0, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0191 : BasePool := (.leaf ⟨((-5973, -1980, 1836), (36,
    -4515, -4752), (2700, -4320, 4125)), 0, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0192 : BasePool := (.node gPool5p12_pool12_part_0190
    gPool5p12_pool12_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0193 : BasePool := (.leaf ⟨((5595, 1080, -3240), (2808,
    2085, 5544), (1944, -6120, 1317)), 0, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0194 : BasePool := (.leaf ⟨((-1317, 6120, 1944), (5544,
    2085, -2808), (-3240, 1080, -5595)), 0, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0195 : BasePool := (.node gPool5p12_pool12_part_0193
    gPool5p12_pool12_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0196 : BasePool := (.node gPool5p12_pool12_part_0192
    gPool5p12_pool12_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0197 : BasePool := (.leaf ⟨((-2115, -1980, 5880), (1668,
    -6165, -1476), (5976, 1020, 2493)), 0, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0198 : BasePool := (.leaf ⟨((5787, 2640, -1584), (1584,
    -5445, -3288), (-2640, 2520, -5445)), 0, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0199 : BasePool := (.node gPool5p12_pool12_part_0197
    gPool5p12_pool12_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0200 : BasePool := (.leaf ⟨((-5733, -2880, 1344), (1344,
    315, 6408), (-2880, 5880, 315)), 0, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0201 : BasePool := (.leaf ⟨((-2115, 3780, 4920), (5892,
    -405, 2844), (1944, 5340, -3267)), 0, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0202 : BasePool := (.node gPool5p12_pool12_part_0200
    gPool5p12_pool12_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0203 : BasePool := (.node gPool5p12_pool12_part_0199
    gPool5p12_pool12_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0204 : BasePool := (.node gPool5p12_pool12_part_0196
    gPool5p12_pool12_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0205 : BasePool := (.leaf ⟨((-4677, 720, 4536), (-4464,
    -2235, -4248), (1080, -6120, 2085)),
    0, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0206 : BasePool := (.leaf ⟨((-6165, 1020, -1980), (1188,
    6435, -384), (1884, -720, -6237)), 0, 3,
    20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0207 : BasePool := (.node gPool5p12_pool12_part_0205
    gPool5p12_pool12_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0208 : BasePool := (.leaf ⟨((-4893, 1260, -4176), (3276,
    5205, -2268), (2880, -3780, -4515)), 0,
    3, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0209 : BasePool := (.leaf ⟨((-3045, -2880, 5040), (-2880,
    5691, 1512), (-5040, -1512, -3909)), 0, 6,
    6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0210 : BasePool := (.node gPool5p12_pool12_part_0208
    gPool5p12_pool12_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0211 : BasePool := (.node gPool5p12_pool12_part_0207
    gPool5p12_pool12_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0212 : BasePool := (.leaf ⟨((-3555, -1248, 5364), (-720,
    6435, 1020), (-5460, -36,
    -3627)), 0, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0213 : BasePool := (.leaf ⟨((-2205, 2880, 5460), (1680,
    5859, -2412), (-5940, 588,
    -2709)), 0, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0214 : BasePool := (.node gPool5p12_pool12_part_0212
    gPool5p12_pool12_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0215 : BasePool := (.leaf ⟨((5355, 1116, 3612), (-60,
    -6237,
    2016), (3780, -1680,
    -5085)), 0, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0216 : BasePool := (.leaf ⟨((5161, -3302, 2330), (-1370,
    -4985, -4030), (3802, 2686,
    -4615)), 2, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0217 : BasePool := (.node gPool5p12_pool12_part_0215
    gPool5p12_pool12_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0218 : BasePool := (.node gPool5p12_pool12_part_0214
    gPool5p12_pool12_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0219 : BasePool := (.node gPool5p12_pool12_part_0211
    gPool5p12_pool12_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0220 : BasePool := (.node gPool5p12_pool12_part_0204
    gPool5p12_pool12_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0221 : BasePool := (.leaf ⟨((4103, -3946, 3250), (3754,
    -503, -5350), (3470, 5210, 1945)), 2, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0222 : BasePool := (.leaf ⟨((-5305, 3710, 1030), (3682,
    5401,
    -490), (-1126, 182, -6455)), 2, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0223 : BasePool := (.node gPool5p12_pool12_part_0221
    gPool5p12_pool12_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0224 : BasePool := (.leaf ⟨((-2681, 4942, -3370), (-5090,
    55,
    4130), (3142, 4306, 3815)), 2, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0225 : BasePool := (.leaf ⟨((-6553, -154, -50), (-154,
    5303,
    3850),
    (-50, 3850, -5305)), 2, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0226 : BasePool := (.node gPool5p12_pool12_part_0224
    gPool5p12_pool12_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0227 : BasePool := (.node gPool5p12_pool12_part_0223
    gPool5p12_pool12_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0228 : BasePool := (.leaf ⟨((-2473, 86, 6070), (-986,
    -6473,
    -310), (5990, -1030, 2455)), 2, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0229 : BasePool := (.leaf ⟨((4919, 842, -4250), (-4310,
    295,
    -4930),
    (-442, 6494, 775)), 2, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0230 : BasePool := (.node gPool5p12_pool12_part_0228
    gPool5p12_pool12_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0231 : BasePool := (.leaf ⟨((55, -3110, -5770), (-6218,
    1801, -1030),
    (2074, 5482, -2935)), 2, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0232 : BasePool := (.leaf ⟨((-3479, 1078, 5450), (4250,
    -3625, 3430), (3578,
    5354, 1225)), 2, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0233 : BasePool := (.node gPool5p12_pool12_part_0231
    gPool5p12_pool12_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0234 : BasePool := (.node gPool5p12_pool12_part_0230
    gPool5p12_pool12_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0235 : BasePool := (.node gPool5p12_pool12_part_0227
    gPool5p12_pool12_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0236 : BasePool := (.leaf ⟨((-887, 5734, 3050), (5734,
    2137,
    -2350), (-3050, 2350, -5305)), 2, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0237 : BasePool := (.leaf ⟨((-4937, -4310, 134), (-4090,
    4745,
    1930), (-1366, 1370, -6263)), 2, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0238 : BasePool := (.node gPool5p12_pool12_part_0236
    gPool5p12_pool12_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0239 : BasePool := (.leaf ⟨((6215, 1370, 1570), (-1594,
    -55,
    6358), (1342, -6410, 281)), 2, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0240 : BasePool := (.leaf ⟨((6473, -310, -986), (1030,
    2455,
    5990), (86,
    -6070, 2473)), 2, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0241 : BasePool := (.node gPool5p12_pool12_part_0239
    gPool5p12_pool12_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0242 : BasePool := (.node gPool5p12_pool12_part_0238
    gPool5p12_pool12_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0243 : BasePool := (.leaf ⟨((5705, -3130, 790), (-1414,
    -3865,
    -5102), (2902, 4270, -4039)), 2, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0244 : BasePool := (.leaf ⟨((5303, -3850, 154), (-3850,
    -5305, -50),
    (154, -50, -6553)), 2, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0245 : BasePool := (.node gPool5p12_pool12_part_0243
    gPool5p12_pool12_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0246 : BasePool := (.leaf ⟨((5047, 1030, -4054), (490,
    -6455, -1030),
    (-4154, 490, -5047)), 2, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0247 : BasePool := (.leaf ⟨((-5353, -1930, -3254), (-470,
    -5255, 3890),
    (-3754, 3410, 4153)), 2, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0248 : BasePool := (.node gPool5p12_pool12_part_0246
    gPool5p12_pool12_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0249 : BasePool := (.node gPool5p12_pool12_part_0245
    gPool5p12_pool12_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0250 : BasePool := (.node gPool5p12_pool12_part_0242
    gPool5p12_pool12_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0251 : BasePool := (.node gPool5p12_pool12_part_0235
    gPool5p12_pool12_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0252 : BasePool := (.node gPool5p12_pool12_part_0220
    gPool5p12_pool12_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0253 : BasePool := (.node gPool5p12_pool12_part_0189
    gPool5p12_pool12_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0254 : BasePool := (.node gPool5p12_pool12_part_0126
    gPool5p12_pool12_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0255 : BasePool := (.leaf ⟨((-4745, 4270, 1490), (2114,
    185,
    6202), (3998, 4970, -1511)), 2, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0256 : BasePool := (.leaf ⟨((-3865, -1930, 4930), (-5066,
    -425, -4138), (1538, -6250, -1241)), 2, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0257 : BasePool := (.node gPool5p12_pool12_part_0255
    gPool5p12_pool12_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0258 : BasePool := (.leaf ⟨((-4375, 2570, 4150), (2314,
    -3815, 4802), (4298, 4670, 1639)), 2, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0259 : BasePool := (.leaf ⟨((4999, -3110, 2882), (-1318,
    3095, 5626), (-4030, -4870, 1735)), 2, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0260 : BasePool := (.node gPool5p12_pool12_part_0258
    gPool5p12_pool12_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0261 : BasePool := (.node gPool5p12_pool12_part_0257
    gPool5p12_pool12_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0262 : BasePool := (.leaf ⟨((-4409, 4690, 1238), (-3262,
    -4105, 3934), (3590, 2030, 5095)), 2, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0263 : BasePool := (.leaf ⟨((4825, 1570, -4150), (-3694,
    -1975, -5042), (-2458, 6050, -569)), 2, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0264 : BasePool := (.node gPool5p12_pool12_part_0262
    gPool5p12_pool12_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0265 : BasePool := (.leaf ⟨((4135, -4730, -1870), (-4906,
    -4345, 142), (-1342, 1310, -6281)), 2, 2, 14,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0266 : BasePool := (.leaf ⟨((-6119, 1930, -1342), (58,
    3865,
    5294), (2350, 4930, -3625)), 2, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0267 : BasePool := (.node gPool5p12_pool12_part_0265
    gPool5p12_pool12_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0268 : BasePool := (.node gPool5p12_pool12_part_0264
    gPool5p12_pool12_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0269 : BasePool := (.node gPool5p12_pool12_part_0261
    gPool5p12_pool12_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0270 : BasePool := (.leaf ⟨((3625, 4930, -2350), (-194,
    2935, 5858), (5458, -3170, 1769)),
    2, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0271 : BasePool := (.leaf ⟨((4121, 4430, -2522), (4622,
    -4615, -554), (-2150, -1430, -6025)), 2, 2,
    18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0272 : BasePool := (.node gPool5p12_pool12_part_0270
    gPool5p12_pool12_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0273 : BasePool := (.leaf ⟨((3943, -5210, -526), (4310,
    2855, 4030), (-2974, -2770, 5143)), 2, 2,
    19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0274 : BasePool := (.leaf ⟨((-2665, 1370, 5830), (566,
    -6295, 1738), (5962, 1210, 2441)), 2, 2, 19,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0275 : BasePool := (.node gPool5p12_pool12_part_0273
    gPool5p12_pool12_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0276 : BasePool := (.node gPool5p12_pool12_part_0272
    gPool5p12_pool12_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0277 : BasePool := (.leaf ⟨((-6263, -1490, -1234), (50,
    4055, -5150), (1934, -4930, -3863)),
    2, 2, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0278 : BasePool := (.leaf ⟨((-1673, 550, 6314), (5830,
    2695,
    1310), (-2486, 5950, -1177)), 2, 3,
    1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0279 : BasePool := (.node gPool5p12_pool12_part_0277
    gPool5p12_pool12_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0280 : BasePool := (.leaf ⟨((3529, -3890, -3922), (3778,
    5095, -1654), (4030, -1370, 4985)), 2, 3,
    7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0281 : BasePool := (.leaf ⟨((6167, 350, 2194), (1730,
    3305,
    -5390), (-1394, 5650, 3017)), 2, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0282 : BasePool := (.node gPool5p12_pool12_part_0280
    gPool5p12_pool12_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0283 : BasePool := (.node gPool5p12_pool12_part_0279
    gPool5p12_pool12_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0284 : BasePool := (.node gPool5p12_pool12_part_0276
    gPool5p12_pool12_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0285 : BasePool := (.node gPool5p12_pool12_part_0269
    gPool5p12_pool12_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0286 : BasePool := (.leaf ⟨((-6089, -1910, -1498), (2198,
    -6055, -1214), (-1030,
    -1630, 6265)), 2, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0287 : BasePool := (.leaf ⟨((3049, 490, -5782), (-5782,
    -295, -3074), (-490, 6530,
    295)), 2, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0288 : BasePool := (.node gPool5p12_pool12_part_0286
    gPool5p12_pool12_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0289 : BasePool := (.leaf ⟨((4457, 3470, -3326), (-2290,
    -2455, -5630), (-4226,
    4990, -457)), 2, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0290 : BasePool := (.leaf ⟨((5447, 2270, 2854), (-3250,
    695,
    5650), (1654, -6110,
    1703)), 2, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0291 : BasePool := (.node gPool5p12_pool12_part_0289
    gPool5p12_pool12_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0292 : BasePool := (.node gPool5p12_pool12_part_0288
    gPool5p12_pool12_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0293 : BasePool := (.leaf ⟨((2935, -5630, -1630), (4286,
    3305, -3698),
    (3998, 590, 5161)), 2, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0294 : BasePool := (.leaf ⟨((-6055, -1030, 2290), (-2506,
    2855, -5342), (-158,
    -5810, -3031)), 2, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0295 : BasePool := (.node gPool5p12_pool12_part_0293
    gPool5p12_pool12_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0296 : BasePool := (.leaf ⟨((6103, 2350, 446), (2270,
    -5305,
    -3110),
    (-754, 3050, -5753)), 2, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0297 : BasePool := (.leaf ⟨((-4999, 1010, -4118), (-1118,
    -6455, -226),
    (-4090, 530, 5095)), 2, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0298 : BasePool := (.node gPool5p12_pool12_part_0296
    gPool5p12_pool12_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0299 : BasePool := (.node gPool5p12_pool12_part_0295
    gPool5p12_pool12_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0300 : BasePool := (.node gPool5p12_pool12_part_0292
    gPool5p12_pool12_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0301 : BasePool := (.leaf ⟨((601, 2830, 5882),
    (-6382, -985, 1126), (1370, -5830, 2665)), 2, 3, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0302 : BasePool := (.leaf ⟨((5735, -3130, -530), (1766,
    4055, -4838), (2638, 4090, 4391)), 2, 3, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0303 : BasePool := (.node gPool5p12_pool12_part_0301
    gPool5p12_pool12_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0304 : BasePool := (.leaf ⟨((2473, -5990, 986), (6070,
    2455, -310), (-86, 1030, 6473)), 2, 3, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0305 : BasePool := (.leaf ⟨((-5335, -3682, -974), (-770,
    -599,
    6482), (-3730, 5390, 55)), 2, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0306 : BasePool := (.node gPool5p12_pool12_part_0304
    gPool5p12_pool12_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0307 : BasePool := (.node gPool5p12_pool12_part_0303
    gPool5p12_pool12_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0308 : BasePool := (.leaf ⟨((-6265, 746, -1778), (-1030,
    3815, 5230), (1630, 5278, -3529)), 2, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0309 : BasePool := (.leaf ⟨((-6295, 146, 1822), (1730,
    2585,
    5770), (-590, 6022, -2521)), 2, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0310 : BasePool := (.node gPool5p12_pool12_part_0308
    gPool5p12_pool12_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0311 : BasePool := (.leaf ⟨((4135, 1342, -4906), (-1870,
    6281,
    142), (4730, 1310, 4345)), 2, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0312 : BasePool := (.leaf ⟨((-1465, -838, 6334), (-3670,
    -5209, -1538),
    (5230, -3890, 695)), 2, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0313 : BasePool := (.node gPool5p12_pool12_part_0311
    gPool5p12_pool12_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0314 : BasePool := (.node gPool5p12_pool12_part_0310
    gPool5p12_pool12_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0315 : BasePool := (.node gPool5p12_pool12_part_0307
    gPool5p12_pool12_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0316 : BasePool := (.node gPool5p12_pool12_part_0300
    gPool5p12_pool12_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0317 : BasePool := (.node gPool5p12_pool12_part_0285
    gPool5p12_pool12_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0318 : BasePool := (.leaf ⟨((-1625,
    5038, 3866), (-6050, -2441, 638), (1930, -3410, 5255)), 2, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0319 : BasePool := (.leaf ⟨((215, -4558,
    -4706), (530, -4681, 4558), (-6530, -530, 215)), 2, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0320 : BasePool := (.node gPool5p12_pool12_part_0318
    gPool5p12_pool12_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0321 : BasePool := (.leaf ⟨((2455, 622,
    -6046), (4990, -3929, 1622), (-3470, -5210, -1945)), 2, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0322 : BasePool := (.leaf ⟨((4375, -1778,
    -4546), (-2050, 4871, -3878), (4430, 4010, 2695)), 2, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0323 : BasePool := (.node gPool5p12_pool12_part_0321
    gPool5p12_pool12_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0324 : BasePool := (.node gPool5p12_pool12_part_0320
    gPool5p12_pool12_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0325 : BasePool := (.leaf ⟨((-5465, 202, 3614), (1030,
    6361,
    1202), (-3470, 1570, -5335)), 2, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0326 : BasePool := (.leaf ⟨((4265,
    -4474, 2182), (-4870, -4345, 610), (1030, -2018, -6151)), 2, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0327 : BasePool := (.node gPool5p12_pool12_part_0325
    gPool5p12_pool12_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0328 : BasePool := (.leaf ⟨((-5945, 1450, -2350), (-250,
    5273, 3886), (2750, 3614, -4727)), 2, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0329 : BasePool := (.leaf ⟨((6025, 1906, 1742), (-1570,
    6215, -1370), (-2050, 842, 6169)), 2, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0330 : BasePool := (.node gPool5p12_pool12_part_0328
    gPool5p12_pool12_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0331 : BasePool := (.node gPool5p12_pool12_part_0327
    gPool5p12_pool12_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0332 : BasePool := (.node gPool5p12_pool12_part_0324
    gPool5p12_pool12_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0333 : BasePool := (.leaf ⟨((6505, -530, -610), (530,
    -937,
    6466), (-610, -6466, -887)), 2, 6, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0334 : BasePool := (.leaf ⟨((6025, -1238, -2266), (2150,
    5591, 2662), (1430, -3190, 5545)), 2, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0335 : BasePool := (.node gPool5p12_pool12_part_0333
    gPool5p12_pool12_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0336 : BasePool := (.leaf ⟨((4535, -3886, -2702), (4670,
    3065, 3430), (-770, -4298, 4889)), 2, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0337 : BasePool := (.leaf ⟨((4345, 3886, -2998), (-2830,
    5255, 2710), (4010, -502, 5161)), 2, 6, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0338 : BasePool := (.node gPool5p12_pool12_part_0336
    gPool5p12_pool12_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0339 : BasePool := (.node gPool5p12_pool12_part_0335
    gPool5p12_pool12_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0340 : BasePool := (.leaf ⟨((-6505, 170, 790), (170,
    -5977,
    2686), (790, 2686, 5927)), 2, 6, 19,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0341 : BasePool := (.leaf ⟨((-1945, 350, 6250), (610,
    -6503,
    554), (6230, 746, 1897)), 2, 6, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0342 : BasePool := (.node gPool5p12_pool12_part_0340
    gPool5p12_pool12_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0343 : BasePool := (.leaf ⟨((-2441, -1738, 5830), (-1210,
    6295, 1370), (-5962, -566, -2665)), 3, 1, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0344 : BasePool := (.leaf ⟨((-4361, 902, 4810), (4550,
    -1625, 4430), (1802, 6286, 455)), 3, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0345 : BasePool := (.node gPool5p12_pool12_part_0343
    gPool5p12_pool12_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0346 : BasePool := (.node gPool5p12_pool12_part_0342
    gPool5p12_pool12_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0347 : BasePool := (.node gPool5p12_pool12_part_0339
    gPool5p12_pool12_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0348 : BasePool := (.node gPool5p12_pool12_part_0332
    gPool5p12_pool12_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0349 : BasePool := (.leaf ⟨((-5417, 3494, -1190), (2506,
    5033, 3370), (2710, 2330,
    -5495)), 3, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0350 : BasePool := (.leaf ⟨((-6265, -470, -1870), (-1802,
    3689, 5110), (686, 5398,
    -3655)), 3, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0351 : BasePool := (.node gPool5p12_pool12_part_0349
    gPool5p12_pool12_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0352 : BasePool := (.leaf ⟨((-6487, -866, -370), (734,
    -6263, 1790), (-590, 1730,
    6295)), 3, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0353 : BasePool := (.leaf ⟨((-5417, -2506, 2710), (3494,
    -5033, 2330), (1190, 3370, 5495)),
    3, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0354 : BasePool := (.node gPool5p12_pool12_part_0352
    gPool5p12_pool12_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0355 : BasePool := (.node gPool5p12_pool12_part_0351
    gPool5p12_pool12_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0356 : BasePool := (.leaf ⟨((-1673, 2486, 5830), (6314,
    1177, 1310), (-550, 5950,
    -2695)), 3, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0357 : BasePool := (.leaf ⟨((-3065, 1730, 5530), (3682,
    -4249, 3370), (4474, 4682, 1015)),
    3, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0358 : BasePool := (.node gPool5p12_pool12_part_0356
    gPool5p12_pool12_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0359 : BasePool := (.leaf ⟨((-5641, -3338, -70), (-3130,
    5335, -2170), (1162, -1834,
    -6185)), 3, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0360 : BasePool := (.leaf ⟨((2521, -6022, -590), (5770,
    2585, -1730), (1822, 146, 6295)),
    3, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0361 : BasePool := (.node gPool5p12_pool12_part_0359
    gPool5p12_pool12_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0362 : BasePool := (.node gPool5p12_pool12_part_0358
    gPool5p12_pool12_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0363 : BasePool := (.node gPool5p12_pool12_part_0355
    gPool5p12_pool12_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0364 : BasePool := (.leaf ⟨((-601, 6382, 1370), (2830,
    -985,
    5830), (5882,
    1126, -2665)), 3, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0365 : BasePool := (.leaf ⟨((-6377, 1214, 910), (-286,
    -4823, 4430), (1490, 4270,
    4745)), 3, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0366 : BasePool := (.node gPool5p12_pool12_part_0364
    gPool5p12_pool12_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0367 : BasePool := (.leaf ⟨((-2569, 3958, 4550), (1030,
    -4585, 4570), (5942, 2506,
    1175)), 3, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0368 : BasePool := (.leaf ⟨((3047, -5654, 1310), (-3446,
    -2953, -4730), (4670, 1510,
    -4345)), 3, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0369 : BasePool := (.node gPool5p12_pool12_part_0367
    gPool5p12_pool12_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0370 : BasePool := (.node gPool5p12_pool12_part_0366
    gPool5p12_pool12_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0371 : BasePool := (.leaf ⟨((-5209, 838, 3890), (3670,
    -1465, 5230),
    (1538, 6334, 695)), 3, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0372 : BasePool := (.leaf ⟨((-6377, -286, -1490), (-1214,
    4823, 4270), (910,
    4430, -4745)), 3, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0373 : BasePool := (.node gPool5p12_pool12_part_0371
    gPool5p12_pool12_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0374 : BasePool := (.leaf ⟨((-6473, 86, 1030), (986,
    2473,
    5990), (-310,
    6070, -2455)), 3, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0375 : BasePool := (.leaf ⟨((3817, -610, -5294), (3730,
    -4345, 3190), (-3806,
    -4870, -2183)), 3, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0376 : BasePool := (.node gPool5p12_pool12_part_0374
    gPool5p12_pool12_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0377 : BasePool := (.node gPool5p12_pool12_part_0373
    gPool5p12_pool12_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0378 : BasePool := (.node gPool5p12_pool12_part_0370
    gPool5p12_pool12_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0379 : BasePool := (.node gPool5p12_pool12_part_0363
    gPool5p12_pool12_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0380 : BasePool := (.node gPool5p12_pool12_part_0348
    gPool5p12_pool12_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0381 : BasePool := (.node gPool5p12_pool12_part_0317
    gPool5p12_pool12_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0382 : BasePool := (.leaf ⟨((-5047,
    490, 4154), (1030, 6455, 490), (-4054, 1030, -5047)), 3, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0383 : BasePool := (.leaf ⟨((-2407, -530,
    6074), (-2350, -5945, -1450), (5626, -2710, 1993)), 3, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0384 : BasePool := (.node gPool5p12_pool12_part_0382
    gPool5p12_pool12_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0385 : BasePool := (.leaf ⟨((5273, 250,
    -3886), (-1450, -5945, -2350), (-3614, 2750, -4727)), 3, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0386 : BasePool := (.leaf ⟨((-5879, 350,
    2878), (-1778, -5575, -2954), (2290, -3430, 5095)), 3, 2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0387 : BasePool := (.node gPool5p12_pool12_part_0385
    gPool5p12_pool12_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0388 : BasePool := (.node gPool5p12_pool12_part_0384
    gPool5p12_pool12_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0389 : BasePool := (.leaf ⟨((4649, -170, -4618), (-3418,
    -4535, -3274), (-3110, 4730, -3305)), 3, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0390 : BasePool := (.leaf ⟨((6295, 1730, -590), (-146,
    2585,
    6022), (1822, -5770, 2521)), 3, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0391 : BasePool := (.node gPool5p12_pool12_part_0389
    gPool5p12_pool12_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0392 : BasePool := (.leaf ⟨((4151, 3490, -3682), (-1982,
    5495, 2974), (4670, -770, 4535)), 3, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0393 : BasePool := (.leaf ⟨((-4345, 4570, 1790), (1594,
    3575, -5258), (-4642, -3050, -3481)), 3, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0394 : BasePool := (.node gPool5p12_pool12_part_0392
    gPool5p12_pool12_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0395 : BasePool := (.node gPool5p12_pool12_part_0391
    gPool5p12_pool12_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0396 : BasePool := (.node gPool5p12_pool12_part_0388
    gPool5p12_pool12_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0397 : BasePool := (.leaf ⟨((-4039, -4130, 3098), (-2402,
    4985, 3514), (-4570, 1030, -4585)), 3, 2,
    19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0398 : BasePool := (.leaf ⟨((5335, -3730, -770), (-974,
    -55,
    -6482), (3682, 5390, -599)), 3, 2, 19,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0399 : BasePool := (.node gPool5p12_pool12_part_0397
    gPool5p12_pool12_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0400 : BasePool := (.leaf ⟨((5753, -1070, 2954), (770,
    -5495, -3490), (3046, 3410, -4697)), 3, 2,
    19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0401 : BasePool := (.leaf ⟨((-5417, -3670, 394), (-1850,
    3305, 5350), (-3194, 4310, -3767)), 3, 2, 19,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0402 : BasePool := (.node gPool5p12_pool12_part_0400
    gPool5p12_pool12_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0403 : BasePool := (.node gPool5p12_pool12_part_0399
    gPool5p12_pool12_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0404 : BasePool := (.leaf ⟨((-6265, 1870, 470), (-686,
    -3655, 5398), (1802, 5110, 3689)), 3,
    3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0405 : BasePool := (.leaf ⟨((-6377, -910, -1214), (-1490,
    4745, 4270), (286, 4430, -4823)), 3, 3, 9,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0406 : BasePool := (.node gPool5p12_pool12_part_0404
    gPool5p12_pool12_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0407 : BasePool := (.leaf ⟨((-6265, 1630, -1030), (1214,
    6055, 2198), (1498, 1910, -6089)), 3, 3, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0408 : BasePool := (.leaf ⟨((-5641, 70, 3338), (-1162,
    -6185, -1834), (3130, -2170, 5335)), 3, 3, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0409 : BasePool := (.node gPool5p12_pool12_part_0407
    gPool5p12_pool12_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0410 : BasePool := (.node gPool5p12_pool12_part_0406
    gPool5p12_pool12_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0411 : BasePool := (.node gPool5p12_pool12_part_0403
    gPool5p12_pool12_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0412 : BasePool := (.node gPool5p12_pool12_part_0396
    gPool5p12_pool12_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0413 : BasePool := (.leaf ⟨((-6391, -1310, 638), (1138,
    -2695, 5866), (-910,
    5830, 2855)), 3, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0414 : BasePool := (.leaf ⟨((-4601, 3890, -2582), (4418,
    2455, -4174), (-1510, -4670,
    -4345)), 3, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0415 : BasePool := (.node gPool5p12_pool12_part_0413
    gPool5p12_pool12_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0416 : BasePool := (.leaf ⟨((4697, -3410, -3046), (-3490,
    -5495, 770), (-2954,
    1070, -5753)), 3, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0417 : BasePool := (.leaf ⟨((1465, -3130, -5570), (-6074,
    -2455, -218), (-1982,
    5210, -3449)), 3, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0418 : BasePool := (.node gPool5p12_pool12_part_0416
    gPool5p12_pool12_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0419 : BasePool := (.node gPool5p12_pool12_part_0415
    gPool5p12_pool12_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0420 : BasePool := (.leaf ⟨((-5977, -2450, -1114), (2290,
    -6055,
    1030), (-1414, 550, 6377)), 3, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0421 : BasePool := (.leaf ⟨((-6089, -1030, -2198), (1498,
    -6265,
    -1214), (-1910, -1630, 6055)), 3, 3, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0422 : BasePool := (.node gPool5p12_pool12_part_0420
    gPool5p12_pool12_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0423 : BasePool := (.leaf ⟨((-6263, 1730, -866), (-1790,
    -6295, 370), (-734, 590, 6487)), 3, 3, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0424 : BasePool := (.leaf ⟨((5593, -550, -3374), (2890,
    -2695,
    5230), (-1826, -5950, -2057)), 3, 3, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0425 : BasePool := (.node gPool5p12_pool12_part_0423
    gPool5p12_pool12_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0426 : BasePool := (.node gPool5p12_pool12_part_0422
    gPool5p12_pool12_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0427 : BasePool := (.node gPool5p12_pool12_part_0419
    gPool5p12_pool12_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0428 : BasePool := (.leaf ⟨((6185, 1834,
    -1162), (-2170, 5335, -3130), (70, 3338, 5641)), 3, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0429 : BasePool := (.leaf ⟨((-5305, 1402, -3586),
    (-3110, 2039, 5398), (2270, 6070, -985)), 3, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0430 : BasePool := (.node gPool5p12_pool12_part_0428
    gPool5p12_pool12_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0431 : BasePool := (.leaf ⟨((-4745, -1930, 4090),
    (1370, -6263, -1366), (4310, -134, 4937)), 3, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0432 : BasePool := (.leaf ⟨((-985, 6442, -706), (-5830,
    -569, 2942), (2830, 1070, 5815)), 3, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0433 : BasePool := (.node gPool5p12_pool12_part_0431
    gPool5p12_pool12_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0434 : BasePool := (.node gPool5p12_pool12_part_0430
    gPool5p12_pool12_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0435 : BasePool := (.leaf ⟨((-2345, 5330, 3010),
    (-6110, -2233, -806), (370, -3094, 5767)), 3, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0436 : BasePool := (.leaf ⟨((2455, 1934, -5762), (5630,
    -3065, 1370), (-2290, -5462, -2809)), 3, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0437 : BasePool := (.node gPool5p12_pool12_part_0435
    gPool5p12_pool12_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0438 : BasePool := (.leaf ⟨((-2695, 5830, 1310), (550,
    1673, -6314), (-5950, -2486, -1177)), 3, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0439 : BasePool := (.leaf ⟨((-3815, -3142, 4306), (-3370,
    -2681, -4942), (4130, -5090, -55)), 3, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0440 : BasePool := (.node gPool5p12_pool12_part_0438
    gPool5p12_pool12_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0441 : BasePool := (.node gPool5p12_pool12_part_0437
    gPool5p12_pool12_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0442 : BasePool := (.node gPool5p12_pool12_part_0434
    gPool5p12_pool12_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0443 : BasePool := (.node gPool5p12_pool12_part_0427
    gPool5p12_pool12_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0444 : BasePool := (.node gPool5p12_pool12_part_0412
    gPool5p12_pool12_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0445 : BasePool := (.leaf ⟨((-4535, -4198, -2186),
    (-4730,
    3911, 2302), (-170, 3170, -5735)), 3, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0446 : BasePool := (.leaf ⟨((4585, -3514, -3098), (1030,
    4985, -4130), (4570, 2402, 4039)), 3, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0447 : BasePool := (.node gPool5p12_pool12_part_0445
    gPool5p12_pool12_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0448 : BasePool := (.leaf ⟨((-6055, -2450, -550), (-1630,
    2743, 5726), (-1910, 5426, -3143)), 3, 6, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0449 : BasePool := (.leaf ⟨((-6055, -2390, 770), (1450,
    -1687, 6166), (-2050, 5866, 2087)), 3, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0450 : BasePool := (.node gPool5p12_pool12_part_0448
    gPool5p12_pool12_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0451 : BasePool := (.node gPool5p12_pool12_part_0447
    gPool5p12_pool12_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0452 : BasePool := (.leaf ⟨((4745, -1370, 4310), (-1930,
    -6263, 134), (4090, -1366, -4937)), 3, 6,
    14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0453 : BasePool := (.leaf ⟨((-6505, 58, 806), (790, -919,
    6442), (170, 6490, 905)), 3, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0454 : BasePool := (.node gPool5p12_pool12_part_0452
    gPool5p12_pool12_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0455 : BasePool := (.leaf ⟨((6295, -1510, 1030), (1370,
    6343, 926), (-1210, -674, 6407)), 3, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0456 : BasePool := (.leaf ⟨((1945, -4618, -4226), (-4790,
    1751, -4118), (4030, 4310, -2855)), 3, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0457 : BasePool := (.node gPool5p12_pool12_part_0455
    gPool5p12_pool12_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0458 : BasePool := (.node gPool5p12_pool12_part_0454
    gPool5p12_pool12_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0459 : BasePool := (.node gPool5p12_pool12_part_0451
    gPool5p12_pool12_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0460 : BasePool := (.leaf ⟨((-6055, 1030, -2290), (-550,
    -6377, -1414), (-2450, -1114, 5977)), 3,
    6, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0461 : BasePool := (.leaf ⟨((-5335, -3530, -1430),
    (-1622,
    -121, 6350), (-3446, 5522, -775)), 4, 1,
    1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0462 : BasePool := (.node gPool5p12_pool12_part_0460
    gPool5p12_pool12_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0463 : BasePool := (.leaf ⟨((-4105, 5110, 70), (1498,
    1289,
    -6250), (-4886, -3898, -1975)), 4, 1,
    2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0464 : BasePool := (.leaf ⟨((5671, 2378, 2270), (-250,
    4825,
    -4430), (-3278, 3746, 4265)), 4, 1, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0465 : BasePool := (.node gPool5p12_pool12_part_0463
    gPool5p12_pool12_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0466 : BasePool := (.node gPool5p12_pool12_part_0462
    gPool5p12_pool12_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0467 : BasePool := (.leaf ⟨((-5815, -1070, 2830), (2942,
    -569, 5830), (-706, 6442, 985)), 4,
    1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0468 : BasePool := (.leaf ⟨((1289, -6098, -2030), (-610,
    1945, -6230), (6398, 1414, -185)), 4, 1, 6,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0469 : BasePool := (.node gPool5p12_pool12_part_0467
    gPool5p12_pool12_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0470 : BasePool := (.leaf ⟨((-1735, 4870, 4030), (4342,
    -2119, 4430), (4594, 3842, -2665)), 4, 1, 8,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0471 : BasePool := (.leaf ⟨((3751, -5182, 1430), (-3250,
    -3575, -4430), (4282, 1826, -4615)), 4, 1, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0472 : BasePool := (.node gPool5p12_pool12_part_0470
    gPool5p12_pool12_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0473 : BasePool := (.node gPool5p12_pool12_part_0469
    gPool5p12_pool12_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0474 : BasePool := (.node gPool5p12_pool12_part_0466
    gPool5p12_pool12_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0475 : BasePool := (.node gPool5p12_pool12_part_0459
    gPool5p12_pool12_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0476 : BasePool := (.leaf ⟨((-5929, -1922, -2030),
    (-1870,
    6265, -470),
    (2078, 154, -6215)), 4, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0477 : BasePool := (.leaf ⟨((5767, 806, -3010), (-3094,
    2233, -5330), (370,
    6110, 2345)), 4, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0478 : BasePool := (.node gPool5p12_pool12_part_0476
    gPool5p12_pool12_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0479 : BasePool := (.leaf ⟨((-6377, 1214, -910), (-286,
    -4823, -4430),
    (-1490, -4270, 4745)), 4, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0480 : BasePool := (.leaf ⟨((-1769, 5858, -2350), (-3170,
    -2935, -4930),
    (-5458, -194, 3625)), 4, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0481 : BasePool := (.node gPool5p12_pool12_part_0479
    gPool5p12_pool12_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0482 : BasePool := (.node gPool5p12_pool12_part_0478
    gPool5p12_pool12_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0483 : BasePool := (.leaf ⟨((-2473, 4486, 4090), (5914,
    2777,
    530), (-1370, 3890, -5095)), 4, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0484 : BasePool := (.leaf ⟨((-6025, -2150, -1430), (1238,
    -5591,
    3190), (-2266, 2662, 5545)), 4, 1, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0485 : BasePool := (.node gPool5p12_pool12_part_0483
    gPool5p12_pool12_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0486 : BasePool := (.leaf ⟨((-6089, 770, -2302), (2402,
    1015,
    -6014), (-350, -6430, -1225)), 4, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0487 : BasePool := (.leaf ⟨((2935, -3670, -4570), (5846,
    1465, 2578),
    (-422, -5230, 3929)), 4, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0488 : BasePool := (.node gPool5p12_pool12_part_0486
    gPool5p12_pool12_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0489 : BasePool := (.node gPool5p12_pool12_part_0485
    gPool5p12_pool12_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0490 : BasePool := (.node gPool5p12_pool12_part_0482
    gPool5p12_pool12_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0491 : BasePool := (.leaf ⟨((4087, -4510, -2434),
    (-4030, -905, -5090), (3166, 4670, -3337)), 4, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0492 : BasePool := (.leaf ⟨((2695, -5830, 1310),
    (-5866, -2855, -638), (1138, -910, -6391)), 4, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0493 : BasePool := (.node gPool5p12_pool12_part_0491
    gPool5p12_pool12_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0494 : BasePool := (.leaf ⟨((5335, 3470,
    -1570), (-3614, 5465, -202), (1202, 1030, 6361)), 4, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0495 : BasePool := (.leaf ⟨((-4073, -2830, 4286),
    (-1790, -4345, -4570), (4814, -4010, 1927)), 4, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0496 : BasePool := (.node gPool5p12_pool12_part_0494
    gPool5p12_pool12_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0497 : BasePool := (.node gPool5p12_pool12_part_0493
    gPool5p12_pool12_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0498 : BasePool := (.leaf ⟨((-2183,
    3170, 5306), (5650, 3305, 350), (-2506, 4690, -3833)), 4, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0499 : BasePool := (.leaf ⟨((-2665, 5830,
    -1370), (-1126, 985, 6382), (5882, 2830, 601)), 4, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0500 : BasePool := (.node gPool5p12_pool12_part_0498
    gPool5p12_pool12_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0501 : BasePool := (.leaf ⟨((-5993, 1190,
    -2374), (2330, -455, -6110), (-1274, -6430, -7)), 4, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0502 : BasePool := (.leaf ⟨((3751, -3250,
    -4282), (5182, 3575, 1826), (1430, -4430, 4615)), 4, 2, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0503 : BasePool := (.node gPool5p12_pool12_part_0501
    gPool5p12_pool12_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0504 : BasePool := (.node gPool5p12_pool12_part_0500
    gPool5p12_pool12_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0505 : BasePool := (.node gPool5p12_pool12_part_0497
    gPool5p12_pool12_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0506 : BasePool := (.node gPool5p12_pool12_part_0490
    gPool5p12_pool12_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0507 : BasePool := (.node gPool5p12_pool12_part_0475
    gPool5p12_pool12_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0508 : BasePool := (.node gPool5p12_pool12_part_0444
    gPool5p12_pool12_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0509 : BasePool := (.node gPool5p12_pool12_part_0381
    gPool5p12_pool12_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p12_pool12_part_0510 : BasePool := (.node gPool5p12_pool12_part_0254
    gPool5p12_pool12_part_0509)

/-- Generated certificate root. -/
noncomputable def pool12 : BasePool := gPool5p12_pool12_part_0510

theorem pool12_ok : poolValid 19 23 dirs19 dirs23 pool12 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
