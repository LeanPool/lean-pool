/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p21 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool21` for the quad geo pool5p21 case. -/
noncomputable abbrev gPool5p21_pool21_part_0000 : BasePool := (.leaf ⟨((4345, -1070, 4790), (-4870,
    -1735, 4030), (610, -6230, -1945)), 2, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0001 : BasePool := (.leaf ⟨((-5705, 790, -3130), (610,
    6505,
    530), (3170, 170, -5735)), 2, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0002 : BasePool := (.node gPool5p21_pool21_part_0000
    gPool5p21_pool21_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0003 : BasePool := (.leaf ⟨((5095, -3890, 1370), (-3590,
    -5255,
    -1570), (2030, 470, -6215)), 2, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0004 : BasePool := (.leaf ⟨((-295, 4570, 4690), (-4930,
    2935, -3170),
    (-4310, -3670, 3305)), 4, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0005 : BasePool := (.node gPool5p21_pool21_part_0003
    gPool5p21_pool21_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0006 : BasePool := (.node gPool5p21_pool21_part_0002
    gPool5p21_pool21_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0007 : BasePool := (.leaf ⟨((-1251, 180, 6432), (-6420,
    405,
    -1260), (-432, -6540, 99)), 0, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0008 : BasePool := (.leaf ⟨((-1155, 3240, -5580), (-3240,
    4611, 3348),
    (5580, 3348, 789)), 0, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0009 : BasePool := (.node gPool5p21_pool21_part_0007
    gPool5p21_pool21_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0010 : BasePool := (.leaf ⟨((-2235, 5328, -3096), (720,
    -3045, -5760),
    (-6120, -2304, 453)), 0, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0011 : BasePool := (.leaf ⟨((-4515, -36, -4752), (-1980,
    5973, 1836), (4320,
    2700, -4125)), 0, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0012 : BasePool := (.node gPool5p21_pool21_part_0010
    gPool5p21_pool21_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0013 : BasePool := (.node gPool5p21_pool21_part_0009
    gPool5p21_pool21_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0014 : BasePool := (.node gPool5p21_pool21_part_0006
    gPool5p21_pool21_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0015 : BasePool := (.leaf ⟨((3045, 4176, 4032), (5040,
    357,
    -4176), (-2880, 5040, -3045)), 0, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0016 : BasePool := (.leaf ⟨((985, 5830, -2830), (4430,
    -2695,
    -4010), (-4730, -1310, -4345)), 2, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0017 : BasePool := (.node gPool5p21_pool21_part_0015
    gPool5p21_pool21_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0018 : BasePool := (.leaf ⟨((-1945, -4790, 4030), (610,
    -4345, -4870), (6230, -1070, 1735)), 4, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0019 : BasePool := (.leaf ⟨((-1155, -5940, 2520), (-756,
    2667, 5940), (-6408, 756, -1155)), 0, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0020 : BasePool := (.node gPool5p21_pool21_part_0018
    gPool5p21_pool21_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0021 : BasePool := (.node gPool5p21_pool21_part_0017
    gPool5p21_pool21_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0022 : BasePool := (.leaf ⟨((1155, 3240, -5580),
    (6264, -1923, 180), (-1548, -5364, -3435)), 0, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0023 : BasePool := (.leaf ⟨((1899, -5580, -2868),
    (-2220, 2205, -5760), (5868, 2640, -1251)), 0, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0024 : BasePool := (.node gPool5p21_pool21_part_0022
    gPool5p21_pool21_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0025 : BasePool := (.leaf ⟨((6237, -1680, 1116),
    (-2016, -5085, 3612), (-60, -3780, -5355)), 0, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0026 : BasePool := (.leaf ⟨((195, 5220, 3960), (3492,
    -3435, 4356), (5544, 1980, -2883)), 0, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0027 : BasePool := (.node gPool5p21_pool21_part_0025
    gPool5p21_pool21_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0028 : BasePool := (.node gPool5p21_pool21_part_0024
    gPool5p21_pool21_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0029 : BasePool := (.node gPool5p21_pool21_part_0021
    gPool5p21_pool21_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0030 : BasePool := (.node gPool5p21_pool21_part_0014
    gPool5p21_pool21_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0031 : BasePool := (.leaf ⟨((477, -5220, 3936), (-4164,
    -3285, -3852), (5040, -2220, -3555)), 0, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0032 : BasePool := (.leaf ⟨((1251, -6420, -432), (180,
    -405,
    6540), (-6432, -1260, 99)), 0, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0033 : BasePool := (.node gPool5p21_pool21_part_0031
    gPool5p21_pool21_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0034 : BasePool := (.leaf ⟨((195, 6120, -2340), (6552,
    -195,
    36), (-36, -2340, -6123)), 0, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0035 : BasePool := (.leaf ⟨((4611,
    3240, 3348), (-3240, -1155, 5580), (3348, -5580, 789)), 0, 2, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0036 : BasePool := (.node gPool5p21_pool21_part_0034
    gPool5p21_pool21_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0037 : BasePool := (.node gPool5p21_pool21_part_0033
    gPool5p21_pool21_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0038 : BasePool := (.leaf ⟨((3771, -3240, 4272), (-600,
    -5445, -3600), (5328, 1680, -3429)), 0, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0039 : BasePool := (.leaf ⟨((-2115, -6120, 1020), (-4488,
    765, -4716), (4284, -2220, -4437)), 0, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0040 : BasePool := (.node gPool5p21_pool21_part_0038
    gPool5p21_pool21_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0041 : BasePool := (.leaf ⟨((-3555, -720, -5460), (-1248,
    6435, -36), (5364, 1020, -3627)), 0, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0042 : BasePool := (.leaf ⟨((2235, 720, 6120), (5328,
    3045,
    -2304), (-3096, 5760, 453)), 0, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0043 : BasePool := (.node gPool5p21_pool21_part_0041
    gPool5p21_pool21_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0044 : BasePool := (.node gPool5p21_pool21_part_0040
    gPool5p21_pool21_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0045 : BasePool := (.node gPool5p21_pool21_part_0037
    gPool5p21_pool21_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0046 : BasePool := (.leaf ⟨((1155, 2520, -5940), (6408,
    -1155, 756), (-756, -5940, -2667)), 0, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0047 : BasePool := (.leaf ⟨((6123, 2340, 36), (36, -195,
    6552), (2340, -6120, -195)), 0, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0048 : BasePool := (.node gPool5p21_pool21_part_0046
    gPool5p21_pool21_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0049 : BasePool := (.leaf ⟨((2787, 3600, -4716), (2016,
    -5475, -2988), (-5580, -180, -3435)), 0, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0050 : BasePool := (.leaf ⟨((-195, 6300, 1800), (-2340,
    -1749, 5868), (6120, -468, 2301)), 0, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0051 : BasePool := (.node gPool5p21_pool21_part_0049
    gPool5p21_pool21_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0052 : BasePool := (.node gPool5p21_pool21_part_0048
    gPool5p21_pool21_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0053 : BasePool := (.leaf ⟨((-195, -3960, 5220), (-1800,
    -4989, -3852), (6300, -1548, -939)), 0, 5, 3,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0054 : BasePool := (.leaf ⟨((-1155, 756, 6408), (-5940,
    -2667, -756), (2520, -5940, 1155)), 0, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0055 : BasePool := (.node gPool5p21_pool21_part_0053
    gPool5p21_pool21_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0056 : BasePool := (.leaf ⟨((3045, -5040, 2880), (5040,
    3909, 1512), (-2880, 1512, 5691)), 0, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0057 : BasePool := (.leaf ⟨((-1155, 1548, 6264), (5580,
    3435, 180), (-3240, 5364, -1923)), 0, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0058 : BasePool := (.node gPool5p21_pool21_part_0056
    gPool5p21_pool21_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0059 : BasePool := (.node gPool5p21_pool21_part_0055
    gPool5p21_pool21_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0060 : BasePool := (.node gPool5p21_pool21_part_0052
    gPool5p21_pool21_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0061 : BasePool := (.node gPool5p21_pool21_part_0045
    gPool5p21_pool21_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0062 : BasePool := (.node gPool5p21_pool21_part_0030
    gPool5p21_pool21_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0063 : BasePool := (.leaf ⟨((-1125, 6432, 576), (-4320,
    -315, -4920), (-4800,
    -1224, 4293)), 0, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0064 : BasePool := (.leaf ⟨((6435, -1188, -384), (-1020,
    -6165, 1980), (-720,
    -1884, -6237)), 0, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0065 : BasePool := (.node gPool5p21_pool21_part_0063
    gPool5p21_pool21_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0066 : BasePool := (.leaf ⟨((-3045, 5040, 2880), (5040,
    3909, -1512),
    (-2880, 1512, -5691)), 0, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0067 : BasePool := (.leaf ⟨((-3223, -1414, -5530), (4214,
    -4873, -1210),
    (-3850, -4150, 3305)), 1, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0068 : BasePool := (.node gPool5p21_pool21_part_0066
    gPool5p21_pool21_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0069 : BasePool := (.node gPool5p21_pool21_part_0065
    gPool5p21_pool21_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0070 : BasePool := (.leaf ⟨((-5063, -3050, -2834),
    (-4150,
    4055, 3050), (334, 4150, -5063)), 1, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0071 : BasePool := (.leaf ⟨((5401, -3710, -182), (-3682,
    -5305,
    -1126), (490, 1030, -6455)), 1, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0072 : BasePool := (.node gPool5p21_pool21_part_0070
    gPool5p21_pool21_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0073 : BasePool := (.leaf ⟨((5623, -1010, 3214), (2350,
    -3305,
    -5150), (2414, 5570, -2473)), 1, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0074 : BasePool := (.leaf ⟨((887, -6250, 1766), (6470,
    695,
    -790),
    (566, 1850, 6263)), 1, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0075 : BasePool := (.node gPool5p21_pool21_part_0073
    gPool5p21_pool21_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0076 : BasePool := (.node gPool5p21_pool21_part_0072
    gPool5p21_pool21_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0077 : BasePool := (.node gPool5p21_pool21_part_0069
    gPool5p21_pool21_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0078 : BasePool := (.leaf ⟨((6553, 70, -146), (-70,
    -4105, -5110), (-146, 5110, -4103)), 1, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0079 : BasePool := (.leaf ⟨((1895, 5570, -2890), (6274,
    -1625, 982), (118, -3050, -5801)), 1, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0080 : BasePool := (.node gPool5p21_pool21_part_0078
    gPool5p21_pool21_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0081 : BasePool := (.leaf ⟨((-631, 6470, 842), (4342,
    -215, 4906), (4870, 1030, -4265)), 1, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0082 : BasePool := (.leaf ⟨((-3625, -3430, 4250), (2534,
    -5575,
    -2338), (4838, 350, 4409)), 1, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0083 : BasePool := (.node gPool5p21_pool21_part_0081
    gPool5p21_pool21_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0084 : BasePool := (.node gPool5p21_pool21_part_0080
    gPool5p21_pool21_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0085 : BasePool := (.leaf ⟨((-6455, -1010, -530),
    (-530, 5353, -3746), (1010, -3646, -5353)), 1, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0086 : BasePool := (.leaf ⟨((-1799, 6250, 818), (-5782,
    -1975, 2374), (2510, -70, 6055)), 2, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0087 : BasePool := (.node gPool5p21_pool21_part_0085
    gPool5p21_pool21_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0088 : BasePool := (.leaf ⟨((-601, 1370, 6382), (5882,
    -2665, 1126), (2830, 5830, -985)), 2, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0089 : BasePool := (.leaf ⟨((-3305, -5570, 1010), (-814,
    1625,
    6298), (-5602, 3050, -1511)), 2, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0090 : BasePool := (.node gPool5p21_pool21_part_0088
    gPool5p21_pool21_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0091 : BasePool := (.node gPool5p21_pool21_part_0087
    gPool5p21_pool21_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0092 : BasePool := (.node gPool5p21_pool21_part_0084
    gPool5p21_pool21_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0093 : BasePool := (.node gPool5p21_pool21_part_0077
    gPool5p21_pool21_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0094 : BasePool := (.leaf ⟨((-937,
    5210, -3866), (5770, 2455, 1910), (2966, -3130, -4937)), 2, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0095 : BasePool := (.leaf ⟨((-6055, 770,
    -2390), (-1966, -5335, 3262), (-1562, 3730, 5159)), 2, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0096 : BasePool := (.node gPool5p21_pool21_part_0094
    gPool5p21_pool21_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0097 : BasePool := (.leaf ⟨((2585,
    -3730, -4730), (-4846, -4345, 778), (-3578, 3190, -4471)), 2, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0098 : BasePool := (.leaf ⟨((1625,
    -1930, -6050), (3866, 5255, -638), (5038, -3410, 2441)), 2, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0099 : BasePool := (.node gPool5p21_pool21_part_0097
    gPool5p21_pool21_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0100 : BasePool := (.node gPool5p21_pool21_part_0096
    gPool5p21_pool21_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0101 : BasePool := (.leaf ⟨((3767, -2770, 4594), (3890,
    -2455, -4670), (3694, 5410, 233)), 2, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0102 : BasePool := (.leaf ⟨((215,
    -5794, 3058), (530, 3065, 5770), (-6530, 58, 569)), 2, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0103 : BasePool := (.node gPool5p21_pool21_part_0101
    gPool5p21_pool21_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0104 : BasePool := (.leaf ⟨((-3305,
    5602, -814), (-1010, -1511, -6298), (-5570, -3050, 1625)), 2, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0105 : BasePool := (.leaf ⟨((-2935,
    5770, 1030), (-4682, -3001, 3470), (3526, 818, 5465)), 4, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0106 : BasePool := (.node gPool5p21_pool21_part_0104
    gPool5p21_pool21_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0107 : BasePool := (.node gPool5p21_pool21_part_0103
    gPool5p21_pool21_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0108 : BasePool := (.node gPool5p21_pool21_part_0100
    gPool5p21_pool21_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0109 : BasePool := (.leaf ⟨((-5641, 70, -3338), (-1162,
    -6185, 1834), (-3130, 2170, 5335)), 4, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0110 : BasePool := (.leaf ⟨((-4985, 1370, -4030), (1654,
    -5095, -3778), (-3922, -3890, 3529)), 4, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0111 : BasePool := (.node gPool5p21_pool21_part_0109
    gPool5p21_pool21_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0112 : BasePool := (.leaf ⟨((6265, -1030, -1630), (746,
    -3815, 5278), (-1778, -5230, -3529)), 4, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0113 : BasePool := (.leaf ⟨((-1703, 6110, -1654), (5650,
    695, -3250), (-2854, -2270, -5447)), 4, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0114 : BasePool := (.node gPool5p21_pool21_part_0112
    gPool5p21_pool21_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0115 : BasePool := (.node gPool5p21_pool21_part_0111
    gPool5p21_pool21_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0116 : BasePool := (.leaf ⟨((-2263, -470, -6134), (-5770,
    -2105, 2290), (-2134, 6190, 313)), 4, 2,
    13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0117 : BasePool := (.leaf ⟨((-2359, 2050, -5762), (-4862,
    -4375, 434), (-3710, 4430, 3095)), 4, 2, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0118 : BasePool := (.node gPool5p21_pool21_part_0116
    gPool5p21_pool21_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0119 : BasePool := (.leaf ⟨((-3767, -790, 5306), (-2170,
    -5705, -2390), (4906, -3130, 3017)), 4, 3,
    6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0120 : BasePool := (.leaf ⟨((6055, -70, 2510), (-2374,
    1975,
    5782), (-818, -6250, 1799)), 4, 3, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0121 : BasePool := (.node gPool5p21_pool21_part_0119
    gPool5p21_pool21_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0122 : BasePool := (.node gPool5p21_pool21_part_0118
    gPool5p21_pool21_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0123 : BasePool := (.node gPool5p21_pool21_part_0115
    gPool5p21_pool21_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0124 : BasePool := (.node gPool5p21_pool21_part_0108
    gPool5p21_pool21_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0125 : BasePool := (.node gPool5p21_pool21_part_0093
    gPool5p21_pool21_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0126 : BasePool := (.node gPool5p21_pool21_part_0062
    gPool5p21_pool21_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0127 : BasePool := (.leaf ⟨((-4279, 4510, -2078), (-3278,
    -505, 5654), (3730, 4730, 2585)), 4, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0128 : BasePool := (.leaf ⟨((-3065, 1730, -5530), (5326,
    3305,
    -1918), (2282, -5390, -2951)), 4, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0129 : BasePool := (.node gPool5p21_pool21_part_0127
    gPool5p21_pool21_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0130 : BasePool := (.leaf ⟨((-6025, -1430, -2150), (554,
    4615, -4622), (2522, -4430, -4121)), 4, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0131 : BasePool := (.leaf ⟨((-6503, -610, 554), (-350,
    -1945,
    -6250), (746, -6230, 1897)), 4, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0132 : BasePool := (.node gPool5p21_pool21_part_0130
    gPool5p21_pool21_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0133 : BasePool := (.node gPool5p21_pool21_part_0129
    gPool5p21_pool21_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0134 : BasePool := (.leaf ⟨((-985, -5762, -2966),
    (4430, 1591, -4562), (4730, -2690, 3655)), 4, 5, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0135 : BasePool := (.leaf ⟨((4055, -3050, 4150),
    (-4150, -5063, 334), (3050, -2834, -5063)), 4, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0136 : BasePool := (.node gPool5p21_pool21_part_0134
    gPool5p21_pool21_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0137 : BasePool := (.leaf ⟨((2455, -6046,
    -622), (-3470, -1945, 5210), (-4990, -1622, -3929)), 4, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0138 : BasePool := (.leaf ⟨((-5945, -2350,
    -1450), (2750, -4727, -3614), (250, -3886, 5273)), 4, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0139 : BasePool := (.node gPool5p21_pool21_part_0137
    gPool5p21_pool21_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0140 : BasePool := (.node gPool5p21_pool21_part_0136
    gPool5p21_pool21_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0141 : BasePool := (.node gPool5p21_pool21_part_0133
    gPool5p21_pool21_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0142 : BasePool := (.leaf ⟨((2185, 874, -6118), (-4370,
    4807, -874), (4370, 4370, 2185)), 2, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0143 : BasePool := (.leaf ⟨((2205, 2880, -5460), (5760,
    -3045, 720), (-2220, -5040, -3555)), 0, 0, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0144 : BasePool := (.node gPool5p21_pool21_part_0142
    gPool5p21_pool21_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0145 : BasePool := (.leaf ⟨((-3165, -3780, -4320),
    (-1188,
    -4395, 4716), (-5616, 3060, 1437)), 0, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0146 : BasePool := (.leaf ⟨((2105, 4090, -4670), (2290,
    -5095, -3430), (-5770, -530, -3065)), 4, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0147 : BasePool := (.node gPool5p21_pool21_part_0145
    gPool5p21_pool21_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0148 : BasePool := (.node gPool5p21_pool21_part_0144
    gPool5p21_pool21_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0149 : BasePool := (.leaf ⟨((-1899, 2220, -5868), (5580,
    -2205, -2640), (-2868, -5760, -1251)), 0,
    3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0150 : BasePool := (.leaf ⟨((1735, -6230, -1070), (6314,
    1655, 602), (-302, -1190, 6439)), 1, 2, 4,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0151 : BasePool := (.node gPool5p21_pool21_part_0149
    gPool5p21_pool21_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0152 : BasePool := (.leaf ⟨((-6313, -1034, -1430), (1034,
    2137, -6110), (1430, -6110, -1895)), 4, 1,
    3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0153 : BasePool := (.leaf ⟨((1367, 106, -6410), (6406,
    233,
    1370), (250, -6550, -55)), 4, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0154 : BasePool := (.node gPool5p21_pool21_part_0152
    gPool5p21_pool21_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0155 : BasePool := (.node gPool5p21_pool21_part_0151
    gPool5p21_pool21_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0156 : BasePool := (.node gPool5p21_pool21_part_0148
    gPool5p21_pool21_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0157 : BasePool := (.node gPool5p21_pool21_part_0141
    gPool5p21_pool21_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0158 : BasePool := (.leaf ⟨((-2645, 3220, -5060), (-5060,
    1771, 3772), (3220, 5428,
    1771)), 1, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0159 : BasePool := (.leaf ⟨((-1955, 3680, 5060), (-3680,
    3611, -4048), (-5060, -4048,
    989)), 4, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0160 : BasePool := (.node gPool5p21_pool21_part_0158
    gPool5p21_pool21_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0161 : BasePool := (.leaf ⟨((1955, -1840, -5980), (-3680,
    -5405, 460), (-5060, 3220,
    -2645)), 1, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0162 : BasePool := (.leaf ⟨((1155, 5940, -2520), (-5580,
    2205, 2640), (3240, 1680, 5445)),
    0, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0163 : BasePool := (.node gPool5p21_pool21_part_0161
    gPool5p21_pool21_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0164 : BasePool := (.node gPool5p21_pool21_part_0160
    gPool5p21_pool21_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0165 : BasePool := (.leaf ⟨((5095, 3430, -2290), (-2954,
    5575, 1778), (2878, -350,
    5879)), 2, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0166 : BasePool := (.leaf ⟨((6365, 1520, -380), (-1520,
    5605, -3040), (-380, 3040, 5795)),
    2, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0167 : BasePool := (.node gPool5p21_pool21_part_0165
    gPool5p21_pool21_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0168 : BasePool := (.leaf ⟨((323, -6536, -380), (1064,
    -323,
    6460), (-6460, -380, 1045)), 4,
    1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0169 : BasePool := (.leaf ⟨((-5205, 3780, 1260), (-1260,
    405, -6420), (-3780, -5340, 405)), 0, 0, 8,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0170 : BasePool := (.node gPool5p21_pool21_part_0168
    gPool5p21_pool21_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0171 : BasePool := (.node gPool5p21_pool21_part_0167
    gPool5p21_pool21_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0172 : BasePool := (.node gPool5p21_pool21_part_0164
    gPool5p21_pool21_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0173 : BasePool := (.leaf ⟨((3305, 5150, -2350), (-4150,
    4055, 3050), (3850, -50,
    5305)), 1, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0174 : BasePool := (.leaf ⟨((-6505, 790, -170), (610,
    5705,
    3170), (530, 3130, -5735)), 4,
    0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0175 : BasePool := (.node gPool5p21_pool21_part_0173
    gPool5p21_pool21_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0176 : BasePool := (.leaf ⟨((1125, 4800, -4320), (576,
    4293,
    4920), (6432, -1224, 315)), 0,
    1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0177 : BasePool := (.leaf ⟨((-2781, 5892, 720), (3492,
    981,
    5460), (4800, 2700, -3555)), 0, 1, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0178 : BasePool := (.node gPool5p21_pool21_part_0176
    gPool5p21_pool21_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0179 : BasePool := (.node gPool5p21_pool21_part_0175
    gPool5p21_pool21_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0180 : BasePool := (.leaf ⟨((-2781, -4800, 3492), (720,
    3555, 5460), (-5892, 2700, -981)),
    0, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0181 : BasePool := (.leaf ⟨((4985, 4130, -1030), (-1370,
    55,
    -6410), (-4030, 5090, 905)), 1, 0, 1,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0182 : BasePool := (.node gPool5p21_pool21_part_0180
    gPool5p21_pool21_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0183 : BasePool := (.leaf ⟨((-4985, 4030, -1370), (1030,
    -905, -6410), (-4130, -5090, 55)), 1, 0, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0184 : BasePool := (.leaf ⟨((3415, -5570, -530), (4970,
    3305, -2710), (2570, 1010, 5945)), 1, 0, 16,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0185 : BasePool := (.node gPool5p21_pool21_part_0183
    gPool5p21_pool21_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0186 : BasePool := (.node gPool5p21_pool21_part_0182
    gPool5p21_pool21_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0187 : BasePool := (.node gPool5p21_pool21_part_0179
    gPool5p21_pool21_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0188 : BasePool := (.node gPool5p21_pool21_part_0172
    gPool5p21_pool21_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0189 : BasePool := (.node gPool5p21_pool21_part_0157
    gPool5p21_pool21_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0190 : BasePool := (.leaf ⟨((-6055, -1450, 2050), (-2050,
    5945,
    -1850), (-1450, -2350, -5945)), 2, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0191 : BasePool := (.leaf ⟨((5545, -1430, -3190), (-770,
    5335,
    -3730), (3410, 3530, 4345)), 2, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0192 : BasePool := (.node gPool5p21_pool21_part_0190
    gPool5p21_pool21_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0193 : BasePool := (.leaf ⟨((-3065, -4670, -3430),
    (-5770,
    2105, 2290), (-530, 4090, -5095)), 2, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0194 : BasePool := (.leaf ⟨((6185, -70, 2170), (-770,
    6055,
    2390), (-2030, -2510, 5705)), 2, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0195 : BasePool := (.node gPool5p21_pool21_part_0193
    gPool5p21_pool21_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0196 : BasePool := (.node gPool5p21_pool21_part_0192
    gPool5p21_pool21_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0197 : BasePool := (.leaf ⟨((4615, -4030, 2330),
    (-1430, 1895, 6110), (-4430, -4810, 455)), 4, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0198 : BasePool := (.leaf ⟨((-4535, 4730, 170), (770,
    505, 6490), (4670, 4510, -905)), 4, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0199 : BasePool := (.node gPool5p21_pool21_part_0197
    gPool5p21_pool21_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0200 : BasePool := (.leaf ⟨((-4125, -2700, -4320), (5076,
    -1707, -3780), (432, -5724, 3165)), 0, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0201 : BasePool := (.leaf ⟨((-5157, 2424, 3240), (1800,
    6075,
    -1680), (-3624, -432, -5445)), 0, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0202 : BasePool := (.node gPool5p21_pool21_part_0200
    gPool5p21_pool21_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0203 : BasePool := (.node gPool5p21_pool21_part_0199
    gPool5p21_pool21_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0204 : BasePool := (.node gPool5p21_pool21_part_0196
    gPool5p21_pool21_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0205 : BasePool := (.leaf ⟨((-2115, -1020,
    -6120), (-4284, -4437, 2220), (-4488, 4716, 765)), 0, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0206 : BasePool := (.leaf ⟨((-405, 1260, -6420),
    (2004, 6147, 1080), (6228, -1896, -765)), 0, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0207 : BasePool := (.node gPool5p21_pool21_part_0205
    gPool5p21_pool21_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0208 : BasePool := (.leaf ⟨((4515, -4320, -1980),
    (4752, 4125, 1836), (36, -2700, 5973)), 0, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0209 : BasePool := (.leaf ⟨((5085, 4032, 924), (1680,
    -675,
    -6300), (-3780, 5124, -1557)), 0, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0210 : BasePool := (.node gPool5p21_pool21_part_0208
    gPool5p21_pool21_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0211 : BasePool := (.node gPool5p21_pool21_part_0207
    gPool5p21_pool21_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0212 : BasePool := (.leaf ⟨((-5445, -432, -3624),
    (-1680, 6075, 1800), (3240, 2424, -5157)), 0, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0213 : BasePool := (.leaf ⟨((6185, 770, 2030), (1694,
    -5545, -3058), (1358, 3410, -5431)), 1, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0214 : BasePool := (.node gPool5p21_pool21_part_0212
    gPool5p21_pool21_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0215 : BasePool := (.leaf ⟨((1721, 770, 6278), (-1778,
    -6185, 1246), (6070, -2030, -1415)), 1, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0216 : BasePool := (.leaf ⟨((5431, -2030, 3058), (-1358,
    -6185,
    -1694), (3410, 770, -5545)), 1, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0217 : BasePool := (.node gPool5p21_pool21_part_0215
    gPool5p21_pool21_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0218 : BasePool := (.node gPool5p21_pool21_part_0214
    gPool5p21_pool21_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0219 : BasePool := (.node gPool5p21_pool21_part_0211
    gPool5p21_pool21_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0220 : BasePool := (.node gPool5p21_pool21_part_0204
    gPool5p21_pool21_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0221 : BasePool := (.leaf ⟨((-4345,
    -4870, -610), (-4474, 4265, -2182), (2018, -1030, -6151)), 1, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0222 : BasePool := (.leaf ⟨((-2263,
    -5770, -2134), (-470, -2105, 6190), (-6134, 2290, 313)), 1, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0223 : BasePool := (.node gPool5p21_pool21_part_0221
    gPool5p21_pool21_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0224 : BasePool := (.leaf ⟨((5977,
    -1190, -2414), (-1190, 4105, -4970), (2414, 4970, 3527)), 1, 2, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0225 : BasePool := (.leaf ⟨((4585, -3098,
    3514), (4570, 4039, -2402), (-1030, 4130, 4985)), 1, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0226 : BasePool := (.node gPool5p21_pool21_part_0224
    gPool5p21_pool21_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0227 : BasePool := (.node gPool5p21_pool21_part_0223
    gPool5p21_pool21_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0228 : BasePool := (.leaf ⟨((-4121, -278, 5090), (-4310,
    -3305, -3670), (2722, -5654, 1895)), 2, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0229 : BasePool := (.leaf ⟨((6487, -734, 590), (-866,
    -6263,
    1730), (370, -1790, -6295)), 2, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0230 : BasePool := (.node gPool5p21_pool21_part_0228
    gPool5p21_pool21_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0231 : BasePool := (.leaf ⟨((-1975, 6050, 1570), (-4958,
    -2519, 3470), (3806, -142, 5335)), 2, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0232 : BasePool := (.leaf ⟨((4055, -3130, 4090), (4150,
    -1097, -4954), (3050, 5654, 1303)), 2, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0233 : BasePool := (.node gPool5p21_pool21_part_0231
    gPool5p21_pool21_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0234 : BasePool := (.node gPool5p21_pool21_part_0230
    gPool5p21_pool21_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0235 : BasePool := (.node gPool5p21_pool21_part_0227
    gPool5p21_pool21_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0236 : BasePool := (.leaf ⟨((-3481, -3758, -4090), (4510,
    905, -4670), (3242, -5294, 2105)), 3, 1,
    8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0237 : BasePool := (.leaf ⟨((-313, 6466, 1030), (-866,
    -1063, 6410), (6490, 170, 905)), 4, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0238 : BasePool := (.node gPool5p21_pool21_part_0236
    gPool5p21_pool21_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0239 : BasePool := (.leaf ⟨((5495, -2330, 2710), (-2086,
    1945, 5902), (-2902, -5810, 889)), 4, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0240 : BasePool := (.leaf ⟨((1945, 2330, 5810), (-6250,
    1063, 1666), (-350, -6034, 2537)), 4, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0241 : BasePool := (.node gPool5p21_pool21_part_0239
    gPool5p21_pool21_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0242 : BasePool := (.node gPool5p21_pool21_part_0238
    gPool5p21_pool21_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0243 : BasePool := (.leaf ⟨((-3865, -1538, -5066), (4930,
    1241, -4138), (1930, -6250, 425)), 4, 6, 20,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0244 : BasePool := (.leaf ⟨((-855, -3990, -5130), (2394,
    4617, -3990), (6042, -2394, 855)), 0, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0245 : BasePool := (.node gPool5p21_pool21_part_0243
    gPool5p21_pool21_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0246 : BasePool := (.leaf ⟨((-1045, 6460, -380), (4940,
    1045, 4180), (4180, 380, -5035)), 4, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0247 : BasePool := (.leaf ⟨((-3515, -1976, 5168), (5320,
    475, 3800), (-1520, 6232, 1349)), 2, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0248 : BasePool := (.node gPool5p21_pool21_part_0246
    gPool5p21_pool21_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0249 : BasePool := (.node gPool5p21_pool21_part_0245
    gPool5p21_pool21_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0250 : BasePool := (.node gPool5p21_pool21_part_0242
    gPool5p21_pool21_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0251 : BasePool := (.node gPool5p21_pool21_part_0235
    gPool5p21_pool21_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0252 : BasePool := (.node gPool5p21_pool21_part_0220
    gPool5p21_pool21_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0253 : BasePool := (.node gPool5p21_pool21_part_0189
    gPool5p21_pool21_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0254 : BasePool := (.node gPool5p21_pool21_part_0126
    gPool5p21_pool21_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0255 : BasePool := (.leaf ⟨((-5795, 2660, 1520), (380,
    -2603,
    6004), (3040, 5396, 2147)), 4, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0256 : BasePool := (.leaf ⟨((4395, -4860, 180), (-180,
    -405,
    -6540),
    (4860, 4380, -405)), 0, 0, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0257 : BasePool := (.node gPool5p21_pool21_part_0255
    gPool5p21_pool21_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0258 : BasePool := (.leaf ⟨((-2717, 3344, 4940), (4256,
    -2717, 4180),
    (4180, 4940, -1045)), 4, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0259 : BasePool := (.leaf ⟨((-6025, 1430, -2150), (-2350,
    -775, 6070), (1070,
    6350, 1225)), 2, 0, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0260 : BasePool := (.node gPool5p21_pool21_part_0258
    gPool5p21_pool21_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0261 : BasePool := (.node gPool5p21_pool21_part_0257
    gPool5p21_pool21_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0262 : BasePool := (.leaf ⟨((-1625, 3050, -5570), (4430,
    -3575,
    -3250), (-4550, -4570, -1175)), 3, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0263 : BasePool := (.leaf ⟨((55, -6550, -250), (5950,
    -55,
    2750),
    (-2750, -250, 5945)), 4, 0, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0264 : BasePool := (.node gPool5p21_pool21_part_0262
    gPool5p21_pool21_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0265 : BasePool := (.leaf ⟨((5691, -1512, -2880), (-1512,
    3909,
    -5040), (2880, 5040, 3045)), 0, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0266 : BasePool := (.leaf ⟨((-2205, -5940, -1680), (1236,
    1323,
    -6300), (6048, -2436, 675)), 0, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0267 : BasePool := (.node gPool5p21_pool21_part_0265
    gPool5p21_pool21_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0268 : BasePool := (.node gPool5p21_pool21_part_0264
    gPool5p21_pool21_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0269 : BasePool := (.node gPool5p21_pool21_part_0261
    gPool5p21_pool21_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0270 : BasePool := (.leaf ⟨((1317, 6120,
    -1944), (-5544, 2085, 2808), (3240, 1080, 5595)), 0, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0271 : BasePool := (.leaf ⟨((-3645, 5340, 1080),
    (-5220, -3051, -2532), (-1560, -2268, 5949)), 0, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0272 : BasePool := (.node gPool5p21_pool21_part_0270
    gPool5p21_pool21_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0273 : BasePool := (.leaf ⟨((1303, -6146,
    -1870), (-4046, 697, -5110), (4990, 2170, -3655)), 2, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0274 : BasePool := (.leaf ⟨((1591, -4562, 4430),
    (2690, -3655, -4730), (5762, 2966, 985)), 2, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0275 : BasePool := (.node gPool5p21_pool21_part_0273
    gPool5p21_pool21_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0276 : BasePool := (.node gPool5p21_pool21_part_0272
    gPool5p21_pool21_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0277 : BasePool := (.leaf ⟨((5671, 3278,
    -250), (-2270, 4265, 4430), (2378, -3746, 4825)), 4, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0278 : BasePool := (.leaf ⟨((425, -5066, 4138),
    (-1930, 3865, 4930), (-6250, -1538, -1241)), 4, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0279 : BasePool := (.node gPool5p21_pool21_part_0277
    gPool5p21_pool21_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0280 : BasePool := (.leaf ⟨((-1225, -6146,
    -1922), (1070, 1735, -6230), (6350, -1478, 679)), 4, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0281 : BasePool := (.leaf ⟨((4117, 3956, 3220),
    (-5060, 2645, 3220), (644, -4508, 4715)), 3, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0282 : BasePool := (.node gPool5p21_pool21_part_0280
    gPool5p21_pool21_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0283 : BasePool := (.node gPool5p21_pool21_part_0279
    gPool5p21_pool21_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0284 : BasePool := (.node gPool5p21_pool21_part_0276
    gPool5p21_pool21_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0285 : BasePool := (.node gPool5p21_pool21_part_0269
    gPool5p21_pool21_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0286 : BasePool := (.leaf ⟨((5635, 920, 3220), (920,
    5635,
    -3220), (-3220, 3220, 4715)), 3, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0287 : BasePool := (.leaf ⟨((-1955,
    2116, -5888), (5060, 4163, -184), (3680, -4600, -2875)), 1, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0288 : BasePool := (.node gPool5p21_pool21_part_0286
    gPool5p21_pool21_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0289 : BasePool := (.leaf ⟨((3971,
    -3800, -3572), (1672, -3325, 5396), (-4940, -4180, -1045)), 4, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0290 : BasePool := (.leaf ⟨((5445,
    2640, 2520), (1680, 2205, -5940), (-3240, 5580, 1155)), 0, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0291 : BasePool := (.node gPool5p21_pool21_part_0289
    gPool5p21_pool21_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0292 : BasePool := (.node gPool5p21_pool21_part_0288
    gPool5p21_pool21_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0293 : BasePool := (.leaf ⟨((3065, -5630, -1370), (-5530,
    -3305, 1210), (-1730, 590, -6295)), 4, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0294 : BasePool := (.leaf ⟨((-3575, -4570, 3050), (3250,
    1175, 5570), (-4430, 4550, 1625)), 4, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0295 : BasePool := (.node gPool5p21_pool21_part_0293
    gPool5p21_pool21_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0296 : BasePool := (.leaf ⟨((2935, 1630, 5630), (3998,
    -5161, -590), (4286, 3698, -3305)), 2, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0297 : BasePool := (.leaf ⟨((6263,
    -1766, -790), (566, -887, 6470), (-1850, -6250, -695)), 3, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0298 : BasePool := (.node gPool5p21_pool21_part_0296
    gPool5p21_pool21_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0299 : BasePool := (.node gPool5p21_pool21_part_0295
    gPool5p21_pool21_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0300 : BasePool := (.node gPool5p21_pool21_part_0292
    gPool5p21_pool21_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0301 : BasePool := (.leaf ⟨((5465, -2770, 2330), (-1030,
    2855, 5810), (-3470, -5210, 1945)), 1, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0302 : BasePool := (.leaf ⟨((3305, -3850, -4150), (-2350,
    -5305, 3050), (-5150, -50, -4055)), 1, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0303 : BasePool := (.node gPool5p21_pool21_part_0301
    gPool5p21_pool21_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0304 : BasePool := (.leaf ⟨((2493, 3240, 5124), (-3624,
    -3645, 4068), (4860, -4380, 405)), 0, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0305 : BasePool := (.leaf ⟨((6025, -2522, -554), (2150,
    4121, 4622), (-1430, -4430, 4615)), 1, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0306 : BasePool := (.node gPool5p21_pool21_part_0304
    gPool5p21_pool21_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0307 : BasePool := (.node gPool5p21_pool21_part_0303
    gPool5p21_pool21_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0308 : BasePool := (.leaf ⟨((2261, 1900, -5852), (-5548,
    3325, -1064), (2660, 5320, 2755)), 4, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0309 : BasePool := (.leaf ⟨((-2695, -4430, -4010),
    (-5830,
    985, 2830), (-1310, 4730, -4345)), 4, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0310 : BasePool := (.node gPool5p21_pool21_part_0308
    gPool5p21_pool21_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0311 : BasePool := (.leaf ⟨((981, -5892, -2700), (3492,
    2781, -4800), (5460, -720, 3555)), 0, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0312 : BasePool := (.leaf ⟨((5595, 3240, -1080), (-1080,
    3645, 5340), (3240, -4380, 3645)), 0, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0313 : BasePool := (.node gPool5p21_pool21_part_0311
    gPool5p21_pool21_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0314 : BasePool := (.node gPool5p21_pool21_part_0310
    gPool5p21_pool21_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0315 : BasePool := (.node gPool5p21_pool21_part_0307
    gPool5p21_pool21_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0316 : BasePool := (.node gPool5p21_pool21_part_0300
    gPool5p21_pool21_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0317 : BasePool := (.node gPool5p21_pool21_part_0285
    gPool5p21_pool21_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0318 : BasePool := (.leaf ⟨((-4105, -1190, 4970), (-4690,
    -1655, -4270),
    (2030, -6230, 185)), 3, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0319 : BasePool := (.leaf ⟨((-4893, 3276, -2880), (1260,
    5205, 3780), (4176,
    2268, -4515)), 0, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0320 : BasePool := (.node gPool5p21_pool21_part_0318
    gPool5p21_pool21_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0321 : BasePool := (.leaf ⟨((5417, -2710, 2506), (1190,
    5495, 3370), (-3494,
    -2330, 5033)), 2, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0322 : BasePool := (.leaf ⟨((-4345, -4846, 778), (-3730,
    2585, -4730), (3190, -3578,
    -4471)), 2, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0323 : BasePool := (.node gPool5p21_pool21_part_0321
    gPool5p21_pool21_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0324 : BasePool := (.node gPool5p21_pool21_part_0320
    gPool5p21_pool21_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0325 : BasePool := (.leaf ⟨((2695, -5090, -3130), (2450,
    4073, -4514),
    (5450, 686, 3577)), 2, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0326 : BasePool := (.leaf ⟨((4535, -170, -4730), (3418,
    4649, 3110), (3274,
    -4618, 3305)), 4, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0327 : BasePool := (.node gPool5p21_pool21_part_0325
    gPool5p21_pool21_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0328 : BasePool := (.leaf ⟨((1367, 6406, 250), (106, 233,
    -6550), (-6410,
    1370, -55)), 4, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0329 : BasePool := (.leaf ⟨((4745, -3386, 2998), (-1370,
    3065, 5630), (-4310, -4702,
    1511)), 4, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0330 : BasePool := (.node gPool5p21_pool21_part_0328
    gPool5p21_pool21_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0331 : BasePool := (.node gPool5p21_pool21_part_0327
    gPool5p21_pool21_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0332 : BasePool := (.node gPool5p21_pool21_part_0324
    gPool5p21_pool21_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0333 : BasePool := (.leaf ⟨((-1449, 5382, 3450), (6210,
    345,
    2070), (1518, 3726, -5175)), 0, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0334 : BasePool := (.leaf ⟨((-6327, -1710, 114), (-114,
    855,
    6498),
    (-1710, 6270, -855)), 0, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0335 : BasePool := (.node gPool5p21_pool21_part_0333
    gPool5p21_pool21_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0336 : BasePool := (.leaf ⟨((-1881, 6270, -342), (1710,
    855,
    6270),
    (6042, 1710, -1881)), 0, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0337 : BasePool := (.leaf ⟨((5175, 3726, -1518), (-2070,
    345, -6210), (-3450,
    5382, 1449)), 0, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0338 : BasePool := (.node gPool5p21_pool21_part_0336
    gPool5p21_pool21_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0339 : BasePool := (.node gPool5p21_pool21_part_0335
    gPool5p21_pool21_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0340 : BasePool := (.leaf ⟨((1771, 5428, 3220), (3772,
    1771,
    -5060),
    (-5060, 3220, -2645)), 1, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0341 : BasePool := (.leaf ⟨((-1955, 5980, 1840), (-92,
    -1955, 6256), (6256,
    1840, 667)), 1, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0342 : BasePool := (.node gPool5p21_pool21_part_0340
    gPool5p21_pool21_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0343 : BasePool := (.leaf ⟨((2645, 5980, 460), (5612,
    -2645,
    2116), (2116,
    -460, -6187)), 4, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0344 : BasePool := (.leaf ⟨((4715, 3220, 3220), (4508,
    -2645, -3956), (-644, 5060,
    -4117)), 4, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0345 : BasePool := (.node gPool5p21_pool21_part_0343
    gPool5p21_pool21_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0346 : BasePool := (.node gPool5p21_pool21_part_0342
    gPool5p21_pool21_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0347 : BasePool := (.node gPool5p21_pool21_part_0339
    gPool5p21_pool21_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0348 : BasePool := (.node gPool5p21_pool21_part_0332
    gPool5p21_pool21_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0349 : BasePool := (.leaf ⟨((-2147, -1520, 6004), (-3040,
    5795, 380), (-5396, -2660, -2603)), 1, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0350 : BasePool := (.leaf ⟨((1755, 3960, 4920), (-6120,
    -195,
    2340), (1560, -5220, 3645)), 0, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0351 : BasePool := (.node gPool5p21_pool21_part_0349
    gPool5p21_pool21_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0352 : BasePool := (.leaf ⟨((405, -6420, -1260), (-5340,
    405,
    -3780), (3780, 1260, -5205)), 0, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0353 : BasePool := (.leaf ⟨((2235, -6120, -720), (-6120,
    -2115,
    -1020), (720, 1020, -6435)), 0, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0354 : BasePool := (.node gPool5p21_pool21_part_0352
    gPool5p21_pool21_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0355 : BasePool := (.node gPool5p21_pool21_part_0351
    gPool5p21_pool21_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0356 : BasePool := (.leaf ⟨((-3555, 4800, 2700),
    (4800, 1125, 4320), (2700, 4320, -4125)), 0, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0357 : BasePool := (.leaf ⟨((-3555, 5040, -2220), (-720,
    -3045, -5760), (-5460, -2880, 2205)), 0, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0358 : BasePool := (.node gPool5p21_pool21_part_0356
    gPool5p21_pool21_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0359 : BasePool := (.leaf ⟨((1895, 6110, 1430),
    (-4810, 455, 4430), (4030, -2330, 4615)), 1, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0360 : BasePool := (.leaf ⟨((1895, -6110, -1430), (4810,
    455, 4430), (-4030, -2330, 4615)), 4, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0361 : BasePool := (.node gPool5p21_pool21_part_0359
    gPool5p21_pool21_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0362 : BasePool := (.node gPool5p21_pool21_part_0358
    gPool5p21_pool21_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0363 : BasePool := (.node gPool5p21_pool21_part_0355
    gPool5p21_pool21_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0364 : BasePool := (.leaf ⟨((-3305, 5630,
    590), (-5530, -3065, -1730), (-1210, -1370, 6295)), 4, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0365 : BasePool := (.leaf ⟨((1895, 1870,
    -5990), (-1030, 6265, 1630), (6190, 470, 2105)), 4, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0366 : BasePool := (.node gPool5p21_pool21_part_0364
    gPool5p21_pool21_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0367 : BasePool := (.leaf ⟨((1945, 350,
    -6250), (-5350, -3305, -1850), (-3250, 5650, -695)), 4, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0368 : BasePool := (.leaf ⟨((195, -6120,
    2340), (-3960, 1755, 4920), (-5220, -1560, -3645)), 0, 0, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0369 : BasePool := (.node gPool5p21_pool21_part_0367
    gPool5p21_pool21_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0370 : BasePool := (.node gPool5p21_pool21_part_0366
    gPool5p21_pool21_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0371 : BasePool := (.leaf ⟨((-3305, 2350, -5150), (3850,
    5305, -50), (4150, -3050, -4055)), 1, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0372 : BasePool := (.leaf ⟨((3655, 5110, 1870), (2690,
    -3655, 4730), (4730, -1870, -4135)), 1, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0373 : BasePool := (.node gPool5p21_pool21_part_0371
    gPool5p21_pool21_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0374 : BasePool := (.leaf ⟨((-3305, -1850, 5350), (5650,
    -695, 3250), (-350, 6250, 1945)), 1, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0375 : BasePool := (.leaf ⟨((-295, -4310, 4930), (4690,
    3305, 3170), (-4570, 3670, 2935)), 4, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0376 : BasePool := (.node gPool5p21_pool21_part_0374
    gPool5p21_pool21_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0377 : BasePool := (.node gPool5p21_pool21_part_0373
    gPool5p21_pool21_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0378 : BasePool := (.node gPool5p21_pool21_part_0370
    gPool5p21_pool21_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0379 : BasePool := (.node gPool5p21_pool21_part_0363
    gPool5p21_pool21_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0380 : BasePool := (.node gPool5p21_pool21_part_0348
    gPool5p21_pool21_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0381 : BasePool := (.node gPool5p21_pool21_part_0317
    gPool5p21_pool21_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0382 : BasePool := (.leaf ⟨((-4375, 4150, -2570), (-4430,
    -4825, -250),
    (-2050, 1570, 6025)), 4, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0383 : BasePool := (.leaf ⟨((455, -4430, 4810), (-2330,
    -4615, -4030), (6110,
    -1430, -1895)), 4, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0384 : BasePool := (.node gPool5p21_pool21_part_0382
    gPool5p21_pool21_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0385 : BasePool := (.leaf ⟨((-1895, -4030, -4810),
    (-1430,
    -4615, 4430),
    (-6110, 2330, 455)), 4, 0, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0386 : BasePool := (.leaf ⟨((6165, 2220, -180), (-1020,
    3285, 5580), (1980,
    -5220, 3435)), 0, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0387 : BasePool := (.node gPool5p21_pool21_part_0385
    gPool5p21_pool21_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0388 : BasePool := (.node gPool5p21_pool21_part_0384
    gPool5p21_pool21_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0389 : BasePool := (.leaf ⟨((1945, 4030, -4790), (6230,
    -1735,
    1070), (-610, -4870, -4345)), 1, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0390 : BasePool := (.leaf ⟨((1945, -4030, 4790), (-6230,
    -1735,
    1070), (610, -4870, -4345)), 4, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0391 : BasePool := (.node gPool5p21_pool21_part_0389
    gPool5p21_pool21_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0392 : BasePool := (.leaf ⟨((-3815, -4670, -2570), (1030,
    2455, -5990), (5230, -3890, -695)), 1, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0393 : BasePool := (.leaf ⟨((-2855, 5210, -2770), (5810,
    1945,
    -2330), (-1030, -3470, -5465)), 4, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0394 : BasePool := (.node gPool5p21_pool21_part_0392
    gPool5p21_pool21_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0395 : BasePool := (.node gPool5p21_pool21_part_0391
    gPool5p21_pool21_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0396 : BasePool := (.node gPool5p21_pool21_part_0388
    gPool5p21_pool21_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0397 : BasePool := (.leaf ⟨((-2455, 5770,
    -1910), (-5630, -2935, -1630), (-2290, 1030, 6055)), 4, 0, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0398 : BasePool := (.leaf ⟨((-3627, -36,
    5460), (1020, 6435, 720), (-5364, 1248, -3555)), 0, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0399 : BasePool := (.node gPool5p21_pool21_part_0397
    gPool5p21_pool21_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0400 : BasePool := (.leaf ⟨((-315, 5880,
    2880), (504, -2853, 5880), (6528, 504, -315)), 0, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0401 : BasePool := (.leaf ⟨((765, 6420, 1080),
    (3564, -1323, 5340), (5448, -36, -3645)), 0, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0402 : BasePool := (.node gPool5p21_pool21_part_0400
    gPool5p21_pool21_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0403 : BasePool := (.node gPool5p21_pool21_part_0399
    gPool5p21_pool21_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0404 : BasePool := (.leaf ⟨((3645, 1560,
    -5220), (4824, -3843, 2220), (-2532, -5076, -3285)), 0, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0405 : BasePool := (.leaf ⟨((-4221, 4920,
    972), (-3240, -3645, 4380), (3828, 2340, 4779)), 0, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0406 : BasePool := (.node gPool5p21_pool21_part_0404
    gPool5p21_pool21_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0407 : BasePool := (.leaf ⟨((1323, 5340,
    3564), (36, -3645, 5448), (6420, -1080, -765)), 0, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0408 : BasePool := (.leaf ⟨((-3261, 3780, -4248),
    (-4860, -4395, -180), (-2952, 3060, 4989)), 0, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0409 : BasePool := (.node gPool5p21_pool21_part_0407
    gPool5p21_pool21_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0410 : BasePool := (.node gPool5p21_pool21_part_0406
    gPool5p21_pool21_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0411 : BasePool := (.node gPool5p21_pool21_part_0403
    gPool5p21_pool21_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0412 : BasePool := (.node gPool5p21_pool21_part_0396
    gPool5p21_pool21_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0413 : BasePool := (.leaf ⟨((387, -600, 6516), (-216,
    -6525,
    -588), (6540, -180, -405)), 0, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0414 : BasePool := (.leaf ⟨((-765, 2220, -6120), (-2988,
    5355, 2316), (5784, 3060, 387)), 0, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0415 : BasePool := (.node gPool5p21_pool21_part_0413
    gPool5p21_pool21_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0416 : BasePool := (.leaf ⟨((27, 4800, -4464), (-6336,
    -1125, -1248), (-1680, 4320, 4635)), 0, 2, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0417 : BasePool := (.leaf ⟨((-4989, -3060, -2952), (-180,
    -4395, 4860), (-4248, 3780, 3261)), 0, 2, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0418 : BasePool := (.node gPool5p21_pool21_part_0416
    gPool5p21_pool21_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0419 : BasePool := (.node gPool5p21_pool21_part_0415
    gPool5p21_pool21_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0420 : BasePool := (.leaf ⟨((3747, -4860, 2304), (-3996,
    -4395, -2772), (3600, 180, -5475)), 0, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0421 : BasePool := (.leaf ⟨((-21, 5940, -2772), (5940,
    -1155, -2520), (-2772, -2520, -5379)), 0, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0422 : BasePool := (.node gPool5p21_pool21_part_0420
    gPool5p21_pool21_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0423 : BasePool := (.leaf ⟨((-4989, -1800, 3852), (-3960,
    -195, -5220), (1548, -6300, -939)), 0, 3, 10,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0424 : BasePool := (.leaf ⟨((-2781, 5340, -2592), (-4860,
    -405, 4380), (3408, 3780, 4131)), 0, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0425 : BasePool := (.node gPool5p21_pool21_part_0423
    gPool5p21_pool21_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0426 : BasePool := (.node gPool5p21_pool21_part_0422
    gPool5p21_pool21_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0427 : BasePool := (.node gPool5p21_pool21_part_0419
    gPool5p21_pool21_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0428 : BasePool := (.leaf ⟨((4293, 3960, 2976), (2424,
    1755,
    -5832), (-4320, 4920, -315)),
    0, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0429 : BasePool := (.leaf ⟨((1251, -6420, 432), (180,
    -405,
    -6540), (6432, 1260, 99)), 0, 3, 17,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0430 : BasePool := (.node gPool5p21_pool21_part_0428
    gPool5p21_pool21_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0431 : BasePool := (.leaf ⟨((4059, -4920, -1512), (3960,
    1755, 4920), (-3288, -3960, 4059)), 0, 3,
    18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0432 : BasePool := (.leaf ⟨((-405, 4380, -4860), (4068,
    -3645, -3624), (-5124, -3240, -2493)), 0, 3, 19,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0433 : BasePool := (.node gPool5p21_pool21_part_0431
    gPool5p21_pool21_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0434 : BasePool := (.node gPool5p21_pool21_part_0430
    gPool5p21_pool21_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0435 : BasePool := (.leaf ⟨((5085, 3780, -1680), (-3612,
    5355, 1116), (2016, 60, 6237)), 0,
    3, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0436 : BasePool := (.leaf ⟨((-4131, -3780, 3408), (4380,
    -405, 4860), (-2592, 5340, 2781)), 0, 3, 20,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0437 : BasePool := (.node gPool5p21_pool21_part_0435
    gPool5p21_pool21_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0438 : BasePool := (.leaf ⟨((-5205, -1260, 3780), (-3276,
    4893, -2880), (-2268, -4176, -4515)), 0, 4,
    4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0439 : BasePool := (.leaf ⟨((3771, -5328, -600), (-4272,
    -3429, 3600), (-3240, -1680, -5445)), 0, 4, 11,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0440 : BasePool := (.node gPool5p21_pool21_part_0438
    gPool5p21_pool21_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0441 : BasePool := (.node gPool5p21_pool21_part_0437
    gPool5p21_pool21_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0442 : BasePool := (.node gPool5p21_pool21_part_0434
    gPool5p21_pool21_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0443 : BasePool := (.node gPool5p21_pool21_part_0427
    gPool5p21_pool21_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0444 : BasePool := (.node gPool5p21_pool21_part_0412
    gPool5p21_pool21_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0445 : BasePool := (.leaf ⟨((-2205, 5940, -1680), (-1236,
    1323,
    6300), (6048, 2436, 675)), 0, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0446 : BasePool := (.leaf ⟨((-3165, -3780, -4320), (5724,
    -1707,
    -2700), (432, -5076, 4125)), 0, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0447 : BasePool := (.node gPool5p21_pool21_part_0445
    gPool5p21_pool21_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0448 : BasePool := (.leaf ⟨((5445, 2640, 2520), (1584,
    -5787,
    2640), (3288, -1584, -5445)), 0, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0449 : BasePool := (.leaf ⟨((-3261, 4248, -3780), (2952,
    4989, 3060),
    (4860, -180, -4395)), 0, 4, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0450 : BasePool := (.node gPool5p21_pool21_part_0448
    gPool5p21_pool21_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0451 : BasePool := (.node gPool5p21_pool21_part_0447
    gPool5p21_pool21_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0452 : BasePool := (.leaf ⟨((-3045, 5760, -720), (2304,
    453,
    -6120), (-5328, -3096, -2235)), 0, 4, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0453 : BasePool := (.leaf ⟨((-3555, -2700, 4800), (5460,
    -981,
    3492), (-720, 5892, 2781)), 0, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0454 : BasePool := (.node gPool5p21_pool21_part_0452
    gPool5p21_pool21_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0455 : BasePool := (.leaf ⟨((6075, 432, -2424), (1680,
    -5445,
    3240), (-1800, -3624, -5157)), 0, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0456 : BasePool := (.leaf ⟨((4125, 4752, 1836), (-4320,
    4515, -1980),
    (-2700, 36, 5973)), 0, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0457 : BasePool := (.node gPool5p21_pool21_part_0455
    gPool5p21_pool21_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0458 : BasePool := (.node gPool5p21_pool21_part_0454
    gPool5p21_pool21_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0459 : BasePool := (.node gPool5p21_pool21_part_0451
    gPool5p21_pool21_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0460 : BasePool := (.leaf ⟨((-5475, -2772, 2304),
    (-180, 4395, 4860), (-3600, 3996, -3747)), 0, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0461 : BasePool := (.leaf ⟨((-5445, -3240, -1680),
    (-600, 3771, -5328), (3600, -4272, -3429)), 0, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0462 : BasePool := (.node gPool5p21_pool21_part_0460
    gPool5p21_pool21_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0463 : BasePool := (.leaf ⟨((-5595, -2808,
    1944), (-1080, -2085, -6120), (3240, -5544, 1317)), 0, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0464 : BasePool := (.leaf ⟨((-3435, 5364,
    1548), (180, 1923, -6264), (-5580, -3240, -1155)), 0, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0465 : BasePool := (.node gPool5p21_pool21_part_0463
    gPool5p21_pool21_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0466 : BasePool := (.node gPool5p21_pool21_part_0462
    gPool5p21_pool21_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0467 : BasePool := (.leaf ⟨((-3645, 4824, -2532), (1560,
    3843, 5076), (5220, 2220, -3285)), 0, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0468 : BasePool := (.leaf ⟨((-195, -2340, 6120), (6300,
    -1749, -468), (1800, 5868, 2301)), 0, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0469 : BasePool := (.node gPool5p21_pool21_part_0467
    gPool5p21_pool21_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0470 : BasePool := (.leaf ⟨((6165, 2220, 180), (2196,
    -6147,
    600), (372, -504, -6525)), 0, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0471 : BasePool := (.leaf ⟨((5661,
    1248, -3060), (-2448, 5661, -2220), (2220, 3060, 5355)), 0, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0472 : BasePool := (.node gPool5p21_pool21_part_0470
    gPool5p21_pool21_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0473 : BasePool := (.node gPool5p21_pool21_part_0469
    gPool5p21_pool21_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0474 : BasePool := (.node gPool5p21_pool21_part_0466
    gPool5p21_pool21_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0475 : BasePool := (.node gPool5p21_pool21_part_0459
    gPool5p21_pool21_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0476 : BasePool := (.leaf ⟨((1707, 5076, 3780), (-2700,
    4125, -4320), (-5724, -432, 3165)), 0, 1,
    7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0477 : BasePool := (.leaf ⟨((-3285, -5580, -1020), (1356,
    -1917, 6120), (-5508, 2856, 2115)), 0, 1, 9,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0478 : BasePool := (.node gPool5p21_pool21_part_0476
    gPool5p21_pool21_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0479 : BasePool := (.leaf ⟨((-6147, -1896, 1260), (1080,
    765, 6420), (-2004, 6228, -405)), 0, 1, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0480 : BasePool := (.leaf ⟨((3435, 5580, 180), (4716,
    -2787,
    -3600), (-2988, 2016, -5475)), 0, 1, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0481 : BasePool := (.node gPool5p21_pool21_part_0479
    gPool5p21_pool21_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0482 : BasePool := (.node gPool5p21_pool21_part_0478
    gPool5p21_pool21_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0483 : BasePool := (.leaf ⟨((-5013, -3780, -1884), (3516,
    -2115, -5112), (2340, -4920, 3645)), 0,
    2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0484 : BasePool := (.leaf ⟨((1989, 1560, -6048), (6120,
    -1755, 1560), (-1248, -6120, -1989)), 0, 2, 5,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0485 : BasePool := (.node gPool5p21_pool21_part_0483
    gPool5p21_pool21_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0486 : BasePool := (.leaf ⟨((3429, 1680, -5328), (3600,
    -5445, 600), (-4272, -3240, -3771)), 0, 2,
    10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0487 : BasePool := (.leaf ⟨((939, -6300, 1548), (5220,
    -195,
    -3960), (3852, 1800, 4989)), 0, 3, 1,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0488 : BasePool := (.node gPool5p21_pool21_part_0486
    gPool5p21_pool21_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0489 : BasePool := (.node gPool5p21_pool21_part_0485
    gPool5p21_pool21_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0490 : BasePool := (.node gPool5p21_pool21_part_0482
    gPool5p21_pool21_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0491 : BasePool := (.leaf ⟨((-99, -6540, 432), (1260,
    405,
    6420), (-6432, 180,
    1251)), 0, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0492 : BasePool := (.leaf ⟨((4221, -4920, 972), (-3240,
    -3645, -4380), (3828, 2340,
    -4779)), 0, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0493 : BasePool := (.node gPool5p21_pool21_part_0491
    gPool5p21_pool21_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0494 : BasePool := (.leaf ⟨((-6147, -2220, -504), (2196,
    -6165, 372), (-600, 180,
    6525)), 0, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0495 : BasePool := (.leaf ⟨((-3285, -5580, -1020),
    (-4908,
    2205, 3744), (-2844, 2640,
    -5283)), 0, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0496 : BasePool := (.node gPool5p21_pool21_part_0494
    gPool5p21_pool21_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0497 : BasePool := (.node gPool5p21_pool21_part_0493
    gPool5p21_pool21_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0498 : BasePool := (.leaf ⟨((675, -1680, 6300), (-4032,
    -5085, -924),
    (5124, -3780, -1557)), 0, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0499 : BasePool := (.leaf ⟨((-1755, 6120, -1560), (-6312,
    -1755, 216), (-216,
    1560, 6363)), 0, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0500 : BasePool := (.node gPool5p21_pool21_part_0498
    gPool5p21_pool21_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0501 : BasePool := (.leaf ⟨((-765, -2220, 6120), (2988,
    5355, 2316), (-5784,
    3060, 387)), 0, 3, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0502 : BasePool := (.leaf ⟨((-1323, -2436, 5940), (-6300,
    -675, -1680), (1236, -6048,
    -2205)), 0, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0503 : BasePool := (.node gPool5p21_pool21_part_0501
    gPool5p21_pool21_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0504 : BasePool := (.node gPool5p21_pool21_part_0500
    gPool5p21_pool21_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0505 : BasePool := (.node gPool5p21_pool21_part_0497
    gPool5p21_pool21_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0506 : BasePool := (.node gPool5p21_pool21_part_0490
    gPool5p21_pool21_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0507 : BasePool := (.node gPool5p21_pool21_part_0475
    gPool5p21_pool21_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0508 : BasePool := (.node gPool5p21_pool21_part_0444
    gPool5p21_pool21_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0509 : BasePool := (.node gPool5p21_pool21_part_0381
    gPool5p21_pool21_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p21_pool21_part_0510 : BasePool := (.node gPool5p21_pool21_part_0254
    gPool5p21_pool21_part_0509)

/-- Generated certificate root. -/
noncomputable def pool21 : BasePool := gPool5p21_pool21_part_0510

theorem pool21_ok : poolValid 19 23 dirs19 dirs23 pool21 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
