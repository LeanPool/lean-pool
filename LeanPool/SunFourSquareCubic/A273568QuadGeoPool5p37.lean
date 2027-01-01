/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p37 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool37` for the quad geo pool5p37 case. -/
noncomputable abbrev gPool5p37_pool37Part0000 : BasePool := (.leaf ⟨((-3767, 2770, 4594), (3890,
    -2455, 4670), (3694, 5410, -233)), 1, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0001 : BasePool := (.leaf ⟨((-4361, 1802, 4550), (4810,
    455,
    4430), (902, 6286, -1625)), 4, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0002 : BasePool := (.node gPool5p37_pool37Part0000
    gPool5p37_pool37Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0003 : BasePool := (.leaf ⟨((3305, 1210, 5530), (-4858,
    -2681,
    3490), (2906, -5858, -455)), 4, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0004 : BasePool := (.leaf ⟨((-3611, -3680, -4048), (3680,
    1955, -5060),
    (4048, -5060, 989)), 2, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0005 : BasePool := (.node gPool5p37_pool37Part0003
    gPool5p37_pool37Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0006 : BasePool := (.node gPool5p37_pool37Part0002
    gPool5p37_pool37Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0007 : BasePool := (.leaf ⟨((805, -920, 6440), (-3128,
    5635,
    1196), (-5704, -3220, 253)), 2, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0008 : BasePool := (.leaf ⟨((6371, 460, -1472), (460,
    5405,
    3680),
    (1472, -3680, 5221)), 4, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0009 : BasePool := (.node gPool5p37_pool37Part0007
    gPool5p37_pool37Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0010 : BasePool := (.leaf ⟨((-1045, 380, 6460), (6460,
    -323,
    1064),
    (380, 6536, -323)), 2, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0011 : BasePool := (.leaf ⟨((2645, 3220, 5060), (-5060,
    -1771, 3772), (3220,
    -5428, 1771)), 3, 5, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0012 : BasePool := (.node gPool5p37_pool37Part0010
    gPool5p37_pool37Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0013 : BasePool := (.node gPool5p37_pool37Part0009
    gPool5p37_pool37Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0014 : BasePool := (.node gPool5p37_pool37Part0006
    gPool5p37_pool37Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0015 : BasePool := (.leaf ⟨((-5909, 988, 2660), (380,
    6365,
    -1520), (-2812, -1216, -5795)), 2, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0016 : BasePool := (.leaf ⟨((6365, -380, -1520), (-988,
    -5909,
    -2660), (-1216, 2812, -5795)), 4, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0017 : BasePool := (.node gPool5p37_pool37Part0015
    gPool5p37_pool37Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0018 : BasePool := (.leaf ⟨((3325, 3116, 4712), (4180,
    -5035,
    380), (3800, 2812, -4541)), 4, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0019 : BasePool := (.leaf ⟨((-5355, 2220, 3060), (-60,
    -5355, 3780),
    (3780, 3060, 4395)), 0, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0020 : BasePool := (.node gPool5p37_pool37Part0018
    gPool5p37_pool37Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0021 : BasePool := (.node gPool5p37_pool37Part0017
    gPool5p37_pool37Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0022 : BasePool := (.leaf ⟨((5465, -2770, -2330), (-1030,
    2855,
    -5810), (3470, 5210, 1945)), 2, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0023 : BasePool := (.leaf ⟨((-455, -1190, -6430), (3490,
    -5495, 770),
    (-5530, -3370, 1015)), 2, 0, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0024 : BasePool := (.node gPool5p37_pool37Part0022
    gPool5p37_pool37Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0025 : BasePool := (.leaf ⟨((1225, -3430, 5450), (350,
    5575,
    3430),
    (-6430, -350, 1225)), 4, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0026 : BasePool := (.leaf ⟨((-2455, -3890, -4670),
    (-5990,
    695, 2570), (-1030,
    5230, -3815)), 4, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0027 : BasePool := (.node gPool5p37_pool37Part0025
    gPool5p37_pool37Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0028 : BasePool := (.node gPool5p37_pool37Part0024
    gPool5p37_pool37Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0029 : BasePool := (.node gPool5p37_pool37Part0021
    gPool5p37_pool37Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0030 : BasePool := (.node gPool5p37_pool37Part0014
    gPool5p37_pool37Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0031 : BasePool := (.leaf ⟨((-6055, 2050, 1450),
    (-1450, -5945, 2350), (2050, 1850, 5945)), 4, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0032 : BasePool := (.leaf ⟨((-315, 504, 6528), (-5880,
    2853, -504), (-2880, -5880, 315)), 0, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0033 : BasePool := (.node gPool5p37_pool37Part0031
    gPool5p37_pool37Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0034 : BasePool := (.leaf ⟨((2115, 4488, -4284), (-6120,
    765, -2220), (-1020, 4716, 4437)), 0, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0035 : BasePool := (.leaf ⟨((4055, 3050, -4150), (50,
    -5305,
    -3850), (-5150, 2350, -3305)), 1, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0036 : BasePool := (.node gPool5p37_pool37Part0034
    gPool5p37_pool37Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0037 : BasePool := (.node gPool5p37_pool37Part0033
    gPool5p37_pool37Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0038 : BasePool := (.leaf ⟨((-3305, 5650, -350),
    (-1850, -695, 6250), (5350, 3250, 1945)), 1, 0, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0039 : BasePool := (.leaf ⟨((775, 4930, 4250), (-4250,
    3625, -3430), (-4930, -2350, 3625)), 2, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0040 : BasePool := (.node gPool5p37_pool37Part0038
    gPool5p37_pool37Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0041 : BasePool := (.leaf ⟨((2345, 3010, 5330),
    (5110, -4105, 70), (3370, 4130, -3815)), 3, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0042 : BasePool := (.leaf ⟨((-5465, -1030, 3470), (-2770,
    -2855, -5210), (2330, -5810, 1945)), 4, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0043 : BasePool := (.node gPool5p37_pool37Part0041
    gPool5p37_pool37Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0044 : BasePool := (.node gPool5p37_pool37Part0040
    gPool5p37_pool37Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0045 : BasePool := (.node gPool5p37_pool37Part0037
    gPool5p37_pool37Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0046 : BasePool := (.leaf ⟨((-695,
    1850, -6250), (-5650, -3305, -350), (-3250, 5350, 1945)), 4, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0047 : BasePool := (.leaf ⟨((-2665,
    -4430, 4030), (-1370, 4745, 4310), (-5830, 910, -2855)), 4, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0048 : BasePool := (.node gPool5p37_pool37Part0046
    gPool5p37_pool37Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0049 : BasePool := (.leaf ⟨((-5355, 60, 3780), (1116,
    -6237,
    1680), (3612, 2016, 5085)), 0, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0050 : BasePool := (.leaf ⟨((2115,
    -3780, 4920), (-3516, -5013, -2340), (5112, -1884, -3645)), 0, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0051 : BasePool := (.node gPool5p37_pool37Part0049
    gPool5p37_pool37Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0052 : BasePool := (.node gPool5p37_pool37Part0048
    gPool5p37_pool37Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0053 : BasePool := (.leaf ⟨((5085, 1680, -3780), (-2016,
    6237, 60), (3612, 1116, 5355)), 0, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0054 : BasePool := (.leaf ⟨((-5445, 1680, 3240), (432,
    6075,
    -2424), (-3624, -1800, -5157)), 0, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0055 : BasePool := (.node gPool5p37_pool37Part0053
    gPool5p37_pool37Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0056 : BasePool := (.leaf ⟨((-2205, -5580, -2640),
    (-4908,
    3285, -2844), (3744, 1020, -5283)), 0, 2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0057 : BasePool := (.leaf ⟨((-5691, 2880, 1512), (2880,
    3045, 5040), (1512, 5040, -3909)), 0, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0058 : BasePool := (.node gPool5p37_pool37Part0056
    gPool5p37_pool37Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0059 : BasePool := (.node gPool5p37_pool37Part0055
    gPool5p37_pool37Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0060 : BasePool := (.node gPool5p37_pool37Part0052
    gPool5p37_pool37Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0061 : BasePool := (.node gPool5p37_pool37Part0045
    gPool5p37_pool37Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0062 : BasePool := (.node gPool5p37_pool37Part0030
    gPool5p37_pool37Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0063 : BasePool := (.leaf ⟨((1755, -6120, -1560), (-6312,
    -1755, -216), (-216,
    1560, -6363)), 0, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0064 : BasePool := (.leaf ⟨((-405, 4380, 4860), (4068,
    -3645, 3624), (5124, 3240,
    -2493)), 0, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0065 : BasePool := (.node gPool5p37_pool37Part0063
    gPool5p37_pool37Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0066 : BasePool := (.leaf ⟨((3435, 180, 5580), (-2988,
    -5475, 2016), (4716,
    -3600, -2787)), 0, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0067 : BasePool := (.leaf ⟨((-1557, -5460, -3276),
    (-3276,
    -2205, 5232), (-5460,
    2880, -2205)), 0, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0068 : BasePool := (.node gPool5p37_pool37Part0066
    gPool5p37_pool37Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0069 : BasePool := (.node gPool5p37_pool37Part0065
    gPool5p37_pool37Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0070 : BasePool := (.leaf ⟨((-405, 4860, 4380), (-5340,
    -2781,
    2592), (3780, -3408, 4131)), 0, 5, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0071 : BasePool := (.leaf ⟨((2115, 1944, -5892), (4920,
    3267, 2844),
    (3780, -5340, -405)), 0, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0072 : BasePool := (.node gPool5p37_pool37Part0070
    gPool5p37_pool37Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0073 : BasePool := (.leaf ⟨((1625, 4430, 4550), (-3050,
    -3575, 4570),
    (5570, -3250, 1175)), 1, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0074 : BasePool := (.leaf ⟨((-215, -530, 6530), (-1030,
    6455, 490), (-6470,
    -1010, -295)), 2, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0075 : BasePool := (.node gPool5p37_pool37Part0073
    gPool5p37_pool37Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0076 : BasePool := (.node gPool5p37_pool37Part0072
    gPool5p37_pool37Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0077 : BasePool := (.node gPool5p37_pool37Part0069
    gPool5p37_pool37Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0078 : BasePool := (.leaf ⟨((-2345, 5330, 3010), (3370,
    3815,
    -4130), (-5110, 70, -4105)), 3, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0079 : BasePool := (.leaf ⟨((5945, -2750, -250), (-250,
    55,
    -6550),
    (2750, 5950, -55)), 3, 0, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0080 : BasePool := (.node gPool5p37_pool37Part0078
    gPool5p37_pool37Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0081 : BasePool := (.leaf ⟨((99, 432, -6540), (6432,
    1251,
    180),
    (1260, -6420, -405)), 0, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0082 : BasePool := (.leaf ⟨((-5445, 3240, 1680), (-3624,
    -5157, -1800), (432,
    -2424, 6075)), 0, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0083 : BasePool := (.node gPool5p37_pool37Part0081
    gPool5p37_pool37Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0084 : BasePool := (.node gPool5p37_pool37Part0080
    gPool5p37_pool37Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0085 : BasePool := (.leaf ⟨((1917, 1356, 6120), (-5580,
    3285, 1020),
    (-2856, -5508, 2115)), 0, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0086 : BasePool := (.leaf ⟨((-6237, -1116, 1680), (60,
    5355,
    3780), (-2016,
    3612, -5085)), 0, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0087 : BasePool := (.node gPool5p37_pool37Part0085
    gPool5p37_pool37Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0088 : BasePool := (.leaf ⟨((-6075, -1680, 1800), (432,
    -5445, -3624),
    (2424, -3240, 5157)), 0, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0089 : BasePool := (.leaf ⟨((6237, -1980, -384), (-1884,
    -6165, 1188), (-720,
    -1020, -6435)), 0, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0090 : BasePool := (.node gPool5p37_pool37Part0088
    gPool5p37_pool37Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0091 : BasePool := (.node gPool5p37_pool37Part0087
    gPool5p37_pool37Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0092 : BasePool := (.node gPool5p37_pool37Part0084
    gPool5p37_pool37Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0093 : BasePool := (.node gPool5p37_pool37Part0077
    gPool5p37_pool37Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0094 : BasePool := (.leaf ⟨((-4923, 1800, 3936),
    (264, 6075, -2448), (-4320, -1680, -4635)), 0, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0095 : BasePool := (.leaf ⟨((4515, 36, -4752), (-1980,
    5973, -1836), (4320, 2700, 4125)), 0, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0096 : BasePool := (.node gPool5p37_pool37Part0094
    gPool5p37_pool37Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0097 : BasePool := (.leaf ⟨((-3645, 1080, -5340), (1560,
    -5949, -2268), (-5220, -2532, 3051)), 0, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0098 : BasePool := (.leaf ⟨((-195, -1800, -6300), (6120,
    -2301, 468), (-2340, -5868, 1749)), 0, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0099 : BasePool := (.node gPool5p37_pool37Part0097
    gPool5p37_pool37Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0100 : BasePool := (.node gPool5p37_pool37Part0096
    gPool5p37_pool37Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0101 : BasePool := (.leaf ⟨((-2695, 550,
    -5950), (2450, 6055, -550), (5450, -2450, -2695)), 3, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0102 : BasePool := (.leaf ⟨((-189, 60, -6552),
    (3780, 5355, -60), (5352, -3780, -189)), 0, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0103 : BasePool := (.node gPool5p37_pool37Part0101
    gPool5p37_pool37Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0104 : BasePool := (.leaf ⟨((71, -4090, -5122),
    (2522, 4745, -3754), (6050, -1930, 1625)), 1, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0105 : BasePool := (.leaf ⟨((-1097, 4150, 4954), (-3130,
    4055, -4090), (-5654, -3050, 1303)), 1, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0106 : BasePool := (.node gPool5p37_pool37Part0104
    gPool5p37_pool37Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0107 : BasePool := (.node gPool5p37_pool37Part0103
    gPool5p37_pool37Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0108 : BasePool := (.node gPool5p37_pool37Part0100
    gPool5p37_pool37Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0109 : BasePool := (.leaf ⟨((1625,
    5570, 3050), (814, -3305, 5602), (6298, -1010, -1511)), 1, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0110 : BasePool := (.leaf ⟨((775, -1430,
    -6350), (6266, 1895, 338), (1762, -6110, 1591)), 1, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0111 : BasePool := (.node gPool5p37_pool37Part0109
    gPool5p37_pool37Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0112 : BasePool := (.leaf ⟨((-4793, -2750,
    3526), (2050, -5945, -1850), (3974, -250, 5207)), 1, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0113 : BasePool := (.leaf ⟨((-3305, -1730,
    -5390), (5326, -3065, -2282), (-1918, -5530, 2951)), 1, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0114 : BasePool := (.node gPool5p37_pool37Part0112
    gPool5p37_pool37Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0115 : BasePool := (.node gPool5p37_pool37Part0111
    gPool5p37_pool37Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0116 : BasePool := (.leaf ⟨((-1511, -4970, -3998), (6202,
    -185, -2114), (1490, -4270, 4745)), 1, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0117 : BasePool := (.leaf ⟨((-5801, 2770, 1282), (-2018,
    -1415, -6074), (-2290, -5770, 2105)), 1, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0118 : BasePool := (.node gPool5p37_pool37Part0116
    gPool5p37_pool37Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0119 : BasePool := (.leaf ⟨((4039, -4130, -3098), (2402,
    4985, -3514), (4570, 1030, 4585)), 1, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0120 : BasePool := (.leaf ⟨((-697, 5810, 2954), (-910,
    2855,
    -5830), (-6454, -1030, 503)), 1, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0121 : BasePool := (.node gPool5p37_pool37Part0119
    gPool5p37_pool37Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0122 : BasePool := (.node gPool5p37_pool37Part0118
    gPool5p37_pool37Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0123 : BasePool := (.node gPool5p37_pool37Part0115
    gPool5p37_pool37Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0124 : BasePool := (.node gPool5p37_pool37Part0108
    gPool5p37_pool37Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0125 : BasePool := (.node gPool5p37_pool37Part0093
    gPool5p37_pool37Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0126 : BasePool := (.node gPool5p37_pool37Part0062
    gPool5p37_pool37Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0127 : BasePool := (.leaf ⟨((-5447, -2270, 2854), (3250,
    -695, 5650), (-1654,
    6110, 1703)), 1, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0128 : BasePool := (.leaf ⟨((-4345, 4790, 1070), (-3530,
    -2057, -5126), (-3410,
    -3974, 3943)), 1, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0129 : BasePool := (.node gPool5p37_pool37Part0127
    gPool5p37_pool37Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0130 : BasePool := (.leaf ⟨((-6295, 1826, -82), (-370,
    -985,
    6470), (1790,
    6218, 1049)), 1, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0131 : BasePool := (.leaf ⟨((3065, -1678, 5546), (-530,
    -6329, -1622), (5770, 310,
    -3095)), 1, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0132 : BasePool := (.node gPool5p37_pool37Part0130
    gPool5p37_pool37Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0133 : BasePool := (.node gPool5p37_pool37Part0129
    gPool5p37_pool37Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0134 : BasePool := (.leaf ⟨((4345, -1310, -4730), (-4670,
    -3047, -3446),
    (-1510, 5654, -2953)), 1, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0135 : BasePool := (.leaf ⟨((-3625, 4838, 2534), (4250,
    4409, -2338), (-3430,
    350, -5575)), 1, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0136 : BasePool := (.node gPool5p37_pool37Part0134
    gPool5p37_pool37Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0137 : BasePool := (.leaf ⟨((-5335, 1622, 3446), (3530,
    -121, 5522), (1430,
    6350, -775)), 1, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0138 : BasePool := (.leaf ⟨((-4985, -2402, 3514), (-4130,
    4039, -3098), (-1030,
    -4570, -4585)), 1, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0139 : BasePool := (.node gPool5p37_pool37Part0137
    gPool5p37_pool37Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0140 : BasePool := (.node gPool5p37_pool37Part0136
    gPool5p37_pool37Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0141 : BasePool := (.node gPool5p37_pool37Part0133
    gPool5p37_pool37Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0142 : BasePool := (.leaf ⟨((-5705, 790, 3130), (2170,
    -3767, 4906), (2390, 5306, 3017)), 1, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0143 : BasePool := (.leaf ⟨((4745, 2114, 3998), (-4270,
    185,
    4970), (1490, -6202, 1511)), 1, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0144 : BasePool := (.node gPool5p37_pool37Part0142
    gPool5p37_pool37Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0145 : BasePool := (.leaf ⟨((-3065, 3682, 4474), (-1730,
    4249,
    -4682), (-5530, -3370, -1015)), 1, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0146 : BasePool := (.leaf ⟨((6295, -1790, 370), (-1730,
    -6263,
    -866), (590, 734, -6487)), 1, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0147 : BasePool := (.node gPool5p37_pool37Part0145
    gPool5p37_pool37Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0148 : BasePool := (.node gPool5p37_pool37Part0144
    gPool5p37_pool37Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0149 : BasePool := (.leaf ⟨((-1625, -5174, 3682), (70,
    -3815, -5330), (6350, -1282, 1001)), 1, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0150 : BasePool := (.leaf ⟨((4345, 2998, 3886), (-4010,
    5161,
    502), (-2830, -2710, 5255)), 1, 6, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0151 : BasePool := (.node gPool5p37_pool37Part0149
    gPool5p37_pool37Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0152 : BasePool := (.leaf ⟨((3943, 2974, 4310), (-526,
    -5143,
    4030), (5210, -2770, -2855)), 2, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0153 : BasePool := (.leaf ⟨((-2681, 3142, 5090), (-3370,
    3815,
    -4130), (-4942, -4306, 55)), 2, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0154 : BasePool := (.node gPool5p37_pool37Part0152
    gPool5p37_pool37Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0155 : BasePool := (.node gPool5p37_pool37Part0151
    gPool5p37_pool37Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0156 : BasePool := (.node gPool5p37_pool37Part0148
    gPool5p37_pool37Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0157 : BasePool := (.node gPool5p37_pool37Part0141
    gPool5p37_pool37Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0158 : BasePool := (.leaf ⟨((5815,
    -2330, -1930), (1622, -1129, 6250), (-2554, -6022, -425)), 2, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0159 : BasePool := (.leaf ⟨((2519,
    3242, 5110), (-5530, -1015, 3370), (2458, -5606, 2345)), 2, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0160 : BasePool := (.node gPool5p37_pool37Part0158
    gPool5p37_pool37Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0161 : BasePool := (.leaf ⟨((5929, -2078, -1870), (2030,
    6215, -470), (1922, -154, 6265)), 2, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0162 : BasePool := (.leaf ⟨((-1001, 3682, 5330), (6350,
    1625, 70), (-1282, 5174, -3815)), 2, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0163 : BasePool := (.node gPool5p37_pool37Part0161
    gPool5p37_pool37Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0164 : BasePool := (.node gPool5p37_pool37Part0160
    gPool5p37_pool37Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0165 : BasePool := (.leaf ⟨((4937, 2966, 3130), (3866,
    -937,
    -5210), (-1910, 5770, -2455)), 2, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0166 : BasePool := (.leaf ⟨((3095, 3710, -4430), (5762,
    -2359, 2050), (-434, -4862, -4375)), 2, 1, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0167 : BasePool := (.node gPool5p37_pool37Part0165
    gPool5p37_pool37Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0168 : BasePool := (.leaf ⟨((2569, 1030, 5942), (3958,
    4585,
    -2506), (-4550, 4570, 1175)), 2, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0169 : BasePool := (.leaf ⟨((-2105, -470, -6190), (3814,
    -5255, -898), (-4898, -3890, 1961)), 2, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0170 : BasePool := (.node gPool5p37_pool37Part0168
    gPool5p37_pool37Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0171 : BasePool := (.node gPool5p37_pool37Part0167
    gPool5p37_pool37Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0172 : BasePool := (.node gPool5p37_pool37Part0164
    gPool5p37_pool37Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0173 : BasePool := (.leaf ⟨((1175, 5570, 3250), (926,
    -3415,
    5518), (6382, -530, -1399)), 2, 2, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0174 : BasePool := (.leaf ⟨((-1735, 1070, -6230), (-6146,
    1225, 1922), (1478, 6350, 679)), 2, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0175 : BasePool := (.node gPool5p37_pool37Part0173
    gPool5p37_pool37Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0176 : BasePool := (.leaf ⟨((-695, -2570, 5990), (26,
    -6025,
    -2582), (6518, -250, 649)), 2, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0177 : BasePool := (.leaf ⟨((3337, -5090, -2434), (-4670,
    -905, -4510), (3166, 4030, -4087)), 2, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0178 : BasePool := (.node gPool5p37_pool37Part0176
    gPool5p37_pool37Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0179 : BasePool := (.node gPool5p37_pool37Part0175
    gPool5p37_pool37Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0180 : BasePool := (.leaf ⟨((4471, -2270, -4222), (4178,
    -985, 4954), (-2350, -6070, 775)), 2, 2,
    14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0181 : BasePool := (.leaf ⟨((3415, -530, 5570), (2434,
    -5735, -2038), (5038, 3130, -2791)), 2, 2, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0182 : BasePool := (.node gPool5p37_pool37Part0180
    gPool5p37_pool37Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0183 : BasePool := (.leaf ⟨((-1511, -5630, -2998), (4702,
    -3065, 3386), (-4310, -1370, 4745)), 2, 2,
    16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0184 : BasePool := (.leaf ⟨((-743, 5410, 3626), (-4430,
    -3095, 3710), (4774, -2030, 4007)), 2, 2, 16,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0185 : BasePool := (.node gPool5p37_pool37Part0183
    gPool5p37_pool37Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0186 : BasePool := (.node gPool5p37_pool37Part0182
    gPool5p37_pool37Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0187 : BasePool := (.node gPool5p37_pool37Part0179
    gPool5p37_pool37Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0188 : BasePool := (.node gPool5p37_pool37Part0172
    gPool5p37_pool37Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0189 : BasePool := (.node gPool5p37_pool37Part0157
    gPool5p37_pool37Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0190 : BasePool := (.leaf ⟨((1129, -6410, -778), (6278,
    905,
    1654),
    (-1510, -1030, 6295)), 2, 2, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0191 : BasePool := (.leaf ⟨((-1975, -1570, -6050), (3694,
    4825, -2458),
    (5042, -4150, -569)), 2, 2, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0192 : BasePool := (.node gPool5p37_pool37Part0190
    gPool5p37_pool37Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0193 : BasePool := (.leaf ⟨((3305, 4730, -3110), (-5350,
    1433,
    -3506), (-1850, 4306, 4583)), 2, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0194 : BasePool := (.leaf ⟨((-1945, 2330, -5810), (6250,
    1063,
    -1666), (350, -6034, -2537)), 2, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0195 : BasePool := (.node gPool5p37_pool37Part0193
    gPool5p37_pool37Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0196 : BasePool := (.node gPool5p37_pool37Part0192
    gPool5p37_pool37Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0197 : BasePool := (.leaf ⟨((695, 4514, 4702), (2270,
    4265, -4430), (-6110, 2098, -1111)), 2, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0198 : BasePool := (.leaf ⟨((3815, 746, 5278), (-1030,
    -6265,
    1630), (5230, -1778, -3529)), 2, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0199 : BasePool := (.node gPool5p37_pool37Part0197
    gPool5p37_pool37Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0200 : BasePool := (.leaf ⟨((-4055, 4930, 1490), (5150,
    3863,
    1234), (50, 1934, -6263)), 2, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0201 : BasePool := (.leaf ⟨((-1625, 814, -6298), (-5570,
    -3305, 1010),
    (-3050, 5602, 1511)), 2, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0202 : BasePool := (.node gPool5p37_pool37Part0200
    gPool5p37_pool37Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0203 : BasePool := (.node gPool5p37_pool37Part0199
    gPool5p37_pool37Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0204 : BasePool := (.node gPool5p37_pool37Part0196
    gPool5p37_pool37Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0205 : BasePool := (.leaf ⟨((-985, -706, 6442),
    (2830, 5815, 1070), (-5830, 2942, -569)), 2, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0206 : BasePool := (.leaf ⟨((695, -3526, 5482), (-6470,
    295, 1010), (-790, -5518, -3449)), 2, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0207 : BasePool := (.node gPool5p37_pool37Part0205
    gPool5p37_pool37Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0208 : BasePool := (.leaf ⟨((-4345, 4010, 2830), (-4570,
    -1927, -4286), (-1790, -4814, 4073)), 2, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0209 : BasePool := (.leaf ⟨((775, -3446, 5522), (-1430,
    5335, 3530), (-6350, -1622, -121)), 2, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0210 : BasePool := (.node gPool5p37_pool37Part0208
    gPool5p37_pool37Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0211 : BasePool := (.node gPool5p37_pool37Part0207
    gPool5p37_pool37Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0212 : BasePool := (.leaf ⟨((3655, -686,
    -5398), (1870, 6265, 470), (5110, -1802, 3689)), 2, 5, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0213 : BasePool := (.leaf ⟨((2345, 5606, 2458),
    (3370, 1015, -5530), (-5110, 3242, -2519)), 2, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0214 : BasePool := (.node gPool5p37_pool37Part0212
    gPool5p37_pool37Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0215 : BasePool := (.leaf ⟨((-5305, 3050,
    2350), (3110, 5753, -446), (-2270, 754, -6103)), 2, 5, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0216 : BasePool := (.leaf ⟨((-2455, -3130,
    -5210), (-1910, -4937, 3866), (-5770, 2966, 937)), 2, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0217 : BasePool := (.node gPool5p37_pool37Part0215
    gPool5p37_pool37Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0218 : BasePool := (.node gPool5p37_pool37Part0214
    gPool5p37_pool37Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0219 : BasePool := (.node gPool5p37_pool37Part0211
    gPool5p37_pool37Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0220 : BasePool := (.node gPool5p37_pool37Part0204
    gPool5p37_pool37Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0221 : BasePool := (.leaf ⟨((-1895, 5746, 2522), (-4030,
    905, -5090), (-4810, -3022, 3271)), 2, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0222 : BasePool := (.leaf ⟨((3305, -4858, -2906), (-1210,
    2681, -5858), (5530, 3490, 455)), 2, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0223 : BasePool := (.node gPool5p37_pool37Part0221
    gPool5p37_pool37Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0224 : BasePool := (.leaf ⟨((5815, -146, -3022), (-1070,
    6025, -2350), (2830, 2578, 5321)), 2, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0225 : BasePool := (.leaf ⟨((4375, 1018, -4774), (-4150,
    4151, -2918), (2570, 4970, 3415)), 2, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0226 : BasePool := (.node gPool5p37_pool37Part0224
    gPool5p37_pool37Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0227 : BasePool := (.node gPool5p37_pool37Part0223
    gPool5p37_pool37Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0228 : BasePool := (.leaf ⟨((6215, -154, -2078), (-470,
    6265, -1870), (2030, 1922, 5929)), 2, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0229 : BasePool := (.leaf ⟨((-1945, 6230, 610), (6250,
    1897,
    554), (350, 746, -6503)), 2, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0230 : BasePool := (.node gPool5p37_pool37Part0228
    gPool5p37_pool37Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0231 : BasePool := (.leaf ⟨((5305, -50, -3850), (50,
    -6553,
    154), (-3850, -154, -5303)), 2, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0232 : BasePool := (.leaf ⟨((4135,
    2662, 4334), (-4730, -41, 4538), (1870, -5990, 1895)), 2, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0233 : BasePool := (.node gPool5p37_pool37Part0231
    gPool5p37_pool37Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0234 : BasePool := (.node gPool5p37_pool37Part0230
    gPool5p37_pool37Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0235 : BasePool := (.node gPool5p37_pool37Part0227
    gPool5p37_pool37Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0236 : BasePool := (.leaf ⟨((-5815, 1622, 2554), (-2330,
    1129, -6022), (-1930, -6250, -425)), 2, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0237 : BasePool := (.leaf ⟨((-3815, -218, -5326), (-70,
    6551, -218), (5330, -70, -3815)), 2, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0238 : BasePool := (.node gPool5p37_pool37Part0236
    gPool5p37_pool37Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0239 : BasePool := (.leaf ⟨((-455, 658, 6506), (6110,
    -2281,
    658), (2330, 6110, -455)), 2, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0240 : BasePool := (.leaf ⟨((-3305, 1246, 5522), (3170,
    5705, 610), (-4690, 2978, -3479)), 2, 6, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0241 : BasePool := (.node gPool5p37_pool37Part0239
    gPool5p37_pool37Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0242 : BasePool := (.node gPool5p37_pool37Part0238
    gPool5p37_pool37Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0243 : BasePool := (.leaf ⟨((-1895, -5570, -2890), (1870,
    -3383, 5294), (-5990, 706, 2567)), 2, 6, 20,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0244 : BasePool := (.leaf ⟨((5815, -2830, -1070), (-3022,
    -5321, -2350), (146, 2578, -6025)), 3, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0245 : BasePool := (.node gPool5p37_pool37Part0243
    gPool5p37_pool37Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0246 : BasePool := (.leaf ⟨((3911, 4198, 3170), (4730,
    -4535, 170), (2302, 2186, -5735)), 3, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0247 : BasePool := (.leaf ⟨((-5255, 3410, 1930), (638,
    -2441, 6050), (3866, 5038, 1625)), 3, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0248 : BasePool := (.node gPool5p37_pool37Part0246
    gPool5p37_pool37Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0249 : BasePool := (.node gPool5p37_pool37Part0245
    gPool5p37_pool37Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0250 : BasePool := (.node gPool5p37_pool37Part0242
    gPool5p37_pool37Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0251 : BasePool := (.node gPool5p37_pool37Part0235
    gPool5p37_pool37Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0252 : BasePool := (.node gPool5p37_pool37Part0220
    gPool5p37_pool37Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0253 : BasePool := (.node gPool5p37_pool37Part0189
    gPool5p37_pool37Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0254 : BasePool := (.node gPool5p37_pool37Part0126
    gPool5p37_pool37Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0255 : BasePool := (.leaf ⟨((-3815, 4130, 3370), (4222,
    4871,
    -1190), (-3254, 1478, -5495)), 3, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0256 : BasePool := (.leaf ⟨((-887, -1966, 6190), (4034,
    -5063,
    -1030), (5090, 3670, 1895)), 3, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0257 : BasePool := (.node gPool5p37_pool37Part0255
    gPool5p37_pool37Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0258 : BasePool := (.leaf ⟨((6025, 2150, -1430), (1238,
    -5591, -3190), (-2266, 2662, -5545)), 3, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0259 : BasePool := (.leaf ⟨((649, 2582, -5990), (250,
    -6025,
    -2570), (-6518, 26, -695)), 3, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0260 : BasePool := (.node gPool5p37_pool37Part0258
    gPool5p37_pool37Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0261 : BasePool := (.node gPool5p37_pool37Part0257
    gPool5p37_pool37Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0262 : BasePool := (.leaf ⟨((2665, -5962, -566),
    (5830, 2441, 1738), (-1370, -1210, 6295)), 3, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0263 : BasePool := (.leaf ⟨((55, -5770, -3110), (6550,
    167, -194), (250, -3106, 5767)), 3, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0264 : BasePool := (.node gPool5p37_pool37Part0262
    gPool5p37_pool37Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0265 : BasePool := (.leaf ⟨((6055, 770, -2390), (-2050,
    -2087, -5866), (-1450, 6166, -1687)), 3, 5, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0266 : BasePool := (.leaf ⟨((1975, 3806, -4958), (1570,
    -5335, -3470), (-6050, -142, -2519)), 3, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0267 : BasePool := (.node gPool5p37_pool37Part0265
    gPool5p37_pool37Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0268 : BasePool := (.node gPool5p37_pool37Part0264
    gPool5p37_pool37Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0269 : BasePool := (.node gPool5p37_pool37Part0261
    gPool5p37_pool37Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0270 : BasePool := (.leaf ⟨((5095,
    2030, -3590), (-2290, -3353, -5146), (-3430, 5254, -1897)), 3, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0271 : BasePool := (.leaf ⟨((4055,
    -1490, -4930), (-50, 6263, -1934), (5150, 1234, 3863)), 3, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0272 : BasePool := (.node gPool5p37_pool37Part0270
    gPool5p37_pool37Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0273 : BasePool := (.leaf ⟨((-2345,
    -4666, -3962), (6070, -1225, -2150), (790, -4438, 4759)), 3, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0274 : BasePool := (.leaf ⟨((1895, 118,
    -6274), (2890, 5801, 982), (5570, -3050, 1625)), 3, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0275 : BasePool := (.node gPool5p37_pool37Part0273
    gPool5p37_pool37Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0276 : BasePool := (.node gPool5p37_pool37Part0272
    gPool5p37_pool37Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0277 : BasePool := (.leaf ⟨((-505,
    1078, 6446), (6490, -679, 622), (770, 6430, -1015)), 3, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0278 : BasePool := (.leaf ⟨((2455, 1910,
    5770), (3130, 4937, -2966), (-5210, 3866, 937)), 3, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0279 : BasePool := (.node gPool5p37_pool37Part0277
    gPool5p37_pool37Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0280 : BasePool := (.leaf ⟨((-167, 194,
    -6550), (-3106, 5767, 250), (5770, 3110, -55)), 4, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0281 : BasePool := (.leaf ⟨((-6263, 566, 1850),
    (-1766, 887, -6250), (-790, -6470, -695)), 4, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0282 : BasePool := (.node gPool5p37_pool37Part0280
    gPool5p37_pool37Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0283 : BasePool := (.node gPool5p37_pool37Part0279
    gPool5p37_pool37Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0284 : BasePool := (.node gPool5p37_pool37Part0276
    gPool5p37_pool37Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0285 : BasePool := (.node gPool5p37_pool37Part0269
    gPool5p37_pool37Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0286 : BasePool := (.leaf ⟨((-2393, -3274, 5150), (6074,
    -743, 2350), (-590, 5630, 3305)), 4, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0287 : BasePool := (.leaf ⟨((-3065, 530, -5770), (1678,
    6329, -310), (5546, -1622, -3095)), 4, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0288 : BasePool := (.node gPool5p37_pool37Part0286
    gPool5p37_pool37Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0289 : BasePool := (.leaf ⟨((-5465, -2770, 2330), (-2158,
    5881, 1930), (-2906, 842, -5815)), 4, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0290 : BasePool := (.leaf ⟨((697, 4046, -5110), (6146,
    1303,
    1870), (2170, -4990, -3655)), 4, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0291 : BasePool := (.node gPool5p37_pool37Part0289
    gPool5p37_pool37Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0292 : BasePool := (.node gPool5p37_pool37Part0288
    gPool5p37_pool37Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0293 : BasePool := (.leaf ⟨((4153, 3254, 3890), (3754,
    -5353, 470), (3410, 1930, -5255)), 4, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0294 : BasePool := (.leaf ⟨((1031, 1258, -6350), (5210,
    3655, 1570), (3842, -5294, -425)), 4, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0295 : BasePool := (.node gPool5p37_pool37Part0293
    gPool5p37_pool37Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0296 : BasePool := (.leaf ⟨((-6151, 2182, 610), (-1030,
    -4265, 4870), (2018, 4474, 4345)), 4, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0297 : BasePool := (.leaf ⟨((-1609, 238, -6350), (3410,
    -5495, -1070), (-5362, -3566, 1225)), 4, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0298 : BasePool := (.node gPool5p37_pool37Part0296
    gPool5p37_pool37Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0299 : BasePool := (.node gPool5p37_pool37Part0295
    gPool5p37_pool37Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0300 : BasePool := (.node gPool5p37_pool37Part0292
    gPool5p37_pool37Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0301 : BasePool := (.leaf ⟨((-7, 2374, -6110), (-1274,
    5993,
    2330), (6430, 1190, 455)), 4, 1, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0302 : BasePool := (.leaf ⟨((2039, 1402, 6070), (-3110,
    -5305, 2270), (5398, -3586, -985)), 4, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0303 : BasePool := (.node gPool5p37_pool37Part0301
    gPool5p37_pool37Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0304 : BasePool := (.leaf ⟨((-4409, 4838, 350), (-4250,
    -3625, -3430), (-2338, -2534, 5575)), 4, 1, 20,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0305 : BasePool := (.leaf ⟨((-1735, -1070, -6230), (6146,
    1225, -1922), (1478, -6350, 679)), 4, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0306 : BasePool := (.node gPool5p37_pool37Part0304
    gPool5p37_pool37Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0307 : BasePool := (.node gPool5p37_pool37Part0303
    gPool5p37_pool37Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0308 : BasePool := (.leaf ⟨((-4361, 4550, 1802), (902,
    -1625, 6286), (4810, 4430, 455)), 4, 2, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0309 : BasePool := (.leaf ⟨((-4615, -2330, 4030), (-1514,
    -4615, -4402), (4402, -4030, 2711)), 4, 2, 3,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0310 : BasePool := (.node gPool5p37_pool37Part0308
    gPool5p37_pool37Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0311 : BasePool := (.leaf ⟨((5047, -1030, -4054), (-490,
    -6455, 1030), (-4154, -490, -5047)), 4, 2,
    5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0312 : BasePool := (.leaf ⟨((-3113, -3250, 4766), (5230,
    695, 3890), (-2434, 5650, 2263)), 4, 2, 6,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0313 : BasePool := (.node gPool5p37_pool37Part0311
    gPool5p37_pool37Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0314 : BasePool := (.node gPool5p37_pool37Part0310
    gPool5p37_pool37Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0315 : BasePool := (.node gPool5p37_pool37Part0307
    gPool5p37_pool37Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0316 : BasePool := (.node gPool5p37_pool37Part0300
    gPool5p37_pool37Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0317 : BasePool := (.node gPool5p37_pool37Part0285
    gPool5p37_pool37Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0318 : BasePool := (.leaf ⟨((3865, -4270, -3130), (2786,
    -1655,
    5698), (-4502, -4690, 839)), 4, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0319 : BasePool := (.leaf ⟨((-4759, 790, 4438), (-3962,
    2345, -4666),
    (-2150, -6070, -1225)), 4, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0320 : BasePool := (.node gPool5p37_pool37Part0318
    gPool5p37_pool37Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0321 : BasePool := (.leaf ⟨((5401, -490, -3682), (182,
    -6455,
    1126), (-3710, -1030, -5305)), 4, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0322 : BasePool := (.leaf ⟨((-313, 1030, 6466), (6490,
    905,
    170),
    (-866, 6410, -1063)), 4, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0323 : BasePool := (.node gPool5p37_pool37Part0321
    gPool5p37_pool37Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0324 : BasePool := (.node gPool5p37_pool37Part0320
    gPool5p37_pool37Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0325 : BasePool := (.leaf ⟨((6089, 1030, -2198), (1498,
    -6265, 1214), (-1910, -1630, -6055)), 4, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0326 : BasePool := (.leaf ⟨((1895, 4030, 4810), (-5746,
    -905, 3022), (2522, -5090, 3271)), 4, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0327 : BasePool := (.node gPool5p37_pool37Part0325
    gPool5p37_pool37Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0328 : BasePool := (.leaf ⟨((-1465, 3130, -5570),
    (6074, 2455, -218), (1982, -5210, -3449)), 4, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0329 : BasePool := (.leaf ⟨((-2345, -3370, -5110),
    (5606, 1015, -3242), (2458, -5530, 2519)), 4, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0330 : BasePool := (.node gPool5p37_pool37Part0328
    gPool5p37_pool37Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0331 : BasePool := (.node gPool5p37_pool37Part0327
    gPool5p37_pool37Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0332 : BasePool := (.node gPool5p37_pool37Part0324
    gPool5p37_pool37Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0333 : BasePool := (.leaf ⟨((-4151, 4670, 1982), (-3682,
    -4535, 2974), (3490, 770, 5495)), 4, 2, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0334 : BasePool := (.leaf ⟨((-3143, -2710, -5074), (3850,
    3305, -4150), (4274, -4970, 7)), 4, 2, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0335 : BasePool := (.node gPool5p37_pool37Part0333
    gPool5p37_pool37Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0336 : BasePool := (.leaf ⟨((-2105, -3814, 4898), (470,
    -5255, -3890), (6190, -898, 1961)), 4, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0337 : BasePool := (.leaf ⟨((-2345, -790, -6070), (3370,
    -5593, -574), (-5110, -3326, 2407)), 4, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0338 : BasePool := (.node gPool5p37_pool37Part0336
    gPool5p37_pool37Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0339 : BasePool := (.node gPool5p37_pool37Part0335
    gPool5p37_pool37Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0340 : BasePool := (.leaf ⟨((2455, 218, 6074), (5210,
    -3449,
    -1982), (3130, 5570, -1465)), 4, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0341 : BasePool := (.leaf ⟨((-5705, -610, 3170), (-2030,
    -4327, -4486), (2510, -4886, 3577)), 4, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0342 : BasePool := (.node gPool5p37_pool37Part0340
    gPool5p37_pool37Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0343 : BasePool := (.leaf ⟨((3095, -434, -5762), (-4430,
    -4375, -2050), (-3710, 4862, -2359)), 4, 5, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0344 : BasePool := (.leaf ⟨((4535, 2974, 3682), (-770,
    5495,
    -3490), (-4670, 1982, 4151)), 4, 5, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0345 : BasePool := (.node gPool5p37_pool37Part0343
    gPool5p37_pool37Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0346 : BasePool := (.node gPool5p37_pool37Part0342
    gPool5p37_pool37Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0347 : BasePool := (.node gPool5p37_pool37Part0339
    gPool5p37_pool37Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0348 : BasePool := (.node gPool5p37_pool37Part0332
    gPool5p37_pool37Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0349 : BasePool := (.leaf ⟨((455, -6110, -2330), (6430,
    -7,
    1274), (-1190,
    -2374, 5993)), 4, 5, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0350 : BasePool := (.leaf ⟨((3655, -1258, 5294), (5210,
    -1031, -3842), (1570, 6350,
    425)), 4, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0351 : BasePool := (.node gPool5p37_pool37Part0349
    gPool5p37_pool37Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0352 : BasePool := (.leaf ⟨((-1465, 6334, 838), (5230,
    695,
    3890), (3670, 1538,
    -5209)), 4, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0353 : BasePool := (.leaf ⟨((4375, -4774, -1018), (2570,
    3415, -4970), (4150, 2918,
    4151)), 4, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0354 : BasePool := (.node gPool5p37_pool37Part0352
    gPool5p37_pool37Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0355 : BasePool := (.node gPool5p37_pool37Part0351
    gPool5p37_pool37Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0356 : BasePool := (.leaf ⟨((2935, 4682, -3526), (-5770,
    3001, -818), (1030,
    3470, 5465)), 4, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0357 : BasePool := (.leaf ⟨((-1945, 4030, -4790), (3250,
    4937, 2834), (5350, -1534,
    -3463)), 4, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0358 : BasePool := (.node gPool5p37_pool37Part0356
    gPool5p37_pool37Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0359 : BasePool := (.leaf ⟨((6295, 566, -1738), (1370,
    2665,
    5830), (1210, -5962,
    2441)), 4, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0360 : BasePool := (.leaf ⟨((-3865, 58, -5294), (1930,
    6119,
    -1342), (4930, -2350, -3625)),
    4, 6, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0361 : BasePool := (.node gPool5p37_pool37Part0359
    gPool5p37_pool37Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0362 : BasePool := (.node gPool5p37_pool37Part0358
    gPool5p37_pool37Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0363 : BasePool := (.node gPool5p37_pool37Part0355
    gPool5p37_pool37Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0364 : BasePool := (.leaf ⟨((855, -6270, -1710), (6498,
    855,
    114), (114,
    -1710, 6327)), 0, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0365 : BasePool := (.leaf ⟨((2645, -460, -5980), (5980,
    -299, 2668), (-460, -6532,
    299)), 1, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0366 : BasePool := (.node gPool5p37_pool37Part0364
    gPool5p37_pool37Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0367 : BasePool := (.leaf ⟨((893, 3724, 5320), (3724,
    -4693,
    2660), (5320, 2660,
    -2755)), 4, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0368 : BasePool := (.leaf ⟨((-5635, 3220, 920), (-1196,
    -253, -6440), (-3128, -5704,
    805)), 3, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0369 : BasePool := (.node gPool5p37_pool37Part0367
    gPool5p37_pool37Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0370 : BasePool := (.node gPool5p37_pool37Part0366
    gPool5p37_pool37Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0371 : BasePool := (.leaf ⟨((-4163, 5060, -184), (2116,
    1955, 5888), (4600,
    3680, -2875)), 4, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0372 : BasePool := (.leaf ⟨((-4745, 4090, 1930), (-1490,
    -4055, 4930), (4270, 3130,
    3865)), 1, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0373 : BasePool := (.node gPool5p37_pool37Part0371
    gPool5p37_pool37Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0374 : BasePool := (.leaf ⟨((2105, -6190, 470), (5990,
    1895,
    -1870), (1630, 1030,
    6265)), 1, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0375 : BasePool := (.leaf ⟨((2115, 1020, -6120), (4284,
    4437, 2220), (4488, -4716, 765)),
    0, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0376 : BasePool := (.node gPool5p37_pool37Part0374
    gPool5p37_pool37Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0377 : BasePool := (.node gPool5p37_pool37Part0373
    gPool5p37_pool37Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0378 : BasePool := (.node gPool5p37_pool37Part0370
    gPool5p37_pool37Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0379 : BasePool := (.node gPool5p37_pool37Part0363
    gPool5p37_pool37Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0380 : BasePool := (.node gPool5p37_pool37Part0348
    gPool5p37_pool37Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0381 : BasePool := (.node gPool5p37_pool37Part0317
    gPool5p37_pool37Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0382 : BasePool := (.leaf ⟨((-2883, 3960, 4356),
    (5544, 195, 3492), (1980, 5220, -3435)), 0, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0383 : BasePool := (.leaf ⟨((315, -2880, -5880), (-6528,
    315, -504), (504, 5880, -2853)), 0, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0384 : BasePool := (.node gPool5p37_pool37Part0382
    gPool5p37_pool37Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0385 : BasePool := (.leaf ⟨((-5475, 180, 3600), (-2772,
    -4395, -3996), (2304, -4860, 3747)), 0, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0386 : BasePool := (.leaf ⟨((-1917, 5580, -2856), (1356,
    3285, 5508), (6120, 1020, -2115)), 0, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0387 : BasePool := (.node gPool5p37_pool37Part0385
    gPool5p37_pool37Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0388 : BasePool := (.node gPool5p37_pool37Part0384
    gPool5p37_pool37Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0389 : BasePool := (.leaf ⟨((675, 2436, 6048),
    (-6300, -1323, 1236), (1680, -5940, 2205)), 0, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0390 : BasePool := (.leaf ⟨((2345, -6070, 790), (-370,
    -985, -6470), (6110, 2270, -695)), 2, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0391 : BasePool := (.node gPool5p37_pool37Part0389
    gPool5p37_pool37Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0392 : BasePool := (.leaf ⟨((5335, -3130, -2170), (-3470,
    -2455, -4990), (1570, 5210, -3655)), 4, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0393 : BasePool := (.leaf ⟨((3815, -5330, 70), (3370,
    2345,
    -5110), (4130, 3010, 4105)), 4, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0394 : BasePool := (.node gPool5p37_pool37Part0392
    gPool5p37_pool37Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0395 : BasePool := (.node gPool5p37_pool37Part0391
    gPool5p37_pool37Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0396 : BasePool := (.node gPool5p37_pool37Part0388
    gPool5p37_pool37Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0397 : BasePool := (.leaf ⟨((5355, -60, 3780),
    (1116, -6237, -1680), (3612, 2016, -5085)), 0, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0398 : BasePool := (.leaf ⟨((3099, 432, 5760), (432,
    6501, -720), (-5760, 720, 3045)), 0, 1, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0399 : BasePool := (.node gPool5p37_pool37Part0397
    gPool5p37_pool37Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0400 : BasePool := (.leaf ⟨((-3141, 2640, 5112), (-3600,
    -5445, 600), (4488, -2520, 4059)), 0, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0401 : BasePool := (.leaf ⟨((-189, -60, -6552), (-3780,
    5355,
    60), (5352, 3780, -189)), 0, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0402 : BasePool := (.node gPool5p37_pool37Part0400
    gPool5p37_pool37Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0403 : BasePool := (.node gPool5p37_pool37Part0399
    gPool5p37_pool37Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0404 : BasePool := (.leaf ⟨((-2115, 5892, -1944), (3780,
    -405, -5340), (-4920, -2844, -3267)), 0, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0405 : BasePool := (.leaf ⟨((-2205, 1680, 5940), (-2880,
    -5859, 588), (5460, -2412, 2709)), 0, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0406 : BasePool := (.node gPool5p37_pool37Part0404
    gPool5p37_pool37Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0407 : BasePool := (.leaf ⟨((-5445, -2520, -2640),
    (600, 4059, -5112), (3600, -4488, -3141)), 0, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0408 : BasePool := (.leaf ⟨((-6165, 1668, 1476),
    (-1980, -2115, -5880), (-1020, -5976, 2493)), 0, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0409 : BasePool := (.node gPool5p37_pool37Part0407
    gPool5p37_pool37Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0410 : BasePool := (.node gPool5p37_pool37Part0406
    gPool5p37_pool37Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0411 : BasePool := (.node gPool5p37_pool37Part0403
    gPool5p37_pool37Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0412 : BasePool := (.node gPool5p37_pool37Part0396
    gPool5p37_pool37Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0413 : BasePool := (.leaf ⟨((-2263, -5650, -2434), (3890,
    695, -5230), (4766, -3250, 3113)), 1, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0414 : BasePool := (.leaf ⟨((-505, 770, -6490), (6446,
    -1015, -622), (-1078, -6430, -679)), 1, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0415 : BasePool := (.node gPool5p37_pool37Part0413
    gPool5p37_pool37Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0416 : BasePool := (.leaf ⟨((4391, 530, 4838), (-2638,
    5735,
    1766), (-4090, -3130, 4055)), 1, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0417 : BasePool := (.leaf ⟨((2471,
    2030, -5722), (5678, 1415, 2954), (2150, -6070, -1225)), 1, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0418 : BasePool := (.node gPool5p37_pool37Part0416
    gPool5p37_pool37Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0419 : BasePool := (.node gPool5p37_pool37Part0415
    gPool5p37_pool37Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0420 : BasePool := (.leaf ⟨((-2105, -3338, -5234),
    (-5990,
    -359, 2638), (-1630, 5630, -2935)), 1, 5, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0421 : BasePool := (.leaf ⟨((6215, -1342, -1594), (-1570,
    281, -6358), (1370, 6410, -55)), 1, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0422 : BasePool := (.node gPool5p37_pool37Part0420
    gPool5p37_pool37Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0423 : BasePool := (.leaf ⟨((-985, -706, -6442), (2830,
    5815, -1070), (5830, -2942, -569)), 1, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0424 : BasePool := (.leaf ⟨((4073, 4814, -1790), (-4286,
    1927, -4570), (-2830, 4010, 4345)), 2, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0425 : BasePool := (.node gPool5p37_pool37Part0423
    gPool5p37_pool37Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0426 : BasePool := (.node gPool5p37_pool37Part0422
    gPool5p37_pool37Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0427 : BasePool := (.node gPool5p37_pool37Part0419
    gPool5p37_pool37Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0428 : BasePool := (.leaf ⟨((2345, 6110, 370), (-4382,
    1399,
    4670), (4274, -1918, 4585)), 2, 1, 7,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0429 : BasePool := (.leaf ⟨((-1225, 350, 6430), (2302,
    -6089, 770), (6014, 2402, 1015)), 2, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0430 : BasePool := (.node gPool5p37_pool37Part0428
    gPool5p37_pool37Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0431 : BasePool := (.leaf ⟨((887, -610, 6466), (-610,
    -6505,
    -530), (6466, -530, -937)), 2, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0432 : BasePool := (.leaf ⟨((1801, 1030, 6218), (-5482,
    -2935, 2074), (3110, -5770, 55)), 2, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0433 : BasePool := (.node gPool5p37_pool37Part0431
    gPool5p37_pool37Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0434 : BasePool := (.node gPool5p37_pool37Part0430
    gPool5p37_pool37Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0435 : BasePool := (.leaf ⟨((-215, -6530, 530), (-4706,
    -215, -4558), (4558, -530, -4681)), 2, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0436 : BasePool := (.leaf ⟨((2951, 5390, -2282), (1918,
    -3305, -5326), (-5530, 1730, -3065)), 2, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0437 : BasePool := (.node gPool5p37_pool37Part0435
    gPool5p37_pool37Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0438 : BasePool := (.leaf ⟨((5209, 370, 3962), (-3038,
    4585,
    3566), (-2570, -4670, 3815)), 2, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0439 : BasePool := (.leaf ⟨((-4105, 4970, -1190), (2534,
    3305, 5062), (4438, 2710, -3991)), 2, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0440 : BasePool := (.node gPool5p37_pool37Part0438
    gPool5p37_pool37Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0441 : BasePool := (.node gPool5p37_pool37Part0437
    gPool5p37_pool37Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0442 : BasePool := (.node gPool5p37_pool37Part0434
    gPool5p37_pool37Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0443 : BasePool := (.node gPool5p37_pool37Part0427
    gPool5p37_pool37Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0444 : BasePool := (.node gPool5p37_pool37Part0412
    gPool5p37_pool37Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0445 : BasePool := (.leaf ⟨((2665, -5486, 2402), (4430,
    3575, 3250), (-4030,
    302, 5161)), 2, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0446 : BasePool := (.leaf ⟨((2455, 1402, -5914), (-5990,
    1639, -2098), (1030, 6190,
    1895)), 2, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0447 : BasePool := (.node gPool5p37_pool37Part0445
    gPool5p37_pool37Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0448 : BasePool := (.leaf ⟨((1175, 3250, 5570), (6382,
    -1399, -530), (926, 5518,
    -3415)), 3, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0449 : BasePool := (.leaf ⟨((-2855, 5210, 2770), (2662,
    -1609, 5770), (5266, 3638, -1415)),
    3, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0450 : BasePool := (.node gPool5p37_pool37Part0448
    gPool5p37_pool37Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0451 : BasePool := (.node gPool5p37_pool37Part0447
    gPool5p37_pool37Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0452 : BasePool := (.leaf ⟨((457, 4226, 4990), (3326,
    -4457,
    3470), (5630, 2290,
    -2455)), 3, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0453 : BasePool := (.leaf ⟨((-905, -6490, -170), (6442,
    -919, 790), (-806, -58, 6505)), 3,
    1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0454 : BasePool := (.node gPool5p37_pool37Part0452
    gPool5p37_pool37Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0455 : BasePool := (.leaf ⟨((6295, -1822, -146), (-590,
    -2521, 6022), (-1730, -5770, -2585)),
    3, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0456 : BasePool := (.leaf ⟨((-2855, 5810, 1030), (910,
    -697,
    6454), (5830, 2954, -503)), 3, 5, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0457 : BasePool := (.node gPool5p37_pool37Part0455
    gPool5p37_pool37Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0458 : BasePool := (.node gPool5p37_pool37Part0454
    gPool5p37_pool37Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0459 : BasePool := (.node gPool5p37_pool37Part0451
    gPool5p37_pool37Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0460 : BasePool := (.leaf ⟨((-4825, 3694, -2458), (-1570,
    1975, 6050), (4150, 5042,
    -569)), 3, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0461 : BasePool := (.leaf ⟨((-1945, -5210, -3470),
    (-1622,
    3929, -4990), (6046, -622,
    -2455)), 4, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0462 : BasePool := (.node gPool5p37_pool37Part0460
    gPool5p37_pool37Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0463 : BasePool := (.leaf ⟨((-1625, 3050, 5570), (982,
    5801,
    -2890), (-6274, 118,
    -1895)), 4, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0464 : BasePool := (.leaf ⟨((-1625, -70, 6350), (-5174,
    3815, -1282), (-3682, -5330,
    -1001)), 4, 2, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0465 : BasePool := (.node gPool5p37_pool37Part0463
    gPool5p37_pool37Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0466 : BasePool := (.node gPool5p37_pool37Part0462
    gPool5p37_pool37Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0467 : BasePool := (.leaf ⟨((4745, 4310, 1370), (910,
    -2855,
    5830),
    (4430, -4030, -2665)), 1, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0468 : BasePool := (.leaf ⟨((3555, -1248, -5364), (-720,
    -6435, 1020),
    (-5460, 36, -3627)), 0, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0469 : BasePool := (.node gPool5p37_pool37Part0467
    gPool5p37_pool37Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0470 : BasePool := (.leaf ⟨((455, 5858, 2906), (-3490,
    2681,
    -4858),
    (-5530, -1210, 3305)), 1, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0471 : BasePool := (.leaf ⟨((5255, 2710, 2830), (-3410,
    5495, 1070), (-1930,
    -2330, 5815)), 4, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0472 : BasePool := (.node gPool5p37_pool37Part0470
    gPool5p37_pool37Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0473 : BasePool := (.node gPool5p37_pool37Part0469
    gPool5p37_pool37Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0474 : BasePool := (.node gPool5p37_pool37Part0466
    gPool5p37_pool37Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0475 : BasePool := (.node gPool5p37_pool37Part0459
    gPool5p37_pool37Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0476 : BasePool := (.leaf ⟨((3045, -720, -5760),
    (-720, -6501, 432), (-5760, 432, -3099)), 0, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0477 : BasePool := (.leaf ⟨((-2695, -2450, -5450),
    (-5090, 4073, 686), (3130, 4514, -3577)), 4, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0478 : BasePool := (.node gPool5p37_pool37Part0476
    gPool5p37_pool37Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0479 : BasePool := (.leaf ⟨((-1225, 5362, -3566),
    (6350, 1609, 238), (1070, -3410, -5495)), 4, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0480 : BasePool := (.leaf ⟨((-2717, 3344, -4940), (4256,
    -2717, -4180), (-4180, -4940, -1045)), 3, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0481 : BasePool := (.node gPool5p37_pool37Part0479
    gPool5p37_pool37Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0482 : BasePool := (.node gPool5p37_pool37Part0478
    gPool5p37_pool37Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0483 : BasePool := (.leaf ⟨((-6265, 1030,
    1630), (1870, 1895, 5990), (470, 6190, -2105)), 4, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0484 : BasePool := (.leaf ⟨((-5475, 2988, 2016),
    (-180, 3435, -5580), (-3600, -4716, -2787)), 0, 6, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0485 : BasePool := (.node gPool5p37_pool37Part0483
    gPool5p37_pool37Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0486 : BasePool := (.leaf ⟨((985, -4730,
    -4430), (-2830, -4345, 4010), (-5830, 1310, -2695)), 1, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0487 : BasePool := (.leaf ⟨((55, 6550, -250),
    (-5950, -55, -2750), (-2750, 250, 5945)), 2, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0488 : BasePool := (.node gPool5p37_pool37Part0486
    gPool5p37_pool37Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0489 : BasePool := (.node gPool5p37_pool37Part0485
    gPool5p37_pool37Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0490 : BasePool := (.node gPool5p37_pool37Part0482
    gPool5p37_pool37Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0491 : BasePool := (.leaf ⟨((3267, -2844, -4920), (5340,
    -405, 3780), (-1944, -5892, 2115)), 0, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0492 : BasePool := (.leaf ⟨((1923, -3240, 5364), (-6264,
    -1155, 1548), (180, -5580, -3435)), 0, 2, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0493 : BasePool := (.node gPool5p37_pool37Part0491
    gPool5p37_pool37Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0494 : BasePool := (.leaf ⟨((-5595, -2808, -1944),
    (-1080,
    -2085, 6120), (-3240, 5544, 1317)), 0, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0495 : BasePool := (.leaf ⟨((-405, 1260, 6420), (-6540,
    99,
    -432), (-180, -6432, 1251)), 0, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0496 : BasePool := (.node gPool5p37_pool37Part0494
    gPool5p37_pool37Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0497 : BasePool := (.node gPool5p37_pool37Part0493
    gPool5p37_pool37Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0498 : BasePool := (.leaf ⟨((5205, 3276, -2268), (1260,
    -4893, -4176), (-3780, 2880, -4515)), 0, 6, 15,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0499 : BasePool := (.leaf ⟨((-295, 4570, -4690), (-4930,
    2935, 3170), (4310, 3670, 3305)), 3, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0500 : BasePool := (.node gPool5p37_pool37Part0498
    gPool5p37_pool37Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0501 : BasePool := (.leaf ⟨((3645, -2340, 4920), (1884,
    -5013, -3780), (5112, 3516, -2115)), 0, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0502 : BasePool := (.leaf ⟨((195, -2340, -6120), (-36,
    -6123, 2340), (-6552, -36, -195)), 0, 1, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0503 : BasePool := (.node gPool5p37_pool37Part0501
    gPool5p37_pool37Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0504 : BasePool := (.node gPool5p37_pool37Part0500
    gPool5p37_pool37Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0505 : BasePool := (.node gPool5p37_pool37Part0497
    gPool5p37_pool37Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0506 : BasePool := (.node gPool5p37_pool37Part0490
    gPool5p37_pool37Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0507 : BasePool := (.node gPool5p37_pool37Part0475
    gPool5p37_pool37Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0508 : BasePool := (.node gPool5p37_pool37Part0444
    gPool5p37_pool37Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0509 : BasePool := (.node gPool5p37_pool37Part0381
    gPool5p37_pool37Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p37_pool37Part0510 : BasePool := (.node gPool5p37_pool37Part0254
    gPool5p37_pool37Part0509)

/-- Generated certificate root. -/
noncomputable def pool37 : BasePool := gPool5p37_pool37Part0510

theorem pool37_ok : poolValid 19 23 dirs19 dirs23 pool37 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
