/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p33 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool33` for the quad geo pool5p33 case. -/
noncomputable abbrev gPool5p33_pool33Part0000 : BasePool := (.leaf ⟨((3325, -3116, -4712), (-4180,
    -5035, 380), (-3800, 2812, -4541)), 1, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0001 : BasePool := (.leaf ⟨((-5909, -988, -2660), (-380,
    6365,
    -1520), (2812, -1216, -5795)), 3, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0002 : BasePool := (.node gPool5p33_pool33Part0000
    gPool5p33_pool33Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0003 : BasePool := (.leaf ⟨((-3555, 720, 5460), (-5040,
    -3045, -2880), (2220, -5760, 2205)), 0, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0004 : BasePool := (.leaf ⟨((-315, 2880, 5880), (4320,
    4515,
    -1980), (-4920, 3780, -2115)), 0, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0005 : BasePool := (.node gPool5p33_pool33Part0003
    gPool5p33_pool33Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0006 : BasePool := (.node gPool5p33_pool33Part0002
    gPool5p33_pool33Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0007 : BasePool := (.leaf ⟨((-5205, 1260, 3780),
    (-3780, 405, -5340), (-1260, -6420, 405)), 0, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0008 : BasePool := (.leaf ⟨((-3555, -720, -5460), (5040,
    -3045, -2880), (-2220, -5760, 2205)), 0, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0009 : BasePool := (.node gPool5p33_pool33Part0007
    gPool5p33_pool33Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0010 : BasePool := (.leaf ⟨((-195, 6120, 2340),
    (-3960, 1755, -4920), (-5220, -1560, 3645)), 0, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0011 : BasePool := (.leaf ⟨((-5355, -2220, -3060),
    (60, -5355, 3780), (-3780, 3060, 4395)), 0, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0012 : BasePool := (.node gPool5p33_pool33Part0010
    gPool5p33_pool33Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0013 : BasePool := (.node gPool5p33_pool33Part0009
    gPool5p33_pool33Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0014 : BasePool := (.node gPool5p33_pool33Part0006
    gPool5p33_pool33Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0015 : BasePool := (.leaf ⟨((-195,
    -6120, -2340), (3960, 1755, -4920), (5220, -1560, 3645)), 0, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0016 : BasePool := (.leaf ⟨((405, -1260,
    -6420), (3780, -5205, 1260), (-5340, -3780, 405)), 0, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0017 : BasePool := (.node gPool5p33_pool33Part0015
    gPool5p33_pool33Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0018 : BasePool := (.leaf ⟨((-2455, 4670,
    3890), (1030, -3815, 5230), (5990, 2570, 695)), 1, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0019 : BasePool := (.leaf ⟨((985, -4430, -4730),
    (-5830, -2695, 1310), (-2830, 4010, -4345)), 1, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0020 : BasePool := (.node gPool5p33_pool33Part0018
    gPool5p33_pool33Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0021 : BasePool := (.node gPool5p33_pool33Part0017
    gPool5p33_pool33Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0022 : BasePool := (.leaf ⟨((4985,
    -1030, 4130), (-4030, 905, 5090), (-1370, -6410, 55)), 1, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0023 : BasePool := (.leaf ⟨((-6055, -2050,
    -1450), (1450, -5945, 2350), (-2050, 1850, 5945)), 1, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0024 : BasePool := (.node gPool5p33_pool33Part0022
    gPool5p33_pool33Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0025 : BasePool := (.leaf ⟨((-2455,
    3890, 4670), (5990, 695, 2570), (1030, 5230, -3815)), 1, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0026 : BasePool := (.leaf ⟨((1225, 3430,
    -5450), (-350, 5575, 3430), (6430, -350, 1225)), 1, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0027 : BasePool := (.node gPool5p33_pool33Part0025
    gPool5p33_pool33Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0028 : BasePool := (.node gPool5p33_pool33Part0024
    gPool5p33_pool33Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0029 : BasePool := (.node gPool5p33_pool33Part0021
    gPool5p33_pool33Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0030 : BasePool := (.node gPool5p33_pool33Part0014
    gPool5p33_pool33Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0031 : BasePool := (.leaf ⟨((-55, 2750, -5950), (-250,
    5945,
    2750), (6550, 250, 55)), 1, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0032 : BasePool := (.leaf ⟨((-455, -1190, 6430), (3490,
    -5495, -770), (5530, 3370, 1015)), 1, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0033 : BasePool := (.node gPool5p33_pool33Part0031
    gPool5p33_pool33Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0034 : BasePool := (.leaf ⟨((-6295, -1510, -1030),
    (-1790,
    4345, 4570), (-370, 4670, -4585)), 1, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0035 : BasePool := (.leaf ⟨((-1225, 3430, 5450), (-350,
    -5575, 3430), (6430, 350, 1225)), 3, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0036 : BasePool := (.node gPool5p33_pool33Part0034
    gPool5p33_pool33Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0037 : BasePool := (.node gPool5p33_pool33Part0033
    gPool5p33_pool33Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0038 : BasePool := (.leaf ⟨((-4375, -2570, -4150),
    (-2050,
    6025, -1570), (4430, 250, -4825)), 3, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0039 : BasePool := (.leaf ⟨((5465, 2770, 2330), (1030,
    2855,
    -5810), (-3470, 5210, 1945)), 3, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0040 : BasePool := (.node gPool5p33_pool33Part0038
    gPool5p33_pool33Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0041 : BasePool := (.leaf ⟨((2455, -1030, -5990), (4670,
    -3815, 2570), (-3890, -5230, -695)), 3, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0042 : BasePool := (.leaf ⟨((-455, 1190, 6430), (-3490,
    -5495, 770), (5530, -3370, 1015)), 3, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0043 : BasePool := (.node gPool5p33_pool33Part0041
    gPool5p33_pool33Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0044 : BasePool := (.node gPool5p33_pool33Part0040
    gPool5p33_pool33Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0045 : BasePool := (.node gPool5p33_pool33Part0037
    gPool5p33_pool33Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0046 : BasePool := (.leaf ⟨((-3645, 1080, 5340), (1560,
    -5949, 2268), (5220, 2532, 3051)),
    0, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0047 : BasePool := (.leaf ⟨((-3645, 2532, -4824), (5220,
    3285, -2220), (1560, -5076, -3843)), 0, 5,
    18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0048 : BasePool := (.node gPool5p33_pool33Part0046
    gPool5p33_pool33Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0049 : BasePool := (.leaf ⟨((-315, -504, -6528), (5880,
    2853, -504), (2880, -5880, 315)), 0, 6,
    3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0050 : BasePool := (.leaf ⟨((2115, -4488, 4284), (6120,
    765,
    -2220), (1020, 4716, 4437)), 0, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0051 : BasePool := (.node gPool5p33_pool33Part0049
    gPool5p33_pool33Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0052 : BasePool := (.node gPool5p33_pool33Part0048
    gPool5p33_pool33Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0053 : BasePool := (.leaf ⟨((2115, -72, -6204), (5880,
    2115,
    1980), (1980, -6204, 747)), 0, 6, 20,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0054 : BasePool := (.leaf ⟨((-5465, 1030, -3470), (2770,
    -2855, -5210), (-2330, -5810, 1945)), 1, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0055 : BasePool := (.node gPool5p33_pool33Part0053
    gPool5p33_pool33Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0056 : BasePool := (.leaf ⟨((-2665, 4430, -4030), (1370,
    4745, 4310), (5830, 910, -2855)), 1, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0057 : BasePool := (.leaf ⟨((-695, -1850, 6250), (5650,
    -3305, -350), (3250, 5350, 1945)), 1, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0058 : BasePool := (.node gPool5p33_pool33Part0056
    gPool5p33_pool33Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0059 : BasePool := (.node gPool5p33_pool33Part0055
    gPool5p33_pool33Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0060 : BasePool := (.node gPool5p33_pool33Part0052
    gPool5p33_pool33Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0061 : BasePool := (.node gPool5p33_pool33Part0045
    gPool5p33_pool33Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0062 : BasePool := (.node gPool5p33_pool33Part0030
    gPool5p33_pool33Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0063 : BasePool := (.leaf ⟨((1945, 5350, 3250), (350,
    3305,
    -5650), (-6250,
    1850, 695)), 1, 0, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0064 : BasePool := (.leaf ⟨((-1735, -4030, 4870), (6230,
    -1945, 610), (1070, 4790,
    4345)), 2, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0065 : BasePool := (.node gPool5p33_pool33Part0063
    gPool5p33_pool33Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0066 : BasePool := (.leaf ⟨((295, -4310, -4930), (4690,
    -3305, 3170), (-4570,
    -3670, 2935)), 2, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0067 : BasePool := (.leaf ⟨((-2455, 3890, -4670), (5990,
    695, -2570), (-1030, -5230,
    -3815)), 2, 0, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0068 : BasePool := (.node gPool5p33_pool33Part0066
    gPool5p33_pool33Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0069 : BasePool := (.node gPool5p33_pool33Part0065
    gPool5p33_pool33Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0070 : BasePool := (.leaf ⟨((2345, -3010, -5330), (-5110,
    -4105, 70),
    (-3370, 4130, -3815)), 2, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0071 : BasePool := (.leaf ⟨((-4535, -170, 4730), (-4670,
    -905, -4510), (770,
    -6490, 505)), 2, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0072 : BasePool := (.node gPool5p33_pool33Part0070
    gPool5p33_pool33Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0073 : BasePool := (.leaf ⟨((505, 770, 6490), (4730,
    -4535,
    170), (4510,
    4670, -905)), 3, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0074 : BasePool := (.leaf ⟨((4345, -3190, 3730), (-3410,
    -5545, -770), (3530, -1430,
    -5335)), 3, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0075 : BasePool := (.node gPool5p33_pool33Part0073
    gPool5p33_pool33Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0076 : BasePool := (.node gPool5p33_pool33Part0072
    gPool5p33_pool33Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0077 : BasePool := (.node gPool5p33_pool33Part0069
    gPool5p33_pool33Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0078 : BasePool := (.leaf ⟨((775, -4930, -4250), (4250,
    3625,
    -3430), (4930, -2350, 3625)), 3, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0079 : BasePool := (.leaf ⟨((-4825, 1570, -4150), (250,
    -6025,
    -2570), (-4430, -2050, 4375)), 3, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0080 : BasePool := (.node gPool5p33_pool33Part0078
    gPool5p33_pool33Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0081 : BasePool := (.leaf ⟨((-1895, 5090, 3670), (-2890,
    2695, -5230), (-5570, -3130, 1465)), 3, 0, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0082 : BasePool := (.leaf ⟨((4055, -3050, 4150), (-50,
    -5305,
    -3850), (5150, 2350, -3305)), 4, 0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0083 : BasePool := (.node gPool5p33_pool33Part0081
    gPool5p33_pool33Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0084 : BasePool := (.node gPool5p33_pool33Part0080
    gPool5p33_pool33Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0085 : BasePool := (.leaf ⟨((-295, 4690, 4570),
    (-4310, 3305, -3670), (-4930, -3170, 2935)), 4, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0086 : BasePool := (.leaf ⟨((-3815, 2570, 4670),
    (-5230, -695, -3890), (-1030, -5990, 2455)), 4, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0087 : BasePool := (.node gPool5p33_pool33Part0085
    gPool5p33_pool33Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0088 : BasePool := (.leaf ⟨((985, 4430, 4730),
    (5830, -2695, 1310), (2830, 4010, -4345)), 4, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0089 : BasePool := (.leaf ⟨((-3305, -5650, 350), (1850,
    -695, 6250), (-5350, 3250, 1945)), 4, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0090 : BasePool := (.node gPool5p33_pool33Part0088
    gPool5p33_pool33Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0091 : BasePool := (.node gPool5p33_pool33Part0087
    gPool5p33_pool33Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0092 : BasePool := (.node gPool5p33_pool33Part0084
    gPool5p33_pool33Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0093 : BasePool := (.node gPool5p33_pool33Part0077
    gPool5p33_pool33Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0094 : BasePool := (.leaf ⟨((1945, -5350, -3250), (-350,
    3305, -5650), (6250, 1850, 695)), 4, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0095 : BasePool := (.leaf ⟨((-2205, 5580, 2640), (4908,
    3285, -2844), (-3744, 1020, -5283)), 0, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0096 : BasePool := (.node gPool5p33_pool33Part0094
    gPool5p33_pool33Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0097 : BasePool := (.leaf ⟨((-5445, -1680, -3240), (-432,
    6075, -2424), (3624, -1800, -5157)), 0, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0098 : BasePool := (.leaf ⟨((-5691, -2880, -1512),
    (-2880,
    3045, 5040), (-1512, 5040, -3909)), 0, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0099 : BasePool := (.node gPool5p33_pool33Part0097
    gPool5p33_pool33Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0100 : BasePool := (.node gPool5p33_pool33Part0096
    gPool5p33_pool33Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0101 : BasePool := (.leaf ⟨((1755, 6120, 1560), (6312,
    -1755, -216), (216, 1560, -6363)), 0, 3, 9,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0102 : BasePool := (.leaf ⟨((3435, -180, -5580), (2988,
    -5475, 2016), (-4716, -3600, -2787)), 0, 3, 13,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0103 : BasePool := (.node gPool5p33_pool33Part0101
    gPool5p33_pool33Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0104 : BasePool := (.leaf ⟨((-1557, 5460, 3276), (3276,
    -2205, 5232), (5460, 2880, -2205)), 0, 3,
    13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0105 : BasePool := (.leaf ⟨((-405, -4380, -4860), (-4068,
    -3645, 3624), (-5124, 3240, -2493)), 0, 3, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0106 : BasePool := (.node gPool5p33_pool33Part0104
    gPool5p33_pool33Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0107 : BasePool := (.node gPool5p33_pool33Part0103
    gPool5p33_pool33Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0108 : BasePool := (.node gPool5p33_pool33Part0100
    gPool5p33_pool33Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0109 : BasePool := (.leaf ⟨((-1437, 3060, 5616), (-4716,
    -4395, 1188), (4320, -3780,
    3165)), 0, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0110 : BasePool := (.leaf ⟨((-5355, -60, -3780), (-1116,
    -6237, 1680), (-3612, 2016,
    5085)), 0, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0111 : BasePool := (.node gPool5p33_pool33Part0109
    gPool5p33_pool33Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0112 : BasePool := (.leaf ⟨((-387, 2316, -6120), (-3060,
    5355, 2220), (5784, 2988,
    765)), 0, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0113 : BasePool := (.leaf ⟨((2115, 3780, -4920), (3516,
    -5013, -2340), (-5112, -1884,
    -3645)), 0, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0114 : BasePool := (.node gPool5p33_pool33Part0112
    gPool5p33_pool33Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0115 : BasePool := (.node gPool5p33_pool33Part0111
    gPool5p33_pool33Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0116 : BasePool := (.leaf ⟨((5085, -1680, 3780), (2016,
    6237, 60),
    (-3612, 1116, 5355)), 0, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0117 : BasePool := (.leaf ⟨((-3645, -1080, -5340),
    (-1560,
    -5949, 2268),
    (-5220, 2532, 3051)), 0, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0118 : BasePool := (.node gPool5p33_pool33Part0116
    gPool5p33_pool33Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0119 : BasePool := (.leaf ⟨((-5445, -1680, -3240),
    (-3600,
    3429,
    4272), (600, 5328, -3771)), 0, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0120 : BasePool := (.leaf ⟨((195, 3492, -5544), (-5220,
    3435, 1980),
    (3960, 4356, 2883)), 0, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0121 : BasePool := (.node gPool5p33_pool33Part0119
    gPool5p33_pool33Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0122 : BasePool := (.node gPool5p33_pool33Part0118
    gPool5p33_pool33Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0123 : BasePool := (.node gPool5p33_pool33Part0115
    gPool5p33_pool33Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0124 : BasePool := (.node gPool5p33_pool33Part0108
    gPool5p33_pool33Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0125 : BasePool := (.node gPool5p33_pool33Part0093
    gPool5p33_pool33Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0126 : BasePool := (.node gPool5p33_pool33Part0062
    gPool5p33_pool33Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0127 : BasePool := (.leaf ⟨((-4395, 1188, -4716), (3780,
    -3165, -4320), (-3060, -5616, 1437)), 0, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0128 : BasePool := (.leaf ⟨((-405, -4860, -4380), (5340,
    -2781, 2592), (-3780, -3408, 4131)), 0, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0129 : BasePool := (.node gPool5p33_pool33Part0127
    gPool5p33_pool33Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0130 : BasePool := (.leaf ⟨((5355, 3612, 1116), (-3780,
    5085, 1680), (60, -2016, 6237)), 0, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0131 : BasePool := (.leaf ⟨((195, -1800, 6300), (-3960,
    4989, 1548), (-5220, -3852, -939)), 0, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0132 : BasePool := (.node gPool5p33_pool33Part0130
    gPool5p33_pool33Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0133 : BasePool := (.node gPool5p33_pool33Part0129
    gPool5p33_pool33Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0134 : BasePool := (.leaf ⟨((3555, -4800, -2700), (-5040,
    -4131, 708), (-2220, 1692, -5931)), 0, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0135 : BasePool := (.leaf ⟨((2115, -1944, 5892), (-4920,
    3267, 2844), (-3780, -5340, -405)), 0, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0136 : BasePool := (.node gPool5p33_pool33Part0134
    gPool5p33_pool33Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0137 : BasePool := (.leaf ⟨((6075, 264, 2448), (1800,
    -4923,
    -3936), (1680, 4320, -4635)), 0, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0138 : BasePool := (.leaf ⟨((-2205, 1680, -5940), (-2880,
    -5859, -588), (-5460, 2412, 2709)), 0, 6, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0139 : BasePool := (.node gPool5p33_pool33Part0137
    gPool5p33_pool33Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0140 : BasePool := (.node gPool5p33_pool33Part0136
    gPool5p33_pool33Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0141 : BasePool := (.node gPool5p33_pool33Part0133
    gPool5p33_pool33Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0142 : BasePool := (.leaf ⟨((-775, -6070, -2350), (-6350,
    1225, -1070), (1430, 2150,
    -6025)), 1, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0143 : BasePool := (.leaf ⟨((-2345, -5330, -3010),
    (-3370,
    3815, -4130), (5110, 70,
    -4105)), 2, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0144 : BasePool := (.node gPool5p33_pool33Part0142
    gPool5p33_pool33Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0145 : BasePool := (.leaf ⟨((-2695, 1310, 5830), (4010,
    -4345, 2830), (4430, 4730,
    985)), 2, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0146 : BasePool := (.leaf ⟨((5945, 2750, 250), (250, 55,
    -6550), (-2750, 5950, -55)), 2, 0,
    17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0147 : BasePool := (.node gPool5p33_pool33Part0145
    gPool5p33_pool33Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0148 : BasePool := (.node gPool5p33_pool33Part0144
    gPool5p33_pool33Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0149 : BasePool := (.leaf ⟨((-1895, -5090, -3670), (2890,
    2695, -5230), (5570, -3130,
    1465)), 2, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0150 : BasePool := (.leaf ⟨((-215, 530, -6530), (1030,
    6455,
    490), (6470, -1010, -295)),
    3, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0151 : BasePool := (.node gPool5p33_pool33Part0149
    gPool5p33_pool33Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0152 : BasePool := (.leaf ⟨((4585, -1030, 4570), (-370,
    6295, 1790), (-4670, -1510, 4345)),
    3, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0153 : BasePool := (.leaf ⟨((1625, -4430, -4550), (3050,
    -3575, 4570), (-5570, -3250, 1175)), 4, 0,
    3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0154 : BasePool := (.node gPool5p33_pool33Part0152
    gPool5p33_pool33Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0155 : BasePool := (.node gPool5p33_pool33Part0151
    gPool5p33_pool33Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0156 : BasePool := (.node gPool5p33_pool33Part0148
    gPool5p33_pool33Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0157 : BasePool := (.node gPool5p33_pool33Part0141
    gPool5p33_pool33Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0158 : BasePool := (.leaf ⟨((3625, -3430, 4250), (-2350,
    3625, 4930),
    (-4930, -4250, 775)), 4, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0159 : BasePool := (.leaf ⟨((-6075, 1680, -1800), (-432,
    -5445, -3624),
    (-2424, -3240, 5157)), 0, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0160 : BasePool := (.node gPool5p33_pool33Part0158
    gPool5p33_pool33Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0161 : BasePool := (.leaf ⟨((6237, 1980, 384), (1884,
    -6165,
    1188),
    (720, -1020, -6435)), 0, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0162 : BasePool := (.leaf ⟨((-3045, -720, 5760), (-5328,
    -2235, -3096),
    (2304, -6120, 453)), 0, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0163 : BasePool := (.node gPool5p33_pool33Part0161
    gPool5p33_pool33Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0164 : BasePool := (.node gPool5p33_pool33Part0160
    gPool5p33_pool33Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0165 : BasePool := (.leaf ⟨((-4923, -1800, -3936), (-264,
    6075, -2448), (4320, -1680, -4635)), 0, 3, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0166 : BasePool := (.leaf ⟨((-6237, 1116, -1680), (-60,
    5355,
    3780), (2016, 3612, -5085)), 0, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0167 : BasePool := (.node gPool5p33_pool33Part0165
    gPool5p33_pool33Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0168 : BasePool := (.leaf ⟨((1917, -1356, -6120), (5580,
    3285,
    1020), (2856, -5508, 2115)), 0, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0169 : BasePool := (.leaf ⟨((-5445, -3240, -1680), (3624,
    -5157,
    -1800), (-432, -2424, 6075)), 0, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0170 : BasePool := (.node gPool5p33_pool33Part0168
    gPool5p33_pool33Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0171 : BasePool := (.node gPool5p33_pool33Part0167
    gPool5p33_pool33Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0172 : BasePool := (.node gPool5p33_pool33Part0164
    gPool5p33_pool33Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0173 : BasePool := (.leaf ⟨((4515, 1980,
    4320), (-36, 5973, -2700), (-4752, 1836, 4125)), 0, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0174 : BasePool := (.leaf ⟨((99, -432, 6540),
    (-6432, 1251, 180), (-1260, -6420, -405)), 0, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0175 : BasePool := (.node gPool5p33_pool33Part0173
    gPool5p33_pool33Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0176 : BasePool := (.leaf ⟨((-4293, 1224, 4800),
    (4920, 315, 4320), (576, 6432, -1125)), 0, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0177 : BasePool := (.leaf ⟨((315, -1224, -6432), (-4920,
    -4293, 576), (-4320, 4800, -1125)), 0, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0178 : BasePool := (.node gPool5p33_pool33Part0176
    gPool5p33_pool33Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0179 : BasePool := (.node gPool5p33_pool33Part0175
    gPool5p33_pool33Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0180 : BasePool := (.leaf ⟨((195, -3492, 5544),
    (5220, 3435, 1980), (-3960, 4356, 2883)), 0, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0181 : BasePool := (.leaf ⟨((4515, -36, 4752), (1980,
    5973, -1836), (-4320, 2700, 4125)), 0, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0182 : BasePool := (.node gPool5p33_pool33Part0180
    gPool5p33_pool33Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0183 : BasePool := (.leaf ⟨((-3645, -1080, 5340),
    (-1560, -5949, -2268), (5220, -2532, 3051)), 0, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0184 : BasePool := (.leaf ⟨((-195, 1800, 6300), (-6120,
    -2301, 468), (2340, -5868, 1749)), 0, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0185 : BasePool := (.node gPool5p33_pool33Part0183
    gPool5p33_pool33Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0186 : BasePool := (.node gPool5p33_pool33Part0182
    gPool5p33_pool33Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0187 : BasePool := (.node gPool5p33_pool33Part0179
    gPool5p33_pool33Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0188 : BasePool := (.node gPool5p33_pool33Part0172
    gPool5p33_pool33Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0189 : BasePool := (.node gPool5p33_pool33Part0157
    gPool5p33_pool33Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0190 : BasePool := (.leaf ⟨((3435, -3492, 4356), (-5220,
    -195, 3960), (-1980, -5544, -2883)), 0, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0191 : BasePool := (.leaf ⟨((765, 4488, 4716), (-6120,
    2115,
    -1020), (-2220, -4284, 4437)), 0, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0192 : BasePool := (.node gPool5p33_pool33Part0190
    gPool5p33_pool33Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0193 : BasePool := (.leaf ⟨((3555, -2220, -5040), (-2700,
    -5931, 708), (-4800, 1692, -4131)), 0, 6, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0194 : BasePool := (.leaf ⟨((-2205, -1680, 5940), (2880,
    -5859, -588), (5460, 2412, 2709)), 0, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0195 : BasePool := (.node gPool5p33_pool33Part0193
    gPool5p33_pool33Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0196 : BasePool := (.node gPool5p33_pool33Part0192
    gPool5p33_pool33Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0197 : BasePool := (.leaf ⟨((-2695, -550, 5950), (-2450,
    6055, -550), (-5450, -2450, -2695)), 2, 0,
    3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0198 : BasePool := (.leaf ⟨((1465, -3670, 5230), (-5570,
    1895, 2890), (-3130, -5090, -2695)), 3, 0, 14,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0199 : BasePool := (.node gPool5p33_pool33Part0197
    gPool5p33_pool33Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0200 : BasePool := (.leaf ⟨((-189, -60, 6552), (-3780,
    5355,
    -60), (-5352, -3780, -189)), 0, 3, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0201 : BasePool := (.leaf ⟨((1923, -3240, -5364), (-6264,
    -1155, -1548), (-180, 5580, -3435)), 0, 3, 13,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0202 : BasePool := (.node gPool5p33_pool33Part0200
    gPool5p33_pool33Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0203 : BasePool := (.node gPool5p33_pool33Part0199
    gPool5p33_pool33Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0204 : BasePool := (.node gPool5p33_pool33Part0196
    gPool5p33_pool33Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0205 : BasePool := (.leaf ⟨((1923, -180, -6264), (-5364,
    -3435, -1548), (-3240,
    5580, -1155)), 0, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0206 : BasePool := (.leaf ⟨((-765, -5448, -3564), (-1080,
    3645, -5340), (6420, -36,
    -1323)), 0, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0207 : BasePool := (.node gPool5p33_pool33Part0205
    gPool5p33_pool33Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0208 : BasePool := (.leaf ⟨((-3113, 3250, -4766), (-5230,
    695, 3890), (2434, 5650,
    2263)), 1, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0209 : BasePool := (.leaf ⟨((5047, 1030, 4054), (490,
    -6455,
    1030), (4154, -490, -5047)),
    1, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0210 : BasePool := (.node gPool5p33_pool33Part0208
    gPool5p33_pool33Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0211 : BasePool := (.node gPool5p33_pool33Part0207
    gPool5p33_pool33Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0212 : BasePool := (.leaf ⟨((-4615, 2330, -4030), (1514,
    -4615, -4402), (-4402,
    -4030, 2711)), 1, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0213 : BasePool := (.leaf ⟨((-1735, 1070, 6230), (-6146,
    1225, -1922), (-1478,
    -6350, 679)), 1, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0214 : BasePool := (.node gPool5p33_pool33Part0212
    gPool5p33_pool33Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0215 : BasePool := (.leaf ⟨((-4361, -4550, -1802), (-902,
    -1625, 6286),
    (-4810, 4430, 455)), 1, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0216 : BasePool := (.leaf ⟨((5401, 490, 3682), (-182,
    -6455,
    1126), (3710,
    -1030, -5305)), 1, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0217 : BasePool := (.node gPool5p33_pool33Part0215
    gPool5p33_pool33Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0218 : BasePool := (.node gPool5p33_pool33Part0214
    gPool5p33_pool33Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0219 : BasePool := (.node gPool5p33_pool33Part0211
    gPool5p33_pool33Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0220 : BasePool := (.node gPool5p33_pool33Part0204
    gPool5p33_pool33Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0221 : BasePool := (.leaf ⟨((3865, 4270, 3130),
    (-2786, -1655, 5698), (4502, -4690, 839)), 1, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0222 : BasePool := (.leaf ⟨((-4759, -790, -4438), (3962,
    2345, -4666), (2150, -6070, -1225)), 1, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0223 : BasePool := (.node gPool5p33_pool33Part0221
    gPool5p33_pool33Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0224 : BasePool := (.leaf ⟨((-1465, -3130, 5570),
    (-6074, 2455, -218), (-1982, -5210, -3449)), 1, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0225 : BasePool := (.leaf ⟨((1895, -4030, -4810),
    (5746, -905, 3022), (-2522, -5090, 3271)), 1, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0226 : BasePool := (.node gPool5p33_pool33Part0224
    gPool5p33_pool33Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0227 : BasePool := (.node gPool5p33_pool33Part0223
    gPool5p33_pool33Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0228 : BasePool := (.leaf ⟨((6089,
    -1030, 2198), (-1498, -6265, 1214), (1910, -1630, -6055)), 1, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0229 : BasePool := (.leaf ⟨((-313,
    -1030, -6466), (-6490, 905, 170), (866, 6410, -1063)), 1, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0230 : BasePool := (.node gPool5p33_pool33Part0228
    gPool5p33_pool33Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0231 : BasePool := (.leaf ⟨((-377,
    3190, -5714), (1430, -5545, -3190), (-6386, -1430, -377)), 1, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0232 : BasePool := (.leaf ⟨((-4151,
    -4670, -1982), (3682, -4535, 2974), (-3490, 770, 5495)), 1, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0233 : BasePool := (.node gPool5p33_pool33Part0231
    gPool5p33_pool33Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0234 : BasePool := (.node gPool5p33_pool33Part0230
    gPool5p33_pool33Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0235 : BasePool := (.node gPool5p33_pool33Part0227
    gPool5p33_pool33Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0236 : BasePool := (.leaf ⟨((-3143, 2710, 5074), (-3850,
    3305, -4150), (-4274, -4970, 7)), 1, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0237 : BasePool := (.leaf ⟨((1511, -2170, -5998), (-602,
    -6185, 2086), (-6350, 70, -1625)), 1, 3, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0238 : BasePool := (.node gPool5p33_pool33Part0236
    gPool5p33_pool33Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0239 : BasePool := (.leaf ⟨((-2345, 3370, 5110), (-5606,
    1015, -3242), (-2458, -5530, 2519)), 1, 3, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0240 : BasePool := (.leaf ⟨((-5465, 2770, -2330), (2158,
    5881, 1930), (2906, 842, -5815)), 1, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0241 : BasePool := (.node gPool5p33_pool33Part0239
    gPool5p33_pool33Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0242 : BasePool := (.node gPool5p33_pool33Part0238
    gPool5p33_pool33Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0243 : BasePool := (.leaf ⟨((-3065, -530, 5770), (-1678,
    6329, -310), (-5546, -1622, -3095)), 1, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0244 : BasePool := (.leaf ⟨((-6263, -566, -1850), (1766,
    887, -6250), (790, -6470, -695)), 1, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0245 : BasePool := (.node gPool5p33_pool33Part0243
    gPool5p33_pool33Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0246 : BasePool := (.leaf ⟨((-2393, 3274, -5150), (-6074,
    -743, 2350), (590, 5630, 3305)), 1, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0247 : BasePool := (.leaf ⟨((-167, -194, 6550), (3106,
    5767,
    250), (-5770, 3110, -55)), 1, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0248 : BasePool := (.node gPool5p33_pool33Part0246
    gPool5p33_pool33Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0249 : BasePool := (.node gPool5p33_pool33Part0245
    gPool5p33_pool33Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0250 : BasePool := (.node gPool5p33_pool33Part0242
    gPool5p33_pool33Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0251 : BasePool := (.node gPool5p33_pool33Part0235
    gPool5p33_pool33Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0252 : BasePool := (.node gPool5p33_pool33Part0220
    gPool5p33_pool33Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0253 : BasePool := (.node gPool5p33_pool33Part0189
    gPool5p33_pool33Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0254 : BasePool := (.node gPool5p33_pool33Part0126
    gPool5p33_pool33Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0255 : BasePool := (.leaf ⟨((4153, -3254, -3890), (-3754,
    -5353, 470),
    (-3410, 1930, -5255)), 1, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0256 : BasePool := (.leaf ⟨((697, -4046, 5110), (-6146,
    1303, 1870), (-2170,
    -4990, -3655)), 1, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0257 : BasePool := (.node gPool5p33_pool33Part0255
    gPool5p33_pool33Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0258 : BasePool := (.leaf ⟨((1031, -1258, 6350), (-5210,
    3655, 1570),
    (-3842, -5294, -425)), 1, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0259 : BasePool := (.leaf ⟨((2039, -1402, -6070), (3110,
    -5305, 2270),
    (-5398, -3586, -985)), 1, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0260 : BasePool := (.node gPool5p33_pool33Part0258
    gPool5p33_pool33Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0261 : BasePool := (.node gPool5p33_pool33Part0257
    gPool5p33_pool33Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0262 : BasePool := (.leaf ⟨((-7, -2374, 6110), (1274,
    5993,
    2330), (-6430, 1190, 455)), 1, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0263 : BasePool := (.leaf ⟨((-1609, -238, 6350), (-3410,
    -5495,
    -1070), (5362, -3566, 1225)), 1, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0264 : BasePool := (.node gPool5p33_pool33Part0262
    gPool5p33_pool33Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0265 : BasePool := (.leaf ⟨((-6151, -2182, -610), (1030,
    -4265, 4870), (-2018, 4474, 4345)), 1, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0266 : BasePool := (.leaf ⟨((-4409, -4838, -350), (4250,
    -3625, -3430), (2338, -2534, 5575)), 1, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0267 : BasePool := (.node gPool5p33_pool33Part0265
    gPool5p33_pool33Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0268 : BasePool := (.node gPool5p33_pool33Part0264
    gPool5p33_pool33Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0269 : BasePool := (.node gPool5p33_pool33Part0261
    gPool5p33_pool33Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0270 : BasePool := (.leaf ⟨((-2345,
    790, 6070), (-3370, -5593, -574), (5110, -3326, 2407)), 1, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0271 : BasePool := (.leaf ⟨((-2105, 3814,
    -4898), (-470, -5255, -3890), (-6190, -898, 1961)), 1, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0272 : BasePool := (.node gPool5p33_pool33Part0270
    gPool5p33_pool33Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0273 : BasePool := (.leaf ⟨((2695,
    -4010, -4430), (-5450, 343, -3626), (2450, 5174, -3193)), 1, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0274 : BasePool := (.leaf ⟨((1895, -1870,
    5990), (5570, 3383, -706), (-2890, 5294, 2567)), 1, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0275 : BasePool := (.node gPool5p33_pool33Part0273
    gPool5p33_pool33Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0276 : BasePool := (.node gPool5p33_pool33Part0272
    gPool5p33_pool33Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0277 : BasePool := (.leaf ⟨((2455,
    5914, 1402), (-1030, 1895, -6190), (-5990, 2098, 1639)), 1, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0278 : BasePool := (.leaf ⟨((4535, -2974,
    -3682), (770, 5495, -3490), (4670, 1982, 4151)), 1, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0279 : BasePool := (.node gPool5p33_pool33Part0277
    gPool5p33_pool33Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0280 : BasePool := (.leaf ⟨((-5705, 610,
    -3170), (2030, -4327, -4486), (-2510, -4886, 3577)), 1, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0281 : BasePool := (.leaf ⟨((3095, 434, 5762),
    (4430, -4375, -2050), (3710, 4862, -2359)), 1, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0282 : BasePool := (.node gPool5p33_pool33Part0280
    gPool5p33_pool33Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0283 : BasePool := (.node gPool5p33_pool33Part0279
    gPool5p33_pool33Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0284 : BasePool := (.node gPool5p33_pool33Part0276
    gPool5p33_pool33Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0285 : BasePool := (.node gPool5p33_pool33Part0269
    gPool5p33_pool33Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0286 : BasePool := (.leaf ⟨((985, -3494, 5458), (-6470,
    -215, 1030), (-370, -5542, -3481)), 1, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0287 : BasePool := (.leaf ⟨((2455, -218, -6074), (-5210,
    -3449, -1982), (-3130, 5570, -1465)), 1, 5, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0288 : BasePool := (.node gPool5p33_pool33Part0286
    gPool5p33_pool33Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0289 : BasePool := (.leaf ⟨((455, 6110, 2330), (-6430,
    -7,
    1274), (1190, -2374, 5993)), 1, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0290 : BasePool := (.leaf ⟨((1735, -6146, -1478), (1070,
    -1225, 6350), (-6230, -1922, 679)), 1, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0291 : BasePool := (.node gPool5p33_pool33Part0289
    gPool5p33_pool33Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0292 : BasePool := (.node gPool5p33_pool33Part0288
    gPool5p33_pool33Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0293 : BasePool := (.leaf ⟨((-295, -490, 6530), (-4570,
    4697, 146), (-4690, -4546, -553)), 1, 5, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0294 : BasePool := (.leaf ⟨((2345, -2458, 5606), (5110,
    -2519, -3242), (3370, 5530, 1015)), 1, 5, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0295 : BasePool := (.node gPool5p33_pool33Part0293
    gPool5p33_pool33Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0296 : BasePool := (.leaf ⟨((4375, 4774, 1018), (-2570,
    3415, -4970), (-4150, 2918, 4151)), 1, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0297 : BasePool := (.leaf ⟨((-1465, -6334, -838), (-5230,
    695, 3890), (-3670, 1538, -5209)), 1, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0298 : BasePool := (.node gPool5p33_pool33Part0296
    gPool5p33_pool33Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0299 : BasePool := (.node gPool5p33_pool33Part0295
    gPool5p33_pool33Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0300 : BasePool := (.node gPool5p33_pool33Part0292
    gPool5p33_pool33Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0301 : BasePool := (.leaf ⟨((3655, 1258, -5294), (-5210,
    -1031, -3842), (-1570, 6350, 425)),
    1, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0302 : BasePool := (.leaf ⟨((-1945, -4030, 4790), (-3250,
    4937, 2834), (-5350, -1534, -3463)), 1, 6,
    10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0303 : BasePool := (.node gPool5p33_pool33Part0301
    gPool5p33_pool33Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0304 : BasePool := (.leaf ⟨((2935, -4682, 3526), (5770,
    3001, -818), (-1030, 3470, 5465)), 1, 6,
    12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0305 : BasePool := (.leaf ⟨((-1015, 5606, 3242), (-3370,
    2345, -5110), (-5530, -2458, 2519)), 1, 6, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0306 : BasePool := (.node gPool5p33_pool33Part0304
    gPool5p33_pool33Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0307 : BasePool := (.node gPool5p33_pool33Part0303
    gPool5p33_pool33Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0308 : BasePool := (.leaf ⟨((-1945, 350, -6250), (-5810,
    -2537, 1666), (-2330, 6034, 1063)),
    1, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0309 : BasePool := (.leaf ⟨((-1625, 982, 6274), (3050,
    5801,
    -118), (-5570, 2890, -1895)), 1, 6,
    16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0310 : BasePool := (.node gPool5p33_pool33Part0308
    gPool5p33_pool33Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0311 : BasePool := (.leaf ⟨((2345, -5110, -3370), (6070,
    2407, 574), (790, -3326, 5593)), 1, 6,
    16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0312 : BasePool := (.leaf ⟨((-1655, 4270, 4690), (4690,
    4087, -2066), (-4270, 2834, -4087)), 1, 6, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0313 : BasePool := (.node gPool5p33_pool33Part0311
    gPool5p33_pool33Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0314 : BasePool := (.node gPool5p33_pool33Part0310
    gPool5p33_pool33Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0315 : BasePool := (.node gPool5p33_pool33Part0307
    gPool5p33_pool33Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0316 : BasePool := (.node gPool5p33_pool33Part0300
    gPool5p33_pool33Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0317 : BasePool := (.node gPool5p33_pool33Part0285
    gPool5p33_pool33Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0318 : BasePool := (.leaf ⟨((-3865, -58, 5294), (-1930,
    6119,
    -1342), (-4930, -2350, -3625)), 1, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0319 : BasePool := (.leaf ⟨((3095, -3214, 4802), (-2030,
    -5705,
    -2510), (5410, -302, -3689)), 1, 6, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0320 : BasePool := (.node gPool5p33_pool33Part0318
    gPool5p33_pool33Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0321 : BasePool := (.leaf ⟨((6295, -566, 1738), (-1370,
    2665, 5830), (-1210, -5962, 2441)), 1, 6, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0322 : BasePool := (.leaf ⟨((-5255, -3410, -1930), (-638,
    -2441, 6050), (-3866, 5038, 1625)), 2, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0323 : BasePool := (.node gPool5p33_pool33Part0321
    gPool5p33_pool33Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0324 : BasePool := (.node gPool5p33_pool33Part0320
    gPool5p33_pool33Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0325 : BasePool := (.leaf ⟨((3911, -4198,
    -3170), (-4730, -4535, 170), (-2302, 2186, -5735)), 2, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0326 : BasePool := (.leaf ⟨((5815, 2830, 1070),
    (3022, -5321, -2350), (-146, 2578, -6025)), 2, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0327 : BasePool := (.node gPool5p33_pool33Part0325
    gPool5p33_pool33Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0328 : BasePool := (.leaf ⟨((-3815, -4130,
    -3370), (-4222, 4871, -1190), (3254, 1478, -5495)), 2, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0329 : BasePool := (.leaf ⟨((649, -2582, 5990),
    (-250, -6025, -2570), (6518, 26, -695)), 2, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0330 : BasePool := (.node gPool5p33_pool33Part0328
    gPool5p33_pool33Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0331 : BasePool := (.node gPool5p33_pool33Part0327
    gPool5p33_pool33Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0332 : BasePool := (.node gPool5p33_pool33Part0324
    gPool5p33_pool33Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0333 : BasePool := (.leaf ⟨((6025, -2150, 1430), (-1238,
    -5591, -3190), (2266, 2662, -5545)), 2, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0334 : BasePool := (.leaf ⟨((-3577, 686, -5450), (-4514,
    -4073, 2450), (-3130, 5090, 2695)), 2, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0335 : BasePool := (.node gPool5p33_pool33Part0333
    gPool5p33_pool33Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0336 : BasePool := (.leaf ⟨((-887, 1966, -6190), (-4034,
    -5063, -1030), (-5090, 3670, 1895)), 2, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0337 : BasePool := (.leaf ⟨((6025, -26, 2582), (-2570,
    -695,
    5990), (250, -6518, -649)), 2, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0338 : BasePool := (.node gPool5p33_pool33Part0336
    gPool5p33_pool33Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0339 : BasePool := (.node gPool5p33_pool33Part0335
    gPool5p33_pool33Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0340 : BasePool := (.leaf ⟨((-5335, -2854, -2522), (3530,
    -5335, -1430), (-1430, -2522, 5879)), 2, 5, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0341 : BasePool := (.leaf ⟨((455, -4810, -4430), (-5530,
    2087, -2834), (3490, 3934, -3913)), 2, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0342 : BasePool := (.node gPool5p33_pool33Part0340
    gPool5p33_pool33Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0343 : BasePool := (.leaf ⟨((55, 5770, 3110), (-6550,
    167,
    -194), (-250, -3106, 5767)), 2, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0344 : BasePool := (.leaf ⟨((2665, 5962, 566), (-5830,
    2441,
    1738), (1370, -1210, 6295)), 2, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0345 : BasePool := (.node gPool5p33_pool33Part0343
    gPool5p33_pool33Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0346 : BasePool := (.node gPool5p33_pool33Part0342
    gPool5p33_pool33Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0347 : BasePool := (.node gPool5p33_pool33Part0339
    gPool5p33_pool33Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0348 : BasePool := (.node gPool5p33_pool33Part0332
    gPool5p33_pool33Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0349 : BasePool := (.leaf ⟨((6295, -590, 1730), (370,
    6487,
    866), (-1790, -734,
    6263)), 2, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0350 : BasePool := (.leaf ⟨((3095, -5410, -2030), (4430,
    743, 4774), (-3710, -3626,
    4007)), 2, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0351 : BasePool := (.node gPool5p33_pool33Part0349
    gPool5p33_pool33Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0352 : BasePool := (.leaf ⟨((6055, -770, 2390), (2050,
    -2087, -5866), (1450, 6166,
    -1687)), 2, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0353 : BasePool := (.leaf ⟨((2455, 310, -6070), (-1030,
    6473, -86), (5990, 986, 2473)),
    2, 5, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0354 : BasePool := (.node gPool5p33_pool33Part0352
    gPool5p33_pool33Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0355 : BasePool := (.node gPool5p33_pool33Part0351
    gPool5p33_pool33Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0356 : BasePool := (.leaf ⟨((4055, 1490, 4930), (50,
    6263,
    -1934), (-5150, 1234,
    3863)), 2, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0357 : BasePool := (.leaf ⟨((-2345, 4666, 3962), (-6070,
    -1225, -2150), (-790, -4438,
    4759)), 2, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0358 : BasePool := (.node gPool5p33_pool33Part0356
    gPool5p33_pool33Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0359 : BasePool := (.leaf ⟨((5095, -2030, 3590), (2290,
    -3353, -5146), (3430, 5254,
    -1897)), 2, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0360 : BasePool := (.leaf ⟨((1975, -3806, 4958), (-1570,
    -5335, -3470), (6050, -142,
    -2519)), 2, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0361 : BasePool := (.node gPool5p33_pool33Part0359
    gPool5p33_pool33Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0362 : BasePool := (.node gPool5p33_pool33Part0358
    gPool5p33_pool33Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0363 : BasePool := (.node gPool5p33_pool33Part0355
    gPool5p33_pool33Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0364 : BasePool := (.leaf ⟨((-505, -1078, -6446), (-6490,
    -679,
    622), (-770, 6430, -1015)), 2, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0365 : BasePool := (.leaf ⟨((1895, -118, 6274), (-2890,
    5801, 982),
    (-5570, -3050, 1625)), 2, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0366 : BasePool := (.node gPool5p33_pool33Part0364
    gPool5p33_pool33Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0367 : BasePool := (.leaf ⟨((-2585, 1546, 5822), (-5770,
    -2455,
    -1910), (1730, -5878, 2329)), 2, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0368 : BasePool := (.leaf ⟨((2455, -1910, -5770), (-3130,
    4937,
    -2966), (5210, 3866, 937)), 2, 6, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0369 : BasePool := (.node gPool5p33_pool33Part0367
    gPool5p33_pool33Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0370 : BasePool := (.node gPool5p33_pool33Part0366
    gPool5p33_pool33Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0371 : BasePool := (.leaf ⟨((-1735, -1070, 6230),
    (6146, 1225, 1922), (-1478, 6350, 679)), 3, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0372 : BasePool := (.leaf ⟨((1175, -5570, -3250), (-926,
    -3415, 5518), (-6382, -530, -1399)), 3, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0373 : BasePool := (.node gPool5p33_pool33Part0371
    gPool5p33_pool33Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0374 : BasePool := (.leaf ⟨((-3833, 350, -5306),
    (-4690, -3305, 3170), (-2506, 5650, 2183)), 3, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0375 : BasePool := (.leaf ⟨((-2105, 470, 6190), (-3814,
    -5255, -898), (4898, -3890, 1961)), 3, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0376 : BasePool := (.node gPool5p33_pool33Part0374
    gPool5p33_pool33Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0377 : BasePool := (.node gPool5p33_pool33Part0373
    gPool5p33_pool33Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0378 : BasePool := (.node gPool5p33_pool33Part0370
    gPool5p33_pool33Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0379 : BasePool := (.node gPool5p33_pool33Part0363
    gPool5p33_pool33Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0380 : BasePool := (.node gPool5p33_pool33Part0348
    gPool5p33_pool33Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0381 : BasePool := (.node gPool5p33_pool33Part0317
    gPool5p33_pool33Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0382 : BasePool := (.leaf ⟨((2569, -1030, -5942), (-3958,
    4585, -2506), (4550, 4570, 1175)), 3, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0383 : BasePool := (.leaf ⟨((-695, 2570, -5990), (-26,
    -6025, -2582), (-6518, -250, 649)), 3, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0384 : BasePool := (.node gPool5p33_pool33Part0382
    gPool5p33_pool33Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0385 : BasePool := (.leaf ⟨((3337, 5090, 2434), (4670,
    -905,
    -4510), (-3166, 4030, -4087)), 3, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0386 : BasePool := (.leaf ⟨((-743, -5410, -3626), (4430,
    -3095, 3710), (-4774, -2030, 4007)), 3, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0387 : BasePool := (.node gPool5p33_pool33Part0385
    gPool5p33_pool33Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0388 : BasePool := (.node gPool5p33_pool33Part0384
    gPool5p33_pool33Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0389 : BasePool := (.leaf ⟨((-1511, 5630, 2998), (-4702,
    -3065, 3386), (4310, -1370, 4745)), 3, 3, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0390 : BasePool := (.leaf ⟨((3415, 530, -5570), (-2434,
    -5735, -2038), (-5038, 3130, -2791)), 3, 3, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0391 : BasePool := (.node gPool5p33_pool33Part0389
    gPool5p33_pool33Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0392 : BasePool := (.leaf ⟨((4471, 2270, 4222), (-4178,
    -985, 4954), (2350, -6070, 775)), 3, 3, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0393 : BasePool := (.leaf ⟨((-1975, 1570, 6050), (-3694,
    4825, -2458), (-5042, -4150, -569)), 3, 3, 17,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0394 : BasePool := (.node gPool5p33_pool33Part0392
    gPool5p33_pool33Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0395 : BasePool := (.node gPool5p33_pool33Part0391
    gPool5p33_pool33Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0396 : BasePool := (.node gPool5p33_pool33Part0388
    gPool5p33_pool33Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0397 : BasePool := (.leaf ⟨((1129, 6410, 778), (-6278,
    905,
    1654), (1510, -1030,
    6295)), 3, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0398 : BasePool := (.leaf ⟨((-2681, -3142, -5090), (3370,
    3815, -4130), (4942, -4306, 55)),
    3, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0399 : BasePool := (.node gPool5p33_pool33Part0397
    gPool5p33_pool33Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0400 : BasePool := (.leaf ⟨((3943, -2974, -4310), (526,
    -5143, 4030), (-5210, -2770,
    -2855)), 3, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0401 : BasePool := (.leaf ⟨((5929, 2078, 1870), (-2030,
    6215, -470), (-1922, -154, 6265)),
    3, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0402 : BasePool := (.node gPool5p33_pool33Part0400
    gPool5p33_pool33Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0403 : BasePool := (.node gPool5p33_pool33Part0399
    gPool5p33_pool33Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0404 : BasePool := (.leaf ⟨((2519, -3242, -5110), (5530,
    -1015, 3370), (-2458,
    -5606, 2345)), 3, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0405 : BasePool := (.leaf ⟨((5815, 2330, 1930), (-1622,
    -1129, 6250), (2554, -6022,
    -425)), 3, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0406 : BasePool := (.node gPool5p33_pool33Part0404
    gPool5p33_pool33Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0407 : BasePool := (.leaf ⟨((3095, -3710, 4430), (-5762,
    -2359, 2050), (434,
    -4862, -4375)), 3, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0408 : BasePool := (.leaf ⟨((-1001, -3682, -5330),
    (-6350,
    1625, 70), (1282, 5174,
    -3815)), 3, 4, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0409 : BasePool := (.node gPool5p33_pool33Part0407
    gPool5p33_pool33Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0410 : BasePool := (.node gPool5p33_pool33Part0406
    gPool5p33_pool33Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0411 : BasePool := (.node gPool5p33_pool33Part0403
    gPool5p33_pool33Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0412 : BasePool := (.node gPool5p33_pool33Part0396
    gPool5p33_pool33Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0413 : BasePool := (.leaf ⟨((4937, -2966, -3130), (-3866,
    -937, -5210), (1910, 5770, -2455)), 3, 4, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0414 : BasePool := (.leaf ⟨((-985, 706, -6442), (-2830,
    5815,
    1070), (5830, 2942, -569)), 3, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0415 : BasePool := (.node gPool5p33_pool33Part0413
    gPool5p33_pool33Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0416 : BasePool := (.leaf ⟨((695, 3526, -5482), (6470,
    295,
    1010), (790, -5518, -3449)), 3, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0417 : BasePool := (.leaf ⟨((-4055, -4930, -1490),
    (-5150,
    3863,
    1234), (-50, 1934, -6263)), 3, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0418 : BasePool := (.node gPool5p33_pool33Part0416
    gPool5p33_pool33Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0419 : BasePool := (.node gPool5p33_pool33Part0415
    gPool5p33_pool33Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0420 : BasePool := (.leaf ⟨((-1625, -814, 6298), (5570,
    -3305, 1010), (3050, 5602, 1511)), 3, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0421 : BasePool := (.leaf ⟨((3815, -746, -5278), (1030,
    -6265,
    1630), (-5230, -1778, -3529)), 3, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0422 : BasePool := (.node gPool5p33_pool33Part0420
    gPool5p33_pool33Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0423 : BasePool := (.leaf ⟨((295, 1010, -6470), (4930,
    -4297,
    -446), (-4310, -4846, -953)), 3, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0424 : BasePool := (.leaf ⟨((695, -4514, -4702), (-2270,
    4265,
    -4430), (6110, 2098, -1111)), 3, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0425 : BasePool := (.node gPool5p33_pool33Part0423
    gPool5p33_pool33Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0426 : BasePool := (.node gPool5p33_pool33Part0422
    gPool5p33_pool33Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0427 : BasePool := (.node gPool5p33_pool33Part0419
    gPool5p33_pool33Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0428 : BasePool := (.leaf ⟨((3305, -4730,
    3110), (5350, 1433, -3506), (1850, 4306, 4583)), 3, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0429 : BasePool := (.leaf ⟨((-1945, -2330, 5810),
    (-6250, 1063, -1666), (-350, -6034, -2537)), 3, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0430 : BasePool := (.node gPool5p33_pool33Part0428
    gPool5p33_pool33Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0431 : BasePool := (.leaf ⟨((3655, 686, 5398),
    (-1870, 6265, 470), (-5110, -1802, 3689)), 3, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0432 : BasePool := (.leaf ⟨((775, 3446, -5522), (1430,
    5335, 3530), (6350, -1622, -121)), 3, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0433 : BasePool := (.node gPool5p33_pool33Part0431
    gPool5p33_pool33Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0434 : BasePool := (.node gPool5p33_pool33Part0430
    gPool5p33_pool33Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0435 : BasePool := (.leaf ⟨((-4345, -4010,
    -2830), (4570, -1927, -4286), (1790, -4814, 4073)), 3, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0436 : BasePool := (.leaf ⟨((3095, 5410,
    2030), (-4430, 743, 4774), (3710, -3626, 4007)), 3, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0437 : BasePool := (.node gPool5p33_pool33Part0435
    gPool5p33_pool33Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0438 : BasePool := (.leaf ⟨((-5305,
    -3050, -2350), (-3110, 5753, -446), (2270, 754, -6103)), 3, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0439 : BasePool := (.leaf ⟨((2455, -310,
    6070), (1030, 6473, -86), (-5990, 986, 2473)), 3, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0440 : BasePool := (.node gPool5p33_pool33Part0438
    gPool5p33_pool33Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0441 : BasePool := (.node gPool5p33_pool33Part0437
    gPool5p33_pool33Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0442 : BasePool := (.node gPool5p33_pool33Part0434
    gPool5p33_pool33Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0443 : BasePool := (.node gPool5p33_pool33Part0427
    gPool5p33_pool33Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0444 : BasePool := (.node gPool5p33_pool33Part0412
    gPool5p33_pool33Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0445 : BasePool := (.leaf ⟨((2345, -5606, -2458), (-3370,
    1015, -5530), (5110, 3242, -2519)), 3, 5, 20,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0446 : BasePool := (.leaf ⟨((6215, 154, 2078), (470,
    6265,
    -1870), (-2030, 1922, 5929)), 3, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0447 : BasePool := (.node gPool5p33_pool33Part0445
    gPool5p33_pool33Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0448 : BasePool := (.leaf ⟨((4375, -1018, 4774), (4150,
    4151, -2918), (-2570, 4970, 3415)), 3, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0449 : BasePool := (.leaf ⟨((5815, 146, 3022), (1070,
    6025,
    -2350), (-2830, 2578, 5321)), 3, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0450 : BasePool := (.node gPool5p33_pool33Part0448
    gPool5p33_pool33Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0451 : BasePool := (.node gPool5p33_pool33Part0447
    gPool5p33_pool33Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0452 : BasePool := (.leaf ⟨((-2665, -2402, 5486), (4030,
    -5161, -302), (4430, 3250, 3575)), 3, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0453 : BasePool := (.leaf ⟨((-1895, -5746, -2522), (4030,
    905, -5090), (4810, -3022, 3271)), 3, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0454 : BasePool := (.node gPool5p33_pool33Part0452
    gPool5p33_pool33Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0455 : BasePool := (.leaf ⟨((3305, 4858, 2906), (1210,
    2681,
    -5858), (-5530, 3490, 455)), 3, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0456 : BasePool := (.leaf ⟨((-2455, 3130, 5210), (1910,
    -4937, 3866), (5770, 2966, 937)), 3, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0457 : BasePool := (.node gPool5p33_pool33Part0455
    gPool5p33_pool33Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0458 : BasePool := (.node gPool5p33_pool33Part0454
    gPool5p33_pool33Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0459 : BasePool := (.node gPool5p33_pool33Part0451
    gPool5p33_pool33Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0460 : BasePool := (.leaf ⟨((2665, -1126, -5882), (5830,
    -985, 2830), (-1370, -6382, 601)), 3, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0461 : BasePool := (.leaf ⟨((5305, 50, 3850), (-50,
    -6553,
    154), (3850, -154, -5303)), 3, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0462 : BasePool := (.node gPool5p33_pool33Part0460
    gPool5p33_pool33Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0463 : BasePool := (.leaf ⟨((4135, -2662, -4334), (4730,
    -41, 4538), (-1870, -5990, 1895)), 3, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0464 : BasePool := (.leaf ⟨((-1945, -6230, -610), (-6250,
    1897, 554), (-350, 746, -6503)), 3, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0465 : BasePool := (.node gPool5p33_pool33Part0463
    gPool5p33_pool33Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0466 : BasePool := (.node gPool5p33_pool33Part0462
    gPool5p33_pool33Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0467 : BasePool := (.leaf ⟨((-5815, -1622, -2554), (2330,
    1129, -6022), (1930, -6250, -425)), 3, 6, 13,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0468 : BasePool := (.leaf ⟨((-1895, 5570, 2890), (-1870,
    -3383, 5294), (5990, 706, 2567)), 3, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0469 : BasePool := (.node gPool5p33_pool33Part0467
    gPool5p33_pool33Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0470 : BasePool := (.leaf ⟨((-3305, -1246, -5522),
    (-3170,
    5705, 610), (4690, 2978, -3479)), 3, 6, 18,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0471 : BasePool := (.leaf ⟨((55, -2074, -6218), (-5770,
    2935, -1030), (3110, 5482, -1801)), 3, 6, 19,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0472 : BasePool := (.node gPool5p33_pool33Part0470
    gPool5p33_pool33Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0473 : BasePool := (.node gPool5p33_pool33Part0469
    gPool5p33_pool33Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0474 : BasePool := (.node gPool5p33_pool33Part0466
    gPool5p33_pool33Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0475 : BasePool := (.node gPool5p33_pool33Part0459
    gPool5p33_pool33Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0476 : BasePool := (.leaf ⟨((-455, -658, -6506), (-6110,
    -2281, 658), (-2330,
    6110, -455)), 3, 6, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0477 : BasePool := (.leaf ⟨((-3815, 218, 5326), (70,
    6551,
    -218), (-5330, -70,
    -3815)), 3, 6, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0478 : BasePool := (.node gPool5p33_pool33Part0476
    gPool5p33_pool33Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0479 : BasePool := (.leaf ⟨((-3305, 1730, 5390), (-5326,
    -3065, -2282), (1918,
    -5530, 2951)), 4, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0480 : BasePool := (.leaf ⟨((-4793, 2750, -3526), (-2050,
    -5945, -1850), (-3974,
    -250, 5207)), 4, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0481 : BasePool := (.node gPool5p33_pool33Part0479
    gPool5p33_pool33Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0482 : BasePool := (.node gPool5p33_pool33Part0478
    gPool5p33_pool33Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0483 : BasePool := (.leaf ⟨((1625, -5570, -3050), (-814,
    -3305,
    5602), (-6298, -1010, -1511)), 4, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0484 : BasePool := (.leaf ⟨((775, 1430, 6350), (-6266,
    1895,
    338),
    (-1762, -6110, 1591)), 4, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0485 : BasePool := (.node gPool5p33_pool33Part0483
    gPool5p33_pool33Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0486 : BasePool := (.leaf ⟨((-1097, -4150, -4954), (3130,
    4055,
    -4090), (5654, -3050, 1303)), 4, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0487 : BasePool := (.leaf ⟨((71, 4090, 5122), (-2522,
    4745,
    -3754),
    (-6050, -1930, 1625)), 4, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0488 : BasePool := (.node gPool5p33_pool33Part0486
    gPool5p33_pool33Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0489 : BasePool := (.node gPool5p33_pool33Part0485
    gPool5p33_pool33Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0490 : BasePool := (.node gPool5p33_pool33Part0482
    gPool5p33_pool33Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0491 : BasePool := (.leaf ⟨((-1511, 4970, 3998),
    (-6202, -185, -2114), (-1490, -4270, 4745)), 4, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0492 : BasePool := (.leaf ⟨((-697, -5810, -2954),
    (910, 2855, -5830), (6454, -1030, 503)), 4, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0493 : BasePool := (.node gPool5p33_pool33Part0491
    gPool5p33_pool33Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0494 : BasePool := (.leaf ⟨((4039, 4130, 3098),
    (-2402, 4985, -3514), (-4570, 1030, 4585)), 4, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0495 : BasePool := (.leaf ⟨((-5801, -2770, -1282),
    (2018, -1415, -6074), (2290, -5770, 2105)), 4, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0496 : BasePool := (.node gPool5p33_pool33Part0494
    gPool5p33_pool33Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0497 : BasePool := (.node gPool5p33_pool33Part0493
    gPool5p33_pool33Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0498 : BasePool := (.leaf ⟨((-5447,
    2270, -2854), (-3250, -695, 5650), (1654, 6110, 1703)), 4, 3, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0499 : BasePool := (.leaf ⟨((3065, 1678,
    -5546), (530, -6329, -1622), (-5770, 310, -3095)), 4, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0500 : BasePool := (.node gPool5p33_pool33Part0498
    gPool5p33_pool33Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0501 : BasePool := (.leaf ⟨((-2455,
    2770, 5410), (-3890, 3767, -3694), (-4670, -4594, 233)), 4, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0502 : BasePool := (.leaf ⟨((-505, -3278,
    -5654), (4510, -4279, 2078), (-4730, -3730, 2585)), 4, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0503 : BasePool := (.node gPool5p33_pool33Part0501
    gPool5p33_pool33Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0504 : BasePool := (.node gPool5p33_pool33Part0500
    gPool5p33_pool33Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0505 : BasePool := (.node gPool5p33_pool33Part0497
    gPool5p33_pool33Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0506 : BasePool := (.node gPool5p33_pool33Part0490
    gPool5p33_pool33Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0507 : BasePool := (.node gPool5p33_pool33Part0475
    gPool5p33_pool33Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0508 : BasePool := (.node gPool5p33_pool33Part0444
    gPool5p33_pool33Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0509 : BasePool := (.node gPool5p33_pool33Part0381
    gPool5p33_pool33Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p33_pool33Part0510 : BasePool := (.node gPool5p33_pool33Part0254
    gPool5p33_pool33Part0509)

/-- Generated certificate root. -/
noncomputable def pool33 : BasePool := gPool5p33_pool33Part0510

theorem pool33_ok : poolValid 19 23 dirs19 dirs23 pool33 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
