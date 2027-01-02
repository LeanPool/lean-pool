/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p9 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool9` for the quad geo pool5p9 case. -/
noncomputable abbrev gPool5p9_pool9Part0000 : BasePool := (.leaf ⟨((-1975, -1570, 6050), (6250,
    -425, 1930), (-70, 6350, 1625)), 1, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0001 : BasePool := (.leaf ⟨((-1655, -1190, 6230), (4690,
    4105,
    2030), (-4270, 4970, -185)), 2, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0002 : BasePool := (.node gPool5p9_pool9Part0000
    gPool5p9_pool9Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0003 : BasePool := (.leaf ⟨((185, 6230, -2030), (4270,
    -1655,
    -4690), (-4970, -1190, -4105)), 2, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0004 : BasePool := (.leaf ⟨((-1735, -1070, 6230), (-4870,
    4345,
    -610), (-4030, -4790, -1945)), 3, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0005 : BasePool := (.node gPool5p9_pool9Part0003
    gPool5p9_pool9Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0006 : BasePool := (.node gPool5p9_pool9Part0002
    gPool5p9_pool9Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0007 : BasePool := (.leaf ⟨((4345, 3410, -3530),
    (-3190, 5545, 1430), (3730, 770, 5335)), 3, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0008 : BasePool := (.leaf ⟨((295, -490, -6530), (1010,
    -6455, 530), (-6470, -1030, -215)), 3, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0009 : BasePool := (.node gPool5p9_pool9Part0007
    gPool5p9_pool9Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0010 : BasePool := (.leaf ⟨((-1415, -2770, 5770),
    (-6070, 2455, -310), (-2030, -5410, -3095)), 3, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0011 : BasePool := (.leaf ⟨((2105, 5770, -2290),
    (4670, -3065, -3430), (-4090, -530, -5095)), 3, 0, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0012 : BasePool := (.node gPool5p9_pool9Part0010
    gPool5p9_pool9Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0013 : BasePool := (.node gPool5p9_pool9Part0009
    gPool5p9_pool9Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0014 : BasePool := (.node gPool5p9_pool9Part0006
    gPool5p9_pool9Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0015 : BasePool := (.leaf ⟨((2695, 5450, 2450), (-5950,
    2695,
    550), (-550, -2450, 6055)), 4, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0016 : BasePool := (.leaf ⟨((-2345,
    -3010, 5330), (5110, -4105, -70), (3370, 4130, 3815)), 4, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0017 : BasePool := (.node gPool5p9_pool9Part0015
    gPool5p9_pool9Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0018 : BasePool := (.leaf ⟨((3065,
    5530, -1730), (5630, -3305, -590), (-1370, -1210, -6295)), 4, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0019 : BasePool := (.leaf ⟨((5545, 3410,
    770), (3190, -4345, -3730), (-1430, 3530, -5335)), 4, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0020 : BasePool := (.node gPool5p9_pool9Part0018
    gPool5p9_pool9Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0021 : BasePool := (.node gPool5p9_pool9Part0017
    gPool5p9_pool9Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0022 : BasePool := (.leaf ⟨((775, 4250, -4930), (-4930,
    3625,
    2350), (4250, 3430, 3625)), 4, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0023 : BasePool := (.leaf ⟨((-5705, 3170, -610), (3130,
    5735,
    530), (790, 170, -6505)), 4, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0024 : BasePool := (.node gPool5p9_pool9Part0022
    gPool5p9_pool9Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0025 : BasePool := (.leaf ⟨((5095, 1370, 3890), (2030,
    -6215,
    -470), (3590, 1570, -5255)), 4, 0, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0026 : BasePool := (.leaf ⟨((-2695, -5090, 3130), (2890,
    1895,
    5570), (-5230, 3670, 1465)), 4, 0, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0027 : BasePool := (.node gPool5p9_pool9Part0025
    gPool5p9_pool9Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0028 : BasePool := (.node gPool5p9_pool9Part0024
    gPool5p9_pool9Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0029 : BasePool := (.node gPool5p9_pool9Part0021
    gPool5p9_pool9Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0030 : BasePool := (.node gPool5p9_pool9Part0014
    gPool5p9_pool9Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0031 : BasePool := (.leaf ⟨((1557, 3780, -5124), (924,
    5085,
    4032), (6300, -1680, 675)), 0,
    2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0032 : BasePool := (.leaf ⟨((4677, -1080, -4464), (-4536,
    -2085, -4248), (-720, 6120, -2235)), 0, 2,
    1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0033 : BasePool := (.node gPool5p9_pool9Part0031
    gPool5p9_pool9Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0034 : BasePool := (.leaf ⟨((3435, 5220, 1980), (3492,
    -195,
    -5544), (-4356, 3960, -2883)), 0, 2,
    6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0035 : BasePool := (.leaf ⟨((1917, 6120, 1356), (-2856,
    2115,
    -5508), (-5580, 1020, 3285)), 0, 2, 8,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0036 : BasePool := (.node gPool5p9_pool9Part0034
    gPool5p9_pool9Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0037 : BasePool := (.node gPool5p9_pool9Part0033
    gPool5p9_pool9Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0038 : BasePool := (.leaf ⟨((189, -3780, 5352), (60, 5355,
    3780), (-6552, -60, 189)), 0, 2,
    8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0039 : BasePool := (.leaf ⟨((-2085, 1080, 6120), (2808,
    -5595,
    1944), (5544, 3240, 1317)), 0, 2, 13,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0040 : BasePool := (.node gPool5p9_pool9Part0038
    gPool5p9_pool9Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0041 : BasePool := (.leaf ⟨((4779, 4380, -972), (2340,
    -3645,
    -4920), (-3828, 3240, -4221)), 0, 3,
    1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0042 : BasePool := (.leaf ⟨((-5445, 1680, -3240), (432,
    6075,
    2424), (3624, 1800, -5157)), 0, 3, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0043 : BasePool := (.node gPool5p9_pool9Part0041
    gPool5p9_pool9Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0044 : BasePool := (.node gPool5p9_pool9Part0040
    gPool5p9_pool9Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0045 : BasePool := (.node gPool5p9_pool9Part0037
    gPool5p9_pool9Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0046 : BasePool := (.leaf ⟨((-1989, -6120, -1248), (1560,
    -1755, 6120), (-6048,
    1560, 1989)), 0, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0047 : BasePool := (.leaf ⟨((6459, 1080, 288), (1080,
    -5595,
    -3240), (-288, 3240,
    -5691)), 0, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0048 : BasePool := (.node gPool5p9_pool9Part0046
    gPool5p9_pool9Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0049 : BasePool := (.leaf ⟨((-453, -6120, 2304), (3096,
    -2235,
    -5328), (5760, 720,
    3045)), 0, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0050 : BasePool := (.leaf ⟨((-6435, -1020, 720), (36, 3627,
    5460), (-1248, 5364, -3555)),
    0, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0051 : BasePool := (.node gPool5p9_pool9Part0049
    gPool5p9_pool9Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0052 : BasePool := (.node gPool5p9_pool9Part0048
    gPool5p9_pool9Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0053 : BasePool := (.leaf ⟨((-3771, -4272, 3240), (5328,
    -3429, 1680), (600, 3600,
    5445)), 0, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0054 : BasePool := (.leaf ⟨((-4989, -1548, -3960), (-3852,
    -939, 5220), (-1800, 6300,
    -195)), 0, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0055 : BasePool := (.node gPool5p9_pool9Part0053
    gPool5p9_pool9Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0056 : BasePool := (.leaf ⟨((-3645, -3240, 4380), (-3624,
    -2493, -4860), (4068,
    -5124, -405)), 0, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0057 : BasePool := (.leaf ⟨((981, 5892, -2700), (-3492,
    2781,
    4800), (5460, 720,
    3555)), 0, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0058 : BasePool := (.node gPool5p9_pool9Part0056
    gPool5p9_pool9Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0059 : BasePool := (.node gPool5p9_pool9Part0055
    gPool5p9_pool9Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0060 : BasePool := (.node gPool5p9_pool9Part0052
    gPool5p9_pool9Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0061 : BasePool := (.node gPool5p9_pool9Part0045
    gPool5p9_pool9Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0062 : BasePool := (.node gPool5p9_pool9Part0030
    gPool5p9_pool9Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0063 : BasePool := (.leaf ⟨((-5973, -36, -2700),
    (1980, -4515, -4320), (-1836, -4752, 4125)), 0, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0064 : BasePool := (.leaf ⟨((-3051, -2532, 5220),
    (-2268, 5949, 1560), (-5340, -1080, -3645)), 0, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0065 : BasePool := (.node gPool5p9_pool9Part0063
    gPool5p9_pool9Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0066 : BasePool := (.leaf ⟨((-4059, -3288,
    3960), (-1512, -4059, -4920), (4920, -3960, 1755)), 0, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0067 : BasePool := (.leaf ⟨((6123, 36, -2340),
    (2340, -195, 6120), (-36, -6552, -195)), 0, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0068 : BasePool := (.node gPool5p9_pool9Part0066
    gPool5p9_pool9Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0069 : BasePool := (.node gPool5p9_pool9Part0065
    gPool5p9_pool9Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0070 : BasePool := (.leaf ⟨((5787, 1584,
    2640), (2640, -5445, -2520), (1584, 3288, -5445)), 0, 4, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0071 : BasePool := (.leaf ⟨((6123, 36, 2340),
    (2340, -195, -6120), (36, 6552, -195)), 0, 4, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0072 : BasePool := (.node gPool5p9_pool9Part0070
    gPool5p9_pool9Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0073 : BasePool := (.leaf ⟨((-4515, -4572, -1296),
    (1980, -3435, 5220), (-4320, 3204, 3747)), 0, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0074 : BasePool := (.leaf ⟨((765, -5784, 2988), (-6120,
    387, 2316), (-2220, -3060, -5355)), 0, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0075 : BasePool := (.node gPool5p9_pool9Part0073
    gPool5p9_pool9Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0076 : BasePool := (.node gPool5p9_pool9Part0072
    gPool5p9_pool9Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0077 : BasePool := (.node gPool5p9_pool9Part0069
    gPool5p9_pool9Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0078 : BasePool := (.leaf ⟨((-3645,
    -1560, 5220), (1080, 5949, 2532), (-5340, 2268, -3051)), 0, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0079 : BasePool := (.leaf ⟨((6075, -2424,
    432), (1800, 5157, 3624), (-1680, -3240, 5445)), 0, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0080 : BasePool := (.node gPool5p9_pool9Part0078
    gPool5p9_pool9Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0081 : BasePool := (.leaf ⟨((-3555, 5364,
    1248), (5460, 3627, -36), (-720, 1020, -6435)), 0, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0082 : BasePool := (.leaf ⟨((3165, -432, -5724),
    (-4320, 4125, -2700), (3780, 5076, 1707)), 0, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0083 : BasePool := (.node gPool5p9_pool9Part0081
    gPool5p9_pool9Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0084 : BasePool := (.node gPool5p9_pool9Part0080
    gPool5p9_pool9Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0085 : BasePool := (.leaf ⟨((-3645,
    -3624, -4068), (3240, 2493, -5124), (4380, -4860, 405)), 0, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0086 : BasePool := (.leaf ⟨((6435, 384,
    1188), (-720, 6237, 1884), (-1020, -1980, 6165)), 0, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0087 : BasePool := (.node gPool5p9_pool9Part0085
    gPool5p9_pool9Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0088 : BasePool := (.leaf ⟨((-4825,
    -4150, -1570), (-4430, 4375, 2050), (-250, 2570, -6025)), 1, 0, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0089 : BasePool := (.leaf ⟨((6295, 1030,
    1510), (370, 4585, -4670), (-1790, 4570, 4345)), 1, 0, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0090 : BasePool := (.node gPool5p9_pool9Part0088
    gPool5p9_pool9Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0091 : BasePool := (.node gPool5p9_pool9Part0087
    gPool5p9_pool9Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0092 : BasePool := (.node gPool5p9_pool9Part0084
    gPool5p9_pool9Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0093 : BasePool := (.node gPool5p9_pool9Part0077
    gPool5p9_pool9Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0094 : BasePool := (.leaf ⟨((-1655, -4270, 4690), (-6230,
    185,
    -2030), (1190, -4970, -4105)), 3, 0, 20,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0095 : BasePool := (.leaf ⟨((-1415, -6070, 2030), (-2770,
    2455, 5410), (-5770, 310, -3095)), 4, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0096 : BasePool := (.node gPool5p9_pool9Part0094
    gPool5p9_pool9Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0097 : BasePool := (.leaf ⟨((-2855, -5830, -910), (4030,
    -2665, 4430), (-4310, 1370, 4745)), 4, 0, 20,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0098 : BasePool := (.leaf ⟨((2667, 5940, 756), (756, -1155,
    6408), (5940, -2520, -1155)), 0, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0099 : BasePool := (.node gPool5p9_pool9Part0097
    gPool5p9_pool9Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0100 : BasePool := (.node gPool5p9_pool9Part0096
    gPool5p9_pool9Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0101 : BasePool := (.leaf ⟨((-5283, -2640, -2844), (-3744,
    2205, 4908), (-1020, 5580, -3285)), 0,
    2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0102 : BasePool := (.leaf ⟨((-2493, -4860, -3624), (-5124,
    -405, 4068), (-3240, 4380, -3645)), 0, 2,
    7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0103 : BasePool := (.node gPool5p9_pool9Part0101
    gPool5p9_pool9Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0104 : BasePool := (.leaf ⟨((5949, 1080, 2532), (-1560,
    -3645,
    5220), (2268, -5340, -3051)), 0,
    2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0105 : BasePool := (.leaf ⟨((4635, 1680, -4320), (-2448,
    6075,
    -264), (3936, 1800, 4923)), 0, 2, 15,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0106 : BasePool := (.node gPool5p9_pool9Part0104
    gPool5p9_pool9Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0107 : BasePool := (.node gPool5p9_pool9Part0103
    gPool5p9_pool9Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0108 : BasePool := (.node gPool5p9_pool9Part0100
    gPool5p9_pool9Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0109 : BasePool := (.leaf ⟨((6165, 1980, 1020), (-1668,
    2115,
    5976), (1476, -5880,
    2493)), 0, 2, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0110 : BasePool := (.leaf ⟨((-6525, 180, 600), (-588, 405,
    -6516), (-216, -6540, -387)), 0,
    3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0111 : BasePool := (.node gPool5p9_pool9Part0109
    gPool5p9_pool9Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0112 : BasePool := (.leaf ⟨((-2115, -3780, 4920), (-5892,
    -405, -2844), (1944, -5340, -3267)),
    0, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0113 : BasePool := (.leaf ⟨((-3285, 1020, 5580), (5508,
    2115,
    2856), (-1356, 6120, -1917)), 0, 3,
    12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0114 : BasePool := (.node gPool5p9_pool9Part0112
    gPool5p9_pool9Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0115 : BasePool := (.node gPool5p9_pool9Part0111
    gPool5p9_pool9Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0116 : BasePool := (.leaf ⟨((3141, -3600, -4488), (-2640,
    -5445, 2520), (-5112, 600,
    -4059)), 0, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0117 : BasePool := (.leaf ⟨((2709, 5940, 588), (5460,
    -2205,
    -2880), (-2412, 1680,
    -5859)), 0, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0118 : BasePool := (.node gPool5p9_pool9Part0116
    gPool5p9_pool9Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0119 : BasePool := (.leaf ⟨((-3261, 3780, 4248), (-4860,
    -4395, 180), (2952,
    -3060, 4989)), 0, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0120 : BasePool := (.leaf ⟨((-1989, -6048, 1560), (1248,
    -1989, -6120), (6120,
    -1560, 1755)), 0, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0121 : BasePool := (.node gPool5p9_pool9Part0119
    gPool5p9_pool9Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0122 : BasePool := (.node gPool5p9_pool9Part0118
    gPool5p9_pool9Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0123 : BasePool := (.node gPool5p9_pool9Part0115
    gPool5p9_pool9Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0124 : BasePool := (.node gPool5p9_pool9Part0108
    gPool5p9_pool9Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0125 : BasePool := (.node gPool5p9_pool9Part0093
    gPool5p9_pool9Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0126 : BasePool := (.node gPool5p9_pool9Part0062
    gPool5p9_pool9Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0127 : BasePool := (.leaf ⟨((-5445,
    600, 3600), (2520, -4059, 4488), (2640, 5112, 3141)), 0, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0128 : BasePool := (.leaf ⟨((-6165, -1476,
    -1668), (-1020, -2493, 5976), (-1980, 5880, 2115)), 0, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0129 : BasePool := (.node gPool5p9_pool9Part0127
    gPool5p9_pool9Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0130 : BasePool := (.leaf ⟨((5355,
    -60, 3780), (3780, 189, -5352), (-60, 6552, 189)), 0, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0131 : BasePool := (.leaf ⟨((-2205, -1236,
    6048), (-5940, -1323, -2436), (1680, -6300, -675)), 0, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0132 : BasePool := (.node gPool5p9_pool9Part0130
    gPool5p9_pool9Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0133 : BasePool := (.node gPool5p9_pool9Part0129
    gPool5p9_pool9Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0134 : BasePool := (.leaf ⟨((-5445, 1584, 3288), (2640,
    5787,
    1584), (-2520, 2640, -5445)), 0, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0135 : BasePool := (.leaf ⟨((-4585, 4670, -370), (-4570,
    -4345, 1790), (1030, 1510, 6295)), 1, 0, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0136 : BasePool := (.node gPool5p9_pool9Part0134
    gPool5p9_pool9Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0137 : BasePool := (.leaf ⟨((4989, -3960, -1548), (-1800,
    195,
    -6300), (3852, 5220, -939)), 0, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0138 : BasePool := (.leaf ⟨((-2493, -5880, -1476), (-5976,
    2115, 1668), (-1020, 1980, -6165)), 0, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0139 : BasePool := (.node gPool5p9_pool9Part0137
    gPool5p9_pool9Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0140 : BasePool := (.node gPool5p9_pool9Part0136
    gPool5p9_pool9Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0141 : BasePool := (.node gPool5p9_pool9Part0133
    gPool5p9_pool9Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0142 : BasePool := (.leaf ⟨((5013, -1884, -3780), (2340,
    -3645, 4920), (-3516, -5112, -2115)), 0,
    4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0143 : BasePool := (.leaf ⟨((2115, 2856, -5508), (-6120,
    1917,
    -1356), (1020, 5580, 3285)), 0, 6, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0144 : BasePool := (.node gPool5p9_pool9Part0142
    gPool5p9_pool9Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0145 : BasePool := (.leaf ⟨((-3435, 2988, 4716), (-180,
    5475,
    -3600), (-5580, -2016, -2787)), 0, 6,
    5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0146 : BasePool := (.leaf ⟨((6165, -972, -2004), (2220,
    2205,
    5760), (-180, -6096, 2403)), 0, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0147 : BasePool := (.node gPool5p9_pool9Part0145
    gPool5p9_pool9Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0148 : BasePool := (.node gPool5p9_pool9Part0144
    gPool5p9_pool9Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0149 : BasePool := (.leaf ⟨((6281, -1870, -142), (1342,
    4135,
    4906), (-1310, -4730, 4345)), 1, 2,
    1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0150 : BasePool := (.leaf ⟨((6215, -1570, 1370), (-1906,
    -6025, 1742), (842, -2050, -6169)), 1, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0151 : BasePool := (.node gPool5p9_pool9Part0149
    gPool5p9_pool9Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0152 : BasePool := (.leaf ⟨((3481, 5410, 1258), (-5042,
    2455,
    3394), (2330, -2770, 5465)), 1, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0153 : BasePool := (.leaf ⟨((5801, -2890, -982), (-118,
    1895,
    -6274), (3050, 5570, 1625)), 1, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0154 : BasePool := (.node gPool5p9_pool9Part0152
    gPool5p9_pool9Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0155 : BasePool := (.node gPool5p9_pool9Part0151
    gPool5p9_pool9Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0156 : BasePool := (.node gPool5p9_pool9Part0148
    gPool5p9_pool9Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0157 : BasePool := (.node gPool5p9_pool9Part0141
    gPool5p9_pool9Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0158 : BasePool := (.leaf ⟨((-5321, 2350, 3022), (2578,
    6025,
    -146), (-2830, 1070,
    -5815)), 1, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0159 : BasePool := (.leaf ⟨((-4519, 4550, 1358), (742,
    -1175,
    6406), (4690, 4570, 295)), 1,
    2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0160 : BasePool := (.node gPool5p9_pool9Part0158
    gPool5p9_pool9Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0161 : BasePool := (.leaf ⟨((-2441, -6050, -638), (5038,
    -1625, -3866), (3410, -1930, 5255)),
    1, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0162 : BasePool := (.leaf ⟨((3865, 3130, 4270), (-1414,
    5705,
    -2902), (-5102, 790, 4039)), 1, 2,
    12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0163 : BasePool := (.node gPool5p9_pool9Part0161
    gPool5p9_pool9Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0164 : BasePool := (.node gPool5p9_pool9Part0160
    gPool5p9_pool9Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0165 : BasePool := (.leaf ⟨((5273, -1450, 3614), (-250,
    5945,
    2750), (-3886, -2350,
    4727)), 1, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0166 : BasePool := (.leaf ⟨((-5881, -2770, 842), (-2158,
    5465,
    2906), (-1930, 2330,
    -5815)), 1, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0167 : BasePool := (.node gPool5p9_pool9Part0165
    gPool5p9_pool9Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0168 : BasePool := (.leaf ⟨((3065, 4670, -3430), (-3886,
    4535,
    2702), (4298, 770,
    4889)), 1, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0169 : BasePool := (.leaf ⟨((-4121, -4310, 2722), (-278,
    -3305, -5654), (5090, -3670,
    1895)), 1, 2, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0170 : BasePool := (.node gPool5p9_pool9Part0168
    gPool5p9_pool9Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0171 : BasePool := (.node gPool5p9_pool9Part0167
    gPool5p9_pool9Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0172 : BasePool := (.node gPool5p9_pool9Part0164
    gPool5p9_pool9Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0173 : BasePool := (.leaf ⟨((-1001, -5330, 3682), (-1282,
    3815,
    5174), (-6350, 70, -1625)), 1, 2, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0174 : BasePool := (.leaf ⟨((2743, -2450, -5426), (1630,
    6055,
    -1910),
    (5726, -550, 3143)), 1, 2, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0175 : BasePool := (.node gPool5p9_pool9Part0173
    gPool5p9_pool9Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0176 : BasePool := (.leaf ⟨((-5735, -3170, -170), (1454,
    -2935,
    5678), (-2822, 4930, 3271)), 1, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0177 : BasePool := (.leaf ⟨((-2441, -3410, 5038), (-638,
    -5255,
    -3866), (6050, -1930, 1625)), 1, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0178 : BasePool := (.node gPool5p9_pool9Part0176
    gPool5p9_pool9Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0179 : BasePool := (.node gPool5p9_pool9Part0175
    gPool5p9_pool9Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0180 : BasePool := (.leaf ⟨((5575, 3430, -350),
    (-2534, 3625, -4838), (-2338, 4250, 4409)), 1, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0181 : BasePool := (.leaf ⟨((-2393, -5150, 3274), (590,
    3305, 5630), (-6074, 2350, -743)), 1, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0182 : BasePool := (.node gPool5p9_pool9Part0180
    gPool5p9_pool9Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0183 : BasePool := (.leaf ⟨((4297, 4930, -446), (1010,
    -295, 6470), (4846, -4310, -953)), 1, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0184 : BasePool := (.leaf ⟨((-1993, -1450, 6074), (-2710,
    5945,
    530), (-5626, -2350, -2407)), 1, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0185 : BasePool := (.node gPool5p9_pool9Part0183
    gPool5p9_pool9Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0186 : BasePool := (.node gPool5p9_pool9Part0182
    gPool5p9_pool9Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0187 : BasePool := (.node gPool5p9_pool9Part0179
    gPool5p9_pool9Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0188 : BasePool := (.node gPool5p9_pool9Part0172
    gPool5p9_pool9Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0189 : BasePool := (.node gPool5p9_pool9Part0157
    gPool5p9_pool9Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0190 : BasePool := (.leaf ⟨((-3625, -3430, 4250), (-5354,
    1225, -3578), (1078, -5450, -3479)), 1, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0191 : BasePool := (.leaf ⟨((-4585, -1030, -4570), (3514,
    -4985, -2402), (-3098, -4130, 4039)), 1, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0192 : BasePool := (.node gPool5p9_pool9Part0190
    gPool5p9_pool9Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0193 : BasePool := (.leaf ⟨((2455, 6070, 310), (2666, -775,
    -5938), (-5462, 2350, -2759)), 1, 3, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0194 : BasePool := (.leaf ⟨((-2567, -5294, 2890), (-706,
    3383,
    5570), (-5990, 1870, -1895)), 1, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0195 : BasePool := (.node gPool5p9_pool9Part0193
    gPool5p9_pool9Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0196 : BasePool := (.node gPool5p9_pool9Part0192
    gPool5p9_pool9Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0197 : BasePool := (.leaf ⟨((6505, 610, -530), (-338, 5959,
    2710), (734, -2662, 5945)), 1, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0198 : BasePool := (.leaf ⟨((6265, 1630, 1030), (1778,
    -3529,
    -5230), (-746, 5278, -3815)), 1, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0199 : BasePool := (.node gPool5p9_pool9Part0197
    gPool5p9_pool9Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0200 : BasePool := (.leaf ⟨((6151, -2018, 1030), (-610,
    -4345,
    -4870), (2182, 4474, -4265)), 1, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0201 : BasePool := (.leaf ⟨((-2665, -5830, 1370), (-5962,
    2441, -1210), (566, -1738, -6295)), 1, 4, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0202 : BasePool := (.node gPool5p9_pool9Part0200
    gPool5p9_pool9Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0203 : BasePool := (.node gPool5p9_pool9Part0199
    gPool5p9_pool9Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0204 : BasePool := (.node gPool5p9_pool9Part0196
    gPool5p9_pool9Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0205 : BasePool := (.leaf ⟨((3463, -2834, -4790), (1534,
    -4937, 4030), (-5350, -3250,
    -1945)), 1, 4, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0206 : BasePool := (.leaf ⟨((6055, -158, 2506), (-2290,
    -3031,
    5342), (1030, -5810,
    -2855)), 1, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0207 : BasePool := (.node gPool5p9_pool9Part0205
    gPool5p9_pool9Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0208 : BasePool := (.leaf ⟨((2855, 638, -5866), (910, 6391,
    1138), (5830, -1310,
    2695)), 1, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0209 : BasePool := (.leaf ⟨((-5305, -3850, 50), (1030,
    -1337,
    6334), (-3710, 5134, 1687)),
    1, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0210 : BasePool := (.node gPool5p9_pool9Part0208
    gPool5p9_pool9Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0211 : BasePool := (.node gPool5p9_pool9Part0207
    gPool5p9_pool9Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0212 : BasePool := (.leaf ⟨((3065, -58, -5794), (5770,
    -569,
    3058), (-530, -6530,
    -215)), 1, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0213 : BasePool := (.leaf ⟨((-455, -1190, 6430), (-2330,
    -5993, -1274), (6110, -2374,
    -7)), 1, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0214 : BasePool := (.node gPool5p9_pool9Part0212
    gPool5p9_pool9Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0215 : BasePool := (.leaf ⟨((-905, -170, 6490), (6410,
    -1063,
    866), (1030, 6466,
    313)), 1, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0216 : BasePool := (.leaf ⟨((5305, -2270, -3110), (-2350,
    -6103, 446), (-3050, 754,
    -5753)), 1, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0217 : BasePool := (.node gPool5p9_pool9Part0215
    gPool5p9_pool9Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0218 : BasePool := (.node gPool5p9_pool9Part0214
    gPool5p9_pool9Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0219 : BasePool := (.node gPool5p9_pool9Part0211
    gPool5p9_pool9Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0220 : BasePool := (.node gPool5p9_pool9Part0204
    gPool5p9_pool9Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0221 : BasePool := (.leaf ⟨((3655, 1870, 5110), (-4990,
    -1303, 4046), (2170, -6146, 697)), 1, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0222 : BasePool := (.leaf ⟨((-1945, -6250, 350), (-2330,
    1063,
    6034), (-5810, 1666, -2537)), 1, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0223 : BasePool := (.node gPool5p9_pool9Part0221
    gPool5p9_pool9Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0224 : BasePool := (.leaf ⟨((-2695, -5230, -2890), (-5950,
    2057, 1826), (-550, 3374, -5593)), 1, 5, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0225 : BasePool := (.leaf ⟨((3305, -1918, -5326), (-5390,
    -2951,
    -2282), (-1730, 5530, -3065)), 1, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0226 : BasePool := (.node gPool5p9_pool9Part0224
    gPool5p9_pool9Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0227 : BasePool := (.node gPool5p9_pool9Part0223
    gPool5p9_pool9Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0228 : BasePool := (.leaf ⟨((6025, -146, 2578),
    (1070, -5815, -2830), (2350, 3022, -5321)), 1, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0229 : BasePool := (.leaf ⟨((-5705, 118, 3226), (2390,
    -4249, 4382), (2170, 4990, 3655)), 1, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0230 : BasePool := (.node gPool5p9_pool9Part0228
    gPool5p9_pool9Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0231 : BasePool := (.leaf ⟨((-3625, 2534, 4838), (-3430,
    -5575, 350), (4250, -2338, 4409)), 1, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0232 : BasePool := (.leaf ⟨((-2695, -826, 5918), (-3130,
    -5335,
    -2170), (5090, -3718, 1799)), 1, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0233 : BasePool := (.node gPool5p9_pool9Part0231
    gPool5p9_pool9Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0234 : BasePool := (.node gPool5p9_pool9Part0230
    gPool5p9_pool9Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0235 : BasePool := (.node gPool5p9_pool9Part0227
    gPool5p9_pool9Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0236 : BasePool := (.leaf ⟨((1975, 3694,
    -5042), (-1570, -4825, -4150), (-6050, 2458, -569)), 1, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0237 : BasePool := (.leaf ⟨((-3911, -3170,
    -4198), (-2302, 5735, -2186), (4730, 170, -4535)), 2, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0238 : BasePool := (.node gPool5p9_pool9Part0236
    gPool5p9_pool9Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0239 : BasePool := (.leaf ⟨((-5321,
    2830, -2578), (-3022, -5815, -146), (-2350, 1070, 6025)), 2, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0240 : BasePool := (.leaf ⟨((3271, 4810,
    -3022), (2522, 1895, 5746), (5090, -4030, -905)), 2, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0241 : BasePool := (.node gPool5p9_pool9Part0239
    gPool5p9_pool9Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0242 : BasePool := (.node gPool5p9_pool9Part0238
    gPool5p9_pool9Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0243 : BasePool := (.leaf ⟨((-5255, 1930, 3410), (3866,
    1625,
    5038), (638, 6050, -2441)), 2, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0244 : BasePool := (.leaf ⟨((-2585,
    -4730, -3730), (-5654, 505, 3278), (-2078, 4510, -4279)), 2, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0245 : BasePool := (.node gPool5p9_pool9Part0243
    gPool5p9_pool9Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0246 : BasePool := (.leaf ⟨((2519,
    6050, 142), (4958, -1975, -3806), (-3470, 1570, -5335)), 2, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0247 : BasePool := (.leaf ⟨((-3929, -5210,
    -622), (-1622, 1945, -6046), (4990, -3470, -2455)), 2, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0248 : BasePool := (.node gPool5p9_pool9Part0246
    gPool5p9_pool9Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0249 : BasePool := (.node gPool5p9_pool9Part0245
    gPool5p9_pool9Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0250 : BasePool := (.node gPool5p9_pool9Part0242
    gPool5p9_pool9Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0251 : BasePool := (.node gPool5p9_pool9Part0235
    gPool5p9_pool9Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0252 : BasePool := (.node gPool5p9_pool9Part0220
    gPool5p9_pool9Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0253 : BasePool := (.node gPool5p9_pool9Part0189
    gPool5p9_pool9Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0254 : BasePool := (.node gPool5p9_pool9Part0126
    gPool5p9_pool9Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0255 : BasePool := (.leaf ⟨((1225, 6430, 350), (526, -455,
    6518), (6418, -1190,
    -601)), 2, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0256 : BasePool := (.leaf ⟨((6151, 1030, 2018), (2182,
    -4265,
    -4474), (610, 4870, -4345)),
    2, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0257 : BasePool := (.node gPool5p9_pool9Part0255
    gPool5p9_pool9Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0258 : BasePool := (.leaf ⟨((3863, 5150, 1234), (-4930,
    4055,
    -1490), (-1934, -50, 6263)),
    2, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0259 : BasePool := (.leaf ⟨((3481, -3050, -4642), (-5258,
    -3575, -1594), (-1790, 4570, -4345)), 2,
    2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0260 : BasePool := (.node gPool5p9_pool9Part0258
    gPool5p9_pool9Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0261 : BasePool := (.node gPool5p9_pool9Part0257
    gPool5p9_pool9Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0262 : BasePool := (.leaf ⟨((-6377, -1490, -286), (910,
    -4745,
    4430), (-1214, 4270,
    4823)), 2, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0263 : BasePool := (.leaf ⟨((-6455, -530, 1010), (-226,
    -5095,
    -4118), (1118, -4090,
    4999)), 2, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0264 : BasePool := (.node gPool5p9_pool9Part0262
    gPool5p9_pool9Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0265 : BasePool := (.leaf ⟨((-4121, -2150, 4622), (2522,
    -6025, -554), (4430, 1430,
    4615)), 2, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0266 : BasePool := (.leaf ⟨((4919, 4310, 442), (842, -295,
    -6494), (-4250, 4930, -775)),
    2, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0267 : BasePool := (.node gPool5p9_pool9Part0265
    gPool5p9_pool9Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0268 : BasePool := (.node gPool5p9_pool9Part0264
    gPool5p9_pool9Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0269 : BasePool := (.node gPool5p9_pool9Part0261
    gPool5p9_pool9Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0270 : BasePool := (.leaf ⟨((-4649, -3110, -3418), (4618,
    -3305, -3274),
    (-170, -4730, 4535)), 2, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0271 : BasePool := (.leaf ⟨((5465, -1030, -3470), (3526,
    2935,
    4682), (818,
    -5770, 3001)), 2, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0272 : BasePool := (.node gPool5p9_pool9Part0270
    gPool5p9_pool9Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0273 : BasePool := (.leaf ⟨((-3865, -3130, 4270), (-1414,
    5705, 2902),
    (-5102, 790, -4039)), 2, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0274 : BasePool := (.leaf ⟨((-1559, 250, 6362), (4262,
    -4825,
    1234), (4730,
    4430, 985)), 2, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0275 : BasePool := (.node gPool5p9_pool9Part0273
    gPool5p9_pool9Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0276 : BasePool := (.node gPool5p9_pool9Part0272
    gPool5p9_pool9Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0277 : BasePool := (.leaf ⟨((-4535, -170, 4730), (2186,
    5735,
    2302),
    (-4198, 3170, -3911)), 2, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0278 : BasePool := (.leaf ⟨((-2455, -5770, -1910), (1546,
    -2585, 5822),
    (-5878, 1730, 2329)), 2, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0279 : BasePool := (.node gPool5p9_pool9Part0277
    gPool5p9_pool9Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0280 : BasePool := (.leaf ⟨((-5335, 770, 3730), (1966,
    6055,
    1562),
    (-3262, 2390, -5159)), 2, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0281 : BasePool := (.leaf ⟨((-1465, -5230, 3670), (6334,
    -695,
    1538),
    (-838, 3890, 5209)), 2, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0282 : BasePool := (.node gPool5p9_pool9Part0280
    gPool5p9_pool9Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0283 : BasePool := (.node gPool5p9_pool9Part0279
    gPool5p9_pool9Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0284 : BasePool := (.node gPool5p9_pool9Part0276
    gPool5p9_pool9Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0285 : BasePool := (.node gPool5p9_pool9Part0269
    gPool5p9_pool9Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0286 : BasePool := (.leaf ⟨((-2633, 2830,
    5294), (-1570, 5255, -3590), (-5794, -2710, -1433)), 2, 3, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0287 : BasePool := (.leaf ⟨((6025, -1430,
    2150), (554, -4615, -4622), (2522, 4430, -4121)), 2, 3, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0288 : BasePool := (.node gPool5p9_pool9Part0286
    gPool5p9_pool9Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0289 : BasePool := (.leaf ⟨((-2233,
    -1606, 5950), (4906, 3367, 2750), (-3730, 5390, 55)), 2, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0290 : BasePool := (.leaf ⟨((-3001, 818,
    5770), (3470, 5465, 1030), (-4682, 3526, -2935)), 2, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0291 : BasePool := (.node gPool5p9_pool9Part0289
    gPool5p9_pool9Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0292 : BasePool := (.node gPool5p9_pool9Part0288
    gPool5p9_pool9Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0293 : BasePool := (.leaf ⟨((2455, 5410, -2770), (5042,
    -3481,
    -2330), (-3394, -1258, -5465)), 2, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0294 : BasePool := (.leaf ⟨((1031, 3842, -5210), (6350,
    425,
    1570), (1258, -5294, -3655)), 2, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0295 : BasePool := (.node gPool5p9_pool9Part0293
    gPool5p9_pool9Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0296 : BasePool := (.leaf ⟨((3305, 1010, -5570), (5602,
    -1511,
    3050), (-814, -6298, -1625)), 2, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0297 : BasePool := (.leaf ⟨((5095, 4090, 530), (-4118,
    4999,
    1010), (226, -1118, 6455)), 2, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0298 : BasePool := (.node gPool5p9_pool9Part0296
    gPool5p9_pool9Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0299 : BasePool := (.node gPool5p9_pool9Part0295
    gPool5p9_pool9Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0300 : BasePool := (.node gPool5p9_pool9Part0292
    gPool5p9_pool9Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0301 : BasePool := (.leaf ⟨((2455, 310, -6070), (-5462,
    -2759,
    -2350), (-2666, 5938, -775)), 2, 4, 19,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0302 : BasePool := (.leaf ⟨((-2473, -4486, 4090), (-5914,
    2777, -530), (-1370, -3890, -5095)), 2, 4, 20,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0303 : BasePool := (.node gPool5p9_pool9Part0301
    gPool5p9_pool9Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0304 : BasePool := (.leaf ⟨((167, -3106, 5770), (194,
    -5767,
    -3110), (6550, 250, -55)), 2, 4, 20,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0305 : BasePool := (.leaf ⟨((4135, 1870, 4730), (1342,
    -6281,
    1310), (4906, 142, -4345)), 2, 4, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0306 : BasePool := (.node gPool5p9_pool9Part0304
    gPool5p9_pool9Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0307 : BasePool := (.node gPool5p9_pool9Part0303
    gPool5p9_pool9Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0308 : BasePool := (.leaf ⟨((-4535, 3274, -3418), (4730,
    3305,
    -3110), (170, -4618, -4649)), 2, 5,
    1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0309 : BasePool := (.leaf ⟨((1415, 2954, -5678), (-6070,
    -1225, -2150), (-2030, 5722, 2471)), 2, 5, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0310 : BasePool := (.node gPool5p9_pool9Part0308
    gPool5p9_pool9Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0311 : BasePool := (.leaf ⟨((5495, -2974, -1982), (770,
    4535,
    -4670), (3490, 3682, 4151)), 2, 5, 13,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0312 : BasePool := (.leaf ⟨((3575, 5486, -302), (-4430,
    2665,
    -4030), (-3250, 2402, 5161)), 2, 5, 15,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0313 : BasePool := (.node gPool5p9_pool9Part0311
    gPool5p9_pool9Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0314 : BasePool := (.node gPool5p9_pool9Part0310
    gPool5p9_pool9Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0315 : BasePool := (.node gPool5p9_pool9Part0307
    gPool5p9_pool9Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0316 : BasePool := (.node gPool5p9_pool9Part0300
    gPool5p9_pool9Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0317 : BasePool := (.node gPool5p9_pool9Part0285
    gPool5p9_pool9Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0318 : BasePool := (.leaf ⟨((4105, 4438, 2534), (-1190,
    3991,
    -5062),
    (-4970, 2710, 3305)), 2, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0319 : BasePool := (.leaf ⟨((4105, 3010, 4130), (-3010,
    -2857,
    5074), (4130,
    -5074, -407)), 2, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0320 : BasePool := (.node gPool5p9_pool9Part0318
    gPool5p9_pool9Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0321 : BasePool := (.leaf ⟨((1225, 6418, -526), (-350, 601,
    6518), (6430,
    -1190, 455)), 2, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0322 : BasePool := (.leaf ⟨((6455, -1126, -182), (-1030,
    -5305, -3710), (490, 3682,
    -5401)), 2, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0323 : BasePool := (.node gPool5p9_pool9Part0321
    gPool5p9_pool9Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0324 : BasePool := (.node gPool5p9_pool9Part0320
    gPool5p9_pool9Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0325 : BasePool := (.leaf ⟨((-3815, 4222, 3254), (4130,
    4871,
    -1478),
    (-3370, 1190, -5495)), 2, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0326 : BasePool := (.leaf ⟨((-4585, -2506, 3958), (-4570,
    1175, -4550),
    (1030, -5942, -2569)), 2, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0327 : BasePool := (.node gPool5p9_pool9Part0325
    gPool5p9_pool9Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0328 : BasePool := (.leaf ⟨((1655, 6230, -1190), (-1190,
    1513,
    6266),
    (6230, -1366, 1513)), 2, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0329 : BasePool := (.leaf ⟨((-2935, 2042, 5494), (3670,
    5431,
    -58), (-4570,
    3050, -3575)), 2, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0330 : BasePool := (.node gPool5p9_pool9Part0328
    gPool5p9_pool9Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0331 : BasePool := (.node gPool5p9_pool9Part0327
    gPool5p9_pool9Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0332 : BasePool := (.node gPool5p9_pool9Part0324
    gPool5p9_pool9Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0333 : BasePool := (.leaf ⟨((1655, 6314, -602), (-6230,
    1735, 1070), (1190, 302, 6439)), 2, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0334 : BasePool := (.leaf ⟨((-2345, -4274, 4382), (370,
    4585,
    4670), (-6110, 1918, -1399)), 2, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0335 : BasePool := (.node gPool5p9_pool9Part0333
    gPool5p9_pool9Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0336 : BasePool := (.leaf ⟨((-985, -6382, 1126), (2830,
    601,
    5882), (-5830, 1370, 2665)), 2, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0337 : BasePool := (.leaf ⟨((-5305, -2350, -3050), (2270,
    -6103,
    754), (-3110, -446, 5753)), 2, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0338 : BasePool := (.node gPool5p9_pool9Part0336
    gPool5p9_pool9Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0339 : BasePool := (.node gPool5p9_pool9Part0335
    gPool5p9_pool9Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0340 : BasePool := (.leaf ⟨((6185, -2086, -602), (70,
    -1625, 6350), (-2170, -5998, -1511)), 2, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0341 : BasePool := (.leaf ⟨((2695, 5230, -2890), (-5950,
    2057, -1826), (-550, 3374, 5593)), 2, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0342 : BasePool := (.node gPool5p9_pool9Part0340
    gPool5p9_pool9Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0343 : BasePool := (.leaf ⟨((6055, 1630, 1910), (-2450,
    2743, 5426), (550, -5726, 3143)), 2, 6, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0344 : BasePool := (.leaf ⟨((1303, -1870, -6146), (-4990,
    3655,
    -2170), (4046, 5110, -697)), 3, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0345 : BasePool := (.node gPool5p9_pool9Part0343
    gPool5p9_pool9Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0346 : BasePool := (.node gPool5p9_pool9Part0342
    gPool5p9_pool9Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0347 : BasePool := (.node gPool5p9_pool9Part0339
    gPool5p9_pool9Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0348 : BasePool := (.node gPool5p9_pool9Part0332
    gPool5p9_pool9Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0349 : BasePool := (.leaf ⟨((1513,
    1190, -6266), (-6230, 1655, -1190), (1366, 6230, 1513)), 3, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0350 : BasePool := (.leaf ⟨((-3767, -5350,
    394), (-4310, 3305, 3670), (-3194, 1850, -5417)), 3, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0351 : BasePool := (.node gPool5p9_pool9Part0349
    gPool5p9_pool9Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0352 : BasePool := (.leaf ⟨((-3481, 4510,
    3242), (-3758, 905, -5294), (-4090, -4670, 2105)), 3, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0353 : BasePool := (.leaf ⟨((2537, -350, -6034),
    (-5810, -1945, -2330), (-1666, 6250, -1063)), 3, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0354 : BasePool := (.node gPool5p9_pool9Part0352
    gPool5p9_pool9Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0355 : BasePool := (.node gPool5p9_pool9Part0351
    gPool5p9_pool9Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0356 : BasePool := (.leaf ⟨((5705,
    2170, 2390), (-3226, 3655, 4382), (118, -4990, 4249)), 3, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0357 : BasePool := (.leaf ⟨((553, 6530,
    -146), (-4690, 295, -4570), (-4546, 490, 4697)), 3, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0358 : BasePool := (.node gPool5p9_pool9Part0356
    gPool5p9_pool9Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0359 : BasePool := (.leaf ⟨((6503, 610,
    554), (350, 1945, -6250), (-746, 6230, 1897)), 3, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0360 : BasePool := (.leaf ⟨((5593, -790, -3326),
    (-3370, -2345, -5110), (-574, 6070, -2407)), 3, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0361 : BasePool := (.node gPool5p9_pool9Part0359
    gPool5p9_pool9Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0362 : BasePool := (.node gPool5p9_pool9Part0358
    gPool5p9_pool9Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0363 : BasePool := (.node gPool5p9_pool9Part0355
    gPool5p9_pool9Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0364 : BasePool := (.leaf ⟨((-4471, 2350, 4178), (4222,
    -775,
    4954), (2270, 6070, -985)), 3, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0365 : BasePool := (.leaf ⟨((1399,
    4670, -4382), (-1918, 4585, 4274), (6110, 370, 2345)), 3, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0366 : BasePool := (.node gPool5p9_pool9Part0364
    gPool5p9_pool9Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0367 : BasePool := (.leaf ⟨((-2455,
    1030, 5990), (5914, 1895, 2098), (-1402, 6190, -1639)), 3, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0368 : BasePool := (.leaf ⟨((233, 5410,
    -3694), (-4670, -2455, -3890), (-4594, 2770, 3767)), 3, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0369 : BasePool := (.node gPool5p9_pool9Part0367
    gPool5p9_pool9Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0370 : BasePool := (.node gPool5p9_pool9Part0366
    gPool5p9_pool9Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0371 : BasePool := (.leaf ⟨((1945, 2330, -5810), (-2086,
    -5495, -2902), (-5902, 2710, -889)), 3, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0372 : BasePool := (.leaf ⟨((-3913, -4430, 2834), (3490,
    455,
    5530), (-3934, 4810, 2087)), 3, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0373 : BasePool := (.node gPool5p9_pool9Part0371
    gPool5p9_pool9Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0374 : BasePool := (.leaf ⟨((-5641, 3130, -1162), (3338,
    5335,
    -1834), (70, -2170, -6185)), 3, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0375 : BasePool := (.leaf ⟨((4327, -610, -4886), (2030,
    -5705,
    2510), (-4486, -3170, -3577)), 3, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0376 : BasePool := (.node gPool5p9_pool9Part0374
    gPool5p9_pool9Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0377 : BasePool := (.node gPool5p9_pool9Part0373
    gPool5p9_pool9Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0378 : BasePool := (.node gPool5p9_pool9Part0370
    gPool5p9_pool9Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0379 : BasePool := (.node gPool5p9_pool9Part0363
    gPool5p9_pool9Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0380 : BasePool := (.node gPool5p9_pool9Part0348
    gPool5p9_pool9Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0381 : BasePool := (.node gPool5p9_pool9Part0317
    gPool5p9_pool9Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0382 : BasePool := (.leaf ⟨((1511, 2170, -5998), (602,
    -6185,
    -2086),
    (-6350, -70, -1625)), 3, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0383 : BasePool := (.leaf ⟨((-2345, -3370, 5110), (5606,
    1015,
    3242),
    (-2458, 5530, 2519)), 3, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0384 : BasePool := (.node gPool5p9_pool9Part0382
    gPool5p9_pool9Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0385 : BasePool := (.leaf ⟨((2087, 2050, -5866), (-770,
    -6055,
    -2390), (-6166, 1450, -1687)), 3, 3, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0386 : BasePool := (.leaf ⟨((6167, 2194, 350), (1394,
    -3017,
    -5650), (-1730, 5390, -3305)), 3, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0387 : BasePool := (.node gPool5p9_pool9Part0385
    gPool5p9_pool9Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0388 : BasePool := (.node gPool5p9_pool9Part0384
    gPool5p9_pool9Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0389 : BasePool := (.leaf ⟨((1721, -1778, -6070),
    (-770, 6185, -2030), (6278, 1246, 1415)), 3, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0390 : BasePool := (.leaf ⟨((775, 6350, -1430), (1762,
    -1591, -6110), (-6266, 338, -1895)), 3, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0391 : BasePool := (.node gPool5p9_pool9Part0389
    gPool5p9_pool9Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0392 : BasePool := (.leaf ⟨((-6329, -1678, 310), (530,
    -3065, -5770), (1622, -5546, 3095)), 3, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0393 : BasePool := (.leaf ⟨((-3767, -4594, 2770), (3694,
    233,
    5410), (-3890, 4670, 2455)), 3, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0394 : BasePool := (.node gPool5p9_pool9Part0392
    gPool5p9_pool9Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0395 : BasePool := (.node gPool5p9_pool9Part0391
    gPool5p9_pool9Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0396 : BasePool := (.node gPool5p9_pool9Part0388
    gPool5p9_pool9Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0397 : BasePool := (.leaf ⟨((-5881, 2158,
    -1930), (2770, 5465, -2330), (842, -2906, -5815)), 3, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0398 : BasePool := (.leaf ⟨((-5671, -1322,
    -3010), (1030, 4985, -4130), (3122, -4046, -4105)), 3, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0399 : BasePool := (.node gPool5p9_pool9Part0397
    gPool5p9_pool9Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0400 : BasePool := (.leaf ⟨((-3449,
    -5518, 790), (-1010, -295, -6470), (5482, -3526, -695)), 3, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0401 : BasePool := (.leaf ⟨((-6281, -1342,
    -1310), (-1870, 4135, 4730), (-142, 4906, -4345)), 3, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0402 : BasePool := (.node gPool5p9_pool9Part0400
    gPool5p9_pool9Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0403 : BasePool := (.node gPool5p9_pool9Part0399
    gPool5p9_pool9Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0404 : BasePool := (.leaf ⟨((5159, -1562, -3730), (-2390,
    -6055, -770), (-3262, 1966, -5335)), 3, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0405 : BasePool := (.leaf ⟨((-5335, 3730, 770), (3262,
    5159,
    -2390), (-1966, -1562, -6055)), 3, 4, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0406 : BasePool := (.node gPool5p9_pool9Part0404
    gPool5p9_pool9Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0407 : BasePool := (.leaf ⟨((-2345, -6070, 790), (-5110,
    2407,
    3326), (-3370, 574, -5593)), 3, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0408 : BasePool := (.leaf ⟨((-5945, 734, 2662), (-530,
    -6505,
    610), (2710, 338, 5959)), 3, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0409 : BasePool := (.node gPool5p9_pool9Part0407
    gPool5p9_pool9Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0410 : BasePool := (.node gPool5p9_pool9Part0406
    gPool5p9_pool9Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0411 : BasePool := (.node gPool5p9_pool9Part0403
    gPool5p9_pool9Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0412 : BasePool := (.node gPool5p9_pool9Part0396
    gPool5p9_pool9Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0413 : BasePool := (.leaf ⟨((1735, 302, -6314), (-1070,
    -6439,
    -602), (-6230, 1190, -1655)), 3, 5,
    6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0414 : BasePool := (.leaf ⟨((-5815, -2906, 842), (2330,
    -5465,
    -2770), (1930, -2158, 5881)), 3, 5, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0415 : BasePool := (.node gPool5p9_pool9Part0413
    gPool5p9_pool9Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0416 : BasePool := (.leaf ⟨((-6055, -818, -2374), (2510,
    -1799, -5782), (70, -6250, 1975)), 3, 5, 10,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0417 : BasePool := (.leaf ⟨((-1895, -6190, 1030), (5090,
    -887,
    4034), (-3670, 1966, 5063)), 3, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0418 : BasePool := (.node gPool5p9_pool9Part0416
    gPool5p9_pool9Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0419 : BasePool := (.node gPool5p9_pool9Part0415
    gPool5p9_pool9Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0420 : BasePool := (.leaf ⟨((-455, 1802, 6286), (4810,
    4361,
    -902), (-4430, 4550, -1625)), 3, 5,
    12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0421 : BasePool := (.leaf ⟨((-2935, -5846, 422), (-3670,
    1465,
    -5230), (4570, -2578, -3929)), 3, 5, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0422 : BasePool := (.node gPool5p9_pool9Part0420
    gPool5p9_pool9Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0423 : BasePool := (.leaf ⟨((1625, 2626, -5782), (-4430,
    4745,
    910), (4550, 3682, 2951)), 3, 5, 18,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0424 : BasePool := (.leaf ⟨((-2455, -2666, 5462), (6070,
    -775,
    2350), (-310, 5938, 2759)), 3, 5, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0425 : BasePool := (.node gPool5p9_pool9Part0423
    gPool5p9_pool9Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0426 : BasePool := (.node gPool5p9_pool9Part0422
    gPool5p9_pool9Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0427 : BasePool := (.node gPool5p9_pool9Part0419
    gPool5p9_pool9Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0428 : BasePool := (.leaf ⟨((-695, -5650, 3250), (6110,
    -1703,
    -1654), (2270, 2854, 5447)),
    3, 5, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0429 : BasePool := (.leaf ⟨((-2695, -4010, 4430), (-5450,
    -343, -3626), (2450, -5174, -3193)), 3,
    6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0430 : BasePool := (.node gPool5p9_pool9Part0428
    gPool5p9_pool9Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0431 : BasePool := (.leaf ⟨((-6025, -2582, 26), (-250, 649,
    6518), (-2570, 5990, -695)), 3, 6,
    8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0432 : BasePool := (.leaf ⟨((6055, -550, -2450), (-1030,
    -6377, -1114), (-2290, 1414, -5977)), 3, 6, 9,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0433 : BasePool := (.node gPool5p9_pool9Part0431
    gPool5p9_pool9Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0434 : BasePool := (.node gPool5p9_pool9Part0430
    gPool5p9_pool9Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0435 : BasePool := (.leaf ⟨((2695, -2194, -5558), (5230,
    3815,
    1030), (2890, -4858, 3319)),
    3, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0436 : BasePool := (.leaf ⟨((215, 3058, -5794), (-6530,
    569,
    58), (530, 5770, 3065)), 3, 6, 10,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0437 : BasePool := (.node gPool5p9_pool9Part0435
    gPool5p9_pool9Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0438 : BasePool := (.leaf ⟨((-1625, -3754, 5122), (1930,
    4745,
    4090), (-6050, 2522, -71)), 3, 6, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0439 : BasePool := (.leaf ⟨((-4375, 2314, 4298), (2570,
    -3815,
    4670), (4150, 4802, 1639)), 3, 6, 11,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0440 : BasePool := (.node gPool5p9_pool9Part0438
    gPool5p9_pool9Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0441 : BasePool := (.node gPool5p9_pool9Part0437
    gPool5p9_pool9Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0442 : BasePool := (.node gPool5p9_pool9Part0434
    gPool5p9_pool9Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0443 : BasePool := (.node gPool5p9_pool9Part0427
    gPool5p9_pool9Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0444 : BasePool := (.node gPool5p9_pool9Part0412
    gPool5p9_pool9Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0445 : BasePool := (.leaf ⟨((-6295, -1730, 590), (-1790,
    6263,
    -734),
    (-370, -866, -6487)), 3, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0446 : BasePool := (.leaf ⟨((5335, -3262, 1966), (-3730,
    -5159, 1562), (770,
    -2390, -6055)), 3, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0447 : BasePool := (.node gPool5p9_pool9Part0445
    gPool5p9_pool9Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0448 : BasePool := (.leaf ⟨((-5465, 818, 3526), (-3470,
    -3001,
    -4682),
    (1030, -5770, 2935)), 3, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0449 : BasePool := (.leaf ⟨((-2855, -4030, -4310), (-2770,
    5143, -2974),
    (5210, 526, -3943)), 3, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0450 : BasePool := (.node gPool5p9_pool9Part0448
    gPool5p9_pool9Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0451 : BasePool := (.node gPool5p9_pool9Part0447
    gPool5p9_pool9Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0452 : BasePool := (.leaf ⟨((3479, 610, -5522), (-2978,
    5705,
    -1246), (4690, 3170, 3305)), 4, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0453 : BasePool := (.leaf ⟨((2585, 3730, -4730), (4846,
    -4345,
    -778),
    (-3578, -3190, -4471)), 4, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0454 : BasePool := (.node gPool5p9_pool9Part0452
    gPool5p9_pool9Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0455 : BasePool := (.leaf ⟨((3689, 5110, -1802), (-5398,
    3655,
    -686), (470, 1870, 6265)), 4, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0456 : BasePool := (.leaf ⟨((4985, 1030, -4130), (3514,
    -4585,
    3098),
    (-2402, -4570, -4039)), 4, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0457 : BasePool := (.node gPool5p9_pool9Part0455
    gPool5p9_pool9Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0458 : BasePool := (.node gPool5p9_pool9Part0454
    gPool5p9_pool9Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0459 : BasePool := (.node gPool5p9_pool9Part0451
    gPool5p9_pool9Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0460 : BasePool := (.leaf ⟨((3815, -4670, -2570),
    (-3566, -4585, 3038), (-3962, -370, -5209)), 4, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0461 : BasePool := (.leaf ⟨((55, -5770, 3110), (-2074,
    2935, 5482), (-6218, -1030, -1801)), 4, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0462 : BasePool := (.node gPool5p9_pool9Part0460
    gPool5p9_pool9Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0463 : BasePool := (.leaf ⟨((-6055, 1030, 2290),
    (2506, 2855, 5342), (-158, 5810, -3031)), 4, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0464 : BasePool := (.leaf ⟨((2711, -3410, -4898), (4898,
    4345, -314), (3410, -3530, 4345)), 4, 3, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0465 : BasePool := (.node gPool5p9_pool9Part0463
    gPool5p9_pool9Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0466 : BasePool := (.node gPool5p9_pool9Part0462
    gPool5p9_pool9Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0467 : BasePool := (.leaf ⟨((-2791, 3130,
    5038), (2038, 5735, -2434), (-5570, 530, -3415)), 4, 3, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0468 : BasePool := (.leaf ⟨((-6025, 2050, 1570),
    (1742, 6169, -1370), (-1906, -842, -6215)), 4, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0469 : BasePool := (.node gPool5p9_pool9Part0467
    gPool5p9_pool9Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0470 : BasePool := (.leaf ⟨((-2407, -6074,
    -530), (5626, -1993, -2710), (2350, -1450, 5945)), 4, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0471 : BasePool := (.leaf ⟨((-185, -4270, 4970),
    (5362, 2759, 2570), (-3766, 4138, 3415)), 4, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0472 : BasePool := (.node gPool5p9_pool9Part0470
    gPool5p9_pool9Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0473 : BasePool := (.node gPool5p9_pool9Part0469
    gPool5p9_pool9Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0474 : BasePool := (.node gPool5p9_pool9Part0466
    gPool5p9_pool9Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0475 : BasePool := (.node gPool5p9_pool9Part0459
    gPool5p9_pool9Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0476 : BasePool := (.leaf ⟨((-3065, 1370, 5630), (5462,
    2809,
    2290), (-1934, 5762, -2455)), 4, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0477 : BasePool := (.leaf ⟨((5801, 982, 2890), (3050,
    -1625,
    -5570), (-118, 6274, -1895)), 4, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0478 : BasePool := (.node gPool5p9_pool9Part0476
    gPool5p9_pool9Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0479 : BasePool := (.leaf ⟨((-1303, -4046, 4990), (6146,
    697,
    2170), (-1870, 5110, 3655)), 4, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0480 : BasePool := (.leaf ⟨((1433,
    4306, -4730), (3506, -4583, -3110), (-5350, -1850, -3305)), 4, 4, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0481 : BasePool := (.node gPool5p9_pool9Part0479
    gPool5p9_pool9Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0482 : BasePool := (.node gPool5p9_pool9Part0478
    gPool5p9_pool9Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0483 : BasePool := (.leaf ⟨((-6295, 1210, -1370), (1030,
    6407,
    926), (1510, 674, -6343)), 4, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0484 : BasePool := (.leaf ⟨((-3305, -4618, -3274), (3110,
    -4649, 3418), (-4730, 170, 4535)), 4, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0485 : BasePool := (.node gPool5p9_pool9Part0483
    gPool5p9_pool9Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0486 : BasePool := (.leaf ⟨((6455, 1126, -182), (1030,
    -5305,
    3710), (490, -3682, -5401)), 4, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0487 : BasePool := (.leaf ⟨((-2455, 1546, 5878), (-5770,
    -2585, -1730), (1910, -5822, 2329)), 4, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0488 : BasePool := (.node gPool5p9_pool9Part0486
    gPool5p9_pool9Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0489 : BasePool := (.node gPool5p9_pool9Part0485
    gPool5p9_pool9Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0490 : BasePool := (.node gPool5p9_pool9Part0482
    gPool5p9_pool9Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0491 : BasePool := (.leaf ⟨((-1015, -6446, 622), (-770,
    -505,
    -6490), (6430, -1078, -679)), 4, 5,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0492 : BasePool := (.leaf ⟨((-1945, -4790, 4030), (5350,
    -3463, -1534), (3250, 2834, 4937)), 4, 5, 10,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0493 : BasePool := (.node gPool5p9_pool9Part0491
    gPool5p9_pool9Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0494 : BasePool := (.leaf ⟨((6025, -2578, 146), (-2350,
    -5321,
    3022), (-1070, -2830, -5815)), 4, 5,
    10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0495 : BasePool := (.leaf ⟨((2455, 5042, -3394), (-5410,
    3481,
    1258), (2770, 2330, 5465)), 4, 5, 12,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0496 : BasePool := (.node gPool5p9_pool9Part0494
    gPool5p9_pool9Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0497 : BasePool := (.node gPool5p9_pool9Part0493
    gPool5p9_pool9Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0498 : BasePool := (.leaf ⟨((-5255, 3890, 470), (3410,
    4153,
    3754), (1930, 3254, -5353)), 4,
    5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0499 : BasePool := (.leaf ⟨((-55, -2750, 5950), (5390,
    3367,
    1606), (-3730, 4906, 2233)), 4, 5, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0500 : BasePool := (.node gPool5p9_pool9Part0498
    gPool5p9_pool9Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0501 : BasePool := (.leaf ⟨((695, 6250, -1850), (6470,
    -887,
    -566), (-790, -1766, -6263)), 4, 5, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0502 : BasePool := (.leaf ⟨((-1225, -3566, 5362), (1070,
    -5495, -3410), (6350, 238, 1609)), 4, 5, 17,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0503 : BasePool := (.node gPool5p9_pool9Part0501
    gPool5p9_pool9Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0504 : BasePool := (.node gPool5p9_pool9Part0500
    gPool5p9_pool9Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0505 : BasePool := (.node gPool5p9_pool9Part0497
    gPool5p9_pool9Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0506 : BasePool := (.node gPool5p9_pool9Part0490
    gPool5p9_pool9Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0507 : BasePool := (.node gPool5p9_pool9Part0475
    gPool5p9_pool9Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0508 : BasePool := (.node gPool5p9_pool9Part0444
    gPool5p9_pool9Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0509 : BasePool := (.node gPool5p9_pool9Part0381
    gPool5p9_pool9Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p9_pool9Part0510 : BasePool := (.node gPool5p9_pool9Part0254
    gPool5p9_pool9Part0509)

/-- Generated certificate root. -/
noncomputable def pool9 : BasePool := gPool5p9_pool9Part0510

theorem pool9_ok : poolValid 19 23 dirs19 dirs23 pool9 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
