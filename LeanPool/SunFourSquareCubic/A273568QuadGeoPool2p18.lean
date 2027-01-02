/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p18 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool18` for the quad geo pool2p18 case. -/
noncomputable abbrev gPool2p18_pool18Part0000 : BasePool := (.leaf ⟨((3645, 3798, 2586), (-4410,
    1965, 3330), (1290, -4014, 4077)), 0, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0001 : BasePool := (.leaf ⟨((4385, -340, 3880), (1580,
    -5185,
    -2240), (3560, 2720, -3785)), 2, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0002 : BasePool := (.node gPool2p18_pool18Part0000
    gPool2p18_pool18Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0003 : BasePool := (.leaf ⟨((2905, -3740, -3460), (2060,
    4505,
    -3140), (4660, 340, 3545)), 2, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0004 : BasePool := (.leaf ⟨((-1855, 3040, -4660), (2560,
    -3895, -3560),
    (-4940, -3160, -95)), 3, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0005 : BasePool := (.node gPool2p18_pool18Part0003
    gPool2p18_pool18Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0006 : BasePool := (.node gPool2p18_pool18Part0002
    gPool2p18_pool18Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0007 : BasePool := (.leaf ⟨((-1705, 760, -5560), (2840,
    -4895, -1540), (-4840, -3140, 1055)), 3, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0008 : BasePool := (.leaf ⟨((2335, -3460, 4120), (5380,
    1535, -1760), (-40, 4480, 3785)), 3, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0009 : BasePool := (.node gPool2p18_pool18Part0007
    gPool2p18_pool18Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0010 : BasePool := (.leaf ⟨((-4461, 3402, 1710), (3798,
    3789, 2370), (270, 2910, -5085)), 0, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0011 : BasePool := (.leaf ⟨((-1965, 5310, 1530), (-2142,
    765,
    -5406), (-5094, -2370, 1683)), 0, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0012 : BasePool := (.node gPool2p18_pool18Part0010
    gPool2p18_pool18Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0013 : BasePool := (.node gPool2p18_pool18Part0009
    gPool2p18_pool18Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0014 : BasePool := (.node gPool2p18_pool18Part0006
    gPool2p18_pool18Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0015 : BasePool := (.leaf ⟨((5325, 990,
    2250), (558, -5715, 1194), (2394, -870, -5283)), 0, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0016 : BasePool := (.leaf ⟨((-4275, 3990, -450),
    (-3882, -4275, -1026), (-1026, -450, 5757)), 0, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0017 : BasePool := (.node gPool2p18_pool18Part0015
    gPool2p18_pool18Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0018 : BasePool := (.leaf ⟨((5379, 270,
    2322), (-270, -5715, 1290), (2322, -1290, -5229)), 0, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0019 : BasePool := (.leaf ⟨((3411, 4590, 1302),
    (4770, -3315, -810), (102, 1530, -5661)), 0, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0020 : BasePool := (.node gPool2p18_pool18Part0018
    gPool2p18_pool18Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0021 : BasePool := (.node gPool2p18_pool18Part0017
    gPool2p18_pool18Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0022 : BasePool := (.leaf ⟨((-4653, 3570,
    54), (-654, -765, -5778), (-3510, -4590, 1005)), 0, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0023 : BasePool := (.leaf ⟨((3651, -4230, 1782),
    (810, 2835, 5070), (-4518, -2910, 2349)), 0, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0024 : BasePool := (.node gPool2p18_pool18Part0022
    gPool2p18_pool18Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0025 : BasePool := (.leaf ⟨((5571, 630, 1722),
    (630, 4515, -3690), (-1722, 3690, 4221)), 0, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0026 : BasePool := (.leaf ⟨((5325, 990, -2250), (558,
    -5715, -1194), (-2394, 870, -5283)), 0, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0027 : BasePool := (.node gPool2p18_pool18Part0025
    gPool2p18_pool18Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0028 : BasePool := (.node gPool2p18_pool18Part0024
    gPool2p18_pool18Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0029 : BasePool := (.node gPool2p18_pool18Part0021
    gPool2p18_pool18Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0030 : BasePool := (.node gPool2p18_pool18Part0014
    gPool2p18_pool18Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0031 : BasePool := (.leaf ⟨((4029, 1530, 3978), (-2790,
    5085, 870), (-3222, -2490, 4221)), 0, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0032 : BasePool := (.leaf ⟨((-5661, -1530, -102), (630,
    -1965, -5490), (1398, -5310, 2061)), 0, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0033 : BasePool := (.node gPool2p18_pool18Part0031
    gPool2p18_pool18Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0034 : BasePool := (.leaf ⟨((-1683, 5610, -306), (-1194,
    -45, 5742), (5490, 1710, 1155)), 0, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0035 : BasePool := (.leaf ⟨((-1965, 5490, -630), (-5310,
    -2061, -1398), (-1530, 102, 5661)), 0, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0036 : BasePool := (.node gPool2p18_pool18Part0034
    gPool2p18_pool18Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0037 : BasePool := (.node gPool2p18_pool18Part0033
    gPool2p18_pool18Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0038 : BasePool := (.leaf ⟨((-2835, -2394, -4542), (5130,
    -1533, -2394), (-210, -5130, 2835)), 0, 5, 7,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0039 : BasePool := (.leaf ⟨((2835, -642, 5094), (2910,
    4995,
    -990), (-4230, 3006, 2733)), 0, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0040 : BasePool := (.node gPool2p18_pool18Part0038
    gPool2p18_pool18Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0041 : BasePool := (.leaf ⟨((3315, 1530, 4590), (3510,
    3069,
    -3558), (-3330, 4758, 819)), 0, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0042 : BasePool := (.leaf ⟨((3315, -2754, 3978), (3330,
    4797, 546), (-3510, 1950, 4275)), 0, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0043 : BasePool := (.node gPool2p18_pool18Part0041
    gPool2p18_pool18Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0044 : BasePool := (.node gPool2p18_pool18Part0040
    gPool2p18_pool18Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0045 : BasePool := (.node gPool2p18_pool18Part0037
    gPool2p18_pool18Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0046 : BasePool := (.leaf ⟨((3315, -3978, 2754), (-810,
    2835, 5070), (-4770, -3246, 1053)),
    0, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0047 : BasePool := (.leaf ⟨((-4125, 3906, -1458), (4050,
    3267, -2706), (-990, -2910, -4995)), 0, 6,
    7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0048 : BasePool := (.node gPool2p18_pool18Part0046
    gPool2p18_pool18Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0049 : BasePool := (.leaf ⟨((-1005, 5778, -54), (4590,
    765,
    -3570), (-3510, -654, -4653)), 0, 6,
    11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0050 : BasePool := (.leaf ⟨((-1965, 4410, -3330), (2790,
    -2259, -4638), (-4770, -3138, -1341)), 0, 6,
    11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0051 : BasePool := (.node gPool2p18_pool18Part0049
    gPool2p18_pool18Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0052 : BasePool := (.node gPool2p18_pool18Part0048
    gPool2p18_pool18Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0053 : BasePool := (.leaf ⟨((5805, 654, -522), (210,
    2403,
    5346), (810, -5310, 2355)),
    0, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0054 : BasePool := (.leaf ⟨((-4077, 4014, -1290), (3330,
    1965, -4410), (-2586, -3798, -3645)), 0,
    1, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0055 : BasePool := (.node gPool2p18_pool18Part0053
    gPool2p18_pool18Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0056 : BasePool := (.leaf ⟨((5379, 2322, -270), (2322,
    -5229, 1290), (270, -1290, -5715)), 0,
    1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0057 : BasePool := (.leaf ⟨((-3069, 3558, -3510), (4758,
    819, -3330), (-1530, -4590, -3315)), 0, 1,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0058 : BasePool := (.node gPool2p18_pool18Part0056
    gPool2p18_pool18Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0059 : BasePool := (.node gPool2p18_pool18Part0055
    gPool2p18_pool18Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0060 : BasePool := (.node gPool2p18_pool18Part0052
    gPool2p18_pool18Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0061 : BasePool := (.node gPool2p18_pool18Part0045
    gPool2p18_pool18Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0062 : BasePool := (.node gPool2p18_pool18Part0030
    gPool2p18_pool18Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0063 : BasePool := (.leaf ⟨((-4995, 2910, 990), (-642,
    -2835,
    5094), (3006, 4230, 2733)), 0, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0064 : BasePool := (.leaf ⟨((1683, 1530, 5406), (4806,
    -3315, -558),
    (2910, 4590, -2205)), 0, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0065 : BasePool := (.node gPool2p18_pool18Part0063
    gPool2p18_pool18Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0066 : BasePool := (.leaf ⟨((-5859, 210, 162), (210,
    1485,
    5670),
    (162, 5670, -1491)), 0, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0067 : BasePool := (.leaf ⟨((4275, 2490, 3150), (-2922,
    5085, -54), (-2754,
    -1530, 4947)), 0, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0068 : BasePool := (.node gPool2p18_pool18Part0066
    gPool2p18_pool18Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0069 : BasePool := (.node gPool2p18_pool18Part0065
    gPool2p18_pool18Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0070 : BasePool := (.leaf ⟨((-4275, 3990, 450), (-3882,
    -4275,
    1026), (1026, 450, 5757)), 0, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0071 : BasePool := (.leaf ⟨((2835, -810, 5070), (-3978,
    3315, 2754),
    (-3246, -4770, 1053)), 0, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0072 : BasePool := (.node gPool2p18_pool18Part0070
    gPool2p18_pool18Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0073 : BasePool := (.leaf ⟨((4515, -2718, -2574), (-1710,
    -5085,
    2370), (-3330, -1074, -4707)), 0, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0074 : BasePool := (.leaf ⟨((-2729, -2072, -4760),
    (-4760,
    3145,
    1360), (2072, 4496, -3145)), 1, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0075 : BasePool := (.node gPool2p18_pool18Part0073
    gPool2p18_pool18Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0076 : BasePool := (.node gPool2p18_pool18Part0072
    gPool2p18_pool18Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0077 : BasePool := (.node gPool2p18_pool18Part0069
    gPool2p18_pool18Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0078 : BasePool := (.leaf ⟨((-3553, 1496,
    -4420), (-4504, 353, 3740), (1220, 5660, 935)), 1, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0079 : BasePool := (.leaf ⟨((-4993, 476, -3040),
    (-1276, -5593, 1220), (-2800, 1700, 4865)), 1, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0080 : BasePool := (.node gPool2p18_pool18Part0078
    gPool2p18_pool18Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0081 : BasePool := (.leaf ⟨((3937, 4216, 1060),
    (4184, -4063, 620), (1180, 340, -5735)), 1, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0082 : BasePool := (.leaf ⟨((-3481, 1292, -4540), (-340,
    -5695, -1360), (-4708, -544, 3455)), 1, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0083 : BasePool := (.node gPool2p18_pool18Part0081
    gPool2p18_pool18Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0084 : BasePool := (.node gPool2p18_pool18Part0080
    gPool2p18_pool18Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0085 : BasePool := (.leaf ⟨((-4169, -3992,
    -1040), (2840, -1705, -4840), (2992, -3944, 3145)), 1, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0086 : BasePool := (.leaf ⟨((1631, -3592, 4340),
    (3400, -2975, -3740), (4492, 3556, 1255)), 1, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0087 : BasePool := (.node gPool2p18_pool18Part0085
    gPool2p18_pool18Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0088 : BasePool := (.leaf ⟨((-3913, 4016,
    -1720), (-2416, -3913, -3640), (-3640, -1720, 4265)), 1, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0089 : BasePool := (.leaf ⟨((3415, -3080,
    3640), (2632, 4951, 1720), (-3976, 632, 4265)), 1, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0090 : BasePool := (.node gPool2p18_pool18Part0088
    gPool2p18_pool18Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0091 : BasePool := (.node gPool2p18_pool18Part0087
    gPool2p18_pool18Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0092 : BasePool := (.node gPool2p18_pool18Part0084
    gPool2p18_pool18Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0093 : BasePool := (.node gPool2p18_pool18Part0077
    gPool2p18_pool18Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0094 : BasePool := (.leaf ⟨((415, -4580, 3640), (4828,
    2329,
    2380), (-3304, 2828, 3935)), 1, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0095 : BasePool := (.leaf ⟨((95, 3560, -4660), (5848,
    289,
    340), (436, -4652, -3545)), 1, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0096 : BasePool := (.node gPool2p18_pool18Part0094
    gPool2p18_pool18Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0097 : BasePool := (.leaf ⟨((5015, 2720, -1360), (928,
    1129,
    5680), (2896, -5072, 535)), 1, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0098 : BasePool := (.leaf ⟨((4097,
    -2404, 3440), (3196, 4903, -380), (-2720, 2140, 4735)), 1, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0099 : BasePool := (.node gPool2p18_pool18Part0097
    gPool2p18_pool18Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0100 : BasePool := (.node gPool2p18_pool18Part0096
    gPool2p18_pool18Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0101 : BasePool := (.leaf ⟨((-2975, 4900, 1240), (4828,
    2329, 2380), (1496, 2228, -5215)), 1, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0102 : BasePool := (.leaf ⟨((3145, -3440, -3560), (-2992,
    -4681, 1880), (-3944, 808, -4265)), 1, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0103 : BasePool := (.node gPool2p18_pool18Part0101
    gPool2p18_pool18Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0104 : BasePool := (.leaf ⟨((-2377, 5360, -136), (4400,
    1865, -3400), (-3064, -1480, -4777)), 1, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0105 : BasePool := (.leaf ⟨((5569, 340, -1808), (-908,
    -4505, -3644), (-1600, 3740, -4225)), 1, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0106 : BasePool := (.node gPool2p18_pool18Part0104
    gPool2p18_pool18Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0107 : BasePool := (.node gPool2p18_pool18Part0103
    gPool2p18_pool18Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0108 : BasePool := (.node gPool2p18_pool18Part0100
    gPool2p18_pool18Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0109 : BasePool := (.leaf ⟨((1975, -4760, 2800), (-5096,
    -425, 2872), (-2128, -3400, -4279)), 1, 2,
    3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0110 : BasePool := (.leaf ⟨((-5209, 1820, 1988), (-2212,
    -415, -5416), (-1540, -5560, 1055)), 1, 2, 6,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0111 : BasePool := (.node gPool2p18_pool18Part0109
    gPool2p18_pool18Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0112 : BasePool := (.leaf ⟨((5785, -740, -620), (-964,
    -4225, -3952), (52, 4000, -4289)), 1, 2, 7,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0113 : BasePool := (.leaf ⟨((-4417, 2480, -2956), (-3200,
    -4865, 700), (-2156, 2140, 5017)), 1, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0114 : BasePool := (.node gPool2p18_pool18Part0112
    gPool2p18_pool18Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0115 : BasePool := (.node gPool2p18_pool18Part0111
    gPool2p18_pool18Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0116 : BasePool := (.leaf ⟨((3169, 1180, 4792), (4708,
    985,
    -3356), (-1480, 5660, -415)), 1, 2, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0117 : BasePool := (.leaf ⟨((-4961, -3080, -548), (-952,
    2465, -5236), (2980, -4340, -2585)), 1, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0118 : BasePool := (.node gPool2p18_pool18Part0116
    gPool2p18_pool18Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0119 : BasePool := (.leaf ⟨((4895, -472, -3196), (760,
    -5471, 1972), (-3140, -2060, -4505)), 1, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0120 : BasePool := (.leaf ⟨((-5785, 884, -388), (940,
    5695,
    -1040), (220, -1088, -5759)), 1, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0121 : BasePool := (.node gPool2p18_pool18Part0119
    gPool2p18_pool18Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0122 : BasePool := (.node gPool2p18_pool18Part0118
    gPool2p18_pool18Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0123 : BasePool := (.node gPool2p18_pool18Part0115
    gPool2p18_pool18Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0124 : BasePool := (.node gPool2p18_pool18Part0108
    gPool2p18_pool18Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0125 : BasePool := (.node gPool2p18_pool18Part0093
    gPool2p18_pool18Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0126 : BasePool := (.node gPool2p18_pool18Part0062
    gPool2p18_pool18Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0127 : BasePool := (.leaf ⟨((-3425, 2776, 3868), (760,
    -4385, 3820),
    (4700, 2732, 2201)), 1, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0128 : BasePool := (.leaf ⟨((5735, -844, -892), (340,
    5185,
    -2720), (1180,
    2608, 5119)), 1, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0129 : BasePool := (.node gPool2p18_pool18Part0127
    gPool2p18_pool18Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0130 : BasePool := (.leaf ⟨((-5185, -1360, -2380), (2560,
    -4223, -3164),
    (-980, -3836, 4327)), 1, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0131 : BasePool := (.leaf ⟨((2465, -2380, 4760), (-4340,
    2137, 3316),
    (-3080, -4916, -863)), 1, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0132 : BasePool := (.node gPool2p18_pool18Part0130
    gPool2p18_pool18Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0133 : BasePool := (.node gPool2p18_pool18Part0129
    gPool2p18_pool18Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0134 : BasePool := (.leaf ⟨((-2135, 2200, -5000), (-1240,
    5033, 2744), (5320, 2056, -1367)), 1, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0135 : BasePool := (.leaf ⟨((3785, -4312, -1216), (3880,
    2359,
    3712), (-2240, -3200, 4375)), 1, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0136 : BasePool := (.node gPool2p18_pool18Part0134
    gPool2p18_pool18Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0137 : BasePool := (.leaf ⟨((-5185, 1088, 2516), (-2320,
    -4609, -2788), (1460, -3460, 4505)), 1, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0138 : BasePool := (.leaf ⟨((5735, -340, -1180), (620,
    -4063,
    4184), (-1060, -4216, -3937)), 1, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0139 : BasePool := (.node gPool2p18_pool18Part0137
    gPool2p18_pool18Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0140 : BasePool := (.node gPool2p18_pool18Part0136
    gPool2p18_pool18Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0141 : BasePool := (.node gPool2p18_pool18Part0133
    gPool2p18_pool18Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0142 : BasePool := (.leaf ⟨((3785, 4352,
    1064), (4480, -3689, -848), (40, 1360, -5705)), 1, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0143 : BasePool := (.leaf ⟨((-2585, 2980, -4340),
    (-5180, -2303, 1504), (-940, 4496, 3647)), 1, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0144 : BasePool := (.node gPool2p18_pool18Part0142
    gPool2p18_pool18Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0145 : BasePool := (.leaf ⟨((4385, -520, 3860),
    (-2600, 3937, 3484), (-2900, -4316, 2713)), 1, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0146 : BasePool := (.leaf ⟨((5665, 616, -1388), (1160,
    -5215, 2420), (-980, -2612, -5159)), 1, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0147 : BasePool := (.node gPool2p18_pool18Part0145
    gPool2p18_pool18Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0148 : BasePool := (.node gPool2p18_pool18Part0144
    gPool2p18_pool18Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0149 : BasePool := (.leaf ⟨((3785, -40,
    -4480), (3880, -2903, 3304), (-2240, -5096, -1847)), 1, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0150 : BasePool := (.leaf ⟨((1831, -1292,
    5420), (-940, -5695, -1040), (5492, -544, -1985)), 2, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0151 : BasePool := (.node gPool2p18_pool18Part0149
    gPool2p18_pool18Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0152 : BasePool := (.leaf ⟨((-2377, -136,
    -5360), (3064, 4777, -1480), (4400, -3400, -1865)), 2, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0153 : BasePool := (.leaf ⟨((961, -4652, 3440),
    (-3700, -3175, -3260), (4448, -1636, -3455)), 2, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0154 : BasePool := (.node gPool2p18_pool18Part0152
    gPool2p18_pool18Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0155 : BasePool := (.node gPool2p18_pool18Part0151
    gPool2p18_pool18Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0156 : BasePool := (.node gPool2p18_pool18Part0148
    gPool2p18_pool18Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0157 : BasePool := (.node gPool2p18_pool18Part0141
    gPool2p18_pool18Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0158 : BasePool := (.leaf ⟨((4007, -2524, 3460), (-3076,
    -4993, -80), (2980, -1760, -4735)), 2, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0159 : BasePool := (.leaf ⟨((5185, 2380, -1360), (2732,
    -4249, 2980), (224, -3268, -4865)), 2, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0160 : BasePool := (.node gPool2p18_pool18Part0158
    gPool2p18_pool18Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0161 : BasePool := (.leaf ⟨((-2585, 220, -5260), (4708,
    2719, -2200), (2356, -5192, -1375)), 2, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0162 : BasePool := (.leaf ⟨((4825, 700, 3260), (-3332,
    799,
    4760), (124, -5768, 1055)), 2, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0163 : BasePool := (.node gPool2p18_pool18Part0161
    gPool2p18_pool18Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0164 : BasePool := (.node gPool2p18_pool18Part0160
    gPool2p18_pool18Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0165 : BasePool := (.leaf ⟨((1831, -5492, -940), (5420,
    1985, -1040), (1292, -544, 5695)), 2, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0166 : BasePool := (.leaf ⟨((-4183, 1160, -3944), (-1160,
    5065, 2720), (3944, 2720, -3383)), 2, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0167 : BasePool := (.node gPool2p18_pool18Part0165
    gPool2p18_pool18Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0168 : BasePool := (.leaf ⟨((-2849, -980, -5032), (-1132,
    5735, -476), (5000, 740, -2975)), 2, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0169 : BasePool := (.leaf ⟨((-2215, -340, -5420), (2636,
    -5185, -752), (-4748, -2720, 2111)), 2, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0170 : BasePool := (.node gPool2p18_pool18Part0168
    gPool2p18_pool18Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0171 : BasePool := (.node gPool2p18_pool18Part0167
    gPool2p18_pool18Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0172 : BasePool := (.node gPool2p18_pool18Part0164
    gPool2p18_pool18Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0173 : BasePool := (.leaf ⟨((4505, 3740, 340), (1276,
    -1025,
    -5632), (-3532, 4400, -1601)),
    2, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0174 : BasePool := (.leaf ⟨((-5215, 140, 2680), (-436,
    5735,
    -1148), (-2648, -1220, -5089)), 2, 2,
    12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0175 : BasePool := (.node gPool2p18_pool18Part0173
    gPool2p18_pool18Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0176 : BasePool := (.leaf ⟨((-3553, -760, -4604), (-3400,
    4385, 1900), (3196, 3820, -3097)), 2,
    2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0177 : BasePool := (.leaf ⟨((-5281, -2200, -1292), (808,
    1375, -5644), (2420, -5260, -935)), 2, 3, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0178 : BasePool := (.node gPool2p18_pool18Part0176
    gPool2p18_pool18Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0179 : BasePool := (.node gPool2p18_pool18Part0175
    gPool2p18_pool18Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0180 : BasePool := (.leaf ⟨((5407, 1480, 1724), (1880,
    -415,
    -5540), (-1276, 5660, -857)), 2,
    3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0181 : BasePool := (.leaf ⟨((-5593, 1700, -476), (-380,
    385,
    5840), (1724, 5600, -257)), 2, 3, 12,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0182 : BasePool := (.node gPool2p18_pool18Part0180
    gPool2p18_pool18Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0183 : BasePool := (.leaf ⟨((-1313, 40, -5716), (5240,
    -2335, -1220), (-2284, -5380, 487)), 2, 3,
    15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0184 : BasePool := (.leaf ⟨((-385, -64, -5852), (-5840,
    385,
    380), (380, 5852, -89)), 2, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0185 : BasePool := (.node gPool2p18_pool18Part0183
    gPool2p18_pool18Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0186 : BasePool := (.node gPool2p18_pool18Part0182
    gPool2p18_pool18Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0187 : BasePool := (.node gPool2p18_pool18Part0179
    gPool2p18_pool18Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0188 : BasePool := (.node gPool2p18_pool18Part0172
    gPool2p18_pool18Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0189 : BasePool := (.node gPool2p18_pool18Part0157
    gPool2p18_pool18Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0190 : BasePool := (.leaf ⟨((935, -4828, 3196), (-1220,
    -3329, -4672), (5660,
    80, -1535)), 2, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0191 : BasePool := (.leaf ⟨((-5735, -1220, 140), (-740,
    3967, 4256), (-980, 4144,
    -4033)), 2, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0192 : BasePool := (.node gPool2p18_pool18Part0190
    gPool2p18_pool18Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0193 : BasePool := (.leaf ⟨((-3815, 1540, -4180), (3740,
    4097, -1904), (2420,
    -3904, -3647)), 2, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0194 : BasePool := (.leaf ⟨((-1055, 1852, -5464), (-4540,
    3161, 1948), (3560, 4580,
    865)), 2, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0195 : BasePool := (.node gPool2p18_pool18Part0193
    gPool2p18_pool18Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0196 : BasePool := (.node gPool2p18_pool18Part0192
    gPool2p18_pool18Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0197 : BasePool := (.leaf ⟨((-2975, 5032, 476), (3400,
    2401,
    -4132),
    (-3740, -1820, -4135)), 2, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0198 : BasePool := (.leaf ⟨((-4825, 3332, 124), (700,
    799,
    5768), (3260,
    4760, -1055)), 2, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0199 : BasePool := (.node gPool2p18_pool18Part0197
    gPool2p18_pool18Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0200 : BasePool := (.leaf ⟨((-535, -1360, 5680), (-5680,
    -1207, -824),
    (1360, -5576, -1207)), 2, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0201 : BasePool := (.leaf ⟨((-1865, 2032, -5176), (-80,
    5449, 2168), (5560,
    760, -1705)), 2, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0202 : BasePool := (.node gPool2p18_pool18Part0200
    gPool2p18_pool18Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0203 : BasePool := (.node gPool2p18_pool18Part0199
    gPool2p18_pool18Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0204 : BasePool := (.node gPool2p18_pool18Part0196
    gPool2p18_pool18Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0205 : BasePool := (.leaf ⟨((1855, -5552, -364), (2560,
    511,
    5252), (-4940, -1820, 2585)), 2, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0206 : BasePool := (.leaf ⟨((2215, -5108, 1844), (3820,
    2881, 3392),
    (-3860, -80, 4415)), 2, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0207 : BasePool := (.node gPool2p18_pool18Part0205
    gPool2p18_pool18Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0208 : BasePool := (.leaf ⟨((-5215, 2420, -1160), (-140,
    -2777,
    -5164), (-2680, -4564, 2527)), 2, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0209 : BasePool := (.leaf ⟨((2329, -4828, 2380), (-4900,
    -2975,
    -1240), (2228, -1496, -5215)), 3, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0210 : BasePool := (.node gPool2p18_pool18Part0208
    gPool2p18_pool18Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0211 : BasePool := (.node gPool2p18_pool18Part0207
    gPool2p18_pool18Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0212 : BasePool := (.leaf ⟨((3391, 788, 4720), (3020,
    4135, -2860), (-3712, 4084, 1985)), 3, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0213 : BasePool := (.leaf ⟨((-3545, 3140, 3460), (3932,
    4351,
    80), (-2524, 2368, -4735)), 3, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0214 : BasePool := (.node gPool2p18_pool18Part0212
    gPool2p18_pool18Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0215 : BasePool := (.leaf ⟨((-3041, -388, -5000), (4100,
    3175,
    -2740), (2888, -4916, -1375)), 3, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0216 : BasePool := (.leaf ⟨((1943, -1376, 5360), (-5024,
    1943,
    2320), (-2320, -5360, -535)), 3, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0217 : BasePool := (.node gPool2p18_pool18Part0215
    gPool2p18_pool18Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0218 : BasePool := (.node gPool2p18_pool18Part0214
    gPool2p18_pool18Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0219 : BasePool := (.node gPool2p18_pool18Part0211
    gPool2p18_pool18Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0220 : BasePool := (.node gPool2p18_pool18Part0204
    gPool2p18_pool18Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0221 : BasePool := (.leaf ⟨((-5017,
    -2156, -2140), (2956, -4417, -2480), (-700, -3200, 4865)), 3, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0222 : BasePool := (.leaf ⟨((-4993,
    3040, 476), (-2800, -4865, 1700), (1276, 1220, 5593)), 3, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0223 : BasePool := (.node gPool2p18_pool18Part0221
    gPool2p18_pool18Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0224 : BasePool := (.leaf ⟨((4415,
    2740, 2720), (1004, 3175, -4828), (-3728, 4100, 1921)), 3, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0225 : BasePool := (.leaf ⟨((-4769, -3160,
    -1292), (-1592, 95, 5644), (-3020, 4940, -935)), 3, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0226 : BasePool := (.node gPool2p18_pool18Part0224
    gPool2p18_pool18Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0227 : BasePool := (.node gPool2p18_pool18Part0223
    gPool2p18_pool18Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0228 : BasePool := (.leaf ⟨((4639,
    -3400, -1148), (-952, -2975, 4964), (-3460, -3740, -2905)), 3, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0229 : BasePool := (.leaf ⟨((-2201,
    2420, -4868), (-5332, -1985, 1424), (-1060, 4960, 2945)), 3, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0230 : BasePool := (.node gPool2p18_pool18Part0228
    gPool2p18_pool18Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0231 : BasePool := (.leaf ⟨((-5815, 760, 80), (136, 425,
    5848), (752, 5800, -439)), 3, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0232 : BasePool := (.leaf ⟨((-3455, 3260,
    -3440), (-1636, 3175, 4652), (4448, 3700, -961)), 3, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0233 : BasePool := (.node gPool2p18_pool18Part0231
    gPool2p18_pool18Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0234 : BasePool := (.node gPool2p18_pool18Part0230
    gPool2p18_pool18Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0235 : BasePool := (.node gPool2p18_pool18Part0227
    gPool2p18_pool18Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0236 : BasePool := (.leaf ⟨((-3647, 4340, 1504), (940,
    2585,
    -5180), (-4496, -2980, -2303)), 3, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0237 : BasePool := (.leaf ⟨((-4279, 1480, 3728), (-3272,
    1865, -4496), (-2320, -5360, -535)), 3, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0238 : BasePool := (.node gPool2p18_pool18Part0236
    gPool2p18_pool18Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0239 : BasePool := (.leaf ⟨((-5719, 1240, 392), (1192,
    5705,
    -656), (-520, -560, -5815)), 3, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0240 : BasePool := (.leaf ⟨((1985, -1040, 5420), (-544,
    5695, 1292), (-5492, -940, 1831)), 3, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0241 : BasePool := (.node gPool2p18_pool18Part0239
    gPool2p18_pool18Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0242 : BasePool := (.node gPool2p18_pool18Part0238
    gPool2p18_pool18Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0243 : BasePool := (.leaf ⟨((-3145, 1360, 4760), (-784,
    -5705, 1112), (4888, -40, 3241)), 3, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0244 : BasePool := (.leaf ⟨((-5735, -1060, -620), (-4,
    -2945, 5072), (-1228, 4960, 2879)), 3, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0245 : BasePool := (.node gPool2p18_pool18Part0243
    gPool2p18_pool18Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0246 : BasePool := (.leaf ⟨((-2585, 3860, 3580), (1684,
    4385, -3512), (-4988, -520, -3041)), 3, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0247 : BasePool := (.leaf ⟨((-1535, 5360, -1820), (-4576,
    -65, 3668), (3332, 2380, 4199)), 3, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0248 : BasePool := (.node gPool2p18_pool18Part0246
    gPool2p18_pool18Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0249 : BasePool := (.node gPool2p18_pool18Part0245
    gPool2p18_pool18Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0250 : BasePool := (.node gPool2p18_pool18Part0242
    gPool2p18_pool18Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0251 : BasePool := (.node gPool2p18_pool18Part0235
    gPool2p18_pool18Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0252 : BasePool := (.node gPool2p18_pool18Part0220
    gPool2p18_pool18Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0253 : BasePool := (.node gPool2p18_pool18Part0189
    gPool2p18_pool18Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0254 : BasePool := (.node gPool2p18_pool18Part0126
    gPool2p18_pool18Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0255 : BasePool := (.leaf ⟨((2303, -5180, -1504), (2980,
    2585, -4340),
    (4496, 940, 3647)), 3, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0256 : BasePool := (.leaf ⟨((5593, 1220, 1276), (-1700,
    4865, 2800), (-476,
    -3040, 4993)), 3, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0257 : BasePool := (.node gPool2p18_pool18Part0255
    gPool2p18_pool18Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0258 : BasePool := (.leaf ⟨((385, 5600, -1700), (2000,
    -1727, -5236),
    (-5500, -236, -2023)), 3, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0259 : BasePool := (.leaf ⟨((-4225, 2992, 2756), (1600,
    -2431, 5092), (3740,
    4420, 935)), 3, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0260 : BasePool := (.node gPool2p18_pool18Part0258
    gPool2p18_pool18Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0261 : BasePool := (.node gPool2p18_pool18Part0257
    gPool2p18_pool18Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0262 : BasePool := (.leaf ⟨((1375, -5644, 808), (-5260,
    -935, 2420),
    (-2200, -1292, -5281)), 3, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0263 : BasePool := (.leaf ⟨((5375, 2212, -784), (-700,
    -359,
    -5812),
    (-2240, 5420, -65)), 3, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0264 : BasePool := (.node gPool2p18_pool18Part0262
    gPool2p18_pool18Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0265 : BasePool := (.leaf ⟨((-4735, -2816, 2012), (-3440,
    3455, -3260),
    (380, -3812, -4441)), 3, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0266 : BasePool := (.leaf ⟨((2215, -4540, 2980), (5380,
    2273, -536), (-740,
    2936, 5023)), 3, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0267 : BasePool := (.node gPool2p18_pool18Part0265
    gPool2p18_pool18Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0268 : BasePool := (.node gPool2p18_pool18Part0264
    gPool2p18_pool18Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0269 : BasePool := (.node gPool2p18_pool18Part0261
    gPool2p18_pool18Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0270 : BasePool := (.leaf ⟨((3895, -4384, 88), (-3040,
    -2615,
    4280), (-3160, -2888, -4009)), 3, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0271 : BasePool := (.leaf ⟨((-4225, 3952, -964), (-4000,
    -4289,
    -52), (-740, 620, 5785)), 3, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0272 : BasePool := (.node gPool2p18_pool18Part0270
    gPool2p18_pool18Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0273 : BasePool := (.leaf ⟨((3415, -3976, 2632), (3640,
    4265,
    1720), (-3080, 632, 4951)), 3, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0274 : BasePool := (.leaf ⟨((-4415, 80, -3860), (2720,
    -4097, -3196),
    (-2740, -4196, 3047)), 3, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0275 : BasePool := (.node gPool2p18_pool18Part0273
    gPool2p18_pool18Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0276 : BasePool := (.node gPool2p18_pool18Part0272
    gPool2p18_pool18Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0277 : BasePool := (.leaf ⟨((-2615, 1160, -5120), (5000,
    -1193, -2824), (-1600, -5624, -457)), 3, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0278 : BasePool := (.leaf ⟨((2585, 364, 5252), (4940,
    1855,
    -2560), (-1820, 5552, 511)), 3, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0279 : BasePool := (.node gPool2p18_pool18Part0277
    gPool2p18_pool18Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0280 : BasePool := (.leaf ⟨((3815, -3740, 2420), (1540,
    4097,
    3904), (-4180, -1904, 3647)), 3, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0281 : BasePool := (.leaf ⟨((5215, -2632, -524), (1720,
    2399, 5068),
    (-2060, -4660, 2905)), 3, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0282 : BasePool := (.node gPool2p18_pool18Part0280
    gPool2p18_pool18Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0283 : BasePool := (.node gPool2p18_pool18Part0279
    gPool2p18_pool18Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0284 : BasePool := (.node gPool2p18_pool18Part0276
    gPool2p18_pool18Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0285 : BasePool := (.node gPool2p18_pool18Part0269
    gPool2p18_pool18Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0286 : BasePool := (.leaf ⟨((3295, -2104,
    4372), (-4840, -1055, 3140), (-340, -5372, -2329)), 3, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0287 : BasePool := (.leaf ⟨((535, 4496, -3728),
    (5360, -1865, -1480), (-2320, -3272, -4279)), 3, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0288 : BasePool := (.node gPool2p18_pool18Part0286
    gPool2p18_pool18Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0289 : BasePool := (.leaf ⟨((-4169, -2992,
    2840), (-1040, -3145, -4840), (3992, -3944, 1705)), 4, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0290 : BasePool := (.leaf ⟨((-2273, 536,
    -5380), (2936, 5023, -740), (4540, -2980, -2215)), 4, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0291 : BasePool := (.node gPool2p18_pool18Part0289
    gPool2p18_pool18Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0292 : BasePool := (.node gPool2p18_pool18Part0288
    gPool2p18_pool18Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0293 : BasePool := (.leaf ⟨((2023, -5236, 1700), (4436,
    2623, 2800), (-3260, 320, 4865)), 4, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0294 : BasePool := (.leaf ⟨((-535,
    4720, -3440), (3568, 2999, 3560), (4624, -1768, -3145)), 4, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0295 : BasePool := (.node gPool2p18_pool18Part0293
    gPool2p18_pool18Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0296 : BasePool := (.leaf ⟨((-2615,
    -1720, -4960), (4792, 1481, -3040), (2144, -5408, 745)), 4, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0297 : BasePool := (.leaf ⟨((2303, -4496,
    2980), (-1504, -3647, -4340), (5180, 940, -2585)), 4, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0298 : BasePool := (.node gPool2p18_pool18Part0296
    gPool2p18_pool18Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0299 : BasePool := (.node gPool2p18_pool18Part0295
    gPool2p18_pool18Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0300 : BasePool := (.node gPool2p18_pool18Part0292
    gPool2p18_pool18Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0301 : BasePool := (.leaf ⟨((-5087, 584, -2860), (2216,
    4513, -3020), (1900, -3700, -4135)), 4, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0302 : BasePool := (.leaf ⟨((-3175, 3700, -3260), (4652,
    961, -3440), (-1636, -4448, -3455)), 4, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0303 : BasePool := (.node gPool2p18_pool18Part0301
    gPool2p18_pool18Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0304 : BasePool := (.leaf ⟨((1055, -3140, 4840), (-3524,
    3545, 3068), (-4568, -3460, -1249)), 4, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0305 : BasePool := (.leaf ⟨((1193, -5000, 2824), (-1160,
    2615, 5120), (-5624, -1600, -457)), 4, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0306 : BasePool := (.node gPool2p18_pool18Part0304
    gPool2p18_pool18Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0307 : BasePool := (.node gPool2p18_pool18Part0303
    gPool2p18_pool18Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0308 : BasePool := (.leaf ⟨((-4327, -980, -3836), (-2380,
    5185, 1360), (3164, 2560, -4223)), 4, 2,
    8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0309 : BasePool := (.leaf ⟨((2329, -340, 5372), (4372,
    -3295, -2104), (3140, 4840, -1055)), 4, 2, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0310 : BasePool := (.node gPool2p18_pool18Part0308
    gPool2p18_pool18Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0311 : BasePool := (.leaf ⟨((2719, -220, 5192), (4708,
    2585,
    -2356), (-2200, 5260, 1375)), 4, 2, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0312 : BasePool := (.leaf ⟨((-2585, 3860, -3580), (1684,
    4385, 3512), (4988, 520, -3041)), 4, 2, 13,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0313 : BasePool := (.node gPool2p18_pool18Part0311
    gPool2p18_pool18Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0314 : BasePool := (.node gPool2p18_pool18Part0310
    gPool2p18_pool18Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0315 : BasePool := (.node gPool2p18_pool18Part0307
    gPool2p18_pool18Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0316 : BasePool := (.node gPool2p18_pool18Part0300
    gPool2p18_pool18Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0317 : BasePool := (.node gPool2p18_pool18Part0285
    gPool2p18_pool18Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0318 : BasePool := (.leaf ⟨((-4097, 3740, 1904), (1540,
    3815,
    -4180), (-3904, -2420, -3647)), 4, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0319 : BasePool := (.leaf ⟨((5185, 1460, -2320), (2516,
    -4505,
    2788), (-1088, -3460, -4609)), 4, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0320 : BasePool := (.node gPool2p18_pool18Part0318
    gPool2p18_pool18Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0321 : BasePool := (.leaf ⟨((-5695, -1040, 940), (-544,
    -1985, -5492), (1292, -5420, 1831)), 4, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0322 : BasePool := (.leaf ⟨((-1631, -3400, -4492),
    (-3592,
    -2975, 3556), (-4340, 3740, -1255)), 4, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0323 : BasePool := (.node gPool2p18_pool18Part0321
    gPool2p18_pool18Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0324 : BasePool := (.node gPool2p18_pool18Part0320
    gPool2p18_pool18Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0325 : BasePool := (.leaf ⟨((5303, -80, -2504),
    (-1360, -5015, -2720), (-2104, 3040, -4553)), 4, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0326 : BasePool := (.leaf ⟨((-1313, 5420, -1816),
    (3860, 2215, 3820), (4216, -340, -4063)), 4, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0327 : BasePool := (.node gPool2p18_pool18Part0325
    gPool2p18_pool18Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0328 : BasePool := (.leaf ⟨((4825, -2740, -1900),
    (2516, 5185, -1088), (2188, 80, 5441)), 4, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0329 : BasePool := (.leaf ⟨((-4385, 3860, -520), (-1684,
    -2585, -4988), (-3512, -3580, 3041)), 4, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0330 : BasePool := (.node gPool2p18_pool18Part0328
    gPool2p18_pool18Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0331 : BasePool := (.node gPool2p18_pool18Part0327
    gPool2p18_pool18Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0332 : BasePool := (.node gPool2p18_pool18Part0324
    gPool2p18_pool18Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0333 : BasePool := (.leaf ⟨((5185,
    -1360, -2380), (-224, 4865, -3268), (2732, 2980, 4249)), 4, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0334 : BasePool := (.leaf ⟨((-3815,
    -1540, -4180), (-1276, -4895, 2968), (-4268, 2840, 2849)), 4, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0335 : BasePool := (.node gPool2p18_pool18Part0333
    gPool2p18_pool18Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0336 : BasePool := (.leaf ⟨((3671, -3560, 2872), (4328,
    3895, -704), (-1480, 2560, 5065)), 4, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0337 : BasePool := (.leaf ⟨((5735,
    -740, -980), (476, -2975, 5032), (-1132, -5000, -2849)), 4, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0338 : BasePool := (.node gPool2p18_pool18Part0336
    gPool2p18_pool18Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0339 : BasePool := (.node gPool2p18_pool18Part0335
    gPool2p18_pool18Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0340 : BasePool := (.leaf ⟨((1055, -1496, 5572), (4760,
    -2975, -1700), (3260, 4828, 679)), 4, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0341 : BasePool := (.leaf ⟨((-2665,
    -1040, -5120), (-1040, -5527, 1664), (-5120, 1664, 2327)), 4, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0342 : BasePool := (.node gPool2p18_pool18Part0340
    gPool2p18_pool18Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0343 : BasePool := (.leaf ⟨((-4865, -2212, -2416),
    (-1220,
    -2791, 5012), (-3040, 4660, 1855)), 4, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0344 : BasePool := (.leaf ⟨((-5185, -2720, 340), (2320,
    -3967, 3644), (-1460, 3356, 4583)), 4, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0345 : BasePool := (.node gPool2p18_pool18Part0343
    gPool2p18_pool18Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0346 : BasePool := (.node gPool2p18_pool18Part0342
    gPool2p18_pool18Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0347 : BasePool := (.node gPool2p18_pool18Part0339
    gPool2p18_pool18Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0348 : BasePool := (.node gPool2p18_pool18Part0332
    gPool2p18_pool18Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0349 : BasePool := (.leaf ⟨((-2585, 4340, -2980), (940,
    3647, 4496), (5180, 1504, -2303)),
    4, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0350 : BasePool := (.leaf ⟨((4505, 1972, 3196), (-2060,
    5471, -472), (-3140, -760, 4895)), 4, 5,
    11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0351 : BasePool := (.node gPool2p18_pool18Part0349
    gPool2p18_pool18Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0352 : BasePool := (.leaf ⟨((-4865, -700, 3200), (-2980,
    -1433, -4844), (1360, -5644, 833)), 4,
    5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0353 : BasePool := (.leaf ⟨((3415, -3640, 3080), (3640,
    -457, -4576), (3080, 4576, 1993)), 4, 5, 12,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0354 : BasePool := (.node gPool2p18_pool18Part0352
    gPool2p18_pool18Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0355 : BasePool := (.node gPool2p18_pool18Part0351
    gPool2p18_pool18Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0356 : BasePool := (.leaf ⟨((1225, -5728, 296), (5600,
    1129,
    -1328), (1240, 560, 5705)), 4,
    5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0357 : BasePool := (.leaf ⟨((5665, 1160, 980), (-1160,
    863,
    5684), (980, -5684, 1063)), 4, 5, 12,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0358 : BasePool := (.node gPool2p18_pool18Part0356
    gPool2p18_pool18Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0359 : BasePool := (.leaf ⟨((2945, -5072, 4), (4960,
    2879,
    -1228), (1060, 620, 5735)), 4, 5, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0360 : BasePool := (.leaf ⟨((5185, 1460, -2320), (-340,
    -4583, -3644), (-2720, 3356, -3967)), 4, 5, 18,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0361 : BasePool := (.node gPool2p18_pool18Part0359
    gPool2p18_pool18Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0362 : BasePool := (.node gPool2p18_pool18Part0358
    gPool2p18_pool18Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0363 : BasePool := (.node gPool2p18_pool18Part0355
    gPool2p18_pool18Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0364 : BasePool := (.leaf ⟨((3145, -4888, -784), (4760,
    3241, -1112), (1360, -40,
    5705)), 4, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0365 : BasePool := (.leaf ⟨((5015, 3040, -80), (2720,
    -4553,
    -2504), (-1360, 2104, -5303)),
    4, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0366 : BasePool := (.node gPool2p18_pool18Part0364
    gPool2p18_pool18Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0367 : BasePool := (.leaf ⟨((-4505, 1892, -3244), (-3740,
    -2719, 3608), (-340, 4840,
    3295)), 4, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0368 : BasePool := (.leaf ⟨((1895, -5372, 1396), (-5540,
    -1921, 128), (340, -1360,
    -5695)), 4, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0369 : BasePool := (.node gPool2p18_pool18Part0367
    gPool2p18_pool18Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0370 : BasePool := (.node gPool2p18_pool18Part0366
    gPool2p18_pool18Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0371 : BasePool := (.leaf ⟨((-2665, 4624, -2432), (-1040,
    -3145, -4840),
    (-5120, -1768, 2249)), 4, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0372 : BasePool := (.leaf ⟨((-2585, 1508, -5044), (-4420,
    2431, 2992),
    (2860, 5120, 65)), 4, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0373 : BasePool := (.node gPool2p18_pool18Part0371
    gPool2p18_pool18Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0374 : BasePool := (.leaf ⟨((-2905, 5068, -524), (-4660,
    -2399, 2632),
    (2060, 1720, 5215)), 4, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0375 : BasePool := (.leaf ⟨((1375, -1396, 5528), (-2740,
    4825, 1900), (-5000,
    -3028, 479)), 4, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0376 : BasePool := (.node gPool2p18_pool18Part0374
    gPool2p18_pool18Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0377 : BasePool := (.node gPool2p18_pool18Part0373
    gPool2p18_pool18Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0378 : BasePool := (.node gPool2p18_pool18Part0370
    gPool2p18_pool18Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0379 : BasePool := (.node gPool2p18_pool18Part0363
    gPool2p18_pool18Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0380 : BasePool := (.node gPool2p18_pool18Part0348
    gPool2p18_pool18Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0381 : BasePool := (.node gPool2p18_pool18Part0317
    gPool2p18_pool18Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0382 : BasePool := (.leaf ⟨((-4385,
    2600, 2900), (-520, 3937, -4316), (-3860, -3484, -2713)), 4, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0383 : BasePool := (.leaf ⟨((-1985, 1424,
    -5332), (4960, 2945, -1060), (2420, -4868, -2201)), 4, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0384 : BasePool := (.node gPool2p18_pool18Part0382
    gPool2p18_pool18Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0385 : BasePool := (.leaf ⟨((-5215,
    -1160, -2420), (-2680, 2527, 4564), (140, 5164, -2777)), 4, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0386 : BasePool := (.leaf ⟨((-5175, 0,
    -2760), (-2208, -3519, 4140), (-1656, 4692, 3105)), 0, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0387 : BasePool := (.node gPool2p18_pool18Part0385
    gPool2p18_pool18Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0388 : BasePool := (.node gPool2p18_pool18Part0384
    gPool2p18_pool18Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0389 : BasePool := (.leaf ⟨((-5175, -1656, -2208), (2760,
    -3105, -4140), (0, -4692, 3519)), 0, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0390 : BasePool := (.leaf ⟨((935,
    -3740, 4420), (-340, -4505, -3740), (5780, 340, -935)), 4, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0391 : BasePool := (.node gPool2p18_pool18Part0389
    gPool2p18_pool18Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0392 : BasePool := (.leaf ⟨((3315,
    1530, 4590), (-1530, -4947, 2754), (4590, -2754, -2397)), 0, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0393 : BasePool := (.leaf ⟨((45, -2490,
    5310), (-1710, -5085, -2370), (5610, -1530, -765)), 0, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0394 : BasePool := (.node gPool2p18_pool18Part0392
    gPool2p18_pool18Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0395 : BasePool := (.node gPool2p18_pool18Part0391
    gPool2p18_pool18Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0396 : BasePool := (.node gPool2p18_pool18Part0388
    gPool2p18_pool18Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0397 : BasePool := (.leaf ⟨((-3383, 4760, -544), (3944,
    3145, 2992), (2720, 1360, -5015)), 4, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0398 : BasePool := (.leaf ⟨((-1055, -3560, 4540), (4760,
    -3145, -1360), (3260, 3440, 3455)), 1, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0399 : BasePool := (.node gPool2p18_pool18Part0397
    gPool2p18_pool18Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0400 : BasePool := (.leaf ⟨((865, 5540, -1720), (-4580,
    -415, -3640), (-3560, 1880, 4265)), 4, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0401 : BasePool := (.leaf ⟨((-3645, 4302, 1614), (-4590,
    -3315, -1530), (-210, -2214, 5427)), 0, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0402 : BasePool := (.node gPool2p18_pool18Part0400
    gPool2p18_pool18Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0403 : BasePool := (.node gPool2p18_pool18Part0399
    gPool2p18_pool18Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0404 : BasePool := (.leaf ⟨((-3645, 4590, 210), (1290,
    765,
    5670), (4410, 3570, -1485)), 0, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0405 : BasePool := (.leaf ⟨((-5215, 2060, -1720), (-2420,
    -1985, 4960), (1160, 5120, 2615)), 1, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0406 : BasePool := (.node gPool2p18_pool18Part0404
    gPool2p18_pool18Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0407 : BasePool := (.leaf ⟨((-4385, -2900, 2600), (-1900,
    -1825, -5240), (3400, -4760, 425)), 2, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0408 : BasePool := (.leaf ⟨((385, 3460, -4720), (380,
    -4735,
    -3440), (-5840, -80, -535)), 2, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0409 : BasePool := (.node gPool2p18_pool18Part0407
    gPool2p18_pool18Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0410 : BasePool := (.node gPool2p18_pool18Part0406
    gPool2p18_pool18Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0411 : BasePool := (.node gPool2p18_pool18Part0403
    gPool2p18_pool18Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0412 : BasePool := (.node gPool2p18_pool18Part0396
    gPool2p18_pool18Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0413 : BasePool := (.leaf ⟨((-2335, -5380, 40), (-3460,
    1535, 4480), (-4120, 1760,
    -3785)), 2, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0414 : BasePool := (.leaf ⟨((65, 2380, -5360), (1460,
    5185,
    2320), (5680, -1360, -535)),
    4, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0415 : BasePool := (.node gPool2p18_pool18Part0413
    gPool2p18_pool18Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0416 : BasePool := (.leaf ⟨((-65, 1460, -5680), (-2380,
    5185, 1360), (5360, 2320, 535)), 4,
    0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0417 : BasePool := (.leaf ⟨((1155, 3366, 4662), (-3690,
    -3213, 3234), (4410, -3570, 1485)), 0, 6, 2,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0418 : BasePool := (.node gPool2p18_pool18Part0416
    gPool2p18_pool18Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0419 : BasePool := (.node gPool2p18_pool18Part0415
    gPool2p18_pool18Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0420 : BasePool := (.leaf ⟨((675, 5490, -1950), (4650,
    675,
    3510), (3510, -1950, -4275)), 0,
    0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0421 : BasePool := (.leaf ⟨((-5185, -1360, -2380), (-80,
    -5015, 3040), (-2740, 2720, 4415)), 1, 0, 2,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0422 : BasePool := (.node gPool2p18_pool18Part0420
    gPool2p18_pool18Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0423 : BasePool := (.leaf ⟨((1535, 80, 5660), (5360,
    1865,
    -1480), (-1820, 5560, 415)), 1, 0, 13,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0424 : BasePool := (.leaf ⟨((-2585, 2860, -4420), (1820,
    -4135, -3740), (-4940, -3020, 935)), 2, 0, 1,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0425 : BasePool := (.node gPool2p18_pool18Part0423
    gPool2p18_pool18Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0426 : BasePool := (.node gPool2p18_pool18Part0422
    gPool2p18_pool18Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0427 : BasePool := (.node gPool2p18_pool18Part0419
    gPool2p18_pool18Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0428 : BasePool := (.leaf ⟨((-4135, 3740, -1820), (3020,
    935, -4940), (-2860, -4420,
    -2585)), 2, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0429 : BasePool := (.leaf ⟨((2615, -3400, 4000), (5000,
    2975, -740), (-1600, 3740, 4225)),
    2, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0430 : BasePool := (.node gPool2p18_pool18Part0428
    gPool2p18_pool18Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0431 : BasePool := (.leaf ⟨((-3745, 4340, 1240), (4340,
    3905, -560), (-1240, 560, -5705)),
    2, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0432 : BasePool := (.leaf ⟨((-385, -1700, -5600), (-4900,
    -2975, 1240), (-3200, 4760, -1225)), 4,
    0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0433 : BasePool := (.node gPool2p18_pool18Part0431
    gPool2p18_pool18Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0434 : BasePool := (.node gPool2p18_pool18Part0430
    gPool2p18_pool18Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0435 : BasePool := (.leaf ⟨((4797, -2754, 1950), (3330,
    3315, -3510), (546, 3978,
    4275)), 0, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0436 : BasePool := (.leaf ⟨((-2205, -3990, 3690), (-426,
    -3843, -4410), (5418, -1926,
    1155)), 0, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0437 : BasePool := (.node gPool2p18_pool18Part0435
    gPool2p18_pool18Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0438 : BasePool := (.leaf ⟨((4461, 3798, 270), (3402,
    -3789,
    -2910), (-1710, 2370,
    -5085)), 0, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0439 : BasePool := (.leaf ⟨((-4557, -126, -3690), (3150,
    2925, -3990), (1926, -5082,
    -2205)), 0, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0440 : BasePool := (.node gPool2p18_pool18Part0438
    gPool2p18_pool18Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0441 : BasePool := (.node gPool2p18_pool18Part0437
    gPool2p18_pool18Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0442 : BasePool := (.node gPool2p18_pool18Part0434
    gPool2p18_pool18Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0443 : BasePool := (.node gPool2p18_pool18Part0427
    gPool2p18_pool18Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0444 : BasePool := (.node gPool2p18_pool18Part0412
    gPool2p18_pool18Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0445 : BasePool := (.leaf ⟨((-765, -3570, 4590),
    (654, -4653, -3510), (5778, 54, 1005)), 0, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0446 : BasePool := (.leaf ⟨((-5859, -162, -210), (-162,
    -1491, 5670), (-210, 5670, 1485)), 0, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0447 : BasePool := (.node gPool2p18_pool18Part0445
    gPool2p18_pool18Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0448 : BasePool := (.leaf ⟨((-1683, 4806, -2910),
    (-1530, -3315, -4590), (-5406, -558, 2205)), 0, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0449 : BasePool := (.leaf ⟨((-627, -4230, 4014),
    (5814, -765, 102), (450, 3990, 4275)), 0, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0450 : BasePool := (.node gPool2p18_pool18Part0448
    gPool2p18_pool18Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0451 : BasePool := (.node gPool2p18_pool18Part0447
    gPool2p18_pool18Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0452 : BasePool := (.leaf ⟨((-4221, 3690,
    1722), (3690, 4515, -630), (-1722, 630, -5571)), 0, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0453 : BasePool := (.leaf ⟨((3843, 4410, -426),
    (-1926, 1155, -5418), (-3990, 3690, 2205)), 0, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0454 : BasePool := (.node gPool2p18_pool18Part0452
    gPool2p18_pool18Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0455 : BasePool := (.leaf ⟨((-675, -1614,
    5598), (1950, -5373, -1314), (5490, 1710, 1155)), 0, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0456 : BasePool := (.leaf ⟨((-5085, 2370,
    -1710), (2910, 3789, -3402), (-270, -3798, -4461)), 0, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0457 : BasePool := (.node gPool2p18_pool18Part0455
    gPool2p18_pool18Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0458 : BasePool := (.node gPool2p18_pool18Part0454
    gPool2p18_pool18Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0459 : BasePool := (.node gPool2p18_pool18Part0451
    gPool2p18_pool18Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0460 : BasePool := (.leaf ⟨((-5715, -870, -990), (870,
    819,
    -5742), (990, -5742, -669)), 0, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0461 : BasePool := (.leaf ⟨((-4995, -3006, -642), (-990,
    2733, -5094), (2910, -4230, -2835)), 0, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0462 : BasePool := (.node gPool2p18_pool18Part0460
    gPool2p18_pool18Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0463 : BasePool := (.leaf ⟨((-1965, -4014, -3798), (3330,
    -4077, 2586), (-4410, -1290, 3645)), 0, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0464 : BasePool := (.leaf ⟨((-4385, 520, -3860), (3512,
    3041, -3580), (1684, -4988, -2585)), 1, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0465 : BasePool := (.node gPool2p18_pool18Part0463
    gPool2p18_pool18Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0466 : BasePool := (.node gPool2p18_pool18Part0462
    gPool2p18_pool18Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0467 : BasePool := (.leaf ⟨((3745, -4340, 1240), (1612,
    2791, 4900), (-4216, -2788, 2975)), 1, 1,
    13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0468 : BasePool := (.leaf ⟨((-1601, -1568, -5420),
    (-2480,
    -4865, 2140), (-5068, 2876, 665)), 1, 1, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0469 : BasePool := (.node gPool2p18_pool18Part0467
    gPool2p18_pool18Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0470 : BasePool := (.leaf ⟨((679, -1700, 5572), (-4828,
    2975, 1496), (-3260, -4760, -1055)), 1, 2,
    3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0471 : BasePool := (.leaf ⟨((-4169, -1040, -3992),
    (-2992,
    -3145, 3944), (-2840, 4840, 1705)), 1, 2, 7,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0472 : BasePool := (.node gPool2p18_pool18Part0470
    gPool2p18_pool18Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0473 : BasePool := (.node gPool2p18_pool18Part0469
    gPool2p18_pool18Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0474 : BasePool := (.node gPool2p18_pool18Part0466
    gPool2p18_pool18Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0475 : BasePool := (.node gPool2p18_pool18Part0459
    gPool2p18_pool18Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0476 : BasePool := (.leaf ⟨((-641, -3140, 4912), (2788,
    -4505, -2516),
    (5120, 2060, 1985)), 1, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0477 : BasePool := (.leaf ⟨((5719, 520, 1192), (-392,
    5815,
    -656), (-1240,
    560, 5705)), 1, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0478 : BasePool := (.node gPool2p18_pool18Part0476
    gPool2p18_pool18Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0479 : BasePool := (.leaf ⟨((5015, -1360, 2720), (-2896,
    -535, 5072), (-928,
    -5680, -1129)), 1, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0480 : BasePool := (.leaf ⟨((2975, 4760, 1700), (-1496,
    -1055, 5572), (4828,
    -3260, 679)), 1, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0481 : BasePool := (.node gPool2p18_pool18Part0479
    gPool2p18_pool18Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0482 : BasePool := (.node gPool2p18_pool18Part0478
    gPool2p18_pool18Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0483 : BasePool := (.leaf ⟨((-3455, 4708, 544), (-4540,
    -3481, 1292),
    (1360, 340, 5695)), 1, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0484 : BasePool := (.leaf ⟨((-5735, -980, -740), (-140,
    4033, -4256), (1220,
    -4144, -3967)), 1, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0485 : BasePool := (.node gPool2p18_pool18Part0483
    gPool2p18_pool18Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0486 : BasePool := (.leaf ⟨((2665, 3472, 3904), (-4720,
    3479, 128),
    (-2240, -3200, 4375)), 1, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0487 : BasePool := (.leaf ⟨((-4135, -3700, -1900), (1900,
    703, -5504),
    (3700, -4496, 703)), 1, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0488 : BasePool := (.node gPool2p18_pool18Part0486
    gPool2p18_pool18Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0489 : BasePool := (.node gPool2p18_pool18Part0485
    gPool2p18_pool18Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0490 : BasePool := (.node gPool2p18_pool18Part0482
    gPool2p18_pool18Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0491 : BasePool := (.leaf ⟨((1375, 2740, 5000),
    (4916, -3175, 388), (2888, 4100, -3041)), 2, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0492 : BasePool := (.leaf ⟨((-425, 760, -5800), (-5576,
    1705, 632), (1768, 5560, 599)), 2, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0493 : BasePool := (.node gPool2p18_pool18Part0491
    gPool2p18_pool18Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0494 : BasePool := (.leaf ⟨((2465, -952, 5236), (5320,
    289, -2452), (140, 5780, 985)), 2, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0495 : BasePool := (.leaf ⟨((2839, 4352, 2720), (5120,
    -2615,
    -1160), (352, 2936, -5065)), 4, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0496 : BasePool := (.node gPool2p18_pool18Part0494
    gPool2p18_pool18Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0497 : BasePool := (.node gPool2p18_pool18Part0493
    gPool2p18_pool18Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0498 : BasePool := (.leaf ⟨((5537, -1484, 1240),
    (-884, -5287, -2380), (1720, 2060, -5215)), 4, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0499 : BasePool := (.leaf ⟨((4825, -700, 3260), (-1052,
    -5761, 320), (3164, -848, -4865)), 4, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0500 : BasePool := (.node gPool2p18_pool18Part0498
    gPool2p18_pool18Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0501 : BasePool := (.leaf ⟨((3145, -1360, 4760),
    (-4496, -3145, 2072), (2072, -4760, -2729)), 4, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0502 : BasePool := (.leaf ⟨((-1825, -4760, -2900),
    (1624, 2465, -5068), (5332, -2380, 551)), 4, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0503 : BasePool := (.node gPool2p18_pool18Part0501
    gPool2p18_pool18Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0504 : BasePool := (.node gPool2p18_pool18Part0500
    gPool2p18_pool18Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0505 : BasePool := (.node gPool2p18_pool18Part0497
    gPool2p18_pool18Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0506 : BasePool := (.node gPool2p18_pool18Part0490
    gPool2p18_pool18Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0507 : BasePool := (.node gPool2p18_pool18Part0475
    gPool2p18_pool18Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0508 : BasePool := (.node gPool2p18_pool18Part0444
    gPool2p18_pool18Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0509 : BasePool := (.node gPool2p18_pool18Part0381
    gPool2p18_pool18Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18Part0510 : BasePool := (.node gPool2p18_pool18Part0254
    gPool2p18_pool18Part0509)

/-- Generated certificate root. -/
noncomputable def pool18 : BasePool := gPool2p18_pool18Part0510

theorem pool18_ok : poolValid 17 23 dirs17 dirs23 pool18 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
