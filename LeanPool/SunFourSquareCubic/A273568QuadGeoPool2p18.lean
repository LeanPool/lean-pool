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
noncomputable abbrev gPool2p18_pool18_part_0000 : BasePool := (.leaf ⟨((3645, 3798, 2586), (-4410,
    1965, 3330), (1290, -4014, 4077)), 0, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0001 : BasePool := (.leaf ⟨((4385, -340, 3880), (1580,
    -5185,
    -2240), (3560, 2720, -3785)), 2, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0002 : BasePool := (.node gPool2p18_pool18_part_0000
    gPool2p18_pool18_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0003 : BasePool := (.leaf ⟨((2905, -3740, -3460), (2060,
    4505,
    -3140), (4660, 340, 3545)), 2, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0004 : BasePool := (.leaf ⟨((-1855, 3040, -4660), (2560,
    -3895, -3560),
    (-4940, -3160, -95)), 3, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0005 : BasePool := (.node gPool2p18_pool18_part_0003
    gPool2p18_pool18_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0006 : BasePool := (.node gPool2p18_pool18_part_0002
    gPool2p18_pool18_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0007 : BasePool := (.leaf ⟨((-1705, 760, -5560), (2840,
    -4895, -1540), (-4840, -3140, 1055)), 3, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0008 : BasePool := (.leaf ⟨((2335, -3460, 4120), (5380,
    1535, -1760), (-40, 4480, 3785)), 3, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0009 : BasePool := (.node gPool2p18_pool18_part_0007
    gPool2p18_pool18_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0010 : BasePool := (.leaf ⟨((-4461, 3402, 1710), (3798,
    3789, 2370), (270, 2910, -5085)), 0, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0011 : BasePool := (.leaf ⟨((-1965, 5310, 1530), (-2142,
    765,
    -5406), (-5094, -2370, 1683)), 0, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0012 : BasePool := (.node gPool2p18_pool18_part_0010
    gPool2p18_pool18_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0013 : BasePool := (.node gPool2p18_pool18_part_0009
    gPool2p18_pool18_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0014 : BasePool := (.node gPool2p18_pool18_part_0006
    gPool2p18_pool18_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0015 : BasePool := (.leaf ⟨((5325, 990,
    2250), (558, -5715, 1194), (2394, -870, -5283)), 0, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0016 : BasePool := (.leaf ⟨((-4275, 3990, -450),
    (-3882, -4275, -1026), (-1026, -450, 5757)), 0, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0017 : BasePool := (.node gPool2p18_pool18_part_0015
    gPool2p18_pool18_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0018 : BasePool := (.leaf ⟨((5379, 270,
    2322), (-270, -5715, 1290), (2322, -1290, -5229)), 0, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0019 : BasePool := (.leaf ⟨((3411, 4590, 1302),
    (4770, -3315, -810), (102, 1530, -5661)), 0, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0020 : BasePool := (.node gPool2p18_pool18_part_0018
    gPool2p18_pool18_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0021 : BasePool := (.node gPool2p18_pool18_part_0017
    gPool2p18_pool18_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0022 : BasePool := (.leaf ⟨((-4653, 3570,
    54), (-654, -765, -5778), (-3510, -4590, 1005)), 0, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0023 : BasePool := (.leaf ⟨((3651, -4230, 1782),
    (810, 2835, 5070), (-4518, -2910, 2349)), 0, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0024 : BasePool := (.node gPool2p18_pool18_part_0022
    gPool2p18_pool18_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0025 : BasePool := (.leaf ⟨((5571, 630, 1722),
    (630, 4515, -3690), (-1722, 3690, 4221)), 0, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0026 : BasePool := (.leaf ⟨((5325, 990, -2250), (558,
    -5715, -1194), (-2394, 870, -5283)), 0, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0027 : BasePool := (.node gPool2p18_pool18_part_0025
    gPool2p18_pool18_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0028 : BasePool := (.node gPool2p18_pool18_part_0024
    gPool2p18_pool18_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0029 : BasePool := (.node gPool2p18_pool18_part_0021
    gPool2p18_pool18_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0030 : BasePool := (.node gPool2p18_pool18_part_0014
    gPool2p18_pool18_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0031 : BasePool := (.leaf ⟨((4029, 1530, 3978), (-2790,
    5085, 870), (-3222, -2490, 4221)), 0, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0032 : BasePool := (.leaf ⟨((-5661, -1530, -102), (630,
    -1965, -5490), (1398, -5310, 2061)), 0, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0033 : BasePool := (.node gPool2p18_pool18_part_0031
    gPool2p18_pool18_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0034 : BasePool := (.leaf ⟨((-1683, 5610, -306), (-1194,
    -45, 5742), (5490, 1710, 1155)), 0, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0035 : BasePool := (.leaf ⟨((-1965, 5490, -630), (-5310,
    -2061, -1398), (-1530, 102, 5661)), 0, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0036 : BasePool := (.node gPool2p18_pool18_part_0034
    gPool2p18_pool18_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0037 : BasePool := (.node gPool2p18_pool18_part_0033
    gPool2p18_pool18_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0038 : BasePool := (.leaf ⟨((-2835, -2394, -4542), (5130,
    -1533, -2394), (-210, -5130, 2835)), 0, 5, 7,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0039 : BasePool := (.leaf ⟨((2835, -642, 5094), (2910,
    4995,
    -990), (-4230, 3006, 2733)), 0, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0040 : BasePool := (.node gPool2p18_pool18_part_0038
    gPool2p18_pool18_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0041 : BasePool := (.leaf ⟨((3315, 1530, 4590), (3510,
    3069,
    -3558), (-3330, 4758, 819)), 0, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0042 : BasePool := (.leaf ⟨((3315, -2754, 3978), (3330,
    4797, 546), (-3510, 1950, 4275)), 0, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0043 : BasePool := (.node gPool2p18_pool18_part_0041
    gPool2p18_pool18_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0044 : BasePool := (.node gPool2p18_pool18_part_0040
    gPool2p18_pool18_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0045 : BasePool := (.node gPool2p18_pool18_part_0037
    gPool2p18_pool18_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0046 : BasePool := (.leaf ⟨((3315, -3978, 2754), (-810,
    2835, 5070), (-4770, -3246, 1053)),
    0, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0047 : BasePool := (.leaf ⟨((-4125, 3906, -1458), (4050,
    3267, -2706), (-990, -2910, -4995)), 0, 6,
    7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0048 : BasePool := (.node gPool2p18_pool18_part_0046
    gPool2p18_pool18_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0049 : BasePool := (.leaf ⟨((-1005, 5778, -54), (4590,
    765,
    -3570), (-3510, -654, -4653)), 0, 6,
    11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0050 : BasePool := (.leaf ⟨((-1965, 4410, -3330), (2790,
    -2259, -4638), (-4770, -3138, -1341)), 0, 6,
    11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0051 : BasePool := (.node gPool2p18_pool18_part_0049
    gPool2p18_pool18_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0052 : BasePool := (.node gPool2p18_pool18_part_0048
    gPool2p18_pool18_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0053 : BasePool := (.leaf ⟨((5805, 654, -522), (210,
    2403,
    5346), (810, -5310, 2355)),
    0, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0054 : BasePool := (.leaf ⟨((-4077, 4014, -1290), (3330,
    1965, -4410), (-2586, -3798, -3645)), 0,
    1, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0055 : BasePool := (.node gPool2p18_pool18_part_0053
    gPool2p18_pool18_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0056 : BasePool := (.leaf ⟨((5379, 2322, -270), (2322,
    -5229, 1290), (270, -1290, -5715)), 0,
    1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0057 : BasePool := (.leaf ⟨((-3069, 3558, -3510), (4758,
    819, -3330), (-1530, -4590, -3315)), 0, 1,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0058 : BasePool := (.node gPool2p18_pool18_part_0056
    gPool2p18_pool18_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0059 : BasePool := (.node gPool2p18_pool18_part_0055
    gPool2p18_pool18_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0060 : BasePool := (.node gPool2p18_pool18_part_0052
    gPool2p18_pool18_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0061 : BasePool := (.node gPool2p18_pool18_part_0045
    gPool2p18_pool18_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0062 : BasePool := (.node gPool2p18_pool18_part_0030
    gPool2p18_pool18_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0063 : BasePool := (.leaf ⟨((-4995, 2910, 990), (-642,
    -2835,
    5094), (3006, 4230, 2733)), 0, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0064 : BasePool := (.leaf ⟨((1683, 1530, 5406), (4806,
    -3315, -558),
    (2910, 4590, -2205)), 0, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0065 : BasePool := (.node gPool2p18_pool18_part_0063
    gPool2p18_pool18_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0066 : BasePool := (.leaf ⟨((-5859, 210, 162), (210,
    1485,
    5670),
    (162, 5670, -1491)), 0, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0067 : BasePool := (.leaf ⟨((4275, 2490, 3150), (-2922,
    5085, -54), (-2754,
    -1530, 4947)), 0, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0068 : BasePool := (.node gPool2p18_pool18_part_0066
    gPool2p18_pool18_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0069 : BasePool := (.node gPool2p18_pool18_part_0065
    gPool2p18_pool18_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0070 : BasePool := (.leaf ⟨((-4275, 3990, 450), (-3882,
    -4275,
    1026), (1026, 450, 5757)), 0, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0071 : BasePool := (.leaf ⟨((2835, -810, 5070), (-3978,
    3315, 2754),
    (-3246, -4770, 1053)), 0, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0072 : BasePool := (.node gPool2p18_pool18_part_0070
    gPool2p18_pool18_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0073 : BasePool := (.leaf ⟨((4515, -2718, -2574), (-1710,
    -5085,
    2370), (-3330, -1074, -4707)), 0, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0074 : BasePool := (.leaf ⟨((-2729, -2072, -4760),
    (-4760,
    3145,
    1360), (2072, 4496, -3145)), 1, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0075 : BasePool := (.node gPool2p18_pool18_part_0073
    gPool2p18_pool18_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0076 : BasePool := (.node gPool2p18_pool18_part_0072
    gPool2p18_pool18_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0077 : BasePool := (.node gPool2p18_pool18_part_0069
    gPool2p18_pool18_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0078 : BasePool := (.leaf ⟨((-3553, 1496,
    -4420), (-4504, 353, 3740), (1220, 5660, 935)), 1, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0079 : BasePool := (.leaf ⟨((-4993, 476, -3040),
    (-1276, -5593, 1220), (-2800, 1700, 4865)), 1, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0080 : BasePool := (.node gPool2p18_pool18_part_0078
    gPool2p18_pool18_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0081 : BasePool := (.leaf ⟨((3937, 4216, 1060),
    (4184, -4063, 620), (1180, 340, -5735)), 1, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0082 : BasePool := (.leaf ⟨((-3481, 1292, -4540), (-340,
    -5695, -1360), (-4708, -544, 3455)), 1, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0083 : BasePool := (.node gPool2p18_pool18_part_0081
    gPool2p18_pool18_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0084 : BasePool := (.node gPool2p18_pool18_part_0080
    gPool2p18_pool18_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0085 : BasePool := (.leaf ⟨((-4169, -3992,
    -1040), (2840, -1705, -4840), (2992, -3944, 3145)), 1, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0086 : BasePool := (.leaf ⟨((1631, -3592, 4340),
    (3400, -2975, -3740), (4492, 3556, 1255)), 1, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0087 : BasePool := (.node gPool2p18_pool18_part_0085
    gPool2p18_pool18_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0088 : BasePool := (.leaf ⟨((-3913, 4016,
    -1720), (-2416, -3913, -3640), (-3640, -1720, 4265)), 1, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0089 : BasePool := (.leaf ⟨((3415, -3080,
    3640), (2632, 4951, 1720), (-3976, 632, 4265)), 1, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0090 : BasePool := (.node gPool2p18_pool18_part_0088
    gPool2p18_pool18_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0091 : BasePool := (.node gPool2p18_pool18_part_0087
    gPool2p18_pool18_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0092 : BasePool := (.node gPool2p18_pool18_part_0084
    gPool2p18_pool18_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0093 : BasePool := (.node gPool2p18_pool18_part_0077
    gPool2p18_pool18_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0094 : BasePool := (.leaf ⟨((415, -4580, 3640), (4828,
    2329,
    2380), (-3304, 2828, 3935)), 1, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0095 : BasePool := (.leaf ⟨((95, 3560, -4660), (5848,
    289,
    340), (436, -4652, -3545)), 1, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0096 : BasePool := (.node gPool2p18_pool18_part_0094
    gPool2p18_pool18_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0097 : BasePool := (.leaf ⟨((5015, 2720, -1360), (928,
    1129,
    5680), (2896, -5072, 535)), 1, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0098 : BasePool := (.leaf ⟨((4097,
    -2404, 3440), (3196, 4903, -380), (-2720, 2140, 4735)), 1, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0099 : BasePool := (.node gPool2p18_pool18_part_0097
    gPool2p18_pool18_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0100 : BasePool := (.node gPool2p18_pool18_part_0096
    gPool2p18_pool18_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0101 : BasePool := (.leaf ⟨((-2975, 4900, 1240), (4828,
    2329, 2380), (1496, 2228, -5215)), 1, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0102 : BasePool := (.leaf ⟨((3145, -3440, -3560), (-2992,
    -4681, 1880), (-3944, 808, -4265)), 1, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0103 : BasePool := (.node gPool2p18_pool18_part_0101
    gPool2p18_pool18_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0104 : BasePool := (.leaf ⟨((-2377, 5360, -136), (4400,
    1865, -3400), (-3064, -1480, -4777)), 1, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0105 : BasePool := (.leaf ⟨((5569, 340, -1808), (-908,
    -4505, -3644), (-1600, 3740, -4225)), 1, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0106 : BasePool := (.node gPool2p18_pool18_part_0104
    gPool2p18_pool18_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0107 : BasePool := (.node gPool2p18_pool18_part_0103
    gPool2p18_pool18_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0108 : BasePool := (.node gPool2p18_pool18_part_0100
    gPool2p18_pool18_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0109 : BasePool := (.leaf ⟨((1975, -4760, 2800), (-5096,
    -425, 2872), (-2128, -3400, -4279)), 1, 2,
    3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0110 : BasePool := (.leaf ⟨((-5209, 1820, 1988), (-2212,
    -415, -5416), (-1540, -5560, 1055)), 1, 2, 6,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0111 : BasePool := (.node gPool2p18_pool18_part_0109
    gPool2p18_pool18_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0112 : BasePool := (.leaf ⟨((5785, -740, -620), (-964,
    -4225, -3952), (52, 4000, -4289)), 1, 2, 7,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0113 : BasePool := (.leaf ⟨((-4417, 2480, -2956), (-3200,
    -4865, 700), (-2156, 2140, 5017)), 1, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0114 : BasePool := (.node gPool2p18_pool18_part_0112
    gPool2p18_pool18_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0115 : BasePool := (.node gPool2p18_pool18_part_0111
    gPool2p18_pool18_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0116 : BasePool := (.leaf ⟨((3169, 1180, 4792), (4708,
    985,
    -3356), (-1480, 5660, -415)), 1, 2, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0117 : BasePool := (.leaf ⟨((-4961, -3080, -548), (-952,
    2465, -5236), (2980, -4340, -2585)), 1, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0118 : BasePool := (.node gPool2p18_pool18_part_0116
    gPool2p18_pool18_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0119 : BasePool := (.leaf ⟨((4895, -472, -3196), (760,
    -5471, 1972), (-3140, -2060, -4505)), 1, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0120 : BasePool := (.leaf ⟨((-5785, 884, -388), (940,
    5695,
    -1040), (220, -1088, -5759)), 1, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0121 : BasePool := (.node gPool2p18_pool18_part_0119
    gPool2p18_pool18_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0122 : BasePool := (.node gPool2p18_pool18_part_0118
    gPool2p18_pool18_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0123 : BasePool := (.node gPool2p18_pool18_part_0115
    gPool2p18_pool18_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0124 : BasePool := (.node gPool2p18_pool18_part_0108
    gPool2p18_pool18_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0125 : BasePool := (.node gPool2p18_pool18_part_0093
    gPool2p18_pool18_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0126 : BasePool := (.node gPool2p18_pool18_part_0062
    gPool2p18_pool18_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0127 : BasePool := (.leaf ⟨((-3425, 2776, 3868), (760,
    -4385, 3820),
    (4700, 2732, 2201)), 1, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0128 : BasePool := (.leaf ⟨((5735, -844, -892), (340,
    5185,
    -2720), (1180,
    2608, 5119)), 1, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0129 : BasePool := (.node gPool2p18_pool18_part_0127
    gPool2p18_pool18_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0130 : BasePool := (.leaf ⟨((-5185, -1360, -2380), (2560,
    -4223, -3164),
    (-980, -3836, 4327)), 1, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0131 : BasePool := (.leaf ⟨((2465, -2380, 4760), (-4340,
    2137, 3316),
    (-3080, -4916, -863)), 1, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0132 : BasePool := (.node gPool2p18_pool18_part_0130
    gPool2p18_pool18_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0133 : BasePool := (.node gPool2p18_pool18_part_0129
    gPool2p18_pool18_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0134 : BasePool := (.leaf ⟨((-2135, 2200, -5000), (-1240,
    5033, 2744), (5320, 2056, -1367)), 1, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0135 : BasePool := (.leaf ⟨((3785, -4312, -1216), (3880,
    2359,
    3712), (-2240, -3200, 4375)), 1, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0136 : BasePool := (.node gPool2p18_pool18_part_0134
    gPool2p18_pool18_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0137 : BasePool := (.leaf ⟨((-5185, 1088, 2516), (-2320,
    -4609, -2788), (1460, -3460, 4505)), 1, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0138 : BasePool := (.leaf ⟨((5735, -340, -1180), (620,
    -4063,
    4184), (-1060, -4216, -3937)), 1, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0139 : BasePool := (.node gPool2p18_pool18_part_0137
    gPool2p18_pool18_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0140 : BasePool := (.node gPool2p18_pool18_part_0136
    gPool2p18_pool18_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0141 : BasePool := (.node gPool2p18_pool18_part_0133
    gPool2p18_pool18_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0142 : BasePool := (.leaf ⟨((3785, 4352,
    1064), (4480, -3689, -848), (40, 1360, -5705)), 1, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0143 : BasePool := (.leaf ⟨((-2585, 2980, -4340),
    (-5180, -2303, 1504), (-940, 4496, 3647)), 1, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0144 : BasePool := (.node gPool2p18_pool18_part_0142
    gPool2p18_pool18_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0145 : BasePool := (.leaf ⟨((4385, -520, 3860),
    (-2600, 3937, 3484), (-2900, -4316, 2713)), 1, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0146 : BasePool := (.leaf ⟨((5665, 616, -1388), (1160,
    -5215, 2420), (-980, -2612, -5159)), 1, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0147 : BasePool := (.node gPool2p18_pool18_part_0145
    gPool2p18_pool18_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0148 : BasePool := (.node gPool2p18_pool18_part_0144
    gPool2p18_pool18_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0149 : BasePool := (.leaf ⟨((3785, -40,
    -4480), (3880, -2903, 3304), (-2240, -5096, -1847)), 1, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0150 : BasePool := (.leaf ⟨((1831, -1292,
    5420), (-940, -5695, -1040), (5492, -544, -1985)), 2, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0151 : BasePool := (.node gPool2p18_pool18_part_0149
    gPool2p18_pool18_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0152 : BasePool := (.leaf ⟨((-2377, -136,
    -5360), (3064, 4777, -1480), (4400, -3400, -1865)), 2, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0153 : BasePool := (.leaf ⟨((961, -4652, 3440),
    (-3700, -3175, -3260), (4448, -1636, -3455)), 2, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0154 : BasePool := (.node gPool2p18_pool18_part_0152
    gPool2p18_pool18_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0155 : BasePool := (.node gPool2p18_pool18_part_0151
    gPool2p18_pool18_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0156 : BasePool := (.node gPool2p18_pool18_part_0148
    gPool2p18_pool18_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0157 : BasePool := (.node gPool2p18_pool18_part_0141
    gPool2p18_pool18_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0158 : BasePool := (.leaf ⟨((4007, -2524, 3460), (-3076,
    -4993, -80), (2980, -1760, -4735)), 2, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0159 : BasePool := (.leaf ⟨((5185, 2380, -1360), (2732,
    -4249, 2980), (224, -3268, -4865)), 2, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0160 : BasePool := (.node gPool2p18_pool18_part_0158
    gPool2p18_pool18_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0161 : BasePool := (.leaf ⟨((-2585, 220, -5260), (4708,
    2719, -2200), (2356, -5192, -1375)), 2, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0162 : BasePool := (.leaf ⟨((4825, 700, 3260), (-3332,
    799,
    4760), (124, -5768, 1055)), 2, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0163 : BasePool := (.node gPool2p18_pool18_part_0161
    gPool2p18_pool18_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0164 : BasePool := (.node gPool2p18_pool18_part_0160
    gPool2p18_pool18_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0165 : BasePool := (.leaf ⟨((1831, -5492, -940), (5420,
    1985, -1040), (1292, -544, 5695)), 2, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0166 : BasePool := (.leaf ⟨((-4183, 1160, -3944), (-1160,
    5065, 2720), (3944, 2720, -3383)), 2, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0167 : BasePool := (.node gPool2p18_pool18_part_0165
    gPool2p18_pool18_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0168 : BasePool := (.leaf ⟨((-2849, -980, -5032), (-1132,
    5735, -476), (5000, 740, -2975)), 2, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0169 : BasePool := (.leaf ⟨((-2215, -340, -5420), (2636,
    -5185, -752), (-4748, -2720, 2111)), 2, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0170 : BasePool := (.node gPool2p18_pool18_part_0168
    gPool2p18_pool18_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0171 : BasePool := (.node gPool2p18_pool18_part_0167
    gPool2p18_pool18_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0172 : BasePool := (.node gPool2p18_pool18_part_0164
    gPool2p18_pool18_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0173 : BasePool := (.leaf ⟨((4505, 3740, 340), (1276,
    -1025,
    -5632), (-3532, 4400, -1601)),
    2, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0174 : BasePool := (.leaf ⟨((-5215, 140, 2680), (-436,
    5735,
    -1148), (-2648, -1220, -5089)), 2, 2,
    12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0175 : BasePool := (.node gPool2p18_pool18_part_0173
    gPool2p18_pool18_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0176 : BasePool := (.leaf ⟨((-3553, -760, -4604), (-3400,
    4385, 1900), (3196, 3820, -3097)), 2,
    2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0177 : BasePool := (.leaf ⟨((-5281, -2200, -1292), (808,
    1375, -5644), (2420, -5260, -935)), 2, 3, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0178 : BasePool := (.node gPool2p18_pool18_part_0176
    gPool2p18_pool18_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0179 : BasePool := (.node gPool2p18_pool18_part_0175
    gPool2p18_pool18_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0180 : BasePool := (.leaf ⟨((5407, 1480, 1724), (1880,
    -415,
    -5540), (-1276, 5660, -857)), 2,
    3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0181 : BasePool := (.leaf ⟨((-5593, 1700, -476), (-380,
    385,
    5840), (1724, 5600, -257)), 2, 3, 12,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0182 : BasePool := (.node gPool2p18_pool18_part_0180
    gPool2p18_pool18_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0183 : BasePool := (.leaf ⟨((-1313, 40, -5716), (5240,
    -2335, -1220), (-2284, -5380, 487)), 2, 3,
    15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0184 : BasePool := (.leaf ⟨((-385, -64, -5852), (-5840,
    385,
    380), (380, 5852, -89)), 2, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0185 : BasePool := (.node gPool2p18_pool18_part_0183
    gPool2p18_pool18_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0186 : BasePool := (.node gPool2p18_pool18_part_0182
    gPool2p18_pool18_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0187 : BasePool := (.node gPool2p18_pool18_part_0179
    gPool2p18_pool18_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0188 : BasePool := (.node gPool2p18_pool18_part_0172
    gPool2p18_pool18_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0189 : BasePool := (.node gPool2p18_pool18_part_0157
    gPool2p18_pool18_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0190 : BasePool := (.leaf ⟨((935, -4828, 3196), (-1220,
    -3329, -4672), (5660,
    80, -1535)), 2, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0191 : BasePool := (.leaf ⟨((-5735, -1220, 140), (-740,
    3967, 4256), (-980, 4144,
    -4033)), 2, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0192 : BasePool := (.node gPool2p18_pool18_part_0190
    gPool2p18_pool18_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0193 : BasePool := (.leaf ⟨((-3815, 1540, -4180), (3740,
    4097, -1904), (2420,
    -3904, -3647)), 2, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0194 : BasePool := (.leaf ⟨((-1055, 1852, -5464), (-4540,
    3161, 1948), (3560, 4580,
    865)), 2, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0195 : BasePool := (.node gPool2p18_pool18_part_0193
    gPool2p18_pool18_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0196 : BasePool := (.node gPool2p18_pool18_part_0192
    gPool2p18_pool18_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0197 : BasePool := (.leaf ⟨((-2975, 5032, 476), (3400,
    2401,
    -4132),
    (-3740, -1820, -4135)), 2, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0198 : BasePool := (.leaf ⟨((-4825, 3332, 124), (700,
    799,
    5768), (3260,
    4760, -1055)), 2, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0199 : BasePool := (.node gPool2p18_pool18_part_0197
    gPool2p18_pool18_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0200 : BasePool := (.leaf ⟨((-535, -1360, 5680), (-5680,
    -1207, -824),
    (1360, -5576, -1207)), 2, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0201 : BasePool := (.leaf ⟨((-1865, 2032, -5176), (-80,
    5449, 2168), (5560,
    760, -1705)), 2, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0202 : BasePool := (.node gPool2p18_pool18_part_0200
    gPool2p18_pool18_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0203 : BasePool := (.node gPool2p18_pool18_part_0199
    gPool2p18_pool18_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0204 : BasePool := (.node gPool2p18_pool18_part_0196
    gPool2p18_pool18_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0205 : BasePool := (.leaf ⟨((1855, -5552, -364), (2560,
    511,
    5252), (-4940, -1820, 2585)), 2, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0206 : BasePool := (.leaf ⟨((2215, -5108, 1844), (3820,
    2881, 3392),
    (-3860, -80, 4415)), 2, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0207 : BasePool := (.node gPool2p18_pool18_part_0205
    gPool2p18_pool18_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0208 : BasePool := (.leaf ⟨((-5215, 2420, -1160), (-140,
    -2777,
    -5164), (-2680, -4564, 2527)), 2, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0209 : BasePool := (.leaf ⟨((2329, -4828, 2380), (-4900,
    -2975,
    -1240), (2228, -1496, -5215)), 3, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0210 : BasePool := (.node gPool2p18_pool18_part_0208
    gPool2p18_pool18_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0211 : BasePool := (.node gPool2p18_pool18_part_0207
    gPool2p18_pool18_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0212 : BasePool := (.leaf ⟨((3391, 788, 4720), (3020,
    4135, -2860), (-3712, 4084, 1985)), 3, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0213 : BasePool := (.leaf ⟨((-3545, 3140, 3460), (3932,
    4351,
    80), (-2524, 2368, -4735)), 3, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0214 : BasePool := (.node gPool2p18_pool18_part_0212
    gPool2p18_pool18_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0215 : BasePool := (.leaf ⟨((-3041, -388, -5000), (4100,
    3175,
    -2740), (2888, -4916, -1375)), 3, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0216 : BasePool := (.leaf ⟨((1943, -1376, 5360), (-5024,
    1943,
    2320), (-2320, -5360, -535)), 3, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0217 : BasePool := (.node gPool2p18_pool18_part_0215
    gPool2p18_pool18_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0218 : BasePool := (.node gPool2p18_pool18_part_0214
    gPool2p18_pool18_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0219 : BasePool := (.node gPool2p18_pool18_part_0211
    gPool2p18_pool18_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0220 : BasePool := (.node gPool2p18_pool18_part_0204
    gPool2p18_pool18_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0221 : BasePool := (.leaf ⟨((-5017,
    -2156, -2140), (2956, -4417, -2480), (-700, -3200, 4865)), 3, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0222 : BasePool := (.leaf ⟨((-4993,
    3040, 476), (-2800, -4865, 1700), (1276, 1220, 5593)), 3, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0223 : BasePool := (.node gPool2p18_pool18_part_0221
    gPool2p18_pool18_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0224 : BasePool := (.leaf ⟨((4415,
    2740, 2720), (1004, 3175, -4828), (-3728, 4100, 1921)), 3, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0225 : BasePool := (.leaf ⟨((-4769, -3160,
    -1292), (-1592, 95, 5644), (-3020, 4940, -935)), 3, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0226 : BasePool := (.node gPool2p18_pool18_part_0224
    gPool2p18_pool18_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0227 : BasePool := (.node gPool2p18_pool18_part_0223
    gPool2p18_pool18_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0228 : BasePool := (.leaf ⟨((4639,
    -3400, -1148), (-952, -2975, 4964), (-3460, -3740, -2905)), 3, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0229 : BasePool := (.leaf ⟨((-2201,
    2420, -4868), (-5332, -1985, 1424), (-1060, 4960, 2945)), 3, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0230 : BasePool := (.node gPool2p18_pool18_part_0228
    gPool2p18_pool18_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0231 : BasePool := (.leaf ⟨((-5815, 760, 80), (136, 425,
    5848), (752, 5800, -439)), 3, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0232 : BasePool := (.leaf ⟨((-3455, 3260,
    -3440), (-1636, 3175, 4652), (4448, 3700, -961)), 3, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0233 : BasePool := (.node gPool2p18_pool18_part_0231
    gPool2p18_pool18_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0234 : BasePool := (.node gPool2p18_pool18_part_0230
    gPool2p18_pool18_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0235 : BasePool := (.node gPool2p18_pool18_part_0227
    gPool2p18_pool18_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0236 : BasePool := (.leaf ⟨((-3647, 4340, 1504), (940,
    2585,
    -5180), (-4496, -2980, -2303)), 3, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0237 : BasePool := (.leaf ⟨((-4279, 1480, 3728), (-3272,
    1865, -4496), (-2320, -5360, -535)), 3, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0238 : BasePool := (.node gPool2p18_pool18_part_0236
    gPool2p18_pool18_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0239 : BasePool := (.leaf ⟨((-5719, 1240, 392), (1192,
    5705,
    -656), (-520, -560, -5815)), 3, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0240 : BasePool := (.leaf ⟨((1985, -1040, 5420), (-544,
    5695, 1292), (-5492, -940, 1831)), 3, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0241 : BasePool := (.node gPool2p18_pool18_part_0239
    gPool2p18_pool18_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0242 : BasePool := (.node gPool2p18_pool18_part_0238
    gPool2p18_pool18_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0243 : BasePool := (.leaf ⟨((-3145, 1360, 4760), (-784,
    -5705, 1112), (4888, -40, 3241)), 3, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0244 : BasePool := (.leaf ⟨((-5735, -1060, -620), (-4,
    -2945, 5072), (-1228, 4960, 2879)), 3, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0245 : BasePool := (.node gPool2p18_pool18_part_0243
    gPool2p18_pool18_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0246 : BasePool := (.leaf ⟨((-2585, 3860, 3580), (1684,
    4385, -3512), (-4988, -520, -3041)), 3, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0247 : BasePool := (.leaf ⟨((-1535, 5360, -1820), (-4576,
    -65, 3668), (3332, 2380, 4199)), 3, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0248 : BasePool := (.node gPool2p18_pool18_part_0246
    gPool2p18_pool18_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0249 : BasePool := (.node gPool2p18_pool18_part_0245
    gPool2p18_pool18_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0250 : BasePool := (.node gPool2p18_pool18_part_0242
    gPool2p18_pool18_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0251 : BasePool := (.node gPool2p18_pool18_part_0235
    gPool2p18_pool18_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0252 : BasePool := (.node gPool2p18_pool18_part_0220
    gPool2p18_pool18_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0253 : BasePool := (.node gPool2p18_pool18_part_0189
    gPool2p18_pool18_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0254 : BasePool := (.node gPool2p18_pool18_part_0126
    gPool2p18_pool18_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0255 : BasePool := (.leaf ⟨((2303, -5180, -1504), (2980,
    2585, -4340),
    (4496, 940, 3647)), 3, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0256 : BasePool := (.leaf ⟨((5593, 1220, 1276), (-1700,
    4865, 2800), (-476,
    -3040, 4993)), 3, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0257 : BasePool := (.node gPool2p18_pool18_part_0255
    gPool2p18_pool18_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0258 : BasePool := (.leaf ⟨((385, 5600, -1700), (2000,
    -1727, -5236),
    (-5500, -236, -2023)), 3, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0259 : BasePool := (.leaf ⟨((-4225, 2992, 2756), (1600,
    -2431, 5092), (3740,
    4420, 935)), 3, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0260 : BasePool := (.node gPool2p18_pool18_part_0258
    gPool2p18_pool18_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0261 : BasePool := (.node gPool2p18_pool18_part_0257
    gPool2p18_pool18_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0262 : BasePool := (.leaf ⟨((1375, -5644, 808), (-5260,
    -935, 2420),
    (-2200, -1292, -5281)), 3, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0263 : BasePool := (.leaf ⟨((5375, 2212, -784), (-700,
    -359,
    -5812),
    (-2240, 5420, -65)), 3, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0264 : BasePool := (.node gPool2p18_pool18_part_0262
    gPool2p18_pool18_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0265 : BasePool := (.leaf ⟨((-4735, -2816, 2012), (-3440,
    3455, -3260),
    (380, -3812, -4441)), 3, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0266 : BasePool := (.leaf ⟨((2215, -4540, 2980), (5380,
    2273, -536), (-740,
    2936, 5023)), 3, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0267 : BasePool := (.node gPool2p18_pool18_part_0265
    gPool2p18_pool18_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0268 : BasePool := (.node gPool2p18_pool18_part_0264
    gPool2p18_pool18_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0269 : BasePool := (.node gPool2p18_pool18_part_0261
    gPool2p18_pool18_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0270 : BasePool := (.leaf ⟨((3895, -4384, 88), (-3040,
    -2615,
    4280), (-3160, -2888, -4009)), 3, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0271 : BasePool := (.leaf ⟨((-4225, 3952, -964), (-4000,
    -4289,
    -52), (-740, 620, 5785)), 3, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0272 : BasePool := (.node gPool2p18_pool18_part_0270
    gPool2p18_pool18_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0273 : BasePool := (.leaf ⟨((3415, -3976, 2632), (3640,
    4265,
    1720), (-3080, 632, 4951)), 3, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0274 : BasePool := (.leaf ⟨((-4415, 80, -3860), (2720,
    -4097, -3196),
    (-2740, -4196, 3047)), 3, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0275 : BasePool := (.node gPool2p18_pool18_part_0273
    gPool2p18_pool18_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0276 : BasePool := (.node gPool2p18_pool18_part_0272
    gPool2p18_pool18_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0277 : BasePool := (.leaf ⟨((-2615, 1160, -5120), (5000,
    -1193, -2824), (-1600, -5624, -457)), 3, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0278 : BasePool := (.leaf ⟨((2585, 364, 5252), (4940,
    1855,
    -2560), (-1820, 5552, 511)), 3, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0279 : BasePool := (.node gPool2p18_pool18_part_0277
    gPool2p18_pool18_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0280 : BasePool := (.leaf ⟨((3815, -3740, 2420), (1540,
    4097,
    3904), (-4180, -1904, 3647)), 3, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0281 : BasePool := (.leaf ⟨((5215, -2632, -524), (1720,
    2399, 5068),
    (-2060, -4660, 2905)), 3, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0282 : BasePool := (.node gPool2p18_pool18_part_0280
    gPool2p18_pool18_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0283 : BasePool := (.node gPool2p18_pool18_part_0279
    gPool2p18_pool18_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0284 : BasePool := (.node gPool2p18_pool18_part_0276
    gPool2p18_pool18_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0285 : BasePool := (.node gPool2p18_pool18_part_0269
    gPool2p18_pool18_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0286 : BasePool := (.leaf ⟨((3295, -2104,
    4372), (-4840, -1055, 3140), (-340, -5372, -2329)), 3, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0287 : BasePool := (.leaf ⟨((535, 4496, -3728),
    (5360, -1865, -1480), (-2320, -3272, -4279)), 3, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0288 : BasePool := (.node gPool2p18_pool18_part_0286
    gPool2p18_pool18_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0289 : BasePool := (.leaf ⟨((-4169, -2992,
    2840), (-1040, -3145, -4840), (3992, -3944, 1705)), 4, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0290 : BasePool := (.leaf ⟨((-2273, 536,
    -5380), (2936, 5023, -740), (4540, -2980, -2215)), 4, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0291 : BasePool := (.node gPool2p18_pool18_part_0289
    gPool2p18_pool18_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0292 : BasePool := (.node gPool2p18_pool18_part_0288
    gPool2p18_pool18_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0293 : BasePool := (.leaf ⟨((2023, -5236, 1700), (4436,
    2623, 2800), (-3260, 320, 4865)), 4, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0294 : BasePool := (.leaf ⟨((-535,
    4720, -3440), (3568, 2999, 3560), (4624, -1768, -3145)), 4, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0295 : BasePool := (.node gPool2p18_pool18_part_0293
    gPool2p18_pool18_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0296 : BasePool := (.leaf ⟨((-2615,
    -1720, -4960), (4792, 1481, -3040), (2144, -5408, 745)), 4, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0297 : BasePool := (.leaf ⟨((2303, -4496,
    2980), (-1504, -3647, -4340), (5180, 940, -2585)), 4, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0298 : BasePool := (.node gPool2p18_pool18_part_0296
    gPool2p18_pool18_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0299 : BasePool := (.node gPool2p18_pool18_part_0295
    gPool2p18_pool18_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0300 : BasePool := (.node gPool2p18_pool18_part_0292
    gPool2p18_pool18_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0301 : BasePool := (.leaf ⟨((-5087, 584, -2860), (2216,
    4513, -3020), (1900, -3700, -4135)), 4, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0302 : BasePool := (.leaf ⟨((-3175, 3700, -3260), (4652,
    961, -3440), (-1636, -4448, -3455)), 4, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0303 : BasePool := (.node gPool2p18_pool18_part_0301
    gPool2p18_pool18_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0304 : BasePool := (.leaf ⟨((1055, -3140, 4840), (-3524,
    3545, 3068), (-4568, -3460, -1249)), 4, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0305 : BasePool := (.leaf ⟨((1193, -5000, 2824), (-1160,
    2615, 5120), (-5624, -1600, -457)), 4, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0306 : BasePool := (.node gPool2p18_pool18_part_0304
    gPool2p18_pool18_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0307 : BasePool := (.node gPool2p18_pool18_part_0303
    gPool2p18_pool18_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0308 : BasePool := (.leaf ⟨((-4327, -980, -3836), (-2380,
    5185, 1360), (3164, 2560, -4223)), 4, 2,
    8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0309 : BasePool := (.leaf ⟨((2329, -340, 5372), (4372,
    -3295, -2104), (3140, 4840, -1055)), 4, 2, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0310 : BasePool := (.node gPool2p18_pool18_part_0308
    gPool2p18_pool18_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0311 : BasePool := (.leaf ⟨((2719, -220, 5192), (4708,
    2585,
    -2356), (-2200, 5260, 1375)), 4, 2, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0312 : BasePool := (.leaf ⟨((-2585, 3860, -3580), (1684,
    4385, 3512), (4988, 520, -3041)), 4, 2, 13,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0313 : BasePool := (.node gPool2p18_pool18_part_0311
    gPool2p18_pool18_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0314 : BasePool := (.node gPool2p18_pool18_part_0310
    gPool2p18_pool18_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0315 : BasePool := (.node gPool2p18_pool18_part_0307
    gPool2p18_pool18_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0316 : BasePool := (.node gPool2p18_pool18_part_0300
    gPool2p18_pool18_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0317 : BasePool := (.node gPool2p18_pool18_part_0285
    gPool2p18_pool18_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0318 : BasePool := (.leaf ⟨((-4097, 3740, 1904), (1540,
    3815,
    -4180), (-3904, -2420, -3647)), 4, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0319 : BasePool := (.leaf ⟨((5185, 1460, -2320), (2516,
    -4505,
    2788), (-1088, -3460, -4609)), 4, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0320 : BasePool := (.node gPool2p18_pool18_part_0318
    gPool2p18_pool18_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0321 : BasePool := (.leaf ⟨((-5695, -1040, 940), (-544,
    -1985, -5492), (1292, -5420, 1831)), 4, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0322 : BasePool := (.leaf ⟨((-1631, -3400, -4492),
    (-3592,
    -2975, 3556), (-4340, 3740, -1255)), 4, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0323 : BasePool := (.node gPool2p18_pool18_part_0321
    gPool2p18_pool18_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0324 : BasePool := (.node gPool2p18_pool18_part_0320
    gPool2p18_pool18_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0325 : BasePool := (.leaf ⟨((5303, -80, -2504),
    (-1360, -5015, -2720), (-2104, 3040, -4553)), 4, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0326 : BasePool := (.leaf ⟨((-1313, 5420, -1816),
    (3860, 2215, 3820), (4216, -340, -4063)), 4, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0327 : BasePool := (.node gPool2p18_pool18_part_0325
    gPool2p18_pool18_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0328 : BasePool := (.leaf ⟨((4825, -2740, -1900),
    (2516, 5185, -1088), (2188, 80, 5441)), 4, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0329 : BasePool := (.leaf ⟨((-4385, 3860, -520), (-1684,
    -2585, -4988), (-3512, -3580, 3041)), 4, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0330 : BasePool := (.node gPool2p18_pool18_part_0328
    gPool2p18_pool18_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0331 : BasePool := (.node gPool2p18_pool18_part_0327
    gPool2p18_pool18_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0332 : BasePool := (.node gPool2p18_pool18_part_0324
    gPool2p18_pool18_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0333 : BasePool := (.leaf ⟨((5185,
    -1360, -2380), (-224, 4865, -3268), (2732, 2980, 4249)), 4, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0334 : BasePool := (.leaf ⟨((-3815,
    -1540, -4180), (-1276, -4895, 2968), (-4268, 2840, 2849)), 4, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0335 : BasePool := (.node gPool2p18_pool18_part_0333
    gPool2p18_pool18_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0336 : BasePool := (.leaf ⟨((3671, -3560, 2872), (4328,
    3895, -704), (-1480, 2560, 5065)), 4, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0337 : BasePool := (.leaf ⟨((5735,
    -740, -980), (476, -2975, 5032), (-1132, -5000, -2849)), 4, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0338 : BasePool := (.node gPool2p18_pool18_part_0336
    gPool2p18_pool18_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0339 : BasePool := (.node gPool2p18_pool18_part_0335
    gPool2p18_pool18_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0340 : BasePool := (.leaf ⟨((1055, -1496, 5572), (4760,
    -2975, -1700), (3260, 4828, 679)), 4, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0341 : BasePool := (.leaf ⟨((-2665,
    -1040, -5120), (-1040, -5527, 1664), (-5120, 1664, 2327)), 4, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0342 : BasePool := (.node gPool2p18_pool18_part_0340
    gPool2p18_pool18_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0343 : BasePool := (.leaf ⟨((-4865, -2212, -2416),
    (-1220,
    -2791, 5012), (-3040, 4660, 1855)), 4, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0344 : BasePool := (.leaf ⟨((-5185, -2720, 340), (2320,
    -3967, 3644), (-1460, 3356, 4583)), 4, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0345 : BasePool := (.node gPool2p18_pool18_part_0343
    gPool2p18_pool18_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0346 : BasePool := (.node gPool2p18_pool18_part_0342
    gPool2p18_pool18_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0347 : BasePool := (.node gPool2p18_pool18_part_0339
    gPool2p18_pool18_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0348 : BasePool := (.node gPool2p18_pool18_part_0332
    gPool2p18_pool18_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0349 : BasePool := (.leaf ⟨((-2585, 4340, -2980), (940,
    3647, 4496), (5180, 1504, -2303)),
    4, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0350 : BasePool := (.leaf ⟨((4505, 1972, 3196), (-2060,
    5471, -472), (-3140, -760, 4895)), 4, 5,
    11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0351 : BasePool := (.node gPool2p18_pool18_part_0349
    gPool2p18_pool18_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0352 : BasePool := (.leaf ⟨((-4865, -700, 3200), (-2980,
    -1433, -4844), (1360, -5644, 833)), 4,
    5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0353 : BasePool := (.leaf ⟨((3415, -3640, 3080), (3640,
    -457, -4576), (3080, 4576, 1993)), 4, 5, 12,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0354 : BasePool := (.node gPool2p18_pool18_part_0352
    gPool2p18_pool18_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0355 : BasePool := (.node gPool2p18_pool18_part_0351
    gPool2p18_pool18_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0356 : BasePool := (.leaf ⟨((1225, -5728, 296), (5600,
    1129,
    -1328), (1240, 560, 5705)), 4,
    5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0357 : BasePool := (.leaf ⟨((5665, 1160, 980), (-1160,
    863,
    5684), (980, -5684, 1063)), 4, 5, 12,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0358 : BasePool := (.node gPool2p18_pool18_part_0356
    gPool2p18_pool18_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0359 : BasePool := (.leaf ⟨((2945, -5072, 4), (4960,
    2879,
    -1228), (1060, 620, 5735)), 4, 5, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0360 : BasePool := (.leaf ⟨((5185, 1460, -2320), (-340,
    -4583, -3644), (-2720, 3356, -3967)), 4, 5, 18,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0361 : BasePool := (.node gPool2p18_pool18_part_0359
    gPool2p18_pool18_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0362 : BasePool := (.node gPool2p18_pool18_part_0358
    gPool2p18_pool18_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0363 : BasePool := (.node gPool2p18_pool18_part_0355
    gPool2p18_pool18_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0364 : BasePool := (.leaf ⟨((3145, -4888, -784), (4760,
    3241, -1112), (1360, -40,
    5705)), 4, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0365 : BasePool := (.leaf ⟨((5015, 3040, -80), (2720,
    -4553,
    -2504), (-1360, 2104, -5303)),
    4, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0366 : BasePool := (.node gPool2p18_pool18_part_0364
    gPool2p18_pool18_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0367 : BasePool := (.leaf ⟨((-4505, 1892, -3244), (-3740,
    -2719, 3608), (-340, 4840,
    3295)), 4, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0368 : BasePool := (.leaf ⟨((1895, -5372, 1396), (-5540,
    -1921, 128), (340, -1360,
    -5695)), 4, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0369 : BasePool := (.node gPool2p18_pool18_part_0367
    gPool2p18_pool18_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0370 : BasePool := (.node gPool2p18_pool18_part_0366
    gPool2p18_pool18_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0371 : BasePool := (.leaf ⟨((-2665, 4624, -2432), (-1040,
    -3145, -4840),
    (-5120, -1768, 2249)), 4, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0372 : BasePool := (.leaf ⟨((-2585, 1508, -5044), (-4420,
    2431, 2992),
    (2860, 5120, 65)), 4, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0373 : BasePool := (.node gPool2p18_pool18_part_0371
    gPool2p18_pool18_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0374 : BasePool := (.leaf ⟨((-2905, 5068, -524), (-4660,
    -2399, 2632),
    (2060, 1720, 5215)), 4, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0375 : BasePool := (.leaf ⟨((1375, -1396, 5528), (-2740,
    4825, 1900), (-5000,
    -3028, 479)), 4, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0376 : BasePool := (.node gPool2p18_pool18_part_0374
    gPool2p18_pool18_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0377 : BasePool := (.node gPool2p18_pool18_part_0373
    gPool2p18_pool18_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0378 : BasePool := (.node gPool2p18_pool18_part_0370
    gPool2p18_pool18_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0379 : BasePool := (.node gPool2p18_pool18_part_0363
    gPool2p18_pool18_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0380 : BasePool := (.node gPool2p18_pool18_part_0348
    gPool2p18_pool18_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0381 : BasePool := (.node gPool2p18_pool18_part_0317
    gPool2p18_pool18_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0382 : BasePool := (.leaf ⟨((-4385,
    2600, 2900), (-520, 3937, -4316), (-3860, -3484, -2713)), 4, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0383 : BasePool := (.leaf ⟨((-1985, 1424,
    -5332), (4960, 2945, -1060), (2420, -4868, -2201)), 4, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0384 : BasePool := (.node gPool2p18_pool18_part_0382
    gPool2p18_pool18_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0385 : BasePool := (.leaf ⟨((-5215,
    -1160, -2420), (-2680, 2527, 4564), (140, 5164, -2777)), 4, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0386 : BasePool := (.leaf ⟨((-5175, 0,
    -2760), (-2208, -3519, 4140), (-1656, 4692, 3105)), 0, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0387 : BasePool := (.node gPool2p18_pool18_part_0385
    gPool2p18_pool18_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0388 : BasePool := (.node gPool2p18_pool18_part_0384
    gPool2p18_pool18_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0389 : BasePool := (.leaf ⟨((-5175, -1656, -2208), (2760,
    -3105, -4140), (0, -4692, 3519)), 0, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0390 : BasePool := (.leaf ⟨((935,
    -3740, 4420), (-340, -4505, -3740), (5780, 340, -935)), 4, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0391 : BasePool := (.node gPool2p18_pool18_part_0389
    gPool2p18_pool18_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0392 : BasePool := (.leaf ⟨((3315,
    1530, 4590), (-1530, -4947, 2754), (4590, -2754, -2397)), 0, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0393 : BasePool := (.leaf ⟨((45, -2490,
    5310), (-1710, -5085, -2370), (5610, -1530, -765)), 0, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0394 : BasePool := (.node gPool2p18_pool18_part_0392
    gPool2p18_pool18_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0395 : BasePool := (.node gPool2p18_pool18_part_0391
    gPool2p18_pool18_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0396 : BasePool := (.node gPool2p18_pool18_part_0388
    gPool2p18_pool18_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0397 : BasePool := (.leaf ⟨((-3383, 4760, -544), (3944,
    3145, 2992), (2720, 1360, -5015)), 4, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0398 : BasePool := (.leaf ⟨((-1055, -3560, 4540), (4760,
    -3145, -1360), (3260, 3440, 3455)), 1, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0399 : BasePool := (.node gPool2p18_pool18_part_0397
    gPool2p18_pool18_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0400 : BasePool := (.leaf ⟨((865, 5540, -1720), (-4580,
    -415, -3640), (-3560, 1880, 4265)), 4, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0401 : BasePool := (.leaf ⟨((-3645, 4302, 1614), (-4590,
    -3315, -1530), (-210, -2214, 5427)), 0, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0402 : BasePool := (.node gPool2p18_pool18_part_0400
    gPool2p18_pool18_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0403 : BasePool := (.node gPool2p18_pool18_part_0399
    gPool2p18_pool18_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0404 : BasePool := (.leaf ⟨((-3645, 4590, 210), (1290,
    765,
    5670), (4410, 3570, -1485)), 0, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0405 : BasePool := (.leaf ⟨((-5215, 2060, -1720), (-2420,
    -1985, 4960), (1160, 5120, 2615)), 1, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0406 : BasePool := (.node gPool2p18_pool18_part_0404
    gPool2p18_pool18_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0407 : BasePool := (.leaf ⟨((-4385, -2900, 2600), (-1900,
    -1825, -5240), (3400, -4760, 425)), 2, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0408 : BasePool := (.leaf ⟨((385, 3460, -4720), (380,
    -4735,
    -3440), (-5840, -80, -535)), 2, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0409 : BasePool := (.node gPool2p18_pool18_part_0407
    gPool2p18_pool18_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0410 : BasePool := (.node gPool2p18_pool18_part_0406
    gPool2p18_pool18_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0411 : BasePool := (.node gPool2p18_pool18_part_0403
    gPool2p18_pool18_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0412 : BasePool := (.node gPool2p18_pool18_part_0396
    gPool2p18_pool18_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0413 : BasePool := (.leaf ⟨((-2335, -5380, 40), (-3460,
    1535, 4480), (-4120, 1760,
    -3785)), 2, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0414 : BasePool := (.leaf ⟨((65, 2380, -5360), (1460,
    5185,
    2320), (5680, -1360, -535)),
    4, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0415 : BasePool := (.node gPool2p18_pool18_part_0413
    gPool2p18_pool18_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0416 : BasePool := (.leaf ⟨((-65, 1460, -5680), (-2380,
    5185, 1360), (5360, 2320, 535)), 4,
    0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0417 : BasePool := (.leaf ⟨((1155, 3366, 4662), (-3690,
    -3213, 3234), (4410, -3570, 1485)), 0, 6, 2,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0418 : BasePool := (.node gPool2p18_pool18_part_0416
    gPool2p18_pool18_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0419 : BasePool := (.node gPool2p18_pool18_part_0415
    gPool2p18_pool18_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0420 : BasePool := (.leaf ⟨((675, 5490, -1950), (4650,
    675,
    3510), (3510, -1950, -4275)), 0,
    0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0421 : BasePool := (.leaf ⟨((-5185, -1360, -2380), (-80,
    -5015, 3040), (-2740, 2720, 4415)), 1, 0, 2,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0422 : BasePool := (.node gPool2p18_pool18_part_0420
    gPool2p18_pool18_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0423 : BasePool := (.leaf ⟨((1535, 80, 5660), (5360,
    1865,
    -1480), (-1820, 5560, 415)), 1, 0, 13,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0424 : BasePool := (.leaf ⟨((-2585, 2860, -4420), (1820,
    -4135, -3740), (-4940, -3020, 935)), 2, 0, 1,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0425 : BasePool := (.node gPool2p18_pool18_part_0423
    gPool2p18_pool18_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0426 : BasePool := (.node gPool2p18_pool18_part_0422
    gPool2p18_pool18_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0427 : BasePool := (.node gPool2p18_pool18_part_0419
    gPool2p18_pool18_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0428 : BasePool := (.leaf ⟨((-4135, 3740, -1820), (3020,
    935, -4940), (-2860, -4420,
    -2585)), 2, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0429 : BasePool := (.leaf ⟨((2615, -3400, 4000), (5000,
    2975, -740), (-1600, 3740, 4225)),
    2, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0430 : BasePool := (.node gPool2p18_pool18_part_0428
    gPool2p18_pool18_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0431 : BasePool := (.leaf ⟨((-3745, 4340, 1240), (4340,
    3905, -560), (-1240, 560, -5705)),
    2, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0432 : BasePool := (.leaf ⟨((-385, -1700, -5600), (-4900,
    -2975, 1240), (-3200, 4760, -1225)), 4,
    0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0433 : BasePool := (.node gPool2p18_pool18_part_0431
    gPool2p18_pool18_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0434 : BasePool := (.node gPool2p18_pool18_part_0430
    gPool2p18_pool18_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0435 : BasePool := (.leaf ⟨((4797, -2754, 1950), (3330,
    3315, -3510), (546, 3978,
    4275)), 0, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0436 : BasePool := (.leaf ⟨((-2205, -3990, 3690), (-426,
    -3843, -4410), (5418, -1926,
    1155)), 0, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0437 : BasePool := (.node gPool2p18_pool18_part_0435
    gPool2p18_pool18_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0438 : BasePool := (.leaf ⟨((4461, 3798, 270), (3402,
    -3789,
    -2910), (-1710, 2370,
    -5085)), 0, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0439 : BasePool := (.leaf ⟨((-4557, -126, -3690), (3150,
    2925, -3990), (1926, -5082,
    -2205)), 0, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0440 : BasePool := (.node gPool2p18_pool18_part_0438
    gPool2p18_pool18_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0441 : BasePool := (.node gPool2p18_pool18_part_0437
    gPool2p18_pool18_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0442 : BasePool := (.node gPool2p18_pool18_part_0434
    gPool2p18_pool18_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0443 : BasePool := (.node gPool2p18_pool18_part_0427
    gPool2p18_pool18_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0444 : BasePool := (.node gPool2p18_pool18_part_0412
    gPool2p18_pool18_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0445 : BasePool := (.leaf ⟨((-765, -3570, 4590),
    (654, -4653, -3510), (5778, 54, 1005)), 0, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0446 : BasePool := (.leaf ⟨((-5859, -162, -210), (-162,
    -1491, 5670), (-210, 5670, 1485)), 0, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0447 : BasePool := (.node gPool2p18_pool18_part_0445
    gPool2p18_pool18_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0448 : BasePool := (.leaf ⟨((-1683, 4806, -2910),
    (-1530, -3315, -4590), (-5406, -558, 2205)), 0, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0449 : BasePool := (.leaf ⟨((-627, -4230, 4014),
    (5814, -765, 102), (450, 3990, 4275)), 0, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0450 : BasePool := (.node gPool2p18_pool18_part_0448
    gPool2p18_pool18_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0451 : BasePool := (.node gPool2p18_pool18_part_0447
    gPool2p18_pool18_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0452 : BasePool := (.leaf ⟨((-4221, 3690,
    1722), (3690, 4515, -630), (-1722, 630, -5571)), 0, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0453 : BasePool := (.leaf ⟨((3843, 4410, -426),
    (-1926, 1155, -5418), (-3990, 3690, 2205)), 0, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0454 : BasePool := (.node gPool2p18_pool18_part_0452
    gPool2p18_pool18_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0455 : BasePool := (.leaf ⟨((-675, -1614,
    5598), (1950, -5373, -1314), (5490, 1710, 1155)), 0, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0456 : BasePool := (.leaf ⟨((-5085, 2370,
    -1710), (2910, 3789, -3402), (-270, -3798, -4461)), 0, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0457 : BasePool := (.node gPool2p18_pool18_part_0455
    gPool2p18_pool18_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0458 : BasePool := (.node gPool2p18_pool18_part_0454
    gPool2p18_pool18_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0459 : BasePool := (.node gPool2p18_pool18_part_0451
    gPool2p18_pool18_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0460 : BasePool := (.leaf ⟨((-5715, -870, -990), (870,
    819,
    -5742), (990, -5742, -669)), 0, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0461 : BasePool := (.leaf ⟨((-4995, -3006, -642), (-990,
    2733, -5094), (2910, -4230, -2835)), 0, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0462 : BasePool := (.node gPool2p18_pool18_part_0460
    gPool2p18_pool18_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0463 : BasePool := (.leaf ⟨((-1965, -4014, -3798), (3330,
    -4077, 2586), (-4410, -1290, 3645)), 0, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0464 : BasePool := (.leaf ⟨((-4385, 520, -3860), (3512,
    3041, -3580), (1684, -4988, -2585)), 1, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0465 : BasePool := (.node gPool2p18_pool18_part_0463
    gPool2p18_pool18_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0466 : BasePool := (.node gPool2p18_pool18_part_0462
    gPool2p18_pool18_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0467 : BasePool := (.leaf ⟨((3745, -4340, 1240), (1612,
    2791, 4900), (-4216, -2788, 2975)), 1, 1,
    13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0468 : BasePool := (.leaf ⟨((-1601, -1568, -5420),
    (-2480,
    -4865, 2140), (-5068, 2876, 665)), 1, 1, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0469 : BasePool := (.node gPool2p18_pool18_part_0467
    gPool2p18_pool18_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0470 : BasePool := (.leaf ⟨((679, -1700, 5572), (-4828,
    2975, 1496), (-3260, -4760, -1055)), 1, 2,
    3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0471 : BasePool := (.leaf ⟨((-4169, -1040, -3992),
    (-2992,
    -3145, 3944), (-2840, 4840, 1705)), 1, 2, 7,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0472 : BasePool := (.node gPool2p18_pool18_part_0470
    gPool2p18_pool18_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0473 : BasePool := (.node gPool2p18_pool18_part_0469
    gPool2p18_pool18_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0474 : BasePool := (.node gPool2p18_pool18_part_0466
    gPool2p18_pool18_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0475 : BasePool := (.node gPool2p18_pool18_part_0459
    gPool2p18_pool18_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0476 : BasePool := (.leaf ⟨((-641, -3140, 4912), (2788,
    -4505, -2516),
    (5120, 2060, 1985)), 1, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0477 : BasePool := (.leaf ⟨((5719, 520, 1192), (-392,
    5815,
    -656), (-1240,
    560, 5705)), 1, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0478 : BasePool := (.node gPool2p18_pool18_part_0476
    gPool2p18_pool18_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0479 : BasePool := (.leaf ⟨((5015, -1360, 2720), (-2896,
    -535, 5072), (-928,
    -5680, -1129)), 1, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0480 : BasePool := (.leaf ⟨((2975, 4760, 1700), (-1496,
    -1055, 5572), (4828,
    -3260, 679)), 1, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0481 : BasePool := (.node gPool2p18_pool18_part_0479
    gPool2p18_pool18_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0482 : BasePool := (.node gPool2p18_pool18_part_0478
    gPool2p18_pool18_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0483 : BasePool := (.leaf ⟨((-3455, 4708, 544), (-4540,
    -3481, 1292),
    (1360, 340, 5695)), 1, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0484 : BasePool := (.leaf ⟨((-5735, -980, -740), (-140,
    4033, -4256), (1220,
    -4144, -3967)), 1, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0485 : BasePool := (.node gPool2p18_pool18_part_0483
    gPool2p18_pool18_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0486 : BasePool := (.leaf ⟨((2665, 3472, 3904), (-4720,
    3479, 128),
    (-2240, -3200, 4375)), 1, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0487 : BasePool := (.leaf ⟨((-4135, -3700, -1900), (1900,
    703, -5504),
    (3700, -4496, 703)), 1, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0488 : BasePool := (.node gPool2p18_pool18_part_0486
    gPool2p18_pool18_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0489 : BasePool := (.node gPool2p18_pool18_part_0485
    gPool2p18_pool18_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0490 : BasePool := (.node gPool2p18_pool18_part_0482
    gPool2p18_pool18_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0491 : BasePool := (.leaf ⟨((1375, 2740, 5000),
    (4916, -3175, 388), (2888, 4100, -3041)), 2, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0492 : BasePool := (.leaf ⟨((-425, 760, -5800), (-5576,
    1705, 632), (1768, 5560, 599)), 2, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0493 : BasePool := (.node gPool2p18_pool18_part_0491
    gPool2p18_pool18_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0494 : BasePool := (.leaf ⟨((2465, -952, 5236), (5320,
    289, -2452), (140, 5780, 985)), 2, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0495 : BasePool := (.leaf ⟨((2839, 4352, 2720), (5120,
    -2615,
    -1160), (352, 2936, -5065)), 4, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0496 : BasePool := (.node gPool2p18_pool18_part_0494
    gPool2p18_pool18_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0497 : BasePool := (.node gPool2p18_pool18_part_0493
    gPool2p18_pool18_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0498 : BasePool := (.leaf ⟨((5537, -1484, 1240),
    (-884, -5287, -2380), (1720, 2060, -5215)), 4, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0499 : BasePool := (.leaf ⟨((4825, -700, 3260), (-1052,
    -5761, 320), (3164, -848, -4865)), 4, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0500 : BasePool := (.node gPool2p18_pool18_part_0498
    gPool2p18_pool18_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0501 : BasePool := (.leaf ⟨((3145, -1360, 4760),
    (-4496, -3145, 2072), (2072, -4760, -2729)), 4, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0502 : BasePool := (.leaf ⟨((-1825, -4760, -2900),
    (1624, 2465, -5068), (5332, -2380, 551)), 4, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0503 : BasePool := (.node gPool2p18_pool18_part_0501
    gPool2p18_pool18_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0504 : BasePool := (.node gPool2p18_pool18_part_0500
    gPool2p18_pool18_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0505 : BasePool := (.node gPool2p18_pool18_part_0497
    gPool2p18_pool18_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0506 : BasePool := (.node gPool2p18_pool18_part_0490
    gPool2p18_pool18_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0507 : BasePool := (.node gPool2p18_pool18_part_0475
    gPool2p18_pool18_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0508 : BasePool := (.node gPool2p18_pool18_part_0444
    gPool2p18_pool18_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0509 : BasePool := (.node gPool2p18_pool18_part_0381
    gPool2p18_pool18_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p18_pool18_part_0510 : BasePool := (.node gPool2p18_pool18_part_0254
    gPool2p18_pool18_part_0509)

/-- Generated certificate root. -/
noncomputable def pool18 : BasePool := gPool2p18_pool18_part_0510

theorem pool18_ok : poolValid 17 23 dirs17 dirs23 pool18 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
