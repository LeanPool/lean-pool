/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p38 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool38` for the quad geo pool1p38 case. -/
noncomputable abbrev gPool1p38_pool38_part_0000 : BasePool := (.leaf ⟨((2145, 3978, -1746), (3330,
    -255, 3510), (2790, -2754, -2847)), 0, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0001 : BasePool := (.leaf ⟨((-4545, 234, 1662), (690,
    -4113,
    2466), (1530, 2550, 3825)), 0, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0002 : BasePool := (.node gPool1p38_pool38_part_0000
    gPool1p38_pool38_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0003 : BasePool := (.leaf ⟨((-2145, -4230, -990), (990,
    -1551,
    4482), (-4230, 1782, 1551)), 0, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0004 : BasePool := (.leaf ⟨((3105, 3390, 1530), (-2070,
    3231, -2958),
    (-3090, 1242, 3519)), 0, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0005 : BasePool := (.node gPool1p38_pool38_part_0003
    gPool1p38_pool38_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0006 : BasePool := (.node gPool1p38_pool38_part_0002
    gPool1p38_pool38_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0007 : BasePool := (.leaf ⟨((-2655, -2550, -3150),
    (-3330,
    3519, -42), (2310, 2142, -3681)), 0, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0008 : BasePool := (.leaf ⟨((-2145, -4338, 234), (-4230,
    2145,
    990), (-990, 234, -4737)), 0, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0009 : BasePool := (.node gPool1p38_pool38_part_0007
    gPool1p38_pool38_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0010 : BasePool := (.leaf ⟨((255, 2754, 3978), (3510,
    -2847,
    1746), (3330, 2790, -2145)), 0, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0011 : BasePool := (.leaf ⟨((-3231, 1242, -3390), (-2958,
    -3519,
    1530), (-2070, 3090, 3105)), 0, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0012 : BasePool := (.node gPool1p38_pool38_part_0010
    gPool1p38_pool38_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0013 : BasePool := (.node gPool1p38_pool38_part_0009
    gPool1p38_pool38_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0014 : BasePool := (.node gPool1p38_pool38_part_0006
    gPool1p38_pool38_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0015 : BasePool := (.leaf ⟨((-3231, -3390,
    1242), (-2070, 3105, 3090), (-2958, 1530, -3519)), 0, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0016 : BasePool := (.leaf ⟨((4671, -150,
    -1278), (-990, 2655, -3930), (822, 4050, 2529)), 0, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0017 : BasePool := (.node gPool1p38_pool38_part_0015
    gPool1p38_pool38_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0018 : BasePool := (.leaf ⟨((-2175, -4050,
    -1530), (-4266, 1713, 1530), (-738, 2034, -4335)), 0, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0019 : BasePool := (.leaf ⟨((3105, 2070, -3090),
    (3390, -3231, 1242), (-1530, -2958, -3519)), 0, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0020 : BasePool := (.node gPool1p38_pool38_part_0018
    gPool1p38_pool38_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0021 : BasePool := (.node gPool1p38_pool38_part_0017
    gPool1p38_pool38_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0022 : BasePool := (.leaf ⟨((3105,
    -1794, 3258), (3510, 2817, -1794), (-1230, 3510, 3105)), 0, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0023 : BasePool := (.leaf ⟨((-2145, -4230,
    990), (990, -1551, -4482), (4230, -1782, 1551)), 0, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0024 : BasePool := (.node gPool1p38_pool38_part_0022
    gPool1p38_pool38_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0025 : BasePool := (.leaf ⟨((-2175, -4050,
    1530), (-4266, 1713, -1530), (738, -2034, -4335)), 0, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0026 : BasePool := (.leaf ⟨((1215, 3630, 2970),
    (-4554, 1647, -150), (-1122, -2754, 3825)), 0, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0027 : BasePool := (.node gPool1p38_pool38_part_0025
    gPool1p38_pool38_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0028 : BasePool := (.node gPool1p38_pool38_part_0024
    gPool1p38_pool38_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0029 : BasePool := (.node gPool1p38_pool38_part_0021
    gPool1p38_pool38_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0030 : BasePool := (.node gPool1p38_pool38_part_0014
    gPool1p38_pool38_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0031 : BasePool := (.leaf ⟨((-4603, 1496, -220), (1496,
    4403, -1360), (-220, -1360, -4645)), 1, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0032 : BasePool := (.leaf ⟨((-3875, -2300, 1780), (-2452,
    989, -4060), (1564, -4148, -1955)), 1, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0033 : BasePool := (.node gPool1p38_pool38_part_0031
    gPool1p38_pool38_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0034 : BasePool := (.leaf ⟨((187, -884, -4760), (116,
    4763,
    -880), (4840, -80, 205)), 1, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0035 : BasePool := (.leaf ⟨((-4067, 2044, 1660), (2444,
    4067, 980), (-980, 1660, -4445)), 1, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0036 : BasePool := (.node gPool1p38_pool38_part_0034
    gPool1p38_pool38_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0037 : BasePool := (.node gPool1p38_pool38_part_0033
    gPool1p38_pool38_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0038 : BasePool := (.leaf ⟨((-3917, -1256, 2560), (856,
    -4667, -980), (2720, -340, 3995)), 1, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0039 : BasePool := (.leaf ⟨((-4603, -220, 1496), (220,
    4645,
    1360), (-1496, 1360, -4403)), 1, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0040 : BasePool := (.node gPool1p38_pool38_part_0038
    gPool1p38_pool38_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0041 : BasePool := (.leaf ⟨((-3875, 1780, -2300), (-1564,
    1955, 4148), (2452, 4060, -989)), 1, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0042 : BasePool := (.leaf ⟨((-187,
    4760, 884), (-4840, -205, 80), (116, -880, 4763)), 1, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0043 : BasePool := (.node gPool1p38_pool38_part_0041
    gPool1p38_pool38_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0044 : BasePool := (.node gPool1p38_pool38_part_0040
    gPool1p38_pool38_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0045 : BasePool := (.node gPool1p38_pool38_part_0037
    gPool1p38_pool38_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0046 : BasePool := (.leaf ⟨((-3917, 2560, -1256), (-2720,
    -3995, 340), (-856, 980, 4667)), 1, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0047 : BasePool := (.leaf ⟨((4205, -2320, -640), (-1904,
    -3995, 1972), (-1472, -1460, -4379)), 1, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0048 : BasePool := (.node gPool1p38_pool38_part_0046
    gPool1p38_pool38_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0049 : BasePool := (.leaf ⟨((3643, -1580, 2776), (-340,
    3995, 2720), (-3176, -2240, 2893)), 1, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0050 : BasePool := (.leaf ⟨((-4205, 640, 2320), (1472,
    4379,
    1460), (-1904, 1972, -3995)), 1, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0051 : BasePool := (.node gPool1p38_pool38_part_0049
    gPool1p38_pool38_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0052 : BasePool := (.node gPool1p38_pool38_part_0048
    gPool1p38_pool38_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0053 : BasePool := (.leaf ⟨((-3643, -2776, 1580), (-3176,
    2893, -2240), (340, -2720, -3995)), 1, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0054 : BasePool := (.leaf ⟨((-4165, 1496, -1972), (1720,
    4525, -200), (1780, -872, -4421)), 1, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0055 : BasePool := (.node gPool1p38_pool38_part_0053
    gPool1p38_pool38_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0056 : BasePool := (.leaf ⟨((2845, 2284, -3188), (-2180,
    4195, 1060), (3260, 812, 3491)), 1, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0057 : BasePool := (.leaf ⟨((4645, -1220, 640), (1220,
    2597,
    -3904), (640, 3904, 2797)), 1, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0058 : BasePool := (.node gPool1p38_pool38_part_0056
    gPool1p38_pool38_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0059 : BasePool := (.node gPool1p38_pool38_part_0055
    gPool1p38_pool38_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0060 : BasePool := (.node gPool1p38_pool38_part_0052
    gPool1p38_pool38_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0061 : BasePool := (.node gPool1p38_pool38_part_0045
    gPool1p38_pool38_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0062 : BasePool := (.node gPool1p38_pool38_part_0030
    gPool1p38_pool38_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0063 : BasePool := (.leaf ⟨((3875, -772, 2804), (2900,
    1379,
    -3628), (-220, 4580,
    1565)), 1, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0064 : BasePool := (.leaf ⟨((3805, 2620, -1460), (2060,
    -3997, -1804), (-2180, 796,
    -4253)), 1, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0065 : BasePool := (.node gPool1p38_pool38_part_0063
    gPool1p38_pool38_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0066 : BasePool := (.leaf ⟨((-3875, -2804, 772), (220,
    -1565, -4580), (2900,
    -3628, 1379)), 1, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0067 : BasePool := (.leaf ⟨((-4645, -640, 1220), (640,
    2797,
    3904), (-1220, 3904,
    -2597)), 1, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0068 : BasePool := (.node gPool1p38_pool38_part_0066
    gPool1p38_pool38_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0069 : BasePool := (.node gPool1p38_pool38_part_0065
    gPool1p38_pool38_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0070 : BasePool := (.leaf ⟨((-1811, -4448, -640), (1120,
    -1115, 4580),
    (-4352, 1564, 1445)), 2, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0071 : BasePool := (.leaf ⟨((773, 4664, 1060), (4664,
    -973,
    880), (1060, 880,
    -4645)), 2, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0072 : BasePool := (.node gPool1p38_pool38_part_0070
    gPool1p38_pool38_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0073 : BasePool := (.leaf ⟨((2275, 700, 4220), (2548,
    -4061,
    -700), (3436, 2548,
    -2275)), 2, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0074 : BasePool := (.leaf ⟨((-2971, -3280, 1972), (2672,
    -3565, -1904), (2740, -80,
    3995)), 2, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0075 : BasePool := (.node gPool1p38_pool38_part_0073
    gPool1p38_pool38_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0076 : BasePool := (.node gPool1p38_pool38_part_0072
    gPool1p38_pool38_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0077 : BasePool := (.node gPool1p38_pool38_part_0069
    gPool1p38_pool38_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0078 : BasePool := (.leaf ⟨((4613, 680, -1316), (-1400,
    595,
    -4600),
    (-484, 4760, 763)), 2, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0079 : BasePool := (.leaf ⟨((-4069, -340, 2608), (1708,
    -3995, 2144), (2000,
    2720, 3475)), 2, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0080 : BasePool := (.node gPool1p38_pool38_part_0078
    gPool1p38_pool38_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0081 : BasePool := (.leaf ⟨((-2083, -1060, -4244),
    (-2420,
    4195, 140), (3644,
    2180, -2333)), 2, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0082 : BasePool := (.leaf ⟨((-1699, -220, -4532), (-4268,
    -1565, 1676), (-1540, 4580,
    355)), 2, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0083 : BasePool := (.node gPool1p38_pool38_part_0081
    gPool1p38_pool38_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0084 : BasePool := (.node gPool1p38_pool38_part_0080
    gPool1p38_pool38_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0085 : BasePool := (.leaf ⟨((595, -680, 4760), (-4024,
    2555,
    868), (-2632,
    -4060, -251)), 2, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0086 : BasePool := (.leaf ⟨((925, 3220, 3500), (4676, 35,
    -1268), (-868, 3620,
    -3101)), 2, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0087 : BasePool := (.node gPool1p38_pool38_part_0085
    gPool1p38_pool38_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0088 : BasePool := (.leaf ⟨((-3301, -3232, -1460), (320,
    1715, -4520), (3532,
    -3176, -955)), 2, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0089 : BasePool := (.leaf ⟨((-851, -4232, -2200), (2840,
    -2245, 3220), (-3832, -724,
    2875)), 2, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0090 : BasePool := (.node gPool1p38_pool38_part_0088
    gPool1p38_pool38_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0091 : BasePool := (.node gPool1p38_pool38_part_0087
    gPool1p38_pool38_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0092 : BasePool := (.node gPool1p38_pool38_part_0084
    gPool1p38_pool38_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0093 : BasePool := (.node gPool1p38_pool38_part_0077
    gPool1p38_pool38_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0094 : BasePool := (.leaf ⟨((35, 3620, 3220), (-1268,
    -3101, 3500), (4676, -868, 925)), 2, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0095 : BasePool := (.leaf ⟨((541, -2588, -4060), (-1460,
    3805,
    -2620), (4588, 1516, -355)), 2, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0096 : BasePool := (.node gPool1p38_pool38_part_0094
    gPool1p38_pool38_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0097 : BasePool := (.leaf ⟨((-4475, -956, 1592), (1220,
    -4645, 640), (1400, 992, 4531)), 2, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0098 : BasePool := (.leaf ⟨((205, 880, 4760), (-80,
    -4763,
    884),
    (4840, -116, -187)), 2, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0099 : BasePool := (.node gPool1p38_pool38_part_0097
    gPool1p38_pool38_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0100 : BasePool := (.node gPool1p38_pool38_part_0096
    gPool1p38_pool38_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0101 : BasePool := (.leaf ⟨((3155, 2600, -2600), (-3640,
    2693,
    -1724), (520, 3076, 3707)), 2, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0102 : BasePool := (.leaf ⟨((2555, -868, 4024), (-4060,
    251,
    2632),
    (-680, -4760, -595)), 2, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0103 : BasePool := (.node gPool1p38_pool38_part_0101
    gPool1p38_pool38_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0104 : BasePool := (.leaf ⟨((1715, 3176, 3232), (-4520,
    955,
    1460),
    (320, -3532, 3301)), 2, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0105 : BasePool := (.leaf ⟨((1565, 2804, 3628), (-220,
    3875,
    -2900), (-4580,
    772, 1379)), 2, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0106 : BasePool := (.node gPool1p38_pool38_part_0104
    gPool1p38_pool38_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0107 : BasePool := (.node gPool1p38_pool38_part_0103
    gPool1p38_pool38_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0108 : BasePool := (.node gPool1p38_pool38_part_0100
    gPool1p38_pool38_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0109 : BasePool := (.leaf ⟨((4645, -992, 956), (640,
    4531,
    1592), (-1220, -1400, 4475)), 2, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0110 : BasePool := (.leaf ⟨((-4613, 1316, -680), (-484,
    763,
    4760),
    (1400, 4600, -595)), 3, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0111 : BasePool := (.node gPool1p38_pool38_part_0109
    gPool1p38_pool38_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0112 : BasePool := (.leaf ⟨((4069, -2608, 340), (-2000,
    -3475, -2720),
    (1708, 2144, -3995)), 3, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0113 : BasePool := (.leaf ⟨((-2971, 1972, -3280), (-2740,
    -3995, 80), (-2672,
    1904, 3565)), 3, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0114 : BasePool := (.node gPool1p38_pool38_part_0112
    gPool1p38_pool38_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0115 : BasePool := (.node gPool1p38_pool38_part_0111
    gPool1p38_pool38_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0116 : BasePool := (.leaf ⟨((1699, 4532, 220), (-1540,
    355,
    4580),
    (4268, -1676, 1565)), 3, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0117 : BasePool := (.leaf ⟨((-595, -4760, 680), (2632,
    251,
    4060), (-4024,
    868, 2555)), 3, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0118 : BasePool := (.node gPool1p38_pool38_part_0116
    gPool1p38_pool38_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0119 : BasePool := (.leaf ⟨((-109, -4112, -2560), (4720,
    485, -980), (1088,
    -2516, 3995)), 3, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0120 : BasePool := (.leaf ⟨((-1811, -640, -4448), (4352,
    -1445, -1564), (-1120,
    -4580, 1115)), 3, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0121 : BasePool := (.node gPool1p38_pool38_part_0119
    gPool1p38_pool38_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0122 : BasePool := (.node gPool1p38_pool38_part_0118
    gPool1p38_pool38_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0123 : BasePool := (.node gPool1p38_pool38_part_0115
    gPool1p38_pool38_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0124 : BasePool := (.node gPool1p38_pool38_part_0108
    gPool1p38_pool38_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0125 : BasePool := (.node gPool1p38_pool38_part_0093
    gPool1p38_pool38_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0126 : BasePool := (.node gPool1p38_pool38_part_0062
    gPool1p38_pool38_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0127 : BasePool := (.leaf ⟨((-773,
    -1060, -4664), (-1060, 4645, -880), (4664, 880, -973)), 3, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0128 : BasePool := (.leaf ⟨((-4403, 680,
    -1904), (-1960, -2555, 3620), (-496, 4060, 2597)), 3, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0129 : BasePool := (.node gPool1p38_pool38_part_0127
    gPool1p38_pool38_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0130 : BasePool := (.leaf ⟨((3301, 1460,
    3232), (3532, -955, -3176), (-320, 4520, -1715)), 3, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0131 : BasePool := (.leaf ⟨((-1819, 2380, -3808),
    (-3892, -2885, 56), (-2240, 3080, 2995)), 3, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0132 : BasePool := (.node gPool1p38_pool38_part_0130
    gPool1p38_pool38_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0133 : BasePool := (.node gPool1p38_pool38_part_0129
    gPool1p38_pool38_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0134 : BasePool := (.leaf ⟨((-1619, -3880,
    -2408), (-1592, -1915, 4156), (-4280, 2180, -635)), 3, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0135 : BasePool := (.leaf ⟨((851, 2200, 4232),
    (3832, -2875, 724), (2840, 3220, -2245)), 3, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0136 : BasePool := (.node gPool1p38_pool38_part_0134
    gPool1p38_pool38_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0137 : BasePool := (.leaf ⟨((-3565, 2320, -2320),
    (-3248, -2011, 2980), (464, 3748, 3035)), 3, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0138 : BasePool := (.leaf ⟨((-3923, 2264, 1720), (-136,
    -3077, 3740), (2840, 2980, 2555)), 3, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0139 : BasePool := (.node gPool1p38_pool38_part_0137
    gPool1p38_pool38_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0140 : BasePool := (.node gPool1p38_pool38_part_0136
    gPool1p38_pool38_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0141 : BasePool := (.node gPool1p38_pool38_part_0133
    gPool1p38_pool38_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0142 : BasePool := (.leaf ⟨((-3155, 2600,
    -2600), (-520, -3707, -3076), (-3640, -1724, 2693)), 3, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0143 : BasePool := (.leaf ⟨((-1715, -3232,
    -3176), (320, 3301, -3532), (4520, -1460, -955)), 3, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0144 : BasePool := (.node gPool1p38_pool38_part_0142
    gPool1p38_pool38_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0145 : BasePool := (.leaf ⟨((-2555,
    -4024, 868), (680, 595, 4760), (-4060, 2632, 251)), 3, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0146 : BasePool := (.leaf ⟨((3355, 620,
    -3440), (3220, 1307, 3376), (1360, -4624, 493)), 3, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0147 : BasePool := (.node gPool1p38_pool38_part_0145
    gPool1p38_pool38_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0148 : BasePool := (.node gPool1p38_pool38_part_0144
    gPool1p38_pool38_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0149 : BasePool := (.leaf ⟨((-2387, -4216, -40), (-4184,
    2363, 620), (-520, 340, -4805)), 4, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0150 : BasePool := (.leaf ⟨((-4379,
    -1972, -640), (-1460, 3995, -2320), (1472, -1904, -4205)), 4, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0151 : BasePool := (.node gPool1p38_pool38_part_0149
    gPool1p38_pool38_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0152 : BasePool := (.leaf ⟨((-2083, -3644, -2420), (4244,
    -2333, -140), (-1060, -2180, 4195)), 4, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0153 : BasePool := (.leaf ⟨((3301, -3232, 1460), (-320,
    1715, 4520), (-3532, -3176, 955)), 4, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0154 : BasePool := (.node gPool1p38_pool38_part_0152
    gPool1p38_pool38_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0155 : BasePool := (.node gPool1p38_pool38_part_0151
    gPool1p38_pool38_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0156 : BasePool := (.node gPool1p38_pool38_part_0148
    gPool1p38_pool38_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0157 : BasePool := (.node gPool1p38_pool38_part_0141
    gPool1p38_pool38_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0158 : BasePool := (.leaf ⟨((-1883, -4144, -1660), (1456,
    1133, -4480), (4220, -2240, 805)),
    4, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0159 : BasePool := (.leaf ⟨((157, -3124, -3700), (4324,
    1757, -1300), (2180, -3260, 2845)), 4, 1,
    11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0160 : BasePool := (.node gPool1p38_pool38_part_0158
    gPool1p38_pool38_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0161 : BasePool := (.leaf ⟨((-1885, -3980, 2020), (-3908,
    2531, 1340), (-2156, -1108, -4195)), 4,
    1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0162 : BasePool := (.leaf ⟨((1613, 2560, 3784), (1760,
    3355,
    -3020), (-4216, 2380, 187)), 4, 2, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0163 : BasePool := (.node gPool1p38_pool38_part_0161
    gPool1p38_pool38_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0164 : BasePool := (.node gPool1p38_pool38_part_0160
    gPool1p38_pool38_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0165 : BasePool := (.leaf ⟨((-3301, -1460, 3232), (-3532,
    955, -3176), (320, -4520, -1715)),
    4, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0166 : BasePool := (.leaf ⟨((157, -3700, -3124), (2180,
    2845, -3260), (4324, -1300, 1757)), 4, 2,
    9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0167 : BasePool := (.node gPool1p38_pool38_part_0165
    gPool1p38_pool38_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0168 : BasePool := (.leaf ⟨((205, 3920, 2840), (-4336,
    -1115, 1852), (2152, -2620, 3461)), 4, 2,
    9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0169 : BasePool := (.leaf ⟨((1885, -2020, 3980), (-2156,
    -4195, -1108), (3908, -1340, -2531)), 4, 2, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0170 : BasePool := (.node gPool1p38_pool38_part_0168
    gPool1p38_pool38_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0171 : BasePool := (.node gPool1p38_pool38_part_0167
    gPool1p38_pool38_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0172 : BasePool := (.node gPool1p38_pool38_part_0164
    gPool1p38_pool38_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0173 : BasePool := (.leaf ⟨((2779, 2000, 3428), (1328,
    3475,
    -3104), (-3740, 2720,
    1445)), 4, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0174 : BasePool := (.leaf ⟨((4645, 320, 1340), (1376,
    -845,
    -4568), (-68, 4760, -901)), 4,
    3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0175 : BasePool := (.node gPool1p38_pool38_part_0173
    gPool1p38_pool38_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0176 : BasePool := (.leaf ⟨((4133, -1340, -2144), (1340,
    4645, -320), (2144, -320, 4333)), 4,
    3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0177 : BasePool := (.leaf ⟨((4403, -680, -1904), (-1960,
    -2555, -3620), (-496, 4060, -2597)), 4, 3,
    11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0178 : BasePool := (.node gPool1p38_pool38_part_0176
    gPool1p38_pool38_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0179 : BasePool := (.node gPool1p38_pool38_part_0175
    gPool1p38_pool38_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0180 : BasePool := (.leaf ⟨((4421, 460, -1928), (-628,
    4795,
    -296), (1880, 520, 4435)),
    4, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0181 : BasePool := (.leaf ⟨((3355, 3020, 1760), (-3124,
    3685, -368), (-1568, -880, 4499)), 4, 3,
    13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0182 : BasePool := (.node gPool1p38_pool38_part_0180
    gPool1p38_pool38_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0183 : BasePool := (.leaf ⟨((4795, -520, -460), (296,
    4435,
    -1928), (628, 1880, 4421)), 4, 3,
    16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0184 : BasePool := (.leaf ⟨((-2779, -3428, -2000), (3740,
    -1445, -2720), (1328, -3104, 3475)), 4, 4, 5,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0185 : BasePool := (.node gPool1p38_pool38_part_0183
    gPool1p38_pool38_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0186 : BasePool := (.node gPool1p38_pool38_part_0182
    gPool1p38_pool38_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0187 : BasePool := (.node gPool1p38_pool38_part_0179
    gPool1p38_pool38_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0188 : BasePool := (.node gPool1p38_pool38_part_0172
    gPool1p38_pool38_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0189 : BasePool := (.node gPool1p38_pool38_part_0157
    gPool1p38_pool38_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0190 : BasePool := (.leaf ⟨((4645, 1340, 320), (68, 901,
    -4760),
    (-1376, 4568, 845)), 4, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0191 : BasePool := (.leaf ⟨((4421, -1928, 460), (-1880,
    -4435, -520), (628,
    296, -4795)), 4, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0192 : BasePool := (.node gPool1p38_pool38_part_0190
    gPool1p38_pool38_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0193 : BasePool := (.leaf ⟨((-3451, -3332, -680), (1660,
    -805, -4480), (2968,
    -3424, 1715)), 4, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0194 : BasePool := (.leaf ⟨((4133, -2144, -1340), (-2144,
    -4333, 320), (-1340, 320,
    -4645)), 4, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0195 : BasePool := (.node gPool1p38_pool38_part_0193
    gPool1p38_pool38_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0196 : BasePool := (.node gPool1p38_pool38_part_0192
    gPool1p38_pool38_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0197 : BasePool := (.leaf ⟨((-4795, 460, 520), (628,
    4421,
    1880), (-296,
    1928, -4435)), 4, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0198 : BasePool := (.leaf ⟨((-2555, 680, -4060), (1960,
    4403, -496), (3620, -1904,
    -2597)), 4, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0199 : BasePool := (.node gPool1p38_pool38_part_0197
    gPool1p38_pool38_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0200 : BasePool := (.leaf ⟨((-3635, -1936, 2552), (880,
    -4315, -2020), (3080,
    -1052, 3589)), 4, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0201 : BasePool := (.leaf ⟨((-3355, -3392, 844), (-2560,
    3181, 2608), (-2380, 1360,
    -3995)), 4, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0202 : BasePool := (.node gPool1p38_pool38_part_0200
    gPool1p38_pool38_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0203 : BasePool := (.node gPool1p38_pool38_part_0199
    gPool1p38_pool38_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0204 : BasePool := (.node gPool1p38_pool38_part_0196
    gPool1p38_pool38_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0205 : BasePool := (.leaf ⟨((4165, 884, 2312), (1780,
    2075,
    -4000),
    (-1720, 4288, 1459)), 4, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0206 : BasePool := (.leaf ⟨((-2915, -3748, -964), (620,
    739,
    -4748), (3820,
    -2980, 35)), 4, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0207 : BasePool := (.node gPool1p38_pool38_part_0205
    gPool1p38_pool38_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0208 : BasePool := (.leaf ⟨((-2555, -4060, 680), (3620,
    -2597, -1904), (1960,
    -496, 4403)), 4, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0209 : BasePool := (.leaf ⟨((-3635, 2552, -1936), (-3080,
    -3589, 1052), (-880, 2020,
    4315)), 4, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0210 : BasePool := (.node gPool1p38_pool38_part_0208
    gPool1p38_pool38_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0211 : BasePool := (.node gPool1p38_pool38_part_0207
    gPool1p38_pool38_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0212 : BasePool := (.leaf ⟨((2915, 964, 3748), (3820, 35,
    -2980), (-620,
    4748, -739)), 4, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0213 : BasePool := (.leaf ⟨((485, 1552, 4564), (-80,
    4589,
    -1552), (-4820, 80, 485)),
    4, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0214 : BasePool := (.node gPool1p38_pool38_part_0212
    gPool1p38_pool38_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0215 : BasePool := (.leaf ⟨((-3355, 844, -3392), (-2380,
    -3995, 1360), (-2560, 2608,
    3181)), 4, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0216 : BasePool := (.leaf ⟨((-4165, -2312, -884), (-1720,
    1459, 4288), (-1780, 4000,
    -2075)), 4, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0217 : BasePool := (.node gPool1p38_pool38_part_0215
    gPool1p38_pool38_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0218 : BasePool := (.node gPool1p38_pool38_part_0214
    gPool1p38_pool38_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0219 : BasePool := (.node gPool1p38_pool38_part_0211
    gPool1p38_pool38_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0220 : BasePool := (.node gPool1p38_pool38_part_0204
    gPool1p38_pool38_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0221 : BasePool := (.leaf ⟨((-4165, -680, -2380), (-1496,
    4403, 1360), (1972, 1904, -3995)), 3, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0222 : BasePool := (.leaf ⟨((1197, 2280, 4104), (-4104,
    2565,
    -228), (-2280, -3420, 2565)), 0, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0223 : BasePool := (.node gPool1p38_pool38_part_0221
    gPool1p38_pool38_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0224 : BasePool := (.leaf ⟨((2529, -822, -4050), (-1278,
    -4671, 150), (-3930, 990, -2655)), 0, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0225 : BasePool := (.leaf ⟨((-1285, 920, -4580), (4520,
    -955,
    -1460), (-1180, -4660, -605)), 2, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0226 : BasePool := (.node gPool1p38_pool38_part_0224
    gPool1p38_pool38_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0227 : BasePool := (.node gPool1p38_pool38_part_0223
    gPool1p38_pool38_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0228 : BasePool := (.leaf ⟨((-1551, -4230, -1782),
    (990, -2145, 4230), (-4482, 990, 1551)), 0, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0229 : BasePool := (.leaf ⟨((-1551, -1782, -4230),
    (-4482,
    1551, 990), (990, 4230, -2145)), 0, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0230 : BasePool := (.node gPool1p38_pool38_part_0228
    gPool1p38_pool38_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0231 : BasePool := (.leaf ⟨((2385, -630, 4170), (-2226,
    -4257, 630), (3582, -2226, -2385)), 0, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0232 : BasePool := (.leaf ⟨((4335, -2142, -306), (630,
    1905,
    -4410), (2070, 3906, 1983)), 0, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0233 : BasePool := (.node gPool1p38_pool38_part_0231
    gPool1p38_pool38_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0234 : BasePool := (.node gPool1p38_pool38_part_0230
    gPool1p38_pool38_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0235 : BasePool := (.node gPool1p38_pool38_part_0227
    gPool1p38_pool38_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0236 : BasePool := (.leaf ⟨((-1115, -3920,
    2620), (-2992, 2669, 2720), (-3644, -992, -3035)), 1, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0237 : BasePool := (.leaf ⟨((-3269, 3208,
    -1580), (3400, 2125, -2720), (-1108, -2944, -3685)), 1, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0238 : BasePool := (.node gPool1p38_pool38_part_0236
    gPool1p38_pool38_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0239 : BasePool := (.leaf ⟨((3397,
    2380, -2504), (2740, -3995, -80), (-2104, -1360, -4147)), 1, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0240 : BasePool := (.leaf ⟨((1115, -2620,
    3920), (3644, 3035, 992), (-2992, 2720, 2669)), 1, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0241 : BasePool := (.node gPool1p38_pool38_part_0239
    gPool1p38_pool38_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0242 : BasePool := (.node gPool1p38_pool38_part_0238
    gPool1p38_pool38_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0243 : BasePool := (.leaf ⟨((-173,
    -4280, -2264), (4520, -955, 1460), (-1736, -2060, 4027)), 1, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0244 : BasePool := (.leaf ⟨((2461, -3740,
    1852), (-4148, -1955, 1564), (-460, -2380, -4195)), 1, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0245 : BasePool := (.node gPool1p38_pool38_part_0243
    gPool1p38_pool38_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0246 : BasePool := (.leaf ⟨((-4387,
    1580, 1316), (-1180, 605, -4660), (-1684, -4540, -163)), 1, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0247 : BasePool := (.leaf ⟨((-4387, 1316,
    1580), (-1684, -163, -4540), (-1180, -4660, 605)), 1, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0248 : BasePool := (.node gPool1p38_pool38_part_0246
    gPool1p38_pool38_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0249 : BasePool := (.node gPool1p38_pool38_part_0245
    gPool1p38_pool38_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0250 : BasePool := (.node gPool1p38_pool38_part_0242
    gPool1p38_pool38_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0251 : BasePool := (.node gPool1p38_pool38_part_0235
    gPool1p38_pool38_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0252 : BasePool := (.node gPool1p38_pool38_part_0220
    gPool1p38_pool38_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0253 : BasePool := (.node gPool1p38_pool38_part_0189
    gPool1p38_pool38_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0254 : BasePool := (.node gPool1p38_pool38_part_0126
    gPool1p38_pool38_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0255 : BasePool := (.leaf ⟨((-2075, 976, -4268), (3280,
    3475, -800), (2900, -3232,
    -2149)), 1, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0256 : BasePool := (.leaf ⟨((-1915, 4280, -1220), (-4072,
    -2221, -1400), (-1796, 472,
    4475)), 2, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0257 : BasePool := (.node gPool1p38_pool38_part_0255
    gPool1p38_pool38_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0258 : BasePool := (.leaf ⟨((-2725, -4000, 220), (-128,
    -179, -4840), (4004, -2728,
    -5)), 2, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0259 : BasePool := (.leaf ⟨((-3973, -964, -2600), (2236,
    1573, -4000), (1640, -4480, -845)),
    2, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0260 : BasePool := (.node gPool1p38_pool38_part_0258
    gPool1p38_pool38_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0261 : BasePool := (.node gPool1p38_pool38_part_0257
    gPool1p38_pool38_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0262 : BasePool := (.leaf ⟨((-2333, -4244, 140), (3644,
    -2083, -2420), (2180,
    -1060, 4195)), 2, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0263 : BasePool := (.leaf ⟨((-2075, 3280, 2900), (-976,
    -3475, 3232), (4268, 800,
    2149)), 2, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0264 : BasePool := (.node gPool1p38_pool38_part_0262
    gPool1p38_pool38_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0265 : BasePool := (.leaf ⟨((2149, -800, 4268), (3232,
    3475,
    -976), (-2900, 3280,
    2075)), 2, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0266 : BasePool := (.leaf ⟨((-2851, 620, 3868), (-868,
    -4765, 124), (3820, -620, 2915)), 2,
    3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0267 : BasePool := (.node gPool1p38_pool38_part_0265
    gPool1p38_pool38_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0268 : BasePool := (.node gPool1p38_pool38_part_0264
    gPool1p38_pool38_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0269 : BasePool := (.node gPool1p38_pool38_part_0261
    gPool1p38_pool38_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0270 : BasePool := (.leaf ⟨((-4195, -2020, -1340), (2156,
    -1885, -3908),
    (1108, -3980, 2531)), 2, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0271 : BasePool := (.leaf ⟨((-827, -1400, -4564), (-4760,
    595, 680), (364,
    4600, -1477)), 2, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0272 : BasePool := (.node gPool1p38_pool38_part_0270
    gPool1p38_pool38_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0273 : BasePool := (.leaf ⟨((-4195, 1340, 2020), (-2380,
    -3043, -2924),
    (460, -3524, 3293)), 2, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0274 : BasePool := (.leaf ⟨((1229, 4072, -2320), (-2840,
    2555, 2980), (3728,
    604, 3035)), 3, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0275 : BasePool := (.node gPool1p38_pool38_part_0273
    gPool1p38_pool38_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0276 : BasePool := (.node gPool1p38_pool38_part_0272
    gPool1p38_pool38_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0277 : BasePool := (.leaf ⟨((-2075, 2900, 3280), (4268,
    2149, 800),
    (-976, 3232, -3475)), 3, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0278 : BasePool := (.leaf ⟨((205, 80, 4840), (-4816,
    -485,
    212), (488,
    -4820, 59)), 3, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0279 : BasePool := (.node gPool1p38_pool38_part_0277
    gPool1p38_pool38_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0280 : BasePool := (.leaf ⟨((-2333, 140, -4244), (-2180,
    -4195, 1060), (-3644,
    2420, 2083)), 3, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0281 : BasePool := (.leaf ⟨((-3973, -2600, -964), (-1640,
    845, 4480), (-2236, 4000,
    -1573)), 3, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0282 : BasePool := (.node gPool1p38_pool38_part_0280
    gPool1p38_pool38_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0283 : BasePool := (.node gPool1p38_pool38_part_0279
    gPool1p38_pool38_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0284 : BasePool := (.node gPool1p38_pool38_part_0276
    gPool1p38_pool38_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0285 : BasePool := (.node gPool1p38_pool38_part_0269
    gPool1p38_pool38_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0286 : BasePool := (.leaf ⟨((-2851, 3868, 620), (-3820,
    -2915, 620), (868, -124, 4765)), 3, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0287 : BasePool := (.leaf ⟨((-827, -4564, -1400), (-364,
    1477,
    -4600), (4760, -680, -595)), 3, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0288 : BasePool := (.node gPool1p38_pool38_part_0286
    gPool1p38_pool38_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0289 : BasePool := (.leaf ⟨((-3259, 3112, -1780), (1640,
    -845, -4480), (-3188, -3616, -485)), 3, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0290 : BasePool := (.leaf ⟨((3685, -1108, 2944), (1580,
    -3269, -3208), (2720, 3400, -2125)), 3, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0291 : BasePool := (.node gPool1p38_pool38_part_0289
    gPool1p38_pool38_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0292 : BasePool := (.node gPool1p38_pool38_part_0288
    gPool1p38_pool38_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0293 : BasePool := (.leaf ⟨((-221, 4420,
    -1972), (-340, 1955, 4420), (4828, 340, 221)), 2, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0294 : BasePool := (.leaf ⟨((3995, -1972, 1904),
    (-2380, -4165, 680), (1360, -1496, -4403)), 1, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0295 : BasePool := (.node gPool1p38_pool38_part_0293
    gPool1p38_pool38_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0296 : BasePool := (.leaf ⟨((-945, 3390,
    -3330), (-4410, 639, 1902), (1770, 3402, 2961)), 0, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0297 : BasePool := (.leaf ⟨((1905, 3150, -3150),
    (630, 3201, 3582), (4410, -1818, 849)), 0, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0298 : BasePool := (.node gPool1p38_pool38_part_0296
    gPool1p38_pool38_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0299 : BasePool := (.node gPool1p38_pool38_part_0295
    gPool1p38_pool38_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0300 : BasePool := (.node gPool1p38_pool38_part_0292
    gPool1p38_pool38_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0301 : BasePool := (.leaf ⟨((2415,
    594, 4158), (-2970, 3633, 1206), (-2970, -3150, 2175)), 0, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0302 : BasePool := (.leaf ⟨((1925, 1400,
    4220), (2248, 3661, -2240), (-3836, 2848, 805)), 1, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0303 : BasePool := (.node gPool1p38_pool38_part_0301
    gPool1p38_pool38_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0304 : BasePool := (.leaf ⟨((845, -3616,
    3112), (4480, -485, -1780), (1640, 3188, 3259)), 2, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0305 : BasePool := (.leaf ⟨((-3825, -1530,
    -2550), (2550, -3825, -1530), (-1530, -2550, 3825)), 0, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0306 : BasePool := (.node gPool1p38_pool38_part_0304
    gPool1p38_pool38_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0307 : BasePool := (.node gPool1p38_pool38_part_0303
    gPool1p38_pool38_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0308 : BasePool := (.leaf ⟨((731, -2992, 3740), (2992,
    -2669, -2720), (3740, 2720, 1445)), 1, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0309 : BasePool := (.leaf ⟨((731,
    3740, -2992), (-3740, -1445, -2720), (-2992, 2720, 2669)), 1, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0310 : BasePool := (.node gPool1p38_pool38_part_0308
    gPool1p38_pool38_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0311 : BasePool := (.leaf ⟨((-4351, 418, 2090), (2090,
    -95,
    4370), (418, 4826, -95)), 3, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0312 : BasePool := (.leaf ⟨((-255,
    -1530, 4590), (-4302, 2175, 486), (-2214, -4050, -1473)), 0, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0313 : BasePool := (.node gPool1p38_pool38_part_0311
    gPool1p38_pool38_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0314 : BasePool := (.node gPool1p38_pool38_part_0310
    gPool1p38_pool38_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0315 : BasePool := (.node gPool1p38_pool38_part_0307
    gPool1p38_pool38_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0316 : BasePool := (.node gPool1p38_pool38_part_0300
    gPool1p38_pool38_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0317 : BasePool := (.node gPool1p38_pool38_part_0285
    gPool1p38_pool38_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0318 : BasePool := (.leaf ⟨((-3375, 1470, -3150), (-1638,
    -4545, -366), (-3066, 810, 3663)),
    0, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0319 : BasePool := (.leaf ⟨((-3917, -1880, -2144), (2840,
    -2245, -3220), (256, -3860, 2917)), 1, 3,
    13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0320 : BasePool := (.node gPool1p38_pool38_part_0318
    gPool1p38_pool38_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0321 : BasePool := (.leaf ⟨((-763, 2984, 3740), (1384,
    3763,
    -2720), (-4580, 640, -1445)), 1, 4,
    1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0322 : BasePool := (.leaf ⟨((-3917, -2144, -1880), (256,
    2917, -3860), (2840, -3220, -2245)), 1, 4, 10,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0323 : BasePool := (.node gPool1p38_pool38_part_0321
    gPool1p38_pool38_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0324 : BasePool := (.node gPool1p38_pool38_part_0320
    gPool1p38_pool38_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0325 : BasePool := (.leaf ⟨((-227, -4820, -436), (-4580,
    355, -1540), (1564, 340, -4573)), 2,
    2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0326 : BasePool := (.leaf ⟨((-227, -436, -4820), (1564,
    -4573, 340), (-4580, -1540, 355)), 3, 1, 13,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0327 : BasePool := (.node gPool1p38_pool38_part_0325
    gPool1p38_pool38_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0328 : BasePool := (.leaf ⟨((-255, 4590, 1530), (-2214,
    -1473, 4050), (4302, -486, 2175)), 0, 4, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0329 : BasePool := (.leaf ⟨((205, 2968, -3824), (-3560,
    -2501, -2132), (-3280, 2900, 2075)), 1, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0330 : BasePool := (.node gPool1p38_pool38_part_0328
    gPool1p38_pool38_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0331 : BasePool := (.node gPool1p38_pool38_part_0327
    gPool1p38_pool38_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0332 : BasePool := (.node gPool1p38_pool38_part_0324
    gPool1p38_pool38_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0333 : BasePool := (.leaf ⟨((-173, -3080, -3736), (4840,
    -5,
    -220), (136, -3740, 3077)), 2,
    3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0334 : BasePool := (.leaf ⟨((187, -4216, 2380), (4760,
    595,
    680), (-884, 2312, 4165)), 3, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0335 : BasePool := (.node gPool1p38_pool38_part_0333
    gPool1p38_pool38_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0336 : BasePool := (.leaf ⟨((849, -3150, 3582), (-4410,
    -1905, -630), (1818, -3150, -3201)), 0, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0337 : BasePool := (.leaf ⟨((-207, 2826, 3930), (-3090,
    -3105, 2070), (3726, -2418, 1935)), 0, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0338 : BasePool := (.node gPool1p38_pool38_part_0336
    gPool1p38_pool38_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0339 : BasePool := (.node gPool1p38_pool38_part_0335
    gPool1p38_pool38_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0340 : BasePool := (.leaf ⟨((-417, -4806, -450), (-4590,
    255, 1530), (-1494, 558, -4575)), 0, 1,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0341 : BasePool := (.leaf ⟨((1713, 4050, -2034), (-4266,
    2175, 738), (1530, 1530, 4335)), 0, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0342 : BasePool := (.node gPool1p38_pool38_part_0340
    gPool1p38_pool38_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0343 : BasePool := (.leaf ⟨((3633, 1206, -2970), (-3150,
    2175, -2970), (594, 4158, 2415)), 0, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0344 : BasePool := (.leaf ⟨((205, -3824, 2968), (-3280,
    2075, 2900), (-3560, -2132, -2501)), 1, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0345 : BasePool := (.node gPool1p38_pool38_part_0343
    gPool1p38_pool38_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0346 : BasePool := (.node gPool1p38_pool38_part_0342
    gPool1p38_pool38_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0347 : BasePool := (.node gPool1p38_pool38_part_0339
    gPool1p38_pool38_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0348 : BasePool := (.node gPool1p38_pool38_part_0332
    gPool1p38_pool38_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0349 : BasePool := (.leaf ⟨((4475, -472, -1796), (-1400,
    2221, -4072), (1220, 4280,
    1915)), 2, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0350 : BasePool := (.leaf ⟨((-1741, -4112, 1880), (-1360,
    -1445, -4420), (4312, -2116,
    -635)), 3, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0351 : BasePool := (.node gPool1p38_pool38_part_0349
    gPool1p38_pool38_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0352 : BasePool := (.leaf ⟨((-1285, 4580, 920), (1180,
    -605,
    4660), (4520, 1460,
    -955)), 1, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0353 : BasePool := (.leaf ⟨((493, 1360, 4624), (-3440,
    3355,
    -620), (-3376, -3220, 1307)),
    1, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0354 : BasePool := (.node gPool1p38_pool38_part_0352
    gPool1p38_pool38_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0355 : BasePool := (.node gPool1p38_pool38_part_0351
    gPool1p38_pool38_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0356 : BasePool := (.leaf ⟨((-1115, -4580, 1120), (-1564,
    1445, 4352), (-4448,
    640, -1811)), 1, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0357 : BasePool := (.leaf ⟨((1229, 2840, 3728), (-4072,
    2555, -604), (-2320, -2980,
    3035)), 1, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0358 : BasePool := (.node gPool1p38_pool38_part_0356
    gPool1p38_pool38_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0359 : BasePool := (.leaf ⟨((-3077, 136, -3740), (-3736,
    173, 3080), (220, 4840,
    -5)), 1, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0360 : BasePool := (.leaf ⟨((1229, 3728, 2840), (-2320,
    3035, -2980), (-4072, -604, 2555)), 1,
    4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0361 : BasePool := (.node gPool1p38_pool38_part_0359
    gPool1p38_pool38_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0362 : BasePool := (.node gPool1p38_pool38_part_0358
    gPool1p38_pool38_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0363 : BasePool := (.node gPool1p38_pool38_part_0355
    gPool1p38_pool38_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0364 : BasePool := (.leaf ⟨((-1115, 1120, -4580), (-4448,
    -1811, 640),
    (-1564, 4352, 1445)), 1, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0365 : BasePool := (.leaf ⟨((973, -4664, 880), (-4664,
    -773,
    1060), (-880,
    -1060, -4645)), 1, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0366 : BasePool := (.node gPool1p38_pool38_part_0364
    gPool1p38_pool38_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0367 : BasePool := (.leaf ⟨((-179, 4840, 128), (2728, -5,
    4004), (4000,
    220, -2725)), 2, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0368 : BasePool := (.leaf ⟨((731, 3740, 2992), (-1892,
    -2555, 3656), (4400, -1720,
    1075)), 2, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0369 : BasePool := (.node gPool1p38_pool38_part_0367
    gPool1p38_pool38_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0370 : BasePool := (.node gPool1p38_pool38_part_0366
    gPool1p38_pool38_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0371 : BasePool := (.leaf ⟨((-179, 128, 4840), (4000,
    -2725,
    220), (2728,
    4004, -5)), 3, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0372 : BasePool := (.leaf ⟨((581, -692, 4760), (-140,
    -4795,
    -680), (4808, -56, -595)),
    3, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0373 : BasePool := (.node gPool1p38_pool38_part_0371
    gPool1p38_pool38_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0374 : BasePool := (.leaf ⟨((595, 4760, -680), (3400,
    -901,
    -3332), (-3400, -68, -3451)), 3,
    6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0375 : BasePool := (.leaf ⟨((-2875, 3500, 1720), (-3220,
    -925, -3500), (-2200, -3220, 2875)), 2, 0,
    12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0376 : BasePool := (.node gPool1p38_pool38_part_0374
    gPool1p38_pool38_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0377 : BasePool := (.node gPool1p38_pool38_part_0373
    gPool1p38_pool38_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0378 : BasePool := (.node gPool1p38_pool38_part_0370
    gPool1p38_pool38_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0379 : BasePool := (.node gPool1p38_pool38_part_0363
    gPool1p38_pool38_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0380 : BasePool := (.node gPool1p38_pool38_part_0348
    gPool1p38_pool38_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0381 : BasePool := (.node gPool1p38_pool38_part_0317
    gPool1p38_pool38_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0382 : BasePool := (.leaf ⟨((-3475, -800, -3280), (2720,
    2125, -3400), (2000, -4280, -1075)), 3, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0383 : BasePool := (.leaf ⟨((3441, 3330, 738), (-2790,
    2145,
    3330), (1962, -2790, 3441)), 0, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0384 : BasePool := (.node gPool1p38_pool38_part_0382
    gPool1p38_pool38_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0385 : BasePool := (.leaf ⟨((-927, 2286, -4170), (2550,
    3825,
    1530), (4014, -1902, -1935)), 0, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0386 : BasePool := (.leaf ⟨((-1905, 2142, -3906), (-630,
    -4335,
    -2070), (-4410, -306, 1983)), 0, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0387 : BasePool := (.node gPool1p38_pool38_part_0385
    gPool1p38_pool38_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0388 : BasePool := (.node gPool1p38_pool38_part_0384
    gPool1p38_pool38_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0389 : BasePool := (.leaf ⟨((-2693, 3640, -1724),
    (2600, 3155, 2600), (3076, 520, -3707)), 1, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0390 : BasePool := (.leaf ⟨((3355, -3440, -620), (-3472,
    -3379, -40), (-404, 472, -4805)), 1, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0391 : BasePool := (.node gPool1p38_pool38_part_0389
    gPool1p38_pool38_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0392 : BasePool := (.leaf ⟨((4613, 1400, 484), (680,
    -595, -4760), (-1316, 4600, -763)), 2, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0393 : BasePool := (.leaf ⟨((-2851, -3820, 868), (3868,
    -2915,
    -124), (620, 620, 4765)), 2, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0394 : BasePool := (.node gPool1p38_pool38_part_0392
    gPool1p38_pool38_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0395 : BasePool := (.node gPool1p38_pool38_part_0391
    gPool1p38_pool38_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0396 : BasePool := (.node gPool1p38_pool38_part_0388
    gPool1p38_pool38_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0397 : BasePool := (.leaf ⟨((805, -2240, 4220),
    (-4480, 1133, 1456), (-1660, -4144, -1883)), 2, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0398 : BasePool := (.leaf ⟨((4645, -1340, 320), (1340,
    4133, -2144), (320, 2144, 4333)), 2, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0399 : BasePool := (.node gPool1p38_pool38_part_0397
    gPool1p38_pool38_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0400 : BasePool := (.leaf ⟨((-3155, -1880, -3160), (3400,
    -3077, -1564), (-1400, -3236, 3323)), 2, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0401 : BasePool := (.leaf ⟨((-2765, 2896, -2728), (880,
    3685,
    3020), (3880, 1228, -2629)), 2, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0402 : BasePool := (.node gPool1p38_pool38_part_0400
    gPool1p38_pool38_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0403 : BasePool := (.node gPool1p38_pool38_part_0399
    gPool1p38_pool38_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0404 : BasePool := (.leaf ⟨((1925, -1084, 4312),
    (-4220, -1925, 1400), (1400, -4312, -1709)), 2, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0405 : BasePool := (.leaf ⟨((-2995, 3080, -2240),
    (-3640, -1477, 2836), (1120, 3436, 3227)), 2, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0406 : BasePool := (.node gPool1p38_pool38_part_0404
    gPool1p38_pool38_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0407 : BasePool := (.leaf ⟨((-805, -4720, -740),
    (-1360, -493, 4624), (-4580, 976, -1243)), 2, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0408 : BasePool := (.leaf ⟨((-635, 2180, -4280),
    (-4156, 1915, 1592), (2408, 3880, 1619)), 3, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0409 : BasePool := (.node gPool1p38_pool38_part_0407
    gPool1p38_pool38_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0410 : BasePool := (.node gPool1p38_pool38_part_0406
    gPool1p38_pool38_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0411 : BasePool := (.node gPool1p38_pool38_part_0403
    gPool1p38_pool38_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0412 : BasePool := (.node gPool1p38_pool38_part_0396
    gPool1p38_pool38_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0413 : BasePool := (.leaf ⟨((-2875, -3220, -2200),
    (-3476,
    3355, -368), (1768, 1360, -4301)), 1, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0414 : BasePool := (.leaf ⟨((-1619, -4280, 1592), (2408,
    635, 4156), (-3880, 2180, 1915)), 2, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0415 : BasePool := (.node gPool1p38_pool38_part_0413
    gPool1p38_pool38_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0416 : BasePool := (.leaf ⟨((849, -4770, -18), (-1530,
    -255,
    -4590), (4518, 810, -1551)), 0, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0417 : BasePool := (.leaf ⟨((4497,
    -450, 1746), (-954, -4575, 1278), (1530, -1530, -4335)), 0, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0418 : BasePool := (.node gPool1p38_pool38_part_0416
    gPool1p38_pool38_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0419 : BasePool := (.node gPool1p38_pool38_part_0415
    gPool1p38_pool38_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0420 : BasePool := (.leaf ⟨((95, 4826, 418), (4370, 95,
    -2090), (-2090, 418, -4351)), 2, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0421 : BasePool := (.leaf ⟨((3475, 3280,
    800), (2000, -1075, -4280), (-2720, 3400, -2125)), 2, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0422 : BasePool := (.node gPool1p38_pool38_part_0420
    gPool1p38_pool38_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0423 : BasePool := (.leaf ⟨((2693, 1724,
    -3640), (3076, -3707, 520), (-2600, -2600, -3155)), 1, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0424 : BasePool := (.leaf ⟨((-539, -2060,
    -4352), (4748, -955, -136), (-800, -4280, 2125)), 1, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0425 : BasePool := (.node gPool1p38_pool38_part_0423
    gPool1p38_pool38_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0426 : BasePool := (.node gPool1p38_pool38_part_0422
    gPool1p38_pool38_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0427 : BasePool := (.node gPool1p38_pool38_part_0419
    gPool1p38_pool38_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0428 : BasePool := (.leaf ⟨((-1699, 4532, -220), (1540,
    355,
    -4580), (-4268, -1676, -1565)), 1, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0429 : BasePool := (.leaf ⟨((-605, 4804, 172), (-1580,
    -35,
    -4580), (-4540, -628, 1571)), 1, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0430 : BasePool := (.node gPool1p38_pool38_part_0428
    gPool1p38_pool38_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0431 : BasePool := (.leaf ⟨((-635, -4280, 2180), (-2408,
    -1619, -3880), (4156, -1592, -1915)), 2, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0432 : BasePool := (.leaf ⟨((2845, -212, -3916), (-3740,
    1309, -2788), (1180, 4660, 605)), 2, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0433 : BasePool := (.node gPool1p38_pool38_part_0431
    gPool1p38_pool38_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0434 : BasePool := (.node gPool1p38_pool38_part_0430
    gPool1p38_pool38_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0435 : BasePool := (.leaf ⟨((4613, 484, 1400), (-1316,
    -763,
    4600), (680, -4760, -595)), 3, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0436 : BasePool := (.leaf ⟨((4685, 256, 1208), (1120,
    1115,
    -4580), (-520, 4708, 1019)), 3, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0437 : BasePool := (.node gPool1p38_pool38_part_0435
    gPool1p38_pool38_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0438 : BasePool := (.leaf ⟨((4645, 320, -1340), (-320,
    -4333, -2144), (-1340, 2144, -4133)), 3, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0439 : BasePool := (.leaf ⟨((2765, 2728, -2896), (-3880,
    2629, -1228), (880, 3020, 3685)), 3, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0440 : BasePool := (.node gPool1p38_pool38_part_0438
    gPool1p38_pool38_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0441 : BasePool := (.node gPool1p38_pool38_part_0437
    gPool1p38_pool38_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0442 : BasePool := (.node gPool1p38_pool38_part_0434
    gPool1p38_pool38_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0443 : BasePool := (.node gPool1p38_pool38_part_0427
    gPool1p38_pool38_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0444 : BasePool := (.node gPool1p38_pool38_part_0412
    gPool1p38_pool38_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0445 : BasePool := (.leaf ⟨((4445, 1780, 740), (-740,
    3293,
    -3476), (-1780, 3076,
    3293)), 3, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0446 : BasePool := (.leaf ⟨((1925, 4312, -1084), (1400,
    -1709, -4312), (-4220, 1400,
    -1925)), 3, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0447 : BasePool := (.node gPool1p38_pool38_part_0445
    gPool1p38_pool38_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0448 : BasePool := (.leaf ⟨((3451, 68, 3400), (-3332,
    -901,
    3400), (680, -4760,
    -595)), 3, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0449 : BasePool := (.leaf ⟨((-2875, -2200, -3220),
    (-1768,
    4301, -1360), (3476, 368,
    -3355)), 1, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0450 : BasePool := (.node gPool1p38_pool38_part_0448
    gPool1p38_pool38_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0451 : BasePool := (.node gPool1p38_pool38_part_0447
    gPool1p38_pool38_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0452 : BasePool := (.leaf ⟨((-1619, 1592, -4280), (3880,
    -1915, -2180),
    (-2408, -4156, -635)), 3, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0453 : BasePool := (.leaf ⟨((-485, 3980, -2720), (2828,
    -1979, -3400),
    (-3904, -1928, -2125)), 3, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0454 : BasePool := (.node gPool1p38_pool38_part_0452
    gPool1p38_pool38_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0455 : BasePool := (.leaf ⟨((1285, -4324, 1768), (4580,
    805,
    -1360),
    (920, 2032, 4301)), 3, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0456 : BasePool := (.leaf ⟨((4335, 306, 2142), (1530,
    -3825,
    -2550), (1530,
    2958, -3519)), 0, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0457 : BasePool := (.node gPool1p38_pool38_part_0455
    gPool1p38_pool38_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0458 : BasePool := (.node gPool1p38_pool38_part_0454
    gPool1p38_pool38_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0459 : BasePool := (.node gPool1p38_pool38_part_0451
    gPool1p38_pool38_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0460 : BasePool := (.leaf ⟨((-3439, -2698, 2090), (3230,
    -1615, 3230), (-1102, 3686, 2945)), 1, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0461 : BasePool := (.leaf ⟨((605, -1580, 4540), (-3020,
    -3685,
    -880), (3740, -2720, -1445)), 4, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0462 : BasePool := (.node gPool1p38_pool38_part_0460
    gPool1p38_pool38_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0463 : BasePool := (.leaf ⟨((-1445, 2720, -3740), (880,
    -3685,
    -3020), (-4540, -1580, 605)), 3, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0464 : BasePool := (.leaf ⟨((-4095, -1146, -2322), (1890,
    1647,
    -4146), (1770, -4410, -945)), 0, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0465 : BasePool := (.node gPool1p38_pool38_part_0463
    gPool1p38_pool38_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0466 : BasePool := (.node gPool1p38_pool38_part_0462
    gPool1p38_pool38_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0467 : BasePool := (.leaf ⟨((-485, 80, -4820), (2720,
    -3995, -340), (-3980, -2740, 355)), 3, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0468 : BasePool := (.leaf ⟨((3995, 2380, 1360), (980,
    -3485,
    3220), (2560, -2380, -3355)), 4, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0469 : BasePool := (.node gPool1p38_pool38_part_0467
    gPool1p38_pool38_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0470 : BasePool := (.leaf ⟨((-4095, 1890, 1770), (1146,
    -1647,
    4410), (2322, 4146, 945)), 0, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0471 : BasePool := (.leaf ⟨((-2847, -1746, -3510),
    (-2790,
    -2145, 3330),
    (-2754, 3978, 255)), 0, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0472 : BasePool := (.node gPool1p38_pool38_part_0470
    gPool1p38_pool38_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0473 : BasePool := (.node gPool1p38_pool38_part_0469
    gPool1p38_pool38_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0474 : BasePool := (.node gPool1p38_pool38_part_0466
    gPool1p38_pool38_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0475 : BasePool := (.node gPool1p38_pool38_part_0459
    gPool1p38_pool38_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0476 : BasePool := (.leaf ⟨((-1551, 4482,
    990), (1782, 1551, -4230), (-4230, -990, -2145)), 0, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0477 : BasePool := (.leaf ⟨((2079, -1470, 4122),
    (-4230, 495, 2310), (-1122, -4590, -1071)), 0, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0478 : BasePool := (.node gPool1p38_pool38_part_0476
    gPool1p38_pool38_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0479 : BasePool := (.leaf ⟨((-4335, 1530,
    1530), (1278, 4575, -954), (-1746, -450, -4497)), 0, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0480 : BasePool := (.leaf ⟨((1905, -630, 4410),
    (2142, 4335, -306), (-3906, 2070, 1983)), 0, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0481 : BasePool := (.node gPool1p38_pool38_part_0479
    gPool1p38_pool38_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0482 : BasePool := (.node gPool1p38_pool38_part_0478
    gPool1p38_pool38_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0483 : BasePool := (.leaf ⟨((4113, -234,
    -2550), (690, -4545, 1530), (-2466, -1662, -3825)), 0, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0484 : BasePool := (.leaf ⟨((-4095, -2574,
    282), (-2310, 3393, -2574), (1170, -2310, -4095)), 0, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0485 : BasePool := (.node gPool1p38_pool38_part_0483
    gPool1p38_pool38_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0486 : BasePool := (.leaf ⟨((2961, -1902,
    3330), (-3402, 639, 3390), (-1770, -4410, -945)), 0, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0487 : BasePool := (.leaf ⟨((2847, -2790, -2754),
    (1746, -2145, 3978), (-3510, -3330, -255)), 0, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0488 : BasePool := (.node gPool1p38_pool38_part_0486
    gPool1p38_pool38_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0489 : BasePool := (.node gPool1p38_pool38_part_0485
    gPool1p38_pool38_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0490 : BasePool := (.node gPool1p38_pool38_part_0482
    gPool1p38_pool38_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0491 : BasePool := (.leaf ⟨((-4545, -690, 1530), (234,
    4113,
    2550), (-1662, 2466, -3825)), 0, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0492 : BasePool := (.leaf ⟨((1071,
    1122, 4590), (378, 4671, -1230), (-4710, 630, 945)), 0, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0493 : BasePool := (.node gPool1p38_pool38_part_0491
    gPool1p38_pool38_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0494 : BasePool := (.leaf ⟨((945,
    -4698, 714), (1230, 945, 4590), (-4590, -714, 1377)), 0, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0495 : BasePool := (.leaf ⟨((-355, -1540,
    4580), (-4532, 1699, 220), (-1676, -4268, -1565)), 1, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0496 : BasePool := (.node gPool1p38_pool38_part_0494
    gPool1p38_pool38_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0497 : BasePool := (.node gPool1p38_pool38_part_0493
    gPool1p38_pool38_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0498 : BasePool := (.leaf ⟨((4741, 388, -920), (700,
    -4475,
    1720), (-712, -1816, -4435)), 1, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0499 : BasePool := (.leaf ⟨((-4667,
    -56, 1300), (1144, -2483, 4000), (620, 4160, 2405)), 1, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0500 : BasePool := (.node gPool1p38_pool38_part_0498
    gPool1p38_pool38_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0501 : BasePool := (.leaf ⟨((731,
    -2992, 3740), (4400, -1075, -1720), (1892, 3656, 2555)), 1, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0502 : BasePool := (.leaf ⟨((-763, 4760,
    -484), (4600, 595, -1400), (-1316, -680, -4613)), 1, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0503 : BasePool := (.node gPool1p38_pool38_part_0501
    gPool1p38_pool38_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0504 : BasePool := (.node gPool1p38_pool38_part_0500
    gPool1p38_pool38_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0505 : BasePool := (.node gPool1p38_pool38_part_0497
    gPool1p38_pool38_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0506 : BasePool := (.node gPool1p38_pool38_part_0490
    gPool1p38_pool38_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0507 : BasePool := (.node gPool1p38_pool38_part_0475
    gPool1p38_pool38_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0508 : BasePool := (.node gPool1p38_pool38_part_0444
    gPool1p38_pool38_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0509 : BasePool := (.node gPool1p38_pool38_part_0381
    gPool1p38_pool38_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p38_pool38_part_0510 : BasePool := (.node gPool1p38_pool38_part_0254
    gPool1p38_pool38_part_0509)

/-- Generated certificate root. -/
noncomputable def pool38 : BasePool := gPool1p38_pool38_part_0510

theorem pool38_ok : poolValid 17 19 dirs17 dirs19 pool38 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
