/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p14 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool14` for the quad geo pool1p14 case. -/
noncomputable abbrev gPool1p14_pool14_part_0000 : BasePool := (.leaf ⟨((-1983, 2070, -3906), (306,
    4335, 2142), (4410, 630, -1905)), 0, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0001 : BasePool := (.leaf ⟨((-1551, 990, -4482), (-4230,
    -2145,
    990), (-1782, 4230, 1551)), 0, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0002 : BasePool := (.node gPool1p14_pool14_part_0000
    gPool1p14_pool14_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0003 : BasePool := (.leaf ⟨((4545, 1470, -810), (1638,
    -3375,
    3066), (366, -3150, -3663)), 0, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0004 : BasePool := (.leaf ⟨((-945, 3330, -3390), (-3738,
    -2655,
    -1566), (-2934, 2310, 3087)), 0, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0005 : BasePool := (.node gPool1p14_pool14_part_0003
    gPool1p14_pool14_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0006 : BasePool := (.node gPool1p14_pool14_part_0002
    gPool1p14_pool14_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0007 : BasePool := (.leaf ⟨((-4095, 1170, 2310),
    (2550, 1071, 3978), (450, 4578, -1521)), 0, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0008 : BasePool := (.leaf ⟨((-4305, -2214, -198), (-1890,
    3873, -2214), (1170, -1890, -4305)), 0, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0009 : BasePool := (.node gPool1p14_pool14_part_0007
    gPool1p14_pool14_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0010 : BasePool := (.leaf ⟨((4645, 1360, 220), (592,
    -2669, 4000), (1244, -3808, -2725)), 1, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0011 : BasePool := (.leaf ⟨((-4147, 2504, 80), (2104,
    3397,
    2740), (1360, 2380, -3995)), 1, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0012 : BasePool := (.node gPool1p14_pool14_part_0010
    gPool1p14_pool14_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0013 : BasePool := (.node gPool1p14_pool14_part_0009
    gPool1p14_pool14_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0014 : BasePool := (.node gPool1p14_pool14_part_0006
    gPool1p14_pool14_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0015 : BasePool := (.leaf ⟨((-35, 3220,
    -3620), (92, -3619, -3220), (-4844, -92, -35)), 1, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0016 : BasePool := (.leaf ⟨((2275, -4100, -1220),
    (-3092, -2531, 2740), (-2956, -508, -3805)), 1, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0017 : BasePool := (.node gPool1p14_pool14_part_0015
    gPool1p14_pool14_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0018 : BasePool := (.leaf ⟨((-3685, -880,
    3020), (-368, -4499, -1760), (3124, -1568, 3355)), 1, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0019 : BasePool := (.leaf ⟨((-3485, -980, 3220),
    (3332, -349, 3500), (-476, 4732, 925)), 1, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0020 : BasePool := (.node gPool1p14_pool14_part_0018
    gPool1p14_pool14_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0021 : BasePool := (.node gPool1p14_pool14_part_0017
    gPool1p14_pool14_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0022 : BasePool := (.leaf ⟨((-2555, 1720,
    -3740), (3656, -1075, -2992), (-1892, -4400, -731)), 1, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0023 : BasePool := (.leaf ⟨((2467, -3740,
    -1844), (-340, 1955, -4420), (4156, 2380, 733)), 1, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0024 : BasePool := (.node gPool1p14_pool14_part_0022
    gPool1p14_pool14_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0025 : BasePool := (.leaf ⟨((275, 2720,
    -4000), (224, 3995, 2732), (4832, -340, 101)), 1, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0026 : BasePool := (.leaf ⟨((-2765, -680, -3920),
    (1624, 4165, -1868), (3632, -2380, -2149)), 1, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0027 : BasePool := (.node gPool1p14_pool14_part_0025
    gPool1p14_pool14_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0028 : BasePool := (.node gPool1p14_pool14_part_0024
    gPool1p14_pool14_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0029 : BasePool := (.node gPool1p14_pool14_part_0021
    gPool1p14_pool14_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0030 : BasePool := (.node gPool1p14_pool14_part_0014
    gPool1p14_pool14_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0031 : BasePool := (.leaf ⟨((2531, 1340, 3908), (1108,
    4195,
    -2156), (-3980, 2020, 1885)), 1, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0032 : BasePool := (.leaf ⟨((-3859, 2720, 1088), (-2912,
    -3365, -1916), (-320, -2180, 4315)), 1, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0033 : BasePool := (.node gPool1p14_pool14_part_0031
    gPool1p14_pool14_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0034 : BasePool := (.leaf ⟨((-1285, 4580, 920), (4324,
    805,
    2032), (1768, 1360, -4301)), 1, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0035 : BasePool := (.leaf ⟨((-3259, -1780, -3112), (3188,
    485, -3616), (1640, -4480, 845)), 1, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0036 : BasePool := (.node gPool1p14_pool14_part_0034
    gPool1p14_pool14_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0037 : BasePool := (.node gPool1p14_pool14_part_0033
    gPool1p14_pool14_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0038 : BasePool := (.leaf ⟨((-35, -3620, 3220), (-4844,
    -35,
    -92), (92, -3220, -3619)), 1, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0039 : BasePool := (.leaf ⟨((-3875, 220, -2900), (2804,
    1565, -3628), (772, -4580, -1379)), 1, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0040 : BasePool := (.node gPool1p14_pool14_part_0038
    gPool1p14_pool14_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0041 : BasePool := (.leaf ⟨((-4771, 620, 572), (772,
    1885,
    4396), (340, 4420, -1955)), 1, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0042 : BasePool := (.leaf ⟨((-3451, -1660, -2968), (3332,
    -805, -3424), (680, -4480, 1715)), 1, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0043 : BasePool := (.node gPool1p14_pool14_part_0041
    gPool1p14_pool14_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0044 : BasePool := (.node gPool1p14_pool14_part_0040
    gPool1p14_pool14_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0045 : BasePool := (.node gPool1p14_pool14_part_0037
    gPool1p14_pool14_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0046 : BasePool := (.leaf ⟨((3485, 980, -3220), (476,
    4445,
    1868), (3332, -1660, 3101)), 1,
    2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0047 : BasePool := (.leaf ⟨((-2725, 3332, -2224), (-2300,
    901, 4168), (3280, 3400, 1075)), 1, 5, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0048 : BasePool := (.node gPool1p14_pool14_part_0046
    gPool1p14_pool14_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0049 : BasePool := (.leaf ⟨((955, -3176, 3532), (4520,
    1715,
    320), (-1460, 3232, 3301)), 1, 5, 11,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0050 : BasePool := (.leaf ⟨((1925, -2248, 3836), (-1400,
    3661, 2848), (-4220, -2240, 805)), 1, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0051 : BasePool := (.node gPool1p14_pool14_part_0049
    gPool1p14_pool14_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0052 : BasePool := (.node gPool1p14_pool14_part_0048
    gPool1p14_pool14_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0053 : BasePool := (.leaf ⟨((4205, 1472, 1904), (-640,
    4379,
    -1972), (-2320, 1460, 3995)), 1, 6, 1,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0054 : BasePool := (.leaf ⟨((-4195, -1852, -1564), (-460,
    -2461, 4148), (-2380, 3740, 1955)), 1, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0055 : BasePool := (.node gPool1p14_pool14_part_0053
    gPool1p14_pool14_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0056 : BasePool := (.leaf ⟨((3355, 1360, 3220), (3440,
    -493,
    -3376), (-620, 4624, -1307)), 1, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0057 : BasePool := (.leaf ⟨((1565, -3628, 2804), (4580,
    1379, -772), (-220, 2900, 3875)), 1, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0058 : BasePool := (.node gPool1p14_pool14_part_0056
    gPool1p14_pool14_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0059 : BasePool := (.node gPool1p14_pool14_part_0055
    gPool1p14_pool14_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0060 : BasePool := (.node gPool1p14_pool14_part_0052
    gPool1p14_pool14_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0061 : BasePool := (.node gPool1p14_pool14_part_0045
    gPool1p14_pool14_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0062 : BasePool := (.node gPool1p14_pool14_part_0030
    gPool1p14_pool14_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0063 : BasePool := (.leaf ⟨((-3485, -476, -3332), (-3220,
    -925, 3500), (-980,
    4732, 349)), 1, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0064 : BasePool := (.leaf ⟨((-4165, 2312, 884), (-520,
    -2509, 4112), (2420, 3440,
    2405)), 1, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0065 : BasePool := (.node gPool1p14_pool14_part_0063
    gPool1p14_pool14_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0066 : BasePool := (.leaf ⟨((3995, -2380, -1360), (-2740,
    -3397, -2104), (80,
    2504, -4147)), 1, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0067 : BasePool := (.leaf ⟨((1915, 2692, 3544), (-2180,
    3931, -1808), (-3880, -880,
    2765)), 1, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0068 : BasePool := (.node gPool1p14_pool14_part_0066
    gPool1p14_pool14_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0069 : BasePool := (.node gPool1p14_pool14_part_0065
    gPool1p14_pool14_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0070 : BasePool := (.leaf ⟨((3269, -1108, 3400), (1580,
    -3685, -2720),
    (3208, 2944, -2125)), 2, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0071 : BasePool := (.leaf ⟨((-35, 3820, -2980), (4828,
    -221,
    -340), (-404,
    -2972, -3805)), 2, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0072 : BasePool := (.node gPool1p14_pool14_part_0070
    gPool1p14_pool14_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0073 : BasePool := (.leaf ⟨((2693, -3076, -2600), (-1724,
    -3707, 2600),
    (-3640, -520, -3155)), 2, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0074 : BasePool := (.leaf ⟨((605, -4660, 1180), (-2788,
    -1309, -3740),
    (3916, -212, -2845)), 2, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0075 : BasePool := (.node gPool1p14_pool14_part_0073
    gPool1p14_pool14_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0076 : BasePool := (.node gPool1p14_pool14_part_0072
    gPool1p14_pool14_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0077 : BasePool := (.node gPool1p14_pool14_part_0069
    gPool1p14_pool14_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0078 : BasePool := (.leaf ⟨((-173, -2264, 4280),
    (1736, -4027, -2060), (4520, 1460, 955)), 2, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0079 : BasePool := (.leaf ⟨((-4805, 520, -340), (584,
    4685, -1088), (212, -1120, -4709)), 2, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0080 : BasePool := (.node gPool1p14_pool14_part_0078
    gPool1p14_pool14_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0081 : BasePool := (.leaf ⟨((-1229, 2320, -4072), (3728,
    3035, 604), (2840, -2980, -2555)), 2, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0082 : BasePool := (.leaf ⟨((-59, -4820, 488), (-212,
    -485,
    -4816), (4840, -80, -205)), 2, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0083 : BasePool := (.node gPool1p14_pool14_part_0081
    gPool1p14_pool14_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0084 : BasePool := (.node gPool1p14_pool14_part_0080
    gPool1p14_pool14_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0085 : BasePool := (.leaf ⟨((-731, 880, -4708),
    (-2992, 3635, 1144), (3740, 3080, -5)), 2, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0086 : BasePool := (.leaf ⟨((3461, 2840, 1852), (2152,
    205, -4336), (-2620, 3920, -1115)), 2, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0087 : BasePool := (.node gPool1p14_pool14_part_0085
    gPool1p14_pool14_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0088 : BasePool := (.leaf ⟨((-3259, 1640, -3188), (3112,
    -845, -3616), (-1780, -4480, -485)), 2, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0089 : BasePool := (.leaf ⟨((187, -4760, 884), (4840,
    205,
    80), (-116, 880, 4763)), 2, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0090 : BasePool := (.node gPool1p14_pool14_part_0088
    gPool1p14_pool14_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0091 : BasePool := (.node gPool1p14_pool14_part_0087
    gPool1p14_pool14_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0092 : BasePool := (.node gPool1p14_pool14_part_0084
    gPool1p14_pool14_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0093 : BasePool := (.node gPool1p14_pool14_part_0077
    gPool1p14_pool14_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0094 : BasePool := (.leaf ⟨((-3379, 3440,
    472), (-3472, -3355, -404), (40, -620, 4805)), 2, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0095 : BasePool := (.leaf ⟨((1741, -1880, 4112),
    (4312, -635, -2116), (1360, 4420, 1445)), 2, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0096 : BasePool := (.node gPool1p14_pool14_part_0094
    gPool1p14_pool14_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0097 : BasePool := (.leaf ⟨((4645, -68, 1376),
    (1340, -901, -4568), (320, 4760, -845)), 2, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0098 : BasePool := (.leaf ⟨((485, 2516, -4112), (980,
    3995,
    2560), (4720, -1088, -109)), 2, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0099 : BasePool := (.node gPool1p14_pool14_part_0097
    gPool1p14_pool14_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0100 : BasePool := (.node gPool1p14_pool14_part_0096
    gPool1p14_pool14_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0101 : BasePool := (.leaf ⟨((-2125, 4352, 136), (800,
    539, -4748), (-4280, -2060, -955)), 2, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0102 : BasePool := (.leaf ⟨((1445, -1360, 4420), (880,
    4627,
    1136), (-4540, 464, 1627)), 2, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0103 : BasePool := (.node gPool1p14_pool14_part_0101
    gPool1p14_pool14_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0104 : BasePool := (.leaf ⟨((-3155, 2296, -2872), (-1880,
    2245,
    3860), (3160, 3628, -571)), 2, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0105 : BasePool := (.leaf ⟨((4445, 1916, -212), (-1780,
    3875, -2300),
    (-740, 2188, 4259)), 2, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0106 : BasePool := (.node gPool1p14_pool14_part_0104
    gPool1p14_pool14_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0107 : BasePool := (.node gPool1p14_pool14_part_0103
    gPool1p14_pool14_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0108 : BasePool := (.node gPool1p14_pool14_part_0100
    gPool1p14_pool14_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0109 : BasePool := (.leaf ⟨((-605, 1180, -4660),
    (-1580, 4387, 1316), (4540, 1684, -163)), 2, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0110 : BasePool := (.leaf ⟨((-3355, 1760, -3020), (2560,
    -1613, -3784), (-2380, -4216, 187)), 2, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0111 : BasePool := (.node gPool1p14_pool14_part_0109
    gPool1p14_pool14_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0112 : BasePool := (.leaf ⟨((-1955, -572, -4396),
    (340, 4771, -772), (4420, -620, -1885)), 2, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0113 : BasePool := (.leaf ⟨((4165, -1868, -1624), (-2380,
    -2149, -3632), (680, 3920, -2765)), 2, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0114 : BasePool := (.node gPool1p14_pool14_part_0112
    gPool1p14_pool14_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0115 : BasePool := (.node gPool1p14_pool14_part_0111
    gPool1p14_pool14_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0116 : BasePool := (.leaf ⟨((-4435, 296,
    -1928), (-520, -4795, 460), (-1880, 628, 4421)), 2, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0117 : BasePool := (.leaf ⟨((-4475, -1796, -472),
    (1220, -1915, -4280), (1400, -4072, 2221)), 2, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0118 : BasePool := (.node gPool1p14_pool14_part_0116
    gPool1p14_pool14_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0119 : BasePool := (.leaf ⟨((4475, 1592, -956),
    (-1400, 4531, 992), (1220, -640, 4645)), 2, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0120 : BasePool := (.leaf ⟨((-4765, -868, 124), (620,
    -2851, 3868), (-620, 3820, 2915)), 2, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0121 : BasePool := (.node gPool1p14_pool14_part_0119
    gPool1p14_pool14_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0122 : BasePool := (.node gPool1p14_pool14_part_0118
    gPool1p14_pool14_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0123 : BasePool := (.node gPool1p14_pool14_part_0115
    gPool1p14_pool14_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0124 : BasePool := (.node gPool1p14_pool14_part_0108
    gPool1p14_pool14_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0125 : BasePool := (.node gPool1p14_pool14_part_0093
    gPool1p14_pool14_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0126 : BasePool := (.node gPool1p14_pool14_part_0062
    gPool1p14_pool14_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0127 : BasePool := (.leaf ⟨((1445, 668, 4576), (-3740,
    -2651, 1568), (2720, -4000, -275)), 2, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0128 : BasePool := (.leaf ⟨((2765, -680, 3920), (3032,
    3451,
    -1540), (-2576, 3332, 2395)), 3, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0129 : BasePool := (.node gPool1p14_pool14_part_0127
    gPool1p14_pool14_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0130 : BasePool := (.leaf ⟨((4525, 200, 1720), (1192,
    3131,
    -3500), (-1256, 3692, 2875)), 3, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0131 : BasePool := (.leaf ⟨((-4645, 640, 1220), (-992,
    -4531, -1400), (956, -1592, 4475)), 3, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0132 : BasePool := (.node gPool1p14_pool14_part_0130
    gPool1p14_pool14_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0133 : BasePool := (.node gPool1p14_pool14_part_0129
    gPool1p14_pool14_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0134 : BasePool := (.leaf ⟨((4429, 872, -1760), (1960,
    -2245, 3820), (-128, -4204, -2405)), 3, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0135 : BasePool := (.leaf ⟨((4403, -1496, -1360), (296,
    -2747, 3980), (-2000, -3700, -2405)), 3, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0136 : BasePool := (.node gPool1p14_pool14_part_0134
    gPool1p14_pool14_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0137 : BasePool := (.leaf ⟨((-4027, -1736, 2060), (2264,
    -173, 4280), (-1460, 4520, 955)), 3, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0138 : BasePool := (.leaf ⟨((3707, 3076, -520), (-1724,
    2693, 3640), (2600, -2600, 3155)), 3, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0139 : BasePool := (.node gPool1p14_pool14_part_0137
    gPool1p14_pool14_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0140 : BasePool := (.node gPool1p14_pool14_part_0136
    gPool1p14_pool14_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0141 : BasePool := (.node gPool1p14_pool14_part_0133
    gPool1p14_pool14_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0142 : BasePool := (.leaf ⟨((731, -1892, 4400), (3740,
    -2555, -1720), (2992, 3656, 1075)), 3, 1,
    18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0143 : BasePool := (.leaf ⟨((2845, -1180, -3740), (-3916,
    -605, -2788), (212, 4660, -1309)), 3, 2, 1,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0144 : BasePool := (.node gPool1p14_pool14_part_0142
    gPool1p14_pool14_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0145 : BasePool := (.leaf ⟨((-2915, 2420, -3020), (-1796,
    -4195, -1628), (-3428, 140, 3421)), 3, 2,
    5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0146 : BasePool := (.leaf ⟨((3565, -2320, 2320), (464,
    -3035, -3748), (3248, 2980, -2011)), 3, 2, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0147 : BasePool := (.node gPool1p14_pool14_part_0145
    gPool1p14_pool14_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0148 : BasePool := (.node gPool1p14_pool14_part_0144
    gPool1p14_pool14_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0149 : BasePool := (.leaf ⟨((35, 2980, -3820), (-404,
    -3805,
    -2972), (-4828, 340, 221)), 3,
    2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0150 : BasePool := (.leaf ⟨((-35, 4580, -1580), (-4436,
    605,
    1852), (1948, 1460, 4189)), 3, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0151 : BasePool := (.node gPool1p14_pool14_part_0149
    gPool1p14_pool14_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0152 : BasePool := (.leaf ⟨((-571, 3160, -3628), (-2872,
    -3155, -2296), (-3860, 1880, 2245)), 3, 2, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0153 : BasePool := (.leaf ⟨((-1309, 2380, -4012), (4612,
    35,
    -1484), (-700, -4220, -2275)), 3, 2, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0154 : BasePool := (.node gPool1p14_pool14_part_0152
    gPool1p14_pool14_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0155 : BasePool := (.node gPool1p14_pool14_part_0151
    gPool1p14_pool14_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0156 : BasePool := (.node gPool1p14_pool14_part_0148
    gPool1p14_pool14_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0157 : BasePool := (.node gPool1p14_pool14_part_0141
    gPool1p14_pool14_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0158 : BasePool := (.leaf ⟨((3451, -1540, -3032), (-3332,
    -2395, -2576),
    (-680, 3920, -2765)), 3, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0159 : BasePool := (.leaf ⟨((-4643, -1180, 724), (1300,
    -2845, 3700), (-476,
    3740, 3043)), 3, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0160 : BasePool := (.node gPool1p14_pool14_part_0158
    gPool1p14_pool14_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0161 : BasePool := (.leaf ⟨((-3875, -1780, -2300), (1916,
    -4445, 212),
    (-2188, -740, 4259)), 3, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0162 : BasePool := (.leaf ⟨((-4301, -1360, 1768), (2032,
    -805, 4324), (-920,
    4580, 1285)), 3, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0163 : BasePool := (.node gPool1p14_pool14_part_0161
    gPool1p14_pool14_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0164 : BasePool := (.node gPool1p14_pool14_part_0160
    gPool1p14_pool14_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0165 : BasePool := (.leaf ⟨((-1915, -2180, -3880),
    (-4156,
    -635,
    2408), (-1592, 4280, -1619)), 3, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0166 : BasePool := (.leaf ⟨((1477, -4600, 364), (-680,
    -595,
    -4760),
    (4564, 1400, -827)), 3, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0167 : BasePool := (.node gPool1p14_pool14_part_0165
    gPool1p14_pool14_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0168 : BasePool := (.leaf ⟨((4763, 880, 116), (-80, -205,
    4840), (884,
    -4760, -187)), 3, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0169 : BasePool := (.leaf ⟨((-2021, 3500, -2672), (172,
    -2875, -3896), (-4400,
    -1720, 1075)), 3, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0170 : BasePool := (.node gPool1p14_pool14_part_0168
    gPool1p14_pool14_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0171 : BasePool := (.node gPool1p14_pool14_part_0167
    gPool1p14_pool14_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0172 : BasePool := (.node gPool1p14_pool14_part_0164
    gPool1p14_pool14_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0173 : BasePool := (.leaf ⟨((-1955, 2180, -3860), (-2924,
    -3805, -668), (-3332, 2060, 2851)), 3, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0174 : BasePool := (.leaf ⟨((-493, 4720, -976), (1360,
    -805,
    -4580), (-4624, -740, -1243)), 3, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0175 : BasePool := (.node gPool1p14_pool14_part_0173
    gPool1p14_pool14_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0176 : BasePool := (.leaf ⟨((3043, 2180, 3076), (2380,
    1955, -3740), (-2924, 3860, 157)), 3, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0177 : BasePool := (.leaf ⟨((845, -4760, 320), (-2600,
    -187,
    4084), (-4000, -884, -2587)), 3, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0178 : BasePool := (.node gPool1p14_pool14_part_0176
    gPool1p14_pool14_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0179 : BasePool := (.node gPool1p14_pool14_part_0175
    gPool1p14_pool14_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0180 : BasePool := (.leaf ⟨((4315, 1088, -1916),
    (-320, -3859, -2912), (-2180, 2720, -3365)), 3, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0181 : BasePool := (.leaf ⟨((3805, -2620, -1460),
    (-2060, -3997, 1804), (-2180, -796, -4253)), 3, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0182 : BasePool := (.node gPool1p14_pool14_part_0180
    gPool1p14_pool14_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0183 : BasePool := (.leaf ⟨((4835, -44, 308),
    (220, 3875, -2900), (-220, 2908, 3869)), 3, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0184 : BasePool := (.leaf ⟨((-4645, -956, 992), (1220,
    -4475, 1400), (640, 1592, 4531)), 3, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0185 : BasePool := (.node gPool1p14_pool14_part_0183
    gPool1p14_pool14_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0186 : BasePool := (.node gPool1p14_pool14_part_0182
    gPool1p14_pool14_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0187 : BasePool := (.node gPool1p14_pool14_part_0179
    gPool1p14_pool14_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0188 : BasePool := (.node gPool1p14_pool14_part_0172
    gPool1p14_pool14_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0189 : BasePool := (.node gPool1p14_pool14_part_0157
    gPool1p14_pool14_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0190 : BasePool := (.leaf ⟨((4795, -460, 520), (460,
    -613,
    -4784), (520, 4784, -563)), 3, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0191 : BasePool := (.leaf ⟨((-4805, 212, -584), (-340,
    -4709, 1088), (-520, 1120, 4685)), 3, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0192 : BasePool := (.node gPool1p14_pool14_part_0190
    gPool1p14_pool14_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0193 : BasePool := (.leaf ⟨((4805, 472, 404), (40, -3379,
    3472), (620, -3440, -3355)), 3, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0194 : BasePool := (.leaf ⟨((4195,
    -1108, -2156), (1340, -2531, 3908), (-2020, -3980, -1885)), 3, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0195 : BasePool := (.node gPool1p14_pool14_part_0193
    gPool1p14_pool14_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0196 : BasePool := (.node gPool1p14_pool14_part_0192
    gPool1p14_pool14_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0197 : BasePool := (.leaf ⟨((-4805, 584, -212), (520,
    4685,
    1120), (340, 1088, -4709)), 3, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0198 : BasePool := (.leaf ⟨((-605, 1460, -4580), (-3740,
    -3043, -476), (-3020, 3476, 1507)), 3, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0199 : BasePool := (.node gPool1p14_pool14_part_0197
    gPool1p14_pool14_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0200 : BasePool := (.leaf ⟨((3245, 2536, 2552), (-1720,
    -1925, 4100), (3160, -3652, -389)), 3, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0201 : BasePool := (.leaf ⟨((-1955, 2924, -3332), (4420,
    1565, -1220), (340, -3532, -3299)), 3, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0202 : BasePool := (.node gPool1p14_pool14_part_0200
    gPool1p14_pool14_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0203 : BasePool := (.node gPool1p14_pool14_part_0199
    gPool1p14_pool14_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0204 : BasePool := (.node gPool1p14_pool14_part_0196
    gPool1p14_pool14_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0205 : BasePool := (.leaf ⟨((4147, -2104, -1360), (2504,
    3397, 2380), (-80, -2740, 3995)), 4, 1, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0206 : BasePool := (.leaf ⟨((-1811, 4352, -1120), (-640,
    -1445, -4580), (-4448, -1564, 1115)), 4, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0207 : BasePool := (.node gPool1p14_pool14_part_0205
    gPool1p14_pool14_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0208 : BasePool := (.leaf ⟨((2597, -1904, -3620), (-496,
    -4403, 1960), (-4060, -680, -2555)), 4, 1, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0209 : BasePool := (.leaf ⟨((-4643, 476, -1300), (724,
    -3043, -3700), (-1180, -3740, 2845)), 4, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0210 : BasePool := (.node gPool1p14_pool14_part_0208
    gPool1p14_pool14_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0211 : BasePool := (.node gPool1p14_pool14_part_0207
    gPool1p14_pool14_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0212 : BasePool := (.leaf ⟨((-3035, 2720, -2620), (-992,
    2669, 3920), (3644, 2992, -1115)), 4, 1,
    3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0213 : BasePool := (.leaf ⟨((-1915, -1220, -4280), (4412,
    91, -2000), (584, -4688, 1075)), 4, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0214 : BasePool := (.node gPool1p14_pool14_part_0212
    gPool1p14_pool14_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0215 : BasePool := (.leaf ⟨((-187, 3784, -3020), (4216,
    1613, 1760), (2380, -2560, -3355)), 4, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0216 : BasePool := (.leaf ⟨((2461, -460, 4148), (-1852,
    4195, 1564), (-3740, -2380, 1955)), 4, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0217 : BasePool := (.node gPool1p14_pool14_part_0215
    gPool1p14_pool14_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0218 : BasePool := (.node gPool1p14_pool14_part_0214
    gPool1p14_pool14_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0219 : BasePool := (.node gPool1p14_pool14_part_0211
    gPool1p14_pool14_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0220 : BasePool := (.node gPool1p14_pool14_part_0204
    gPool1p14_pool14_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0221 : BasePool := (.leaf ⟨((3299, 340, 3532), (-3332,
    1955,
    2924), (-1220, -4420,
    1565)), 4, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0222 : BasePool := (.leaf ⟨((3917, -2840, 256), (1880,
    2245,
    -3860), (2144, 3220, 2917)), 4,
    2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0223 : BasePool := (.node gPool1p14_pool14_part_0221
    gPool1p14_pool14_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0224 : BasePool := (.leaf ⟨((-1123, 1780, -4364), (-4420,
    -1955, 340), (-1636, 4060, 2077)),
    4, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0225 : BasePool := (.leaf ⟨((1709, -1400, 4312), (-4312,
    -1925, 1084), (1400, -4220, -1925)), 4, 2,
    8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0226 : BasePool := (.node gPool1p14_pool14_part_0224
    gPool1p14_pool14_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0227 : BasePool := (.node gPool1p14_pool14_part_0223
    gPool1p14_pool14_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0228 : BasePool := (.leaf ⟨((-973, 880, -4664), (-880,
    4645,
    1060), (4664, 1060, -773)),
    4, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0229 : BasePool := (.leaf ⟨((-4475, 1220, 1400), (956,
    4645,
    -992), (-1592, -640, -4531)), 4, 2,
    12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0230 : BasePool := (.node gPool1p14_pool14_part_0228
    gPool1p14_pool14_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0231 : BasePool := (.leaf ⟨((-227, 4580, -1564), (-4820,
    -355, -340), (-436, 1540, 4573)), 4, 3,
    1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0232 : BasePool := (.leaf ⟨((-2851, -2060, -3332), (668,
    3805, -2924), (3860, -2180, -1955)), 4, 3, 1,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0233 : BasePool := (.node gPool1p14_pool14_part_0231
    gPool1p14_pool14_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0234 : BasePool := (.node gPool1p14_pool14_part_0230
    gPool1p14_pool14_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0235 : BasePool := (.node gPool1p14_pool14_part_0227
    gPool1p14_pool14_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0236 : BasePool := (.leaf ⟨((3763, 2720, -1384), (640,
    1445,
    4580), (2984, -3740,
    763)), 4, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0237 : BasePool := (.leaf ⟨((-4667, -340, 1256), (-980,
    3995, -2560), (-856, -2720, -3917)),
    4, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0238 : BasePool := (.node gPool1p14_pool14_part_0236
    gPool1p14_pool14_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0239 : BasePool := (.leaf ⟨((-1715, 680, -4480), (2456,
    4165, -308), (3808, -2380, -1819)),
    4, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0240 : BasePool := (.leaf ⟨((4315, 320, 2180), (-2144,
    1715,
    3992), (-508, -4520, 1669)), 4, 3, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0241 : BasePool := (.node gPool1p14_pool14_part_0239
    gPool1p14_pool14_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0242 : BasePool := (.node gPool1p14_pool14_part_0238
    gPool1p14_pool14_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0243 : BasePool := (.leaf ⟨((-2747, 3560, -1804), (2840,
    205, -3920), (-2804, -3280,
    -2203)), 4, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0244 : BasePool := (.leaf ⟨((595, -4216, 2312), (-3880,
    955,
    2740), (-2840, -2188,
    -3259)), 4, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0245 : BasePool := (.node gPool1p14_pool14_part_0243
    gPool1p14_pool14_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0246 : BasePool := (.leaf ⟨((3475, -3376, 32), (3280,
    3365,
    -1180), (800, 868,
    4699)), 4, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0247 : BasePool := (.leaf ⟨((-2075, 4268, -976), (-2900,
    -2149, -3232), (-3280, -800,
    3475)), 4, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0248 : BasePool := (.node gPool1p14_pool14_part_0246
    gPool1p14_pool14_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0249 : BasePool := (.node gPool1p14_pool14_part_0245
    gPool1p14_pool14_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0250 : BasePool := (.node gPool1p14_pool14_part_0242
    gPool1p14_pool14_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0251 : BasePool := (.node gPool1p14_pool14_part_0235
    gPool1p14_pool14_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0252 : BasePool := (.node gPool1p14_pool14_part_0220
    gPool1p14_pool14_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0253 : BasePool := (.node gPool1p14_pool14_part_0189
    gPool1p14_pool14_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0254 : BasePool := (.node gPool1p14_pool14_part_0126
    gPool1p14_pool14_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0255 : BasePool := (.leaf ⟨((2845,
    -3916, 212), (1180, 605, -4660), (3740, 2788, 1309)), 4, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0256 : BasePool := (.leaf ⟨((2405, -2000,
    3700), (-1360, -4403, -1496), (3980, -296, -2747)), 4, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0257 : BasePool := (.node gPool1p14_pool14_part_0255
    gPool1p14_pool14_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0258 : BasePool := (.leaf ⟨((-4195,
    -1340, 2020), (2380, -3043, 2924), (460, 3524, 3293)), 4, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0259 : BasePool := (.leaf ⟨((4195, 2156,
    -1108), (2020, -1885, 3980), (1340, -3908, -2531)), 4, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0260 : BasePool := (.node gPool1p14_pool14_part_0258
    gPool1p14_pool14_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0261 : BasePool := (.node gPool1p14_pool14_part_0257
    gPool1p14_pool14_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0262 : BasePool := (.leaf ⟨((-2405, 128, -4204), (1760,
    4429, -872), (3820, -1960, -2245)), 4, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0263 : BasePool := (.leaf ⟨((4645, -880, -1060), (-880,
    973,
    -4664), (1060, 4664, 773)), 4, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0264 : BasePool := (.node gPool1p14_pool14_part_0262
    gPool1p14_pool14_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0265 : BasePool := (.leaf ⟨((-2875, 172, -3896), (-3500,
    2021, 2672), (1720, 4400, -1075)), 4, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0266 : BasePool := (.leaf ⟨((-3995, 2636, 752), (-2380,
    -3995, 1360), (1360, 752, 4589)), 4, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0267 : BasePool := (.node gPool1p14_pool14_part_0265
    gPool1p14_pool14_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0268 : BasePool := (.node gPool1p14_pool14_part_0264
    gPool1p14_pool14_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0269 : BasePool := (.node gPool1p14_pool14_part_0261
    gPool1p14_pool14_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0270 : BasePool := (.leaf ⟨((2125, 2168, 3776), (3400,
    -3451, 68), (2720, 2620, -3035)), 4, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0271 : BasePool := (.leaf ⟨((595, 680, 4760), (-4760,
    -595,
    680), (680, -4760, 595)), 4, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0272 : BasePool := (.node gPool1p14_pool14_part_0270
    gPool1p14_pool14_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0273 : BasePool := (.leaf ⟨((-1377, -1530, -4386), (4590,
    255, -1530), (714, -4590, 1377)), 0, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0274 : BasePool := (.leaf ⟨((-4275, -1368, -1824), (2280,
    -2565, -3420), (0, -3876, 2907)), 0, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0275 : BasePool := (.node gPool1p14_pool14_part_0273
    gPool1p14_pool14_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0276 : BasePool := (.node gPool1p14_pool14_part_0272
    gPool1p14_pool14_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0277 : BasePool := (.leaf ⟨((-4275, 0, -2280), (-1824,
    -2907, 3420), (-1368, 3876, 2565)), 0, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0278 : BasePool := (.leaf ⟨((1071, 3978, -2550), (-4590,
    255, -1530), (-1122, 2754, 3825)), 0, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0279 : BasePool := (.node gPool1p14_pool14_part_0277
    gPool1p14_pool14_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0280 : BasePool := (.leaf ⟨((-1445, 4420, -1360), (4420,
    901, -1768), (-1360, -1768, -4301)), 2, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0281 : BasePool := (.leaf ⟨((945, 1770, 4410), (-4710,
    945,
    630), (-630, -4410, 1905)), 0, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0282 : BasePool := (.node gPool1p14_pool14_part_0280
    gPool1p14_pool14_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0283 : BasePool := (.node gPool1p14_pool14_part_0279
    gPool1p14_pool14_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0284 : BasePool := (.node gPool1p14_pool14_part_0276
    gPool1p14_pool14_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0285 : BasePool := (.node gPool1p14_pool14_part_0269
    gPool1p14_pool14_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0286 : BasePool := (.leaf ⟨((-925, -3220, 3500), (3500,
    -2875, -1720), (3220, 2200, 2875)),
    1, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0287 : BasePool := (.leaf ⟨((495, 2790, -3930), (-4230,
    2145, 990), (2310, 3330, 2655)), 0, 0, 12,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0288 : BasePool := (.node gPool1p14_pool14_part_0286
    gPool1p14_pool14_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0289 : BasePool := (.leaf ⟨((4195, -1340, 2020), (-1060,
    -4645, -880), (2180, 320, -4315)), 1, 0, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0290 : BasePool := (.leaf ⟨((2075, -4000, -1780), (-3280,
    -2725, 2300), (-2900, 220, -3875)), 1, 0, 6,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0291 : BasePool := (.node gPool1p14_pool14_part_0289
    gPool1p14_pool14_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0292 : BasePool := (.node gPool1p14_pool14_part_0288
    gPool1p14_pool14_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0293 : BasePool := (.leaf ⟨((-485, 1780, 4480), (-980,
    -4445, 1660), (4720, -740, 805)), 1,
    0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0294 : BasePool := (.leaf ⟨((-1445, -3740, -2720),
    (-4540,
    605, 1580), (-880, 3020, -3685)), 1, 0,
    15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0295 : BasePool := (.node gPool1p14_pool14_part_0293
    gPool1p14_pool14_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0296 : BasePool := (.leaf ⟨((-4475, -700, -1720), (-1220,
    -2275, 4100), (-1400, 4220, 1925)), 4,
    0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0297 : BasePool := (.leaf ⟨((-4165, -2420, 520), (-2380,
    4195, 460), (-680, 140, -4795)), 4, 0, 18,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0298 : BasePool := (.node gPool1p14_pool14_part_0296
    gPool1p14_pool14_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0299 : BasePool := (.node gPool1p14_pool14_part_0295
    gPool1p14_pool14_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0300 : BasePool := (.node gPool1p14_pool14_part_0292
    gPool1p14_pool14_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0301 : BasePool := (.leaf ⟨((-2175, -4050, -1530), (486,
    1473, -4590), (4302, -2214,
    -255)), 0, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0302 : BasePool := (.leaf ⟨((3393, 2310, 2574), (2574,
    -4095, 282), (2310, 1170, -4095)), 0,
    2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0303 : BasePool := (.node gPool1p14_pool14_part_0301
    gPool1p14_pool14_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0304 : BasePool := (.leaf ⟨((-4095, -450, 2550), (2310,
    1521, 3978), (-1170, 4578, -1071)), 0,
    5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0305 : BasePool := (.leaf ⟨((-2145, 2790, -3330), (3330,
    3441, 738), (2790, -1962, -3441)), 0, 5, 8,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0306 : BasePool := (.node gPool1p14_pool14_part_0304
    gPool1p14_pool14_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0307 : BasePool := (.node gPool1p14_pool14_part_0303
    gPool1p14_pool14_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0308 : BasePool := (.leaf ⟨((-4545, 1530, -690), (810,
    255,
    -4770), (-1470, -4590, -495)),
    0, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0309 : BasePool := (.leaf ⟨((-945, -3330, -3390), (-4590,
    -255, 1530), (-1230, 3510, -3105)), 0, 0,
    10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0310 : BasePool := (.node gPool1p14_pool14_part_0308
    gPool1p14_pool14_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0311 : BasePool := (.leaf ⟨((605, 3020, -3740), (1580,
    -3685, -2720), (-4540, -880, -1445)), 2,
    0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0312 : BasePool := (.leaf ⟨((-4445, 1660, 980), (-740,
    805,
    -4720), (-1780, -4480, -485)), 2, 0, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0313 : BasePool := (.node gPool1p14_pool14_part_0311
    gPool1p14_pool14_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0314 : BasePool := (.node gPool1p14_pool14_part_0310
    gPool1p14_pool14_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0315 : BasePool := (.node gPool1p14_pool14_part_0307
    gPool1p14_pool14_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0316 : BasePool := (.node gPool1p14_pool14_part_0300
    gPool1p14_pool14_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0317 : BasePool := (.node gPool1p14_pool14_part_0285
    gPool1p14_pool14_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0318 : BasePool := (.leaf ⟨((-3805, 2180, -2060), (1220,
    -1915,
    -4280), (-2740, -3880, 955)), 2, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0319 : BasePool := (.leaf ⟨((-1071, -3978, -2550),
    (-3522,
    -1071,
    3150), (-3150, 2550, -2655)), 0, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0320 : BasePool := (.node gPool1p14_pool14_part_0318
    gPool1p14_pool14_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0321 : BasePool := (.leaf ⟨((-4671, 1122, -630), (-378,
    1071,
    4710), (1230, 4590, -945)), 0, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0322 : BasePool := (.leaf ⟨((927, 4686, -810), (-2970,
    1215,
    3630),
    (3714, -198, 3105)), 0, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0323 : BasePool := (.node gPool1p14_pool14_part_0321
    gPool1p14_pool14_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0324 : BasePool := (.node gPool1p14_pool14_part_0320
    gPool1p14_pool14_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0325 : BasePool := (.leaf ⟨((-3441, -738, -3330), (1962,
    3441,
    -2790), (2790, -3330, -2145)), 0, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0326 : BasePool := (.leaf ⟨((849, -1818, 4410), (-3582,
    -3201,
    -630), (3150, -3150, -1905)), 0, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0327 : BasePool := (.node gPool1p14_pool14_part_0325
    gPool1p14_pool14_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0328 : BasePool := (.leaf ⟨((-207, -2826, 3930), (3090,
    -3105, -2070), (3726, 2418, 1935)), 0, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0329 : BasePool := (.leaf ⟨((945, -630, 4710), (-4062,
    2385,
    1134), (-2466, -4170, -63)), 0, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0330 : BasePool := (.node gPool1p14_pool14_part_0328
    gPool1p14_pool14_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0331 : BasePool := (.node gPool1p14_pool14_part_0327
    gPool1p14_pool14_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0332 : BasePool := (.node gPool1p14_pool14_part_0324
    gPool1p14_pool14_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0333 : BasePool := (.leaf ⟨((-255, -1530,
    -4590), (-4302, 2175, -486), (2214, 4050, -1473)), 0, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0334 : BasePool := (.leaf ⟨((4095, -1170, 2310),
    (282, -4095, -2574), (2574, 2310, -3393)), 0, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0335 : BasePool := (.node gPool1p14_pool14_part_0333
    gPool1p14_pool14_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0336 : BasePool := (.leaf ⟨((-1935, -2070,
    -3930), (-2418, -3105, 2826), (-3726, 3090, 207)), 0, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0337 : BasePool := (.leaf ⟨((-2655, 4050, 150),
    (150, -81, 4842), (4050, 2658, -81)), 0, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0338 : BasePool := (.node gPool1p14_pool14_part_0336
    gPool1p14_pool14_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0339 : BasePool := (.node gPool1p14_pool14_part_0335
    gPool1p14_pool14_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0340 : BasePool := (.leaf ⟨((2175, -1206,
    -4158), (-3150, -3633, -594), (-2970, 2970, -2415)), 0, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0341 : BasePool := (.leaf ⟨((945, -630,
    -4710), (-1230, -4671, 378), (-4590, 1122, -1071)), 0, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0342 : BasePool := (.node gPool1p14_pool14_part_0340
    gPool1p14_pool14_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0343 : BasePool := (.leaf ⟨((-2145,
    -234, -4338), (-990, 4737, 234), (4230, 990, -2145)), 0, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0344 : BasePool := (.leaf ⟨((-495, 2310,
    -4230), (4590, -1071, -1122), (-1470, -4122, -2079)), 0, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0345 : BasePool := (.node gPool1p14_pool14_part_0343
    gPool1p14_pool14_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0346 : BasePool := (.node gPool1p14_pool14_part_0342
    gPool1p14_pool14_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0347 : BasePool := (.node gPool1p14_pool14_part_0339
    gPool1p14_pool14_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0348 : BasePool := (.node gPool1p14_pool14_part_0332
    gPool1p14_pool14_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0349 : BasePool := (.leaf ⟨((255, -1530, 4590), (3330,
    -3279, -1278), (3510, 3222, 879)), 0, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0350 : BasePool := (.leaf ⟨((1517, 3056, 3440), (4144,
    667,
    -2420), (-2000, 3700, -2405)), 1, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0351 : BasePool := (.node gPool1p14_pool14_part_0349
    gPool1p14_pool14_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0352 : BasePool := (.leaf ⟨((-3997, -796, -2620), (1804,
    -4253, -1460), (-2060, -2180, 3805)), 1, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0353 : BasePool := (.leaf ⟨((1285, -4520, 1180), (3112,
    1741, 3280), (-3484, -112, 3365)), 1, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0354 : BasePool := (.node gPool1p14_pool14_part_0352
    gPool1p14_pool14_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0355 : BasePool := (.node gPool1p14_pool14_part_0351
    gPool1p14_pool14_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0356 : BasePool := (.leaf ⟨((2077, 4060, 1636), (-340,
    1955,
    -4420), (-4364, 1780, 1123)), 1, 2,
    14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0357 : BasePool := (.leaf ⟨((-1115, 256, 4708), (-1120,
    4685, -520), (-4580, -1208, -1019)), 1, 5, 7,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0358 : BasePool := (.node gPool1p14_pool14_part_0356
    gPool1p14_pool14_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0359 : BasePool := (.leaf ⟨((-3485, -3332, -476), (-3220,
    3101, 1868), (-980, 1660, -4445)), 1, 5,
    13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0360 : BasePool := (.leaf ⟨((1741, 1360, -4312), (4112,
    1445, 2116), (1880, -4420, -635)), 2, 2, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0361 : BasePool := (.node gPool1p14_pool14_part_0359
    gPool1p14_pool14_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0362 : BasePool := (.node gPool1p14_pool14_part_0358
    gPool1p14_pool14_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0363 : BasePool := (.node gPool1p14_pool14_part_0355
    gPool1p14_pool14_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0364 : BasePool := (.leaf ⟨((-35, -404, -4828), (2980,
    3805,
    -340), (3820, -2972,
    221)), 2, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0365 : BasePool := (.leaf ⟨((925, -476, -4732), (-3220,
    3485, -980), (3500, 3332, 349)), 2,
    6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0366 : BasePool := (.node gPool1p14_pool14_part_0364
    gPool1p14_pool14_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0367 : BasePool := (.leaf ⟨((-1445, -4352, -1564), (4160,
    -1939, 1552), (-2020, -880, 4315)),
    2, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0368 : BasePool := (.leaf ⟨((-4165, 2380, -680), (1868,
    2149, -3920), (-1624, -3632, -2765)), 4, 1,
    8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0369 : BasePool := (.node gPool1p14_pool14_part_0367
    gPool1p14_pool14_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0370 : BasePool := (.node gPool1p14_pool14_part_0366
    gPool1p14_pool14_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0371 : BasePool := (.leaf ⟨((4403, -1496, 1360), (296,
    -2747, -3980), (2000, 3700,
    -2405)), 4, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0372 : BasePool := (.leaf ⟨((3245, 3160, 1720), (-2552,
    389,
    4100), (2536, -3652, 1925)),
    4, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0373 : BasePool := (.node gPool1p14_pool14_part_0371
    gPool1p14_pool14_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0374 : BasePool := (.leaf ⟨((5, -3080, -3740), (4840,
    173,
    -136), (220, -3736, 3077)), 4,
    5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0375 : BasePool := (.leaf ⟨((4525, 1496, 872), (-1720,
    4165,
    1780), (-200, -1972, 4421)), 4, 6, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0376 : BasePool := (.node gPool1p14_pool14_part_0374
    gPool1p14_pool14_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0377 : BasePool := (.node gPool1p14_pool14_part_0373
    gPool1p14_pool14_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0378 : BasePool := (.node gPool1p14_pool14_part_0370
    gPool1p14_pool14_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0379 : BasePool := (.node gPool1p14_pool14_part_0363
    gPool1p14_pool14_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0380 : BasePool := (.node gPool1p14_pool14_part_0348
    gPool1p14_pool14_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0381 : BasePool := (.node gPool1p14_pool14_part_0317
    gPool1p14_pool14_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0382 : BasePool := (.leaf ⟨((-2565, -3420, 2280), (-3420,
    285, -3420), (2280, -3420, -2565)), 0, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0383 : BasePool := (.leaf ⟨((-2945, 3230, 2090), (-1330,
    1615,
    -4370), (-3610, -3230, -95)), 4, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0384 : BasePool := (.node gPool1p14_pool14_part_0382
    gPool1p14_pool14_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0385 : BasePool := (.leaf ⟨((-2945, 2090, 3230), (1102,
    -3439,
    3230), (3686, 2698, 1615)), 4, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0386 : BasePool := (.leaf ⟨((-1445, -3740, 2720), (3740,
    731, 2992),
    (-2720, 2992, 2669)), 2, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0387 : BasePool := (.node gPool1p14_pool14_part_0385
    gPool1p14_pool14_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0388 : BasePool := (.node gPool1p14_pool14_part_0384
    gPool1p14_pool14_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0389 : BasePool := (.leaf ⟨((2655, -3930, 990), (2310,
    495,
    -4230), (3330, 2790, 2145)), 0, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0390 : BasePool := (.leaf ⟨((1615, -1330, 4370), (646,
    4655,
    1178),
    (-4522, 190, 1729)), 4, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0391 : BasePool := (.node gPool1p14_pool14_part_0389
    gPool1p14_pool14_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0392 : BasePool := (.leaf ⟨((-1377, -3150, 3414), (-714,
    -3375,
    -3402), (4590, -1470, 495)), 0, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0393 : BasePool := (.leaf ⟨((495, 3414, -3402), (4590,
    -1377, -714),
    (-1470, -3150, -3375)), 0, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0394 : BasePool := (.node gPool1p14_pool14_part_0392
    gPool1p14_pool14_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0395 : BasePool := (.node gPool1p14_pool14_part_0391
    gPool1p14_pool14_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0396 : BasePool := (.node gPool1p14_pool14_part_0388
    gPool1p14_pool14_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0397 : BasePool := (.leaf ⟨((255, -4770, 810),
    (4590, 495, 1470), (-1530, 690, 4545)), 0, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0398 : BasePool := (.leaf ⟨((1819, -2380, -3808), (-2380,
    -3995, 1360), (-3808, 1360, -2669)), 4, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0399 : BasePool := (.node gPool1p14_pool14_part_0397
    gPool1p14_pool14_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0400 : BasePool := (.leaf ⟨((-4795, 140, 680), (460,
    4195, 2380), (-520, 2420, -4165)), 1, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0401 : BasePool := (.leaf ⟨((-1925, 1720, -4100), (1400,
    4475,
    1220), (4220, -700, -2275)), 1, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0402 : BasePool := (.node gPool1p14_pool14_part_0400
    gPool1p14_pool14_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0403 : BasePool := (.node gPool1p14_pool14_part_0399
    gPool1p14_pool14_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0404 : BasePool := (.leaf ⟨((849, -4410, -1818),
    (-3150, -1905, 3150), (-3582, 630, -3201)), 0, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0405 : BasePool := (.leaf ⟨((-3635, 880, -3080),
    (-1936, -4315, 1052), (-2552, 2020, 3589)), 1, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0406 : BasePool := (.node gPool1p14_pool14_part_0404
    gPool1p14_pool14_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0407 : BasePool := (.leaf ⟨((-581, -4760, 692),
    (4808, -595, -56), (140, 680, 4795)), 2, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0408 : BasePool := (.leaf ⟨((-95, 2242, 4294), (3610,
    -2831,
    1558), (3230, 3230, -1615)), 1, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0409 : BasePool := (.node gPool1p14_pool14_part_0407
    gPool1p14_pool14_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0410 : BasePool := (.node gPool1p14_pool14_part_0406
    gPool1p14_pool14_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0411 : BasePool := (.node gPool1p14_pool14_part_0403
    gPool1p14_pool14_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0412 : BasePool := (.node gPool1p14_pool14_part_0396
    gPool1p14_pool14_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0413 : BasePool := (.leaf ⟨((495,
    4230, 2310), (-2790, 2145, -3330), (-3930, -990, 2655)), 0, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0414 : BasePool := (.leaf ⟨((-285, -4788,
    -684), (3420, 285, -3420), (3420, -684, 3363)), 0, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0415 : BasePool := (.node gPool1p14_pool14_part_0413
    gPool1p14_pool14_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0416 : BasePool := (.leaf ⟨((1647, 1146,
    4410), (1890, 4095, -1770), (-4146, 2322, 945)), 0, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0417 : BasePool := (.leaf ⟨((-3375, 3150, -1470),
    (3066, 3663, 810), (1638, -366, -4545)), 0, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0418 : BasePool := (.node gPool1p14_pool14_part_0416
    gPool1p14_pool14_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0419 : BasePool := (.node gPool1p14_pool14_part_0415
    gPool1p14_pool14_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0420 : BasePool := (.leaf ⟨((-2175, 1530,
    4050), (738, -4335, 2034), (4266, 1530, 1713)), 0, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0421 : BasePool := (.leaf ⟨((-2655, -3150, 2550),
    (-2550, -1071, -3978), (3150, -3522, -1071)), 0, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0422 : BasePool := (.node gPool1p14_pool14_part_0420
    gPool1p14_pool14_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0423 : BasePool := (.leaf ⟨((35, -3820,
    -2980), (4828, -221, 340), (-404, -2972, 3805)), 1, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0424 : BasePool := (.leaf ⟨((-3565, -3280, 80),
    (2576, -2725, 3068), (-2032, 2300, 3749)), 1, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0425 : BasePool := (.node gPool1p14_pool14_part_0423
    gPool1p14_pool14_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0426 : BasePool := (.node gPool1p14_pool14_part_0422
    gPool1p14_pool14_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0427 : BasePool := (.node gPool1p14_pool14_part_0419
    gPool1p14_pool14_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0428 : BasePool := (.leaf ⟨((-355, -2620, 4060), (1516,
    3805, 2588), (-4588, 1460, 541)), 2, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0429 : BasePool := (.leaf ⟨((275,
    4000, -2720), (1568, -2651, -3740), (-4576, -668, -1445)), 4, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0430 : BasePool := (.node gPool1p14_pool14_part_0428
    gPool1p14_pool14_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0431 : BasePool := (.leaf ⟨((1819, -2380, -3808), (-3892,
    -2885, -56), (-2240, 3080, -2995)), 4, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0432 : BasePool := (.leaf ⟨((1197, 2280, -4104), (-4104,
    2565, 228), (2280, 3420, 2565)), 0, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0433 : BasePool := (.node gPool1p14_pool14_part_0431
    gPool1p14_pool14_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0434 : BasePool := (.node gPool1p14_pool14_part_0430
    gPool1p14_pool14_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0435 : BasePool := (.leaf ⟨((817, -494, 4750), (4294,
    -2033,
    -950), (2090, 4370, 95)), 1, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0436 : BasePool := (.leaf ⟨((4805, -520, -340), (520,
    1915,
    4420), (-340, -4420, 1955)), 1, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0437 : BasePool := (.node gPool1p14_pool14_part_0435
    gPool1p14_pool14_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0438 : BasePool := (.leaf ⟨((35, -2380, -4220), (1580,
    3995,
    -2240), (4580, -1360, 805)), 2, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0439 : BasePool := (.leaf ⟨((845,
    4760, 320), (4568, -901, 1340), (1376, 68, -4645)), 1, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0440 : BasePool := (.node gPool1p14_pool14_part_0438
    gPool1p14_pool14_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0441 : BasePool := (.node gPool1p14_pool14_part_0437
    gPool1p14_pool14_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0442 : BasePool := (.node gPool1p14_pool14_part_0434
    gPool1p14_pool14_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0443 : BasePool := (.node gPool1p14_pool14_part_0427
    gPool1p14_pool14_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0444 : BasePool := (.node gPool1p14_pool14_part_0412
    gPool1p14_pool14_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0445 : BasePool := (.leaf ⟨((3043, -3740, -476), (3700,
    2845, 1300), (-724, -1180, 4643)), 1, 2,
    13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0446 : BasePool := (.leaf ⟨((275, 2720, 4000), (4576,
    -1445,
    668), (1568, 3740, -2651)), 2, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0447 : BasePool := (.node gPool1p14_pool14_part_0445
    gPool1p14_pool14_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0448 : BasePool := (.leaf ⟨((-3707, 520, -3076), (-2600,
    -3155, 2600), (-1724, 3640, 2693)), 2, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0449 : BasePool := (.leaf ⟨((2245, -1880, -3860), (2840,
    3917, -256), (3220, -2144, 2917)), 1, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0450 : BasePool := (.node gPool1p14_pool14_part_0448
    gPool1p14_pool14_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0451 : BasePool := (.node gPool1p14_pool14_part_0447
    gPool1p14_pool14_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0452 : BasePool := (.leaf ⟨((-1377, 714, -4590), (-4386,
    1377, 1530), (1530, 4590, 255)), 0, 1, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0453 : BasePool := (.leaf ⟨((-595, 3400, 3400), (-3400,
    2125, -2720), (-3400, -2720, 2125)), 4, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0454 : BasePool := (.node gPool1p14_pool14_part_0452
    gPool1p14_pool14_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0455 : BasePool := (.leaf ⟨((-595, -4760, -680), (680,
    595,
    -4760), (4760, -680, 595)), 4, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0456 : BasePool := (.leaf ⟨((255, 2754, 3978), (1530,
    -3825,
    2550), (4590, 1122, -1071)), 0, 6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0457 : BasePool := (.node gPool1p14_pool14_part_0455
    gPool1p14_pool14_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0458 : BasePool := (.node gPool1p14_pool14_part_0454
    gPool1p14_pool14_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0459 : BasePool := (.node gPool1p14_pool14_part_0451
    gPool1p14_pool14_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0460 : BasePool := (.leaf ⟨((255, 4590, -1530), (-1530,
    -1377, -4386), (-4590, 714, 1377)), 0, 5,
    0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0461 : BasePool := (.leaf ⟨((-3439, 3230, 1102), (-2698,
    -1615, -3686), (-2090, -3230, 2945)), 2, 3, 3,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0462 : BasePool := (.node gPool1p14_pool14_part_0460
    gPool1p14_pool14_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0463 : BasePool := (.leaf ⟨((2033, 4370, -494), (950, 95,
    4750), (4294, -2090, -817)), 2, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0464 : BasePool := (.leaf ⟨((-3825, 2958, 306), (-2550,
    -3519, 2142), (1530, 1530, 4335)), 0, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0465 : BasePool := (.node gPool1p14_pool14_part_0463
    gPool1p14_pool14_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0466 : BasePool := (.node gPool1p14_pool14_part_0462
    gPool1p14_pool14_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0467 : BasePool := (.leaf ⟨((-4655, 950, 950), (1330,
    3743,
    2774), (-190, 2926, -3857)), 4, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0468 : BasePool := (.leaf ⟨((-1905, -4410, 630), (630,
    -945,
    -4710), (4410, -1770, 945)), 0, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0469 : BasePool := (.node gPool1p14_pool14_part_0467
    gPool1p14_pool14_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0470 : BasePool := (.leaf ⟨((3519, -1530, 2958), (2142,
    4335, -306), (-2550, 1530, 3825)), 0, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0471 : BasePool := (.leaf ⟨((-2125, 1088, -4216), (2720,
    3995, -340), (3400, -2516, -2363)), 1, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0472 : BasePool := (.node gPool1p14_pool14_part_0470
    gPool1p14_pool14_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0473 : BasePool := (.node gPool1p14_pool14_part_0469
    gPool1p14_pool14_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0474 : BasePool := (.node gPool1p14_pool14_part_0466
    gPool1p14_pool14_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0475 : BasePool := (.node gPool1p14_pool14_part_0459
    gPool1p14_pool14_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0476 : BasePool := (.leaf ⟨((3365, 2180, 2720), (-1180,
    -2845, 3740), (3280, -3260, -1445)),
    1, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0477 : BasePool := (.leaf ⟨((945, 4410, -1770), (-630,
    1905,
    4410), (4710, -630, 945)), 0, 0, 13,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0478 : BasePool := (.node gPool1p14_pool14_part_0476
    gPool1p14_pool14_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0479 : BasePool := (.leaf ⟨((2125, 2720, -3400), (1088,
    -3995, -2516), (-4216, 340, -2363)), 4, 2,
    0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0480 : BasePool := (.leaf ⟨((-595, 4216, -2312), (4760,
    187,
    -884), (-680, -2380, -4165)), 4, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0481 : BasePool := (.node gPool1p14_pool14_part_0479
    gPool1p14_pool14_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0482 : BasePool := (.node gPool1p14_pool14_part_0478
    gPool1p14_pool14_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0483 : BasePool := (.leaf ⟨((-635, -1880, 4420), (4280,
    -2245, -340), (2180, 3860, 1955)), 1, 0, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0484 : BasePool := (.leaf ⟨((805, -4220, -2240), (-4580,
    -35, -1580), (1360, 2380, -3995)), 1, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0485 : BasePool := (.node gPool1p14_pool14_part_0483
    gPool1p14_pool14_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0486 : BasePool := (.leaf ⟨((-2655, -3330, 2310), (2550,
    -3519, -2142), (3150, 42, 3681)), 0, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0487 : BasePool := (.leaf ⟨((-945, -4590, -1230), (3330,
    255, -3510), (3390, -1530, 3105)), 0, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0488 : BasePool := (.node gPool1p14_pool14_part_0486
    gPool1p14_pool14_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0489 : BasePool := (.node gPool1p14_pool14_part_0485
    gPool1p14_pool14_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0490 : BasePool := (.node gPool1p14_pool14_part_0482
    gPool1p14_pool14_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0491 : BasePool := (.leaf ⟨((-945, -4710, 630), (-1770,
    945,
    4410), (-4410, 630, -1905)), 0,
    0, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0492 : BasePool := (.leaf ⟨((-493, -1360, 4624), (-4624,
    1445, -68), (-1360, -4420, -1445)), 2, 3, 0,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0493 : BasePool := (.node gPool1p14_pool14_part_0491
    gPool1p14_pool14_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0494 : BasePool := (.leaf ⟨((187, 2380, -4216), (884,
    -4165,
    -2312), (-4760, -680, -595)), 2, 3, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0495 : BasePool := (.leaf ⟨((901, 4760, 68), (-3400, 595,
    3400), (3332, -680, 3451)), 4, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0496 : BasePool := (.node gPool1p14_pool14_part_0494
    gPool1p14_pool14_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0497 : BasePool := (.node gPool1p14_pool14_part_0493
    gPool1p14_pool14_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0498 : BasePool := (.leaf ⟨((-2555, 1720, -3740), (-680,
    4165, 2380), (4060, 1780, -1955)), 1, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0499 : BasePool := (.leaf ⟨((805, 1360, -4580), (2240,
    3995,
    1580), (4220, -2380, 35)), 1, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0500 : BasePool := (.node gPool1p14_pool14_part_0498
    gPool1p14_pool14_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0501 : BasePool := (.leaf ⟨((3875, -1780, -2300), (-2900,
    -2075, -3280), (220, 4000, -2725)), 2, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0502 : BasePool := (.leaf ⟨((3995, -2320, -1460), (2720,
    3035, 2620), (-340, -2980, 3805)), 2, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0503 : BasePool := (.node gPool1p14_pool14_part_0501
    gPool1p14_pool14_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0504 : BasePool := (.node gPool1p14_pool14_part_0500
    gPool1p14_pool14_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0505 : BasePool := (.node gPool1p14_pool14_part_0497
    gPool1p14_pool14_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0506 : BasePool := (.node gPool1p14_pool14_part_0490
    gPool1p14_pool14_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0507 : BasePool := (.node gPool1p14_pool14_part_0475
    gPool1p14_pool14_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0508 : BasePool := (.node gPool1p14_pool14_part_0444
    gPool1p14_pool14_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0509 : BasePool := (.node gPool1p14_pool14_part_0381
    gPool1p14_pool14_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p14_pool14_part_0510 : BasePool := (.node gPool1p14_pool14_part_0254
    gPool1p14_pool14_part_0509)

/-- Generated certificate root. -/
noncomputable def pool14 : BasePool := gPool1p14_pool14_part_0510

theorem pool14_ok : poolValid 17 19 dirs17 dirs19 pool14 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
