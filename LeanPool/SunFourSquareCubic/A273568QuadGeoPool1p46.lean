/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p46 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool46` for the quad geo pool1p46 case. -/
noncomputable abbrev gPool1p46_pool46_part_0000 : BasePool := (.leaf ⟨((355, 4588, -1516), (-4060,
    -541, -2588), (-2620, 1460, 3805)), 2, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0001 : BasePool := (.leaf ⟨((805, 4324, -2032), (-4580,
    1285,
    920), (1360, 1768, 4301)), 2, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0002 : BasePool := (.node gPool1p46_pool46_part_0000
    gPool1p46_pool46_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0003 : BasePool := (.leaf ⟨((1573, -4000, 2236), (-4480,
    -845,
    1640), (-964, -2600, -3973)), 3, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0004 : BasePool := (.leaf ⟨((-539, 800, -4748), (-4352,
    -2125, 136),
    (-2060, 4280, 955)), 3, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0005 : BasePool := (.node gPool1p46_pool46_part_0003
    gPool1p46_pool46_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0006 : BasePool := (.node gPool1p46_pool46_part_0002
    gPool1p46_pool46_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0007 : BasePool := (.leaf ⟨((3077, 2980, 2264), (-3740,
    2555,
    1720), (-136, -2840, 3923)), 3, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0008 : BasePool := (.leaf ⟨((-3461, -1852, -2840), (2620,
    1115,
    -3920), (2152, -4336, 205)), 3, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0009 : BasePool := (.node gPool1p46_pool46_part_0007
    gPool1p46_pool46_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0010 : BasePool := (.leaf ⟨((355, -1540, -4580), (-4532,
    -1699,
    220), (-1676, 4268, -1565)), 3, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0011 : BasePool := (.leaf ⟨((2341, 1412, 4000), (-4100,
    1925, 1720),
    (-1088, -4216, 2125)), 3, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0012 : BasePool := (.node gPool1p46_pool46_part_0010
    gPool1p46_pool46_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0013 : BasePool := (.node gPool1p46_pool46_part_0009
    gPool1p46_pool46_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0014 : BasePool := (.node gPool1p46_pool46_part_0006
    gPool1p46_pool46_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0015 : BasePool := (.leaf ⟨((-1075, -2000, 4280),
    (-4688, -91, -1220), (584, -4412, -1915)), 3, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0016 : BasePool := (.leaf ⟨((3043, 476, -3740), (724,
    4643, 1180), (3700, -1300, 2845)), 3, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0017 : BasePool := (.node gPool1p46_pool46_part_0015
    gPool1p46_pool46_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0018 : BasePool := (.leaf ⟨((-2275, 3796, -1972), (1220,
    -1565, -4420), (-4100, -2572, -221)), 3, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0019 : BasePool := (.leaf ⟨((205, -1432, 4624), (4760,
    901,
    68), (-880, 4540, 1445)), 3, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0020 : BasePool := (.node gPool1p46_pool46_part_0018
    gPool1p46_pool46_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0021 : BasePool := (.node gPool1p46_pool46_part_0017
    gPool1p46_pool46_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0022 : BasePool := (.leaf ⟨((4645, 1244, 592), (220,
    -2725, 4000), (1360, -3808, -2669)), 3, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0023 : BasePool := (.leaf ⟨((-3995, 1088, -2516), (-2560,
    109,
    4112), (980, 4720, 485)), 3, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0024 : BasePool := (.node gPool1p46_pool46_part_0022
    gPool1p46_pool46_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0025 : BasePool := (.leaf ⟨((-4435, 1816, -712), (1720,
    4475,
    700), (920, 388, -4741)), 3, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0026 : BasePool := (.leaf ⟨((-2597, 3904, 1220), (-3904,
    -2797, 640),
    (1220, -640, 4645)), 2, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0027 : BasePool := (.node gPool1p46_pool46_part_0025
    gPool1p46_pool46_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0028 : BasePool := (.node gPool1p46_pool46_part_0024
    gPool1p46_pool46_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0029 : BasePool := (.node gPool1p46_pool46_part_0021
    gPool1p46_pool46_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0030 : BasePool := (.node gPool1p46_pool46_part_0014
    gPool1p46_pool46_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0031 : BasePool := (.leaf ⟨((1885, -2020,
    -3980), (3148, -2461, 2740), (-3164, -3652, 355)), 3, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0032 : BasePool := (.leaf ⟨((-1075, 2992,
    3656), (4400, -731, 1892), (1720, 3740, -2555)), 3, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0033 : BasePool := (.node gPool1p46_pool46_part_0031
    gPool1p46_pool46_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0034 : BasePool := (.leaf ⟨((3995, 1904,
    1972), (2320, -4205, -640), (1460, 1472, -4379)), 2, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0035 : BasePool := (.leaf ⟨((2725, -3808, -1244),
    (-4000, -2669, -592), (-220, 1360, -4645)), 3, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0036 : BasePool := (.node gPool1p46_pool46_part_0034
    gPool1p46_pool46_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0037 : BasePool := (.node gPool1p46_pool46_part_0033
    gPool1p46_pool46_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0038 : BasePool := (.leaf ⟨((2845,
    -3700, 1300), (2180, 157, -4324), (3260, 3124, 1757)), 3, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0039 : BasePool := (.leaf ⟨((-95, -2242,
    4294), (-3610, -2831, -1558), (3230, -3230, -1615)), 3, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0040 : BasePool := (.node gPool1p46_pool46_part_0038
    gPool1p46_pool46_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0041 : BasePool := (.leaf ⟨((-3355,
    3020, -1760), (2380, 187, -4216), (-2560, -3784, -1613)), 2, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0042 : BasePool := (.leaf ⟨((-1445,
    -3280, -3260), (-1360, -2963, 3584), (-4420, 1984, -37)), 3, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0043 : BasePool := (.node gPool1p46_pool46_part_0041
    gPool1p46_pool46_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0044 : BasePool := (.node gPool1p46_pool46_part_0040
    gPool1p46_pool46_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0045 : BasePool := (.node gPool1p46_pool46_part_0037
    gPool1p46_pool46_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0046 : BasePool := (.leaf ⟨((-1885, -3164, -3148),
    (-3980,
    -355, 2740), (-2020, 3652, -2461)), 3, 6, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0047 : BasePool := (.leaf ⟨((731, -4400, 1892), (-2992,
    1075, 3656), (-3740, -1720, -2555)), 3, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0048 : BasePool := (.node gPool1p46_pool46_part_0046
    gPool1p46_pool46_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0049 : BasePool := (.leaf ⟨((-3035, 2980, -2320), (-3748,
    -2011, 2320), (464, 3248, 3565)), 2, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0050 : BasePool := (.leaf ⟨((-283, -880, 4756), (2320,
    -4205, -640), (4244, 2240, 667)), 2, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0051 : BasePool := (.node gPool1p46_pool46_part_0049
    gPool1p46_pool46_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0052 : BasePool := (.node gPool1p46_pool46_part_0048
    gPool1p46_pool46_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0053 : BasePool := (.leaf ⟨((-3439, 1102, -3230), (2090,
    -2945, -3230), (-2698, -3686, 1615)), 4, 4, 4,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0054 : BasePool := (.leaf ⟨((3485, 2380, 2380), (-980,
    3995,
    -2560), (-3220, 1360, 3355)), 4, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0055 : BasePool := (.node gPool1p46_pool46_part_0053
    gPool1p46_pool46_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0056 : BasePool := (.leaf ⟨((1445, 4420, 1360), (4580,
    -1565, 220), (640, 1220, -4645)), 4, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0057 : BasePool := (.leaf ⟨((1915, -2180, 3880), (1220,
    -3805, -2740), (4280, 2060, -955)), 1, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0058 : BasePool := (.node gPool1p46_pool46_part_0056
    gPool1p46_pool46_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0059 : BasePool := (.node gPool1p46_pool46_part_0055
    gPool1p46_pool46_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0060 : BasePool := (.node gPool1p46_pool46_part_0052
    gPool1p46_pool46_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0061 : BasePool := (.node gPool1p46_pool46_part_0045
    gPool1p46_pool46_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0062 : BasePool := (.node gPool1p46_pool46_part_0030
    gPool1p46_pool46_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0063 : BasePool := (.leaf ⟨((3105, 2070, 3090), (3390,
    -3231, -1242), (1530,
    2958, -3519)), 0, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0064 : BasePool := (.leaf ⟨((3365, 2720, 2180), (2912,
    -3859, 320), (1916, 1088,
    -4315)), 1, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0065 : BasePool := (.node gPool1p46_pool46_part_0063
    gPool1p46_pool46_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0066 : BasePool := (.leaf ⟨((1309, 4612, 700), (-2380,
    35,
    4220), (4012, -1484,
    2275)), 1, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0067 : BasePool := (.leaf ⟨((-4613, -680, -1316), (1400,
    -595, -4600), (484, -4760, 763)),
    1, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0068 : BasePool := (.node gPool1p46_pool46_part_0066
    gPool1p46_pool46_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0069 : BasePool := (.node gPool1p46_pool46_part_0065
    gPool1p46_pool46_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0070 : BasePool := (.leaf ⟨((2363, -3880, -1684), (3400,
    595, 3400), (-2516, -2840,
    3013)), 1, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0071 : BasePool := (.leaf ⟨((-4165, -1720, -1780), (1496,
    -4525, 872), (-1972, 200, 4421)),
    1, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0072 : BasePool := (.node gPool1p46_pool46_part_0070
    gPool1p46_pool46_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0073 : BasePool := (.leaf ⟨((4445, 1916, 212), (-1780,
    3875,
    2300), (740, -2188, 4259)),
    1, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0074 : BasePool := (.leaf ⟨((-605, -4580, -1460), (-3020,
    1507, -3476), (3740, 476, -3043)), 1, 6,
    13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0075 : BasePool := (.node gPool1p46_pool46_part_0073
    gPool1p46_pool46_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0076 : BasePool := (.node gPool1p46_pool46_part_0072
    gPool1p46_pool46_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0077 : BasePool := (.node gPool1p46_pool46_part_0069
    gPool1p46_pool46_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0078 : BasePool := (.leaf ⟨((-3995, -2732, -224), (-340,
    101, 4832), (-2720,
    4000, -275)), 1, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0079 : BasePool := (.leaf ⟨((-355, 3980, 2740), (-3164,
    1885, -3148), (-3652, -2020,
    2461)), 2, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0080 : BasePool := (.node gPool1p46_pool46_part_0078
    gPool1p46_pool46_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0081 : BasePool := (.leaf ⟨((1157, -520, -4676), (3560,
    3245, 520), (3076, -3560,
    1157)), 2, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0082 : BasePool := (.leaf ⟨((925, -3500, -3220), (4732,
    349,
    980), (-476, -3332, 3485)), 2,
    4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0083 : BasePool := (.node gPool1p46_pool46_part_0081
    gPool1p46_pool46_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0084 : BasePool := (.node gPool1p46_pool46_part_0080
    gPool1p46_pool46_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0085 : BasePool := (.leaf ⟨((-4189, -1948, -1460),
    (-1580,
    -35, 4580), (-1852, 4436,
    -605)), 2, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0086 : BasePool := (.leaf ⟨((2405, 3980, 1360), (3700,
    -2747, 1496), (2000, 296, -4403)),
    2, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0087 : BasePool := (.node gPool1p46_pool46_part_0085
    gPool1p46_pool46_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0088 : BasePool := (.leaf ⟨((-2075, -4268, -976), (2900,
    -2149, 3232), (-3280, 800, 3475)),
    2, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0089 : BasePool := (.leaf ⟨((1955, -340, 4420), (4060,
    2077,
    -1636), (-1780, 4364, 1123)), 2, 6,
    14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0090 : BasePool := (.node gPool1p46_pool46_part_0088
    gPool1p46_pool46_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0091 : BasePool := (.node gPool1p46_pool46_part_0087
    gPool1p46_pool46_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0092 : BasePool := (.node gPool1p46_pool46_part_0084
    gPool1p46_pool46_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0093 : BasePool := (.node gPool1p46_pool46_part_0077
    gPool1p46_pool46_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0094 : BasePool := (.leaf ⟨((773, 3364, -3400), (-1564,
    -3077, -3400),
    (-4520, 1640, 595)), 3, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0095 : BasePool := (.leaf ⟨((-1979, 1928, -3980), (3400,
    -2125, -2720), (-2828,
    -3904, -485)), 3, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0096 : BasePool := (.node gPool1p46_pool46_part_0094
    gPool1p46_pool46_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0097 : BasePool := (.leaf ⟨((2077, 4364, 340), (-1636,
    1123,
    -4420),
    (-4060, 1780, 1955)), 3, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0098 : BasePool := (.leaf ⟨((3869, 2908, -220), (2900,
    -3875, -220), (-308,
    44, -4835)), 3, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0099 : BasePool := (.node gPool1p46_pool46_part_0097
    gPool1p46_pool46_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0100 : BasePool := (.node gPool1p46_pool46_part_0096
    gPool1p46_pool46_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0101 : BasePool := (.leaf ⟨((-2875, 2200, -3220), (1768,
    4301, 1360),
    (3476, -368, -3355)), 3, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0102 : BasePool := (.leaf ⟨((-35, -3220, -3620), (-92,
    -3619, 3220), (-4844,
    92, -35)), 3, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0103 : BasePool := (.node gPool1p46_pool46_part_0101
    gPool1p46_pool46_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0104 : BasePool := (.leaf ⟨((595, 1640, -4520), (2312,
    -4091, -1180), (-4216,
    -2012, -1285)), 3, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0105 : BasePool := (.leaf ⟨((2725, 3332, 2224), (2300,
    901,
    -4168), (-3280, 3400,
    -1075)), 3, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0106 : BasePool := (.node gPool1p46_pool46_part_0104
    gPool1p46_pool46_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0107 : BasePool := (.node gPool1p46_pool46_part_0103
    gPool1p46_pool46_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0108 : BasePool := (.node gPool1p46_pool46_part_0100
    gPool1p46_pool46_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0109 : BasePool := (.leaf ⟨((989, -4148, -2300), (-4060,
    -1955,
    1780), (-2452, 1564, -3875)), 4, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0110 : BasePool := (.leaf ⟨((-805, 1360, -4580), (2032,
    4301, 920),
    (4324, -1768, -1285)), 4, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0111 : BasePool := (.node gPool1p46_pool46_part_0109
    gPool1p46_pool46_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0112 : BasePool := (.leaf ⟨((4261, 548, 2240), (-1060,
    4645,
    880),
    (-2048, -1264, 4205)), 4, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0113 : BasePool := (.leaf ⟨((3677, 1036, 2980), (1564,
    -4573, -340), (2740,
    1220, -3805)), 4, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0114 : BasePool := (.node gPool1p46_pool46_part_0112
    gPool1p46_pool46_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0115 : BasePool := (.node gPool1p46_pool46_part_0111
    gPool1p46_pool46_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0116 : BasePool := (.leaf ⟨((-805, 1660, 4480), (-3332,
    -3451, 680),
    (3424, -2968, 1715)), 4, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0117 : BasePool := (.leaf ⟨((-2851, -668, -3860), (2060,
    3805, -2180), (3332,
    -2924, -1955)), 4, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0118 : BasePool := (.node gPool1p46_pool46_part_0116
    gPool1p46_pool46_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0119 : BasePool := (.leaf ⟨((3995, 1360, 2380), (-2608,
    3181, 2560), (-844,
    -3392, 3355)), 4, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0120 : BasePool := (.leaf ⟨((205, -880, 4760), (4624,
    1445,
    68), (-1432, 4540,
    901)), 4, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0121 : BasePool := (.node gPool1p46_pool46_part_0119
    gPool1p46_pool46_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0122 : BasePool := (.node gPool1p46_pool46_part_0118
    gPool1p46_pool46_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0123 : BasePool := (.node gPool1p46_pool46_part_0115
    gPool1p46_pool46_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0124 : BasePool := (.node gPool1p46_pool46_part_0108
    gPool1p46_pool46_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0125 : BasePool := (.node gPool1p46_pool46_part_0093
    gPool1p46_pool46_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0126 : BasePool := (.node gPool1p46_pool46_part_0062
    gPool1p46_pool46_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0127 : BasePool := (.leaf ⟨((635, -1880,
    4420), (-824, -4435, -1768), (4732, -520, -901)), 4, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0128 : BasePool := (.leaf ⟨((-163, 4540, 1684),
    (-4660, -605, 1180), (1316, -1580, 4387)), 4, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0129 : BasePool := (.node gPool1p46_pool46_part_0127
    gPool1p46_pool46_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0130 : BasePool := (.leaf ⟨((3379, 3440, -472),
    (-3472, 3355, -404), (40, 620, 4805)), 4, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0131 : BasePool := (.leaf ⟨((-251, -2632, -4060), (4760,
    595, -680), (868, -4024, 2555)), 4, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0132 : BasePool := (.node gPool1p46_pool46_part_0130
    gPool1p46_pool46_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0133 : BasePool := (.node gPool1p46_pool46_part_0129
    gPool1p46_pool46_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0134 : BasePool := (.leaf ⟨((-2893, -3176, -2240),
    (-2776, 3643, -1580), (2720, 340, -3995)), 4, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0135 : BasePool := (.leaf ⟨((-4403, -496, -1960),
    (-1904, 2597, 3620), (680, 4060, -2555)), 4, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0136 : BasePool := (.node gPool1p46_pool46_part_0134
    gPool1p46_pool46_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0137 : BasePool := (.leaf ⟨((-2531, -508,
    -4100), (-2740, 3805, 1220), (3092, 2956, -2275)), 3, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0138 : BasePool := (.leaf ⟨((3995, 1360, -2380),
    (-2320, -563, -4216), (-1460, 4616, 187)), 3, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0139 : BasePool := (.node gPool1p46_pool46_part_0137
    gPool1p46_pool46_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0140 : BasePool := (.node gPool1p46_pool46_part_0136
    gPool1p46_pool46_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0141 : BasePool := (.node gPool1p46_pool46_part_0133
    gPool1p46_pool46_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0142 : BasePool := (.leaf ⟨((-2655, -2310, 3330), (3150,
    -3681, -42), (2550, 2142, 3519)), 0, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0143 : BasePool := (.leaf ⟨((3677,
    -1564, -2740), (-1036, -4573, 1220), (-2980, -340, -3805)), 1, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0144 : BasePool := (.node gPool1p46_pool46_part_0142
    gPool1p46_pool46_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0145 : BasePool := (.leaf ⟨((-3635, -3080, 880), (-2552,
    3589, 2020), (-1936, 1052, -4315)), 1, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0146 : BasePool := (.leaf ⟨((-91, -4688, 1220), (-2000,
    -1075, -4280), (4412, -584, -1915)), 3, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0147 : BasePool := (.node gPool1p46_pool46_part_0145
    gPool1p46_pool46_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0148 : BasePool := (.node gPool1p46_pool46_part_0144
    gPool1p46_pool46_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0149 : BasePool := (.leaf ⟨((2779, 1328, 3740), (-2000,
    -3475, 2720), (3428, -3104, -1445)), 4, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0150 : BasePool := (.leaf ⟨((3565, 80, -3280), (2032,
    3749,
    2300), (2576, -3068, 2725)), 4, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0151 : BasePool := (.node gPool1p46_pool46_part_0149
    gPool1p46_pool46_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0152 : BasePool := (.leaf ⟨((-1445, 880, 4540), (2720,
    -3685, 1580), (3740, 3020, 605)), 1, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0153 : BasePool := (.leaf ⟨((-493, -4624, -1360), (-1360,
    1445, -4420), (4624, -68, -1445)), 1, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0154 : BasePool := (.node gPool1p46_pool46_part_0152
    gPool1p46_pool46_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0155 : BasePool := (.node gPool1p46_pool46_part_0151
    gPool1p46_pool46_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0156 : BasePool := (.node gPool1p46_pool46_part_0148
    gPool1p46_pool46_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0157 : BasePool := (.node gPool1p46_pool46_part_0141
    gPool1p46_pool46_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0158 : BasePool := (.leaf ⟨((-4805, -620, -40), (-620,
    4765,
    620), (-40, 620, -4805)), 2, 0,
    10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0159 : BasePool := (.leaf ⟨((-845, -2600, -4000), (-2600,
    -3155, 2600), (-4000, 2600, -845)), 2, 0, 16,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0160 : BasePool := (.node gPool1p46_pool46_part_0158
    gPool1p46_pool46_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0161 : BasePool := (.leaf ⟨((4335, -630, 2070), (-2142,
    -1905, 3906), (306, -4410, -1983)), 0, 3, 18,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0162 : BasePool := (.leaf ⟨((-3903, 810, 2754), (-2754,
    255,
    -3978), (-810, -4770, 255)), 0, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0163 : BasePool := (.node gPool1p46_pool46_part_0161
    gPool1p46_pool46_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0164 : BasePool := (.node gPool1p46_pool46_part_0160
    gPool1p46_pool46_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0165 : BasePool := (.leaf ⟨((4573, 1564, 340), (1036,
    -3677,
    2980), (1220, -2740, -3805)), 1, 1, 7,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0166 : BasePool := (.leaf ⟨((-3859, 2720, 1088), (1888,
    3685, -2516), (-2240, -1580, -3995)), 1, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0167 : BasePool := (.node gPool1p46_pool46_part_0165
    gPool1p46_pool46_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0168 : BasePool := (.leaf ⟨((157, -3860, -2924), (3740,
    1955, -2380), (3076, -2180, 3043)), 1, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0169 : BasePool := (.leaf ⟨((1243, -740, 4624), (4580,
    -805,
    -1360), (976, 4720, 493)), 1, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0170 : BasePool := (.node gPool1p46_pool46_part_0168
    gPool1p46_pool46_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0171 : BasePool := (.node gPool1p46_pool46_part_0167
    gPool1p46_pool46_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0172 : BasePool := (.node gPool1p46_pool46_part_0164
    gPool1p46_pool46_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0173 : BasePool := (.leaf ⟨((4165, -680, 2380), (2456,
    1715,
    -3808), (-308, 4480, 1819)), 1, 3, 4,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0174 : BasePool := (.leaf ⟨((4453, -140, -1904), (-140,
    4795, -680), (1904, 680, 4403)), 1, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0175 : BasePool := (.node gPool1p46_pool46_part_0173
    gPool1p46_pool46_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0176 : BasePool := (.leaf ⟨((-4765, 620, 620), (124,
    -2915,
    3868), (868, 3820, 2851)), 1, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0177 : BasePool := (.leaf ⟨((3101, 3620, -868), (1268,
    35,
    4676), (3500, -3220, -925)), 1, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0178 : BasePool := (.node gPool1p46_pool46_part_0176
    gPool1p46_pool46_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0179 : BasePool := (.node gPool1p46_pool46_part_0175
    gPool1p46_pool46_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0180 : BasePool := (.leaf ⟨((-173, -4520, -1736), (-4280,
    955, -2060), (2264, 1460, -4027)), 1, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0181 : BasePool := (.leaf ⟨((3995, -1360, -2380), (752,
    4589, -1360), (2636, 752, 3995)), 1, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0182 : BasePool := (.node gPool1p46_pool46_part_0180
    gPool1p46_pool46_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0183 : BasePool := (.leaf ⟨((4445, -1660, 980), (1868,
    3101,
    -3220), (476, 3332, 3485)), 1, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0184 : BasePool := (.leaf ⟨((2797,
    3904, 640), (-3904, 2597, 1220), (640, -1220, 4645)), 1, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0185 : BasePool := (.node gPool1p46_pool46_part_0183
    gPool1p46_pool46_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0186 : BasePool := (.node gPool1p46_pool46_part_0182
    gPool1p46_pool46_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0187 : BasePool := (.node gPool1p46_pool46_part_0179
    gPool1p46_pool46_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0188 : BasePool := (.node gPool1p46_pool46_part_0172
    gPool1p46_pool46_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0189 : BasePool := (.node gPool1p46_pool46_part_0157
    gPool1p46_pool46_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0190 : BasePool := (.leaf ⟨((4301, -1768, -1360), (-2200,
    -2875, -3220), (368, 3476, -3355)), 1, 4,
    9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0191 : BasePool := (.leaf ⟨((-3355, -3220, -1360), (620,
    1307, -4624), (3440, -3376, -493)), 1, 5, 4,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0192 : BasePool := (.node gPool1p46_pool46_part_0190
    gPool1p46_pool46_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0193 : BasePool := (.leaf ⟨((3685, 1888, -2516), (2720,
    -3859, 1088), (-1580, -2240, -3995)), 1, 5,
    4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0194 : BasePool := (.leaf ⟨((-4435, -1192, 1544), (-1720,
    581, -4492), (920, -4660, -955)), 1, 5, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0195 : BasePool := (.node gPool1p46_pool46_part_0193
    gPool1p46_pool46_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0196 : BasePool := (.node gPool1p46_pool46_part_0192
    gPool1p46_pool46_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0197 : BasePool := (.leaf ⟨((4589, 752, 1360), (-1360,
    3995,
    2380), (-752, -2636, 3995)), 2,
    1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0198 : BasePool := (.leaf ⟨((-3995, 2740, 80), (-1972,
    -2971, 3280), (1904, 2672, 3565)), 2, 1, 18,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0199 : BasePool := (.node gPool1p46_pool46_part_0197
    gPool1p46_pool46_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0200 : BasePool := (.leaf ⟨((-3323, 3160, -1564), (1400,
    3155, 3400), (3236, 1880, -3077)), 2, 2, 1,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0201 : BasePool := (.leaf ⟨((1115, 4580, 1120), (-4708,
    1019, 520), (256, -1208, 4685)), 2, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0202 : BasePool := (.node gPool1p46_pool46_part_0200
    gPool1p46_pool46_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0203 : BasePool := (.node gPool1p46_pool46_part_0199
    gPool1p46_pool46_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0204 : BasePool := (.node gPool1p46_pool46_part_0196
    gPool1p46_pool46_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0205 : BasePool := (.leaf ⟨((-3875, -2900, -220), (-2908,
    3869, 220), (44, 308, -4835)), 2,
    4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0206 : BasePool := (.leaf ⟨((3397, -2996, -1720), (-1396,
    -3397, 3160), (-3160, -1720, -3245)), 2, 4,
    15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0207 : BasePool := (.node gPool1p46_pool46_part_0205
    gPool1p46_pool46_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0208 : BasePool := (.leaf ⟨((-1309, -3988, -2420),
    (-3740,
    -605, 3020), (-2788, 2684, -2915)),
    2, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0209 : BasePool := (.leaf ⟨((-3451, 2168, 2620), (3400,
    2125, 2720), (68, 3776, -3035)), 2, 4, 18,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0210 : BasePool := (.node gPool1p46_pool46_part_0208
    gPool1p46_pool46_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0211 : BasePool := (.node gPool1p46_pool46_part_0207
    gPool1p46_pool46_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0212 : BasePool := (.leaf ⟨((3805, 340, -2980), (-1220,
    4573, -1036), (2740, 1564, 3677)),
    2, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0213 : BasePool := (.leaf ⟨((3451, 68, 3400), (-2620,
    -3035,
    2720), (2168, -3776, -2125)), 3, 1, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0214 : BasePool := (.node gPool1p46_pool46_part_0212
    gPool1p46_pool46_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0215 : BasePool := (.leaf ⟨((-3475, -800, -3280), (-3232,
    2149, 2900), (976, 4268, -2075)), 3, 1, 7,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0216 : BasePool := (.leaf ⟨((763, 4760, 484), (-4600,
    595,
    1400), (1316, -680, 4613)), 3, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0217 : BasePool := (.node gPool1p46_pool46_part_0215
    gPool1p46_pool46_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0218 : BasePool := (.node gPool1p46_pool46_part_0214
    gPool1p46_pool46_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0219 : BasePool := (.node gPool1p46_pool46_part_0211
    gPool1p46_pool46_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0220 : BasePool := (.node gPool1p46_pool46_part_0204
    gPool1p46_pool46_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0221 : BasePool := (.leaf ⟨((-4795, 520, -460), (296,
    4435,
    1928), (628, 1880,
    -4421)), 3, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0222 : BasePool := (.leaf ⟨((-3323, 1400, -3236), (3160,
    3155, -1880), (1564, -3400,
    -3077)), 3, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0223 : BasePool := (.node gPool1p46_pool46_part_0221
    gPool1p46_pool46_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0224 : BasePool := (.leaf ⟨((-4475, -1720, 700), (-1816,
    4435, -712), (-388, -920,
    -4741)), 3, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0225 : BasePool := (.leaf ⟨((1925, 1720, 4100), (-4216,
    2125, 1088), (-1412, -4000, 2341)),
    3, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0226 : BasePool := (.node gPool1p46_pool46_part_0224
    gPool1p46_pool46_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0227 : BasePool := (.node gPool1p46_pool46_part_0223
    gPool1p46_pool46_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0228 : BasePool := (.leaf ⟨((3259, 2840, 2188), (-2312,
    -595, 4216), (2740, -3880,
    955)), 3, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0229 : BasePool := (.leaf ⟨((1445, -2720, 3740), (3104,
    3475, 1328), (-3428, 2000, 2779)), 3,
    3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0230 : BasePool := (.node gPool1p46_pool46_part_0228
    gPool1p46_pool46_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0231 : BasePool := (.leaf ⟨((-2555, -4060, -680), (868,
    251,
    -4760), (4024, -2632, 595)), 3,
    4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0232 : BasePool := (.leaf ⟨((4645, 1340, -320), (68, 901,
    4760), (1376, -4568, 845)), 3, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0233 : BasePool := (.node gPool1p46_pool46_part_0231
    gPool1p46_pool46_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0234 : BasePool := (.node gPool1p46_pool46_part_0230
    gPool1p46_pool46_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0235 : BasePool := (.node gPool1p46_pool46_part_0227
    gPool1p46_pool46_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0236 : BasePool := (.leaf ⟨((-4475, -136, 1852), (1720,
    -2125, 4000), (700, 4352, 2011)), 3,
    5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0237 : BasePool := (.leaf ⟨((-4165, -2312, 884), (520,
    -2509, -4112), (2420, -3440, 2405)), 3, 5, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0238 : BasePool := (.node gPool1p46_pool46_part_0236
    gPool1p46_pool46_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0239 : BasePool := (.leaf ⟨((-3707, 1724, 2600), (3076,
    2693, 2600), (-520, 3640, -3155)), 4, 1, 9,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0240 : BasePool := (.leaf ⟨((1955, 340, 4420), (-572,
    -4771,
    620), (4396, -772, -1885)), 4, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0241 : BasePool := (.node gPool1p46_pool46_part_0239
    gPool1p46_pool46_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0242 : BasePool := (.node gPool1p46_pool46_part_0238
    gPool1p46_pool46_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0243 : BasePool := (.leaf ⟨((-173, 4520, 1736), (4280,
    955,
    -2060), (-2264, 1460, -4027)), 4, 2, 6,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0244 : BasePool := (.leaf ⟨((4643, 1180, 724), (1300,
    -2845,
    -3700), (-476, 3740, -3043)), 4, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0245 : BasePool := (.node gPool1p46_pool46_part_0243
    gPool1p46_pool46_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0246 : BasePool := (.leaf ⟨((3707, 520, 3076), (-2600,
    3155,
    2600), (-1724, -3640, 2693)), 4, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0247 : BasePool := (.leaf ⟨((2629, 3560, -1972), (-3272,
    3245, 1496), (2420, 520, 4165)), 4, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0248 : BasePool := (.node gPool1p46_pool46_part_0246
    gPool1p46_pool46_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0249 : BasePool := (.node gPool1p46_pool46_part_0245
    gPool1p46_pool46_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0250 : BasePool := (.node gPool1p46_pool46_part_0242
    gPool1p46_pool46_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0251 : BasePool := (.node gPool1p46_pool46_part_0235
    gPool1p46_pool46_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0252 : BasePool := (.node gPool1p46_pool46_part_0220
    gPool1p46_pool46_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0253 : BasePool := (.node gPool1p46_pool46_part_0189
    gPool1p46_pool46_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0254 : BasePool := (.node gPool1p46_pool46_part_0126
    gPool1p46_pool46_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0255 : BasePool := (.leaf ⟨((-1955, -1780, -4060), (1564,
    3875,
    -2452), (4148, -2300, -989)), 4, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0256 : BasePool := (.leaf ⟨((2125, 4280, 800), (-4216,
    2245,
    -812),
    (-1088, -340, 4709)), 4, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0257 : BasePool := (.node gPool1p46_pool46_part_0255
    gPool1p46_pool46_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0258 : BasePool := (.leaf ⟨((-3397, 1396, 3160), (2996,
    3397, 1720),
    (-1720, 3160, -3245)), 4, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0259 : BasePool := (.leaf ⟨((2555, 3740, -1720), (4060,
    -1955, 1780), (680,
    -2380, -4165)), 1, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0260 : BasePool := (.node gPool1p46_pool46_part_0258
    gPool1p46_pool46_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0261 : BasePool := (.node gPool1p46_pool46_part_0257
    gPool1p46_pool46_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0262 : BasePool := (.leaf ⟨((-845, 2600, 4000), (2600,
    -3155, 2600),
    (4000, 2600, -845)), 3, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0263 : BasePool := (.leaf ⟨((1477, -3080, 3436), (-3640,
    -2995, -1120), (2836,
    -2240, -3227)), 1, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0264 : BasePool := (.node gPool1p46_pool46_part_0262
    gPool1p46_pool46_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0265 : BasePool := (.leaf ⟨((1715, 4520, -320), (3176,
    -955,
    3532), (3232,
    -1460, -3301)), 2, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0266 : BasePool := (.leaf ⟨((-2747, -3560, -1804),
    (-2840,
    205, 3920), (-2804,
    3280, -2203)), 2, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0267 : BasePool := (.node gPool1p46_pool46_part_0265
    gPool1p46_pool46_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0268 : BasePool := (.node gPool1p46_pool46_part_0264
    gPool1p46_pool46_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0269 : BasePool := (.node gPool1p46_pool46_part_0261
    gPool1p46_pool46_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0270 : BasePool := (.leaf ⟨((-1503, -690, 4554), (4554,
    495, 1578), (-690, 4770, 495)), 0, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0271 : BasePool := (.leaf ⟨((-3685, -1580, 2720), (-3020,
    605,
    -3740), (880, -4540, -1445)), 3, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0272 : BasePool := (.node gPool1p46_pool46_part_0270
    gPool1p46_pool46_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0273 : BasePool := (.leaf ⟨((1565, 4580, -220), (-1676,
    355,
    -4532), (-4268, 1540, 1699)), 1, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0274 : BasePool := (.leaf ⟨((-3301, 320, 3532), (3232,
    -1715, 3176),
    (1460, 4520, 955)), 2, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0275 : BasePool := (.node gPool1p46_pool46_part_0273
    gPool1p46_pool46_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0276 : BasePool := (.node gPool1p46_pool46_part_0272
    gPool1p46_pool46_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0277 : BasePool := (.leaf ⟨((-3875, 2300, 1780), (2452,
    989,
    4060), (1564, 4148, -1955)), 3, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0278 : BasePool := (.leaf ⟨((-3475, 800, -3280), (32,
    -4699,
    -1180),
    (-3376, -868, 3365)), 1, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0279 : BasePool := (.node gPool1p46_pool46_part_0277
    gPool1p46_pool46_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0280 : BasePool := (.leaf ⟨((3969, 2358, 1470), (2658,
    -3969, -810),
    (810, 1470, -4545)), 0, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0281 : BasePool := (.leaf ⟨((2405, -1360, 3980), (2992,
    -2669, -2720), (2956,
    3808, -485)), 1, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0282 : BasePool := (.node gPool1p46_pool46_part_0280
    gPool1p46_pool46_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0283 : BasePool := (.node gPool1p46_pool46_part_0279
    gPool1p46_pool46_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0284 : BasePool := (.node gPool1p46_pool46_part_0276
    gPool1p46_pool46_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0285 : BasePool := (.node gPool1p46_pool46_part_0269
    gPool1p46_pool46_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0286 : BasePool := (.leaf ⟨((3461, -2620, -2152),
    (1852, -1115, 4336), (-2840, -3920, 205)), 1, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0287 : BasePool := (.leaf ⟨((3707, -520, -3076), (2600,
    3155, 2600), (1724, -3640, 2693)), 1, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0288 : BasePool := (.node gPool1p46_pool46_part_0286
    gPool1p46_pool46_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0289 : BasePool := (.leaf ⟨((2893, 3880, -224), (920,
    -955, -4660), (-3776, 2740, -1307)), 1, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0290 : BasePool := (.leaf ⟨((-3355, -2560, -2380), (3392,
    -3181, -1360), (-844, -2608, 3995)), 1, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0291 : BasePool := (.node gPool1p46_pool46_part_0289
    gPool1p46_pool46_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0292 : BasePool := (.node gPool1p46_pool46_part_0288
    gPool1p46_pool46_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0293 : BasePool := (.leaf ⟨((-2075, -2900,
    -3280), (2132, 2501, -3560), (3824, -2968, 205)), 2, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0294 : BasePool := (.leaf ⟨((-3859, 2240, 1888),
    (-1088, -3995, 2516), (2720, 1580, 3685)), 2, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0295 : BasePool := (.node gPool1p46_pool46_part_0293
    gPool1p46_pool46_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0296 : BasePool := (.leaf ⟨((1811, -4480, 352),
    (-2048, -485, 4364), (-4000, -1780, -2075)), 2, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0297 : BasePool := (.leaf ⟨((-4205, -880, -2240),
    (1264, -4645, -548), (-2048, -1060, 4261)), 3, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0298 : BasePool := (.node gPool1p46_pool46_part_0296
    gPool1p46_pool46_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0299 : BasePool := (.node gPool1p46_pool46_part_0295
    gPool1p46_pool46_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0300 : BasePool := (.node gPool1p46_pool46_part_0292
    gPool1p46_pool46_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0301 : BasePool := (.leaf ⟨((-1477, -680, -4564), (-4600,
    595, 1400), (364, 4760, -827)), 3, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0302 : BasePool := (.leaf ⟨((3917,
    -2840, -256), (1880, 2245, 3860), (-2144, -3220, 2917)), 3, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0303 : BasePool := (.node gPool1p46_pool46_part_0301
    gPool1p46_pool46_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0304 : BasePool := (.leaf ⟨((-4165, -680, -2380), (1624,
    2765, -3632), (1868, -3920, -2149)), 3, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0305 : BasePool := (.leaf ⟨((1741, -3280, 3112), (112,
    3365,
    3484), (-4520, -1180, 1285)), 3, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0306 : BasePool := (.node gPool1p46_pool46_part_0304
    gPool1p46_pool46_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0307 : BasePool := (.node gPool1p46_pool46_part_0303
    gPool1p46_pool46_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0308 : BasePool := (.leaf ⟨((-1445, 2720, -3740), (4576,
    275, -1568), (-668, -4000, -2651)), 3, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0309 : BasePool := (.leaf ⟨((4645, 220, 1360), (-1244,
    2725,
    3808), (-592, -4000, 2669)), 1, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0310 : BasePool := (.node gPool1p46_pool46_part_0308
    gPool1p46_pool46_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0311 : BasePool := (.leaf ⟨((-2221, 1400, -4072), (472,
    -4475, -1796), (-4280, -1220, 1915)), 1, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0312 : BasePool := (.leaf ⟨((-4685, -584, 1088), (520,
    -4805, -340), (1120, -212, 4709)), 2, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0313 : BasePool := (.node gPool1p46_pool46_part_0311
    gPool1p46_pool46_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0314 : BasePool := (.node gPool1p46_pool46_part_0310
    gPool1p46_pool46_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0315 : BasePool := (.node gPool1p46_pool46_part_0307
    gPool1p46_pool46_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0316 : BasePool := (.node gPool1p46_pool46_part_0300
    gPool1p46_pool46_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0317 : BasePool := (.node gPool1p46_pool46_part_0285
    gPool1p46_pool46_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0318 : BasePool := (.leaf ⟨((-3491, 812, -3260), (-1060,
    4195, 2180), (3188,
    2284, -2845)), 3, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0319 : BasePool := (.leaf ⟨((-485, 1780, 4480), (-3188,
    3259, -1640), (-3616, -3112,
    845)), 1, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0320 : BasePool := (.node gPool1p46_pool46_part_0318
    gPool1p46_pool46_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0321 : BasePool := (.leaf ⟨((2875, 1768, -3476), (-2200,
    4301, 368), (3220, 1360,
    3355)), 1, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0322 : BasePool := (.leaf ⟨((-4499, -1760, 368), (1568,
    -3355, 3124), (-880, 3020, 3685)),
    2, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0323 : BasePool := (.node gPool1p46_pool46_part_0321
    gPool1p46_pool46_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0324 : BasePool := (.node gPool1p46_pool46_part_0320
    gPool1p46_pool46_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0325 : BasePool := (.leaf ⟨((187, -4216, 2380), (4616,
    -563,
    -1360), (1460, 2320,
    3995)), 3, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0326 : BasePool := (.leaf ⟨((1819, -2380, 3808), (-2380,
    -3995, -1360), (3808, -1360,
    -2669)), 3, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0327 : BasePool := (.node gPool1p46_pool46_part_0325
    gPool1p46_pool46_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0328 : BasePool := (.leaf ⟨((3293, 460, 3524), (2020,
    -4195,
    -1340), (2924, 2380,
    -3043)), 3, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0329 : BasePool := (.leaf ⟨((-2587, -320, -4084), (4000,
    845, -2600), (884, -4760,
    -187)), 3, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0330 : BasePool := (.node gPool1p46_pool46_part_0328
    gPool1p46_pool46_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0331 : BasePool := (.node gPool1p46_pool46_part_0327
    gPool1p46_pool46_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0332 : BasePool := (.node gPool1p46_pool46_part_0324
    gPool1p46_pool46_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0333 : BasePool := (.leaf ⟨((-1883, 4060, -1856), (4060,
    2395,
    1120), (1856, -1120, -4333)), 1, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0334 : BasePool := (.leaf ⟨((3245, 520, 3560), (3560,
    -1157,
    -3076),
    (520, 4676, -1157)), 3, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0335 : BasePool := (.node gPool1p46_pool46_part_0333
    gPool1p46_pool46_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0336 : BasePool := (.leaf ⟨((-1075, 4688, 584), (-2000,
    91,
    -4412),
    (-4280, -1220, 1915)), 1, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0337 : BasePool := (.leaf ⟨((1925, 4220, -1400), (1084,
    -1925, -4312),
    (-4312, 1400, -1709)), 2, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0338 : BasePool := (.node gPool1p46_pool46_part_0336
    gPool1p46_pool46_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0339 : BasePool := (.node gPool1p46_pool46_part_0335
    gPool1p46_pool46_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0340 : BasePool := (.leaf ⟨((2245, -2840, -3220), (1880,
    3917, -2144), (3860, -256, 2917)), 2, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0341 : BasePool := (.leaf ⟨((4765, 620, -620), (-124,
    -2915,
    -3868), (-868, 3820, -2851)), 3, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0342 : BasePool := (.node gPool1p46_pool46_part_0340
    gPool1p46_pool46_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0343 : BasePool := (.leaf ⟨((973, -880, -4664), (880,
    -4645,
    1060), (-4664, -1060, -773)), 3, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0344 : BasePool := (.leaf ⟨((-1619, 3880, -2408), (1592,
    -1915,
    -4156), (-4280, -2180, -635)), 1, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0345 : BasePool := (.node gPool1p46_pool46_part_0343
    gPool1p46_pool46_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0346 : BasePool := (.node gPool1p46_pool46_part_0342
    gPool1p46_pool46_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0347 : BasePool := (.node gPool1p46_pool46_part_0339
    gPool1p46_pool46_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0348 : BasePool := (.node gPool1p46_pool46_part_0332
    gPool1p46_pool46_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0349 : BasePool := (.leaf ⟨((-1379,
    -3628, -2900), (4580, -1565, -220), (-772, -2804, 3875)), 3, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0350 : BasePool := (.leaf ⟨((109, 4720,
    -1088), (4112, 485, 2516), (2560, -980, -3995)), 1, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0351 : BasePool := (.node gPool1p46_pool46_part_0349
    gPool1p46_pool46_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0352 : BasePool := (.leaf ⟨((-4465, -1862,
    266), (-1330, 2641, -3838), (1330, -3610, -2945)), 3, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0353 : BasePool := (.leaf ⟨((35, -1580, -4580),
    (-2380, -3995, 1360), (-4220, 2240, -805)), 4, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0354 : BasePool := (.node gPool1p46_pool46_part_0352
    gPool1p46_pool46_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0355 : BasePool := (.node gPool1p46_pool46_part_0351
    gPool1p46_pool46_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0356 : BasePool := (.leaf ⟨((-2405,
    3700, 2000), (1300, 2845, -3700), (-4000, -1300, -2405)), 2, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0357 : BasePool := (.leaf ⟨((1955, -1780,
    -4060), (2380, 4165, -680), (3740, -1720, 2555)), 1, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0358 : BasePool := (.node gPool1p46_pool46_part_0356
    gPool1p46_pool46_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0359 : BasePool := (.leaf ⟨((187, 4216,
    2380), (-4616, -563, 1360), (1460, -2320, 3995)), 1, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0360 : BasePool := (.leaf ⟨((1309, -1988, -4220),
    (2380, -3485, 2380), (-4012, -2716, 35)), 1, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0361 : BasePool := (.node gPool1p46_pool46_part_0359
    gPool1p46_pool46_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0362 : BasePool := (.node gPool1p46_pool46_part_0358
    gPool1p46_pool46_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0363 : BasePool := (.node gPool1p46_pool46_part_0355
    gPool1p46_pool46_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0364 : BasePool := (.leaf ⟨((-3485, 2380, 2380), (2716,
    -35,
    4012), (1988, 4220, -1309)), 1, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0365 : BasePool := (.leaf ⟨((2885,
    3080, -2380), (-56, 2995, 3808), (3892, -2240, 1819)), 1, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0366 : BasePool := (.node gPool1p46_pool46_part_0364
    gPool1p46_pool46_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0367 : BasePool := (.leaf ⟨((-4643,
    1300, -476), (-1180, -2845, 3740), (724, 3700, 3043)), 1, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0368 : BasePool := (.leaf ⟨((4781, 680,
    392), (392, -4165, 2444), (680, -2380, -4165)), 1, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0369 : BasePool := (.node gPool1p46_pool46_part_0367
    gPool1p46_pool46_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0370 : BasePool := (.node gPool1p46_pool46_part_0366
    gPool1p46_pool46_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0371 : BasePool := (.leaf ⟨((989,
    -4060, -2452), (-4148, -1955, 1564), (-2300, 1780, -3875)), 1, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0372 : BasePool := (.leaf ⟨((-2053,
    -2296, 3740), (-3896, -947, -2720), (2020, -4160, -1445)), 1, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0373 : BasePool := (.node gPool1p46_pool46_part_0371
    gPool1p46_pool46_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0374 : BasePool := (.leaf ⟨((-4195, -2020, 1340), (-460,
    3293, 3524), (-2380, 2924, -3043)), 1, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0375 : BasePool := (.leaf ⟨((485, -4720, -980), (4112,
    -109,
    2560), (-2516, -1088, 3995)), 2, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0376 : BasePool := (.node gPool1p46_pool46_part_0374
    gPool1p46_pool46_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0377 : BasePool := (.node gPool1p46_pool46_part_0373
    gPool1p46_pool46_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0378 : BasePool := (.node gPool1p46_pool46_part_0370
    gPool1p46_pool46_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0379 : BasePool := (.node gPool1p46_pool46_part_0363
    gPool1p46_pool46_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0380 : BasePool := (.node gPool1p46_pool46_part_0348
    gPool1p46_pool46_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0381 : BasePool := (.node gPool1p46_pool46_part_0317
    gPool1p46_pool46_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0382 : BasePool := (.leaf ⟨((-163, 1316, 4660), (-1684,
    -4387, 1180), (4540,
    -1580, 605)), 2, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0383 : BasePool := (.leaf ⟨((2893, -3176, 2240), (-2776,
    -3643, -1580), (2720, -340,
    -3995)), 2, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0384 : BasePool := (.node gPool1p46_pool46_part_0382
    gPool1p46_pool46_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0385 : BasePool := (.leaf ⟨((-2021, 172, 4400), (3500,
    -2875, 1720), (2672, 3896,
    1075)), 2, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0386 : BasePool := (.leaf ⟨((4645, -1220, -640), (956,
    4475,
    -1592), (992, 1400, 4531)),
    2, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0387 : BasePool := (.node gPool1p46_pool46_part_0385
    gPool1p46_pool46_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0388 : BasePool := (.node gPool1p46_pool46_part_0384
    gPool1p46_pool46_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0389 : BasePool := (.leaf ⟨((-2075, 3280, 2900), (3824,
    -205, 2968), (2132, 3560,
    -2501)), 2, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0390 : BasePool := (.leaf ⟨((-4709, 1120, 212), (-1088,
    -4685, 584), (340, 520, 4805)),
    2, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0391 : BasePool := (.node gPool1p46_pool46_part_0389
    gPool1p46_pool46_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0392 : BasePool := (.leaf ⟨((1445, -2020, -4160), (-3740,
    2053, -2296), (2720, 3896,
    -947)), 2, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0393 : BasePool := (.leaf ⟨((2845, 3260, -2180), (1300,
    1757, 4324), (3700, -3124, 157)),
    3, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0394 : BasePool := (.node gPool1p46_pool46_part_0392
    gPool1p46_pool46_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0395 : BasePool := (.node gPool1p46_pool46_part_0391
    gPool1p46_pool46_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0396 : BasePool := (.node gPool1p46_pool46_part_0388
    gPool1p46_pool46_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0397 : BasePool := (.leaf ⟨((2885, -3080, 2380), (56,
    2995,
    3808), (-3892,
    -2240, 1819)), 4, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0398 : BasePool := (.leaf ⟨((3565, 80, -3280), (1904,
    -3995,
    1972), (-2672, -2740,
    -2971)), 4, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0399 : BasePool := (.node gPool1p46_pool46_part_0397
    gPool1p46_pool46_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0400 : BasePool := (.leaf ⟨((3805, 1220, -2740), (2956,
    -2275, 3092), (-508,
    -4100, -2531)), 4, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0401 : BasePool := (.leaf ⟨((3365, 3280, 1180), (112,
    -1741,
    4520), (3484, -3112,
    -1285)), 4, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0402 : BasePool := (.node gPool1p46_pool46_part_0400
    gPool1p46_pool46_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0403 : BasePool := (.node gPool1p46_pool46_part_0399
    gPool1p46_pool46_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0404 : BasePool := (.leaf ⟨((3995, -1460, 2320), (-1972,
    -4379, 640),
    (1904, -1472, -4205)), 4, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0405 : BasePool := (.leaf ⟨((3155, -1400, 3400), (-920,
    4037, 2516),
    (-3560, -2284, 2363)), 4, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0406 : BasePool := (.node gPool1p46_pool46_part_0404
    gPool1p46_pool46_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0407 : BasePool := (.leaf ⟨((-3995, 2720, -340), (-2560,
    -3917,
    -1256), (-980, -856, 4667)), 4, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0408 : BasePool := (.leaf ⟨((3995, 2560, -980), (2720,
    -3917, 856),
    (-340, -1256, -4667)), 4, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0409 : BasePool := (.node gPool1p46_pool46_part_0407
    gPool1p46_pool46_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0410 : BasePool := (.node gPool1p46_pool46_part_0406
    gPool1p46_pool46_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0411 : BasePool := (.node gPool1p46_pool46_part_0403
    gPool1p46_pool46_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0412 : BasePool := (.node gPool1p46_pool46_part_0396
    gPool1p46_pool46_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0413 : BasePool := (.leaf ⟨((-635, 2180,
    4280), (4420, 1955, -340), (-1880, 3860, -2245)), 4, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0414 : BasePool := (.leaf ⟨((2885, 3080, -2380),
    (3752, -2989, 680), (-1036, -2248, -4165)), 1, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0415 : BasePool := (.node gPool1p46_pool46_part_0413
    gPool1p46_pool46_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0416 : BasePool := (.leaf ⟨((-1571, 4540, 628),
    (-172, 605, -4804), (-4580, -1580, -35)), 1, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0417 : BasePool := (.leaf ⟨((-3355, -2380, -2560), (3020,
    -187, -3784), (1760, -4216, 1613)), 1, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0418 : BasePool := (.node gPool1p46_pool46_part_0416
    gPool1p46_pool46_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0419 : BasePool := (.node gPool1p46_pool46_part_0415
    gPool1p46_pool46_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0420 : BasePool := (.leaf ⟨((-2765, -3920,
    680), (-3632, 2149, -2380), (1624, -1868, -4165)), 2, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0421 : BasePool := (.leaf ⟨((-1915, 1796, 4072),
    (-1220, -4475, 1400), (4280, -472, 2221)), 2, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0422 : BasePool := (.node gPool1p46_pool46_part_0420
    gPool1p46_pool46_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0423 : BasePool := (.leaf ⟨((-3485, -2380,
    -2380), (-2716, -35, 4012), (-1988, 4220, -1309)), 4, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0424 : BasePool := (.leaf ⟨((2405, 4000, 1300),
    (4160, -2483, -56), (620, 1144, -4667)), 4, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0425 : BasePool := (.node gPool1p46_pool46_part_0423
    gPool1p46_pool46_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0426 : BasePool := (.node gPool1p46_pool46_part_0422
    gPool1p46_pool46_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0427 : BasePool := (.node gPool1p46_pool46_part_0419
    gPool1p46_pool46_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0428 : BasePool := (.leaf ⟨((35,
    -4220, -2380), (4580, 805, -1360), (1580, -2240, 3995)), 3, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0429 : BasePool := (.leaf ⟨((3155, -520,
    -3640), (-3224, 1915, -3068), (1768, 4420, 901)), 1, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0430 : BasePool := (.node gPool1p46_pool46_part_0428
    gPool1p46_pool46_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0431 : BasePool := (.leaf ⟨((-1075,
    -4720, -200), (4016, -805, -2588), (2488, -740, 4091)), 2, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0432 : BasePool := (.leaf ⟨((-4645, -220,
    -1360), (-1220, -1565, 4420), (-640, 4580, 1445)), 1, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0433 : BasePool := (.node gPool1p46_pool46_part_0431
    gPool1p46_pool46_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0434 : BasePool := (.node gPool1p46_pool46_part_0430
    gPool1p46_pool46_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0435 : BasePool := (.leaf ⟨((605, -4540, -1580), (-3740,
    -1445, 2720), (-3020, 880, -3685)), 2, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0436 : BasePool := (.leaf ⟨((-1309, 3740, -2788), (-2380,
    1955, 3740), (4012, 2380, 1309)), 1, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0437 : BasePool := (.node gPool1p46_pool46_part_0435
    gPool1p46_pool46_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0438 : BasePool := (.leaf ⟨((1905, 3150, 3150), (4410,
    -849,
    -1818), (-630, 3582, -3201)), 0, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0439 : BasePool := (.leaf ⟨((2669,
    -4000, -592), (-3808, -2725, 1244), (-1360, -220, -4645)), 1, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0440 : BasePool := (.node gPool1p46_pool46_part_0438
    gPool1p46_pool46_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0441 : BasePool := (.node gPool1p46_pool46_part_0437
    gPool1p46_pool46_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0442 : BasePool := (.node gPool1p46_pool46_part_0434
    gPool1p46_pool46_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0443 : BasePool := (.node gPool1p46_pool46_part_0427
    gPool1p46_pool46_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0444 : BasePool := (.node gPool1p46_pool46_part_0412
    gPool1p46_pool46_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0445 : BasePool := (.leaf ⟨((2275, -4220, -700), (-1484,
    -35, -4612), (4012, 2380, -1309)),
    2, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0446 : BasePool := (.leaf ⟨((1379, 2900, 3628), (-772,
    3875,
    -2804), (-4580, 220, 1565)), 2, 3, 7,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0447 : BasePool := (.node gPool1p46_pool46_part_0445
    gPool1p46_pool46_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0448 : BasePool := (.leaf ⟨((901, 3400, 3332), (4168,
    1075,
    -2224), (-2300, 3280, -2725)), 2, 3, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0449 : BasePool := (.leaf ⟨((-4685, 584, -1088), (-520,
    -4805, -340), (-1120, -212, 4709)), 3, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0450 : BasePool := (.node gPool1p46_pool46_part_0448
    gPool1p46_pool46_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0451 : BasePool := (.node gPool1p46_pool46_part_0447
    gPool1p46_pool46_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0452 : BasePool := (.leaf ⟨((4165, 680, -2380), (-2456,
    1715, -3808), (308, 4480, 1819)), 4, 2, 1,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0453 : BasePool := (.leaf ⟨((-845, -3616, -3112), (4480,
    485, -1780), (1640, -3188, 3259)), 4, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0454 : BasePool := (.node gPool1p46_pool46_part_0452
    gPool1p46_pool46_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0455 : BasePool := (.leaf ⟨((-3279, 3330, 1278), (-1530,
    255, -4590), (-3222, -3510, 879)), 0, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0456 : BasePool := (.leaf ⟨((3293, 740, -3476), (-1780,
    4445, -740), (3076, 1780, 3293)), 2, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0457 : BasePool := (.node gPool1p46_pool46_part_0455
    gPool1p46_pool46_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0458 : BasePool := (.node gPool1p46_pool46_part_0454
    gPool1p46_pool46_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0459 : BasePool := (.node gPool1p46_pool46_part_0451
    gPool1p46_pool46_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0460 : BasePool := (.leaf ⟨((2245, 3220, 2840), (-3860,
    2917, -256), (-1880, -2144, 3917)), 2, 6,
    15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0461 : BasePool := (.leaf ⟨((-2555, -1960, -3620), (680,
    -4403, 1904), (-4060, 496, 2597)), 3, 6, 11,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0462 : BasePool := (.node gPool1p46_pool46_part_0460
    gPool1p46_pool46_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0463 : BasePool := (.leaf ⟨((2885, -56, 3892), (3080,
    2995,
    -2240), (-2380, 3808, 1819)), 4, 5, 12,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0464 : BasePool := (.leaf ⟨((4645, 220, -1360), (1220,
    1565,
    4420), (640, -4580, 1445)), 2, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0465 : BasePool := (.node gPool1p46_pool46_part_0463
    gPool1p46_pool46_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0466 : BasePool := (.node gPool1p46_pool46_part_0462
    gPool1p46_pool46_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0467 : BasePool := (.leaf ⟨((-4315, 2180, 320), (-508,
    -1669, 4520), (2144, 3992, 1715)), 1, 1, 16,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0468 : BasePool := (.leaf ⟨((2725, 2224, -3332), (-3280,
    -1075, -3400), (-2300, 4168, 901)), 1, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0469 : BasePool := (.node gPool1p46_pool46_part_0467
    gPool1p46_pool46_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0470 : BasePool := (.leaf ⟨((4589, -1360, -752), (-752,
    -3995, 2636), (-1360, -2380, -3995)), 2, 3, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0471 : BasePool := (.leaf ⟨((-3995, 2720, 340), (-2240,
    -2893, -3176), (-1580, -2776, 3643)), 3, 6, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0472 : BasePool := (.node gPool1p46_pool46_part_0470
    gPool1p46_pool46_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0473 : BasePool := (.node gPool1p46_pool46_part_0469
    gPool1p46_pool46_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0474 : BasePool := (.node gPool1p46_pool46_part_0466
    gPool1p46_pool46_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0475 : BasePool := (.node gPool1p46_pool46_part_0459
    gPool1p46_pool46_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0476 : BasePool := (.leaf ⟨((-2587, -320, 4084), (4000,
    845,
    2600), (-884,
    4760, -187)), 4, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0477 : BasePool := (.leaf ⟨((2275, -2548, 3436), (-700,
    -4061, -2548), (4220, 700,
    -2275)), 3, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0478 : BasePool := (.node gPool1p46_pool46_part_0476
    gPool1p46_pool46_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0479 : BasePool := (.leaf ⟨((-1955, 4060, 1780), (4148,
    989,
    2300), (1564, 2452,
    -3875)), 1, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0480 : BasePool := (.leaf ⟨((-1307, 4660, -224), (-2740,
    -955, -3880), (-3776, -920,
    2893)), 1, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0481 : BasePool := (.node gPool1p46_pool46_part_0479
    gPool1p46_pool46_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0482 : BasePool := (.node gPool1p46_pool46_part_0478
    gPool1p46_pool46_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0483 : BasePool := (.leaf ⟨((-403, -4000, 2704), (1760,
    2405, 3820),
    (-4496, 1300, 1253)), 2, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0484 : BasePool := (.leaf ⟨((-59, 4840, 212), (-488, 205,
    -4816), (-4820,
    -80, 485)), 2, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0485 : BasePool := (.node gPool1p46_pool46_part_0483
    gPool1p46_pool46_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0486 : BasePool := (.leaf ⟨((-1715, -4480, -680), (3424,
    -805, -3332), (2968,
    -1660, 3451)), 3, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0487 : BasePool := (.leaf ⟨((5, 2728, -4004), (4840, 179,
    128), (220, -4000, -2725)),
    4, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0488 : BasePool := (.node gPool1p46_pool46_part_0486
    gPool1p46_pool46_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0489 : BasePool := (.node gPool1p46_pool46_part_0485
    gPool1p46_pool46_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0490 : BasePool := (.node gPool1p46_pool46_part_0482
    gPool1p46_pool46_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0491 : BasePool := (.leaf ⟨((1565, -4580, 220), (1676,
    355,
    -4532), (4268,
    1540, 1699)), 4, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0492 : BasePool := (.leaf ⟨((-3825, 150, 2970), (-306,
    -4833, -150), (2958, -306,
    3825)), 0, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0493 : BasePool := (.node gPool1p46_pool46_part_0491
    gPool1p46_pool46_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0494 : BasePool := (.leaf ⟨((-3279, -1278, -3330), (3222,
    879, -3510), (1530,
    -4590, 255)), 0, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0495 : BasePool := (.leaf ⟨((4301, -1360, -1768), (2032,
    805, 4324), (-920, -4580,
    1285)), 1, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0496 : BasePool := (.node gPool1p46_pool46_part_0494
    gPool1p46_pool46_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0497 : BasePool := (.node gPool1p46_pool46_part_0493
    gPool1p46_pool46_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0498 : BasePool := (.leaf ⟨((2075, -1780, -4000), (4364,
    485, 2048), (-352,
    -4480, 1811)), 1, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0499 : BasePool := (.leaf ⟨((-1309, -2788, 3740), (4660,
    -605, 1180), (-212, 3916,
    2845)), 1, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0500 : BasePool := (.node gPool1p46_pool46_part_0498
    gPool1p46_pool46_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0501 : BasePool := (.leaf ⟨((-3155, -2600, -2600), (3640,
    -2693, -1724), (-520,
    -3076, 3707)), 1, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0502 : BasePool := (.leaf ⟨((-3995, 2740, -80), (2380,
    3397,
    -2504), (-1360, -2104,
    -4147)), 1, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0503 : BasePool := (.node gPool1p46_pool46_part_0501
    gPool1p46_pool46_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0504 : BasePool := (.node gPool1p46_pool46_part_0500
    gPool1p46_pool46_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0505 : BasePool := (.node gPool1p46_pool46_part_0497
    gPool1p46_pool46_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0506 : BasePool := (.node gPool1p46_pool46_part_0490
    gPool1p46_pool46_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0507 : BasePool := (.node gPool1p46_pool46_part_0475
    gPool1p46_pool46_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0508 : BasePool := (.node gPool1p46_pool46_part_0444
    gPool1p46_pool46_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0509 : BasePool := (.node gPool1p46_pool46_part_0381
    gPool1p46_pool46_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p46_pool46_part_0510 : BasePool := (.node gPool1p46_pool46_part_0254
    gPool1p46_pool46_part_0509)

/-- Generated certificate root. -/
noncomputable def pool46 : BasePool := gPool1p46_pool46_part_0510

theorem pool46_ok : poolValid 17 19 dirs17 dirs19 pool46 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
