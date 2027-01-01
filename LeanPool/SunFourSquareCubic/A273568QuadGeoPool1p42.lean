/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p42 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool42` for the quad geo pool1p42 case. -/
noncomputable abbrev gPool1p42_pool42_part_0000 : BasePool := (.leaf ⟨((2341, -4100, -1088), (1412,
    1925, -4216), (4000, 1720, 2125)), 1, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0001 : BasePool := (.leaf ⟨((773, 4520, -1564), (3400,
    595,
    3400), (3364, -1640, -3077)), 1, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0002 : BasePool := (.node gPool1p42_pool42_part_0000
    gPool1p42_pool42_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0003 : BasePool := (.leaf ⟨((-4421, 1780, -872), (1972,
    4165,
    -1496), (200, -1720, -4525)), 1, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0004 : BasePool := (.leaf ⟨((-4499, 880, -1568), (368,
    -3685, -3124),
    (-1760, -3020, 3355)), 1, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0005 : BasePool := (.node gPool1p42_pool42_part_0003
    gPool1p42_pool42_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0006 : BasePool := (.node gPool1p42_pool42_part_0002
    gPool1p42_pool42_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0007 : BasePool := (.leaf ⟨((541, 4060, -2588), (-4588,
    -355, -1516), (-1460, 2620, 3805)), 1, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0008 : BasePool := (.leaf ⟨((-1477, -4564, 680), (364,
    -827,
    -4760), (4600, -1400, 595)), 1, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0009 : BasePool := (.node gPool1p42_pool42_part_0007
    gPool1p42_pool42_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0010 : BasePool := (.leaf ⟨((2893, 2776, -2720), (3176,
    -3643,
    -340), (-2240, -1580, -3995)), 1, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0011 : BasePool := (.leaf ⟨((349, -3332, -3500), (980,
    3485,
    -3220),
    (4732, -476, 925)), 1, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0012 : BasePool := (.node gPool1p42_pool42_part_0010
    gPool1p42_pool42_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0013 : BasePool := (.node gPool1p42_pool42_part_0009
    gPool1p42_pool42_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0014 : BasePool := (.node gPool1p42_pool42_part_0006
    gPool1p42_pool42_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0015 : BasePool := (.leaf ⟨((2461, -4148, 460), (3740,
    1955, -2380), (1852, 1564, 4195)), 1, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0016 : BasePool := (.leaf ⟨((3293, 3476, 740), (-3076,
    3293,
    -1780), (-1780, 740, 4445)), 1, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0017 : BasePool := (.node gPool1p42_pool42_part_0015
    gPool1p42_pool42_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0018 : BasePool := (.leaf ⟨((4253, -1804, 1460), (796,
    3997,
    2620), (-2180, -2060, 3805)), 1, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0019 : BasePool := (.leaf ⟨((-2531, 508, -4100), (2740,
    3805, -1220),
    (3092, -2956, -2275)), 1, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0020 : BasePool := (.node gPool1p42_pool42_part_0018
    gPool1p42_pool42_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0021 : BasePool := (.node gPool1p42_pool42_part_0017
    gPool1p42_pool42_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0022 : BasePool := (.leaf ⟨((805, -4016, -2588), (4720,
    1075, -200), (740, -2488, 4091)), 1, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0023 : BasePool := (.leaf ⟨((-3355, -3124, 1568), (3020,
    -3685,
    -880), (1760, 368, 4499)), 1, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0024 : BasePool := (.node gPool1p42_pool42_part_0022
    gPool1p42_pool42_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0025 : BasePool := (.leaf ⟨((1075, 2488, -4016), (-200,
    -4091,
    -2588), (-4720, 740, -805)), 1, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0026 : BasePool := (.leaf ⟨((485, 2828, -3904), (3980,
    1979,
    1928),
    (2720, -3400, -2125)), 1, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0027 : BasePool := (.node gPool1p42_pool42_part_0025
    gPool1p42_pool42_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0028 : BasePool := (.node gPool1p42_pool42_part_0024
    gPool1p42_pool42_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0029 : BasePool := (.node gPool1p42_pool42_part_0021
    gPool1p42_pool42_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0030 : BasePool := (.node gPool1p42_pool42_part_0014
    gPool1p42_pool42_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0031 : BasePool := (.leaf ⟨((-35, -4748,
    964), (2980, 739, 3748), (-3820, 620, 2915)), 1, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0032 : BasePool := (.leaf ⟨((485, 4364, 2048),
    (-1780, 2075, -4000), (-4480, -352, 1811)), 1, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0033 : BasePool := (.node gPool1p42_pool42_part_0031
    gPool1p42_pool42_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0034 : BasePool := (.leaf ⟨((3397, -2504,
    -2380), (2104, 4147, -1360), (2740, -80, 3995)), 2, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0035 : BasePool := (.leaf ⟨((2963, 3584, 1360),
    (-1984, -37, 4420), (3280, -3260, 1445)), 2, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0036 : BasePool := (.node gPool1p42_pool42_part_0034
    gPool1p42_pool42_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0037 : BasePool := (.node gPool1p42_pool42_part_0033
    gPool1p42_pool42_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0038 : BasePool := (.leaf ⟨((581, -1192,
    4660), (-1720, -4435, -920), (4492, -1544, -955)), 2, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0039 : BasePool := (.leaf ⟨((-1339, -4552,
    -980), (-200, 1075, -4720), (4652, -1264, -485)), 2, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0040 : BasePool := (.node gPool1p42_pool42_part_0038
    gPool1p42_pool42_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0041 : BasePool := (.leaf ⟨((1019,
    -4708, 520), (-4580, -1115, -1120), (1208, -256, -4685)), 2, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0042 : BasePool := (.leaf ⟨((2125, 4000,
    -1720), (-1088, 2341, 4100), (4216, -1412, 1925)), 2, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0043 : BasePool := (.node gPool1p42_pool42_part_0041
    gPool1p42_pool42_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0044 : BasePool := (.node gPool1p42_pool42_part_0040
    gPool1p42_pool42_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0045 : BasePool := (.node gPool1p42_pool42_part_0037
    gPool1p42_pool42_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0046 : BasePool := (.leaf ⟨((901, 4420, -1768), (3068,
    -1915, -3224), (-3640, -520, -3155)), 2, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0047 : BasePool := (.leaf ⟨((1517, 3440, -3056), (-2000,
    -2405, -3700), (-4144, 2420, 667)), 2, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0048 : BasePool := (.node gPool1p42_pool42_part_0046
    gPool1p42_pool42_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0049 : BasePool := (.leaf ⟨((221, 4100, 2572), (1972,
    2275,
    -3796), (-4420, 1220, -1565)), 2, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0050 : BasePool := (.leaf ⟨((2341,
    -1088, 4100), (4000, 2125, -1720), (-1412, 4216, 1925)), 2, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0051 : BasePool := (.node gPool1p42_pool42_part_0049
    gPool1p42_pool42_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0052 : BasePool := (.node gPool1p42_pool42_part_0048
    gPool1p42_pool42_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0053 : BasePool := (.leaf ⟨((-1075, 4400, 1720), (-2992,
    731, -3740), (-3656, -1892, 2555)), 2, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0054 : BasePool := (.leaf ⟨((-4261, 1148, -2000), (-2180,
    -635, 4280), (752, 4664, 1075)), 2, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0055 : BasePool := (.node gPool1p42_pool42_part_0053
    gPool1p42_pool42_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0056 : BasePool := (.leaf ⟨((-3421, 3428, -140), (-3020,
    -2915, 2420), (1628, 1796, 4195)), 2, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0057 : BasePool := (.leaf ⟨((2405, -2956, 2992), (-3980,
    -485, 2720), (-1360, -3808, -2669)), 2, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0058 : BasePool := (.node gPool1p42_pool42_part_0056
    gPool1p42_pool42_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0059 : BasePool := (.node gPool1p42_pool42_part_0055
    gPool1p42_pool42_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0060 : BasePool := (.node gPool1p42_pool42_part_0052
    gPool1p42_pool42_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0061 : BasePool := (.node gPool1p42_pool42_part_0045
    gPool1p42_pool42_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0062 : BasePool := (.node gPool1p42_pool42_part_0030
    gPool1p42_pool42_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0063 : BasePool := (.leaf ⟨((-35, -4748, -964), (2980,
    739,
    -3748), (3820, -620,
    2915)), 2, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0064 : BasePool := (.leaf ⟨((955, 2740, -3880), (-4660,
    1307, -224), (920, 3776, 2893)), 2,
    5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0065 : BasePool := (.node gPool1p42_pool42_part_0063
    gPool1p42_pool42_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0066 : BasePool := (.leaf ⟨((1075, 4552, -1264), (-200,
    1339, 4652), (4720, -980, 485)), 2,
    5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0067 : BasePool := (.leaf ⟨((3155, -520, 3640), (2600,
    3707,
    -1724), (-2600, 3076, 2693)), 2, 5, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0068 : BasePool := (.node gPool1p42_pool42_part_0066
    gPool1p42_pool42_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0069 : BasePool := (.node gPool1p42_pool42_part_0065
    gPool1p42_pool42_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0070 : BasePool := (.leaf ⟨((1915, 2692, -3544), (-2180,
    3931, 1808), (3880, 880, 2765)), 2,
    5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0071 : BasePool := (.leaf ⟨((5, -220, 4840), (3740, 3077,
    136), (-3080, 3736, 173)), 2, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0072 : BasePool := (.node gPool1p42_pool42_part_0070
    gPool1p42_pool42_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0073 : BasePool := (.leaf ⟨((-3995, 2560, 980), (-2720,
    -3917, -856), (340, -1256, 4667)), 2, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0074 : BasePool := (.leaf ⟨((-35, -4844, 92), (-3620,
    -35,
    -3220), (3220, -92, -3619)), 2, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0075 : BasePool := (.node gPool1p42_pool42_part_0073
    gPool1p42_pool42_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0076 : BasePool := (.node gPool1p42_pool42_part_0072
    gPool1p42_pool42_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0077 : BasePool := (.node gPool1p42_pool42_part_0069
    gPool1p42_pool42_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0078 : BasePool := (.leaf ⟨((-3365, 3484, -112), (1180,
    1285, 4520), (3280, 3112, -1741)), 2, 6,
    14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0079 : BasePool := (.leaf ⟨((-2083, -3644, 2420), (4244,
    -2333, 140), (1060, 2180, 4195)), 3, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0080 : BasePool := (.node gPool1p42_pool42_part_0078
    gPool1p42_pool42_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0081 : BasePool := (.leaf ⟨((3397, -2104, 2740), (-2504,
    -4147, -80), (2380, -1360, -3995)), 3, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0082 : BasePool := (.leaf ⟨((3451, -3400, -68), (968,
    1075,
    -4624), (3260, 3280, 1445)), 3, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0083 : BasePool := (.node gPool1p42_pool42_part_0081
    gPool1p42_pool42_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0084 : BasePool := (.node gPool1p42_pool42_part_0080
    gPool1p42_pool42_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0085 : BasePool := (.leaf ⟨((-2995, 1120, -3640), (-3584,
    -2395, 2212), (-1288, 4060, 2309)), 3, 3, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0086 : BasePool := (.leaf ⟨((-1883, -4060, -1856),
    (-4060,
    2395, -1120), (1856, 1120, -4333)), 3, 3, 7,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0087 : BasePool := (.node gPool1p42_pool42_part_0085
    gPool1p42_pool42_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0088 : BasePool := (.leaf ⟨((-2875, 3220, -2200), (724,
    -2245, -4232), (-3832, -2840, 851)), 3, 3,
    7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0089 : BasePool := (.leaf ⟨((4387, -1180, 1684), (1580,
    -605, -4540), (1316, 4660, -163)), 3, 3, 9,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0090 : BasePool := (.node gPool1p42_pool42_part_0088
    gPool1p42_pool42_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0091 : BasePool := (.node gPool1p42_pool42_part_0087
    gPool1p42_pool42_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0092 : BasePool := (.node gPool1p42_pool42_part_0084
    gPool1p42_pool42_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0093 : BasePool := (.node gPool1p42_pool42_part_0077
    gPool1p42_pool42_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0094 : BasePool := (.leaf ⟨((-739, 2980, -3748), (-4748,
    35,
    964), (620,
    3820, 2915)), 3, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0095 : BasePool := (.leaf ⟨((-1363, -4280, -1816), (1960,
    -2245, 3820), (-4216, 340,
    2363)), 3, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0096 : BasePool := (.node gPool1p42_pool42_part_0094
    gPool1p42_pool42_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0097 : BasePool := (.leaf ⟨((-1307, -4660, -224), (2740,
    -955, 3880), (-3776, 920,
    2893)), 3, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0098 : BasePool := (.leaf ⟨((-4315, 2020, -880), (1564,
    1445, -4352), (-1552, -4160,
    -1939)), 3, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0099 : BasePool := (.node gPool1p42_pool42_part_0097
    gPool1p42_pool42_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0100 : BasePool := (.node gPool1p42_pool42_part_0096
    gPool1p42_pool42_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0101 : BasePool := (.leaf ⟨((-4421, 1880, 628), (1928,
    4435,
    296), (-460,
    520, -4795)), 3, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0102 : BasePool := (.leaf ⟨((403, 4496, -1760), (2704,
    1253,
    3820), (4000, -1300,
    -2405)), 3, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0103 : BasePool := (.node gPool1p42_pool42_part_0101
    gPool1p42_pool42_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0104 : BasePool := (.leaf ⟨((605, -3020, 3740), (4580,
    1507,
    476), (-1460, 3476,
    3043)), 3, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0105 : BasePool := (.leaf ⟨((-2555, 4088, 484), (1960,
    1709,
    -4088), (-3620, -1960, -2555)),
    3, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0106 : BasePool := (.node gPool1p42_pool42_part_0104
    gPool1p42_pool42_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0107 : BasePool := (.node gPool1p42_pool42_part_0103
    gPool1p42_pool42_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0108 : BasePool := (.node gPool1p42_pool42_part_0100
    gPool1p42_pool42_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0109 : BasePool := (.leaf ⟨((3805, -508, 2956), (2740,
    2531,
    -3092), (-1220,
    4100, 2275)), 3, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0110 : BasePool := (.leaf ⟨((1565, 3796, -2572), (1220,
    2275, 4100), (4420, -1972,
    -221)), 3, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0111 : BasePool := (.node gPool1p42_pool42_part_0109
    gPool1p42_pool42_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0112 : BasePool := (.leaf ⟨((3355, 404, 3472), (620,
    -4805,
    -40), (3440, 472,
    -3379)), 3, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0113 : BasePool := (.leaf ⟨((-3035, 992, -3644), (-2720,
    2669, 2992), (2620, 3920,
    -1115)), 3, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0114 : BasePool := (.node gPool1p42_pool42_part_0112
    gPool1p42_pool42_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0115 : BasePool := (.node gPool1p42_pool42_part_0111
    gPool1p42_pool42_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0116 : BasePool := (.leaf ⟨((-2875, 3832, -724), (2200,
    851,
    -4232),
    (-3220, -2840, -2245)), 3, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0117 : BasePool := (.leaf ⟨((925, 4676, 868), (3220, 35,
    -3620), (-3500,
    1268, -3101)), 3, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0118 : BasePool := (.node gPool1p42_pool42_part_0116
    gPool1p42_pool42_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0119 : BasePool := (.leaf ⟨((-1115, -4708, 256), (4580,
    -1019, 1208), (-1120,
    520, 4685)), 3, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0120 : BasePool := (.leaf ⟨((-955, -4280, 2060), (4520,
    -173, 1736), (-1460, 2264,
    4027)), 3, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0121 : BasePool := (.node gPool1p42_pool42_part_0119
    gPool1p42_pool42_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0122 : BasePool := (.node gPool1p42_pool42_part_0118
    gPool1p42_pool42_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0123 : BasePool := (.node gPool1p42_pool42_part_0115
    gPool1p42_pool42_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0124 : BasePool := (.node gPool1p42_pool42_part_0108
    gPool1p42_pool42_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0125 : BasePool := (.node gPool1p42_pool42_part_0093
    gPool1p42_pool42_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0126 : BasePool := (.node gPool1p42_pool42_part_0062
    gPool1p42_pool42_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0127 : BasePool := (.leaf ⟨((2245, 1880,
    -3860), (-2840, 3917, 256), (3220, 2144, 2917)), 3, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0128 : BasePool := (.leaf ⟨((-1445, 2720, -3740),
    (-640, 3763, 2984), (4580, 1384, -763)), 3, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0129 : BasePool := (.node gPool1p42_pool42_part_0127
    gPool1p42_pool42_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0130 : BasePool := (.leaf ⟨((-2885, 3752, 1036),
    (3080, 2989, -2248), (-2380, -680, -4165)), 3, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0131 : BasePool := (.leaf ⟨((-3035, 3728, 604),
    (-2320, -1229, -4072), (-2980, -2840, 2555)), 3, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0132 : BasePool := (.node gPool1p42_pool42_part_0130
    gPool1p42_pool42_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0133 : BasePool := (.node gPool1p42_pool42_part_0129
    gPool1p42_pool42_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0134 : BasePool := (.leaf ⟨((-595,
    4216, 2312), (4520, 1285, -1180), (-1640, 2012, -4091)), 3, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0135 : BasePool := (.leaf ⟨((485, 3904,
    2828), (-2720, -2125, 3400), (3980, -1928, 1979)), 3, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0136 : BasePool := (.node gPool1p42_pool42_part_0134
    gPool1p42_pool42_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0137 : BasePool := (.leaf ⟨((-635, -4732,
    -824), (4420, -901, 1768), (-1880, -520, 4435)), 3, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0138 : BasePool := (.leaf ⟨((845, 4000, 2600),
    (-4480, 1573, -964), (-1640, -2236, 3973)), 3, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0139 : BasePool := (.node gPool1p42_pool42_part_0137
    gPool1p42_pool42_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0140 : BasePool := (.node gPool1p42_pool42_part_0136
    gPool1p42_pool42_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0141 : BasePool := (.node gPool1p42_pool42_part_0133
    gPool1p42_pool42_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0142 : BasePool := (.leaf ⟨((-1565, 1676, -4268), (4580,
    355, -1540), (-220, -4532, -1699)), 3, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0143 : BasePool := (.leaf ⟨((4645, -1060, 880), (1060,
    773,
    -4664), (880, 4664, 973)), 3, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0144 : BasePool := (.node gPool1p42_pool42_part_0142
    gPool1p42_pool42_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0145 : BasePool := (.leaf ⟨((-1955, -4396, -572), (4420,
    -1885, -620), (340, -772, 4771)), 3, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0146 : BasePool := (.leaf ⟨((1819,
    -3808, -2380), (-4480, -1715, -680), (-308, 2456, -4165)), 4, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0147 : BasePool := (.node gPool1p42_pool42_part_0145
    gPool1p42_pool42_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0148 : BasePool := (.node gPool1p42_pool42_part_0144
    gPool1p42_pool42_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0149 : BasePool := (.leaf ⟨((2405, -1760, 3820), (128,
    4429,
    1960), (-4204, -872, 2245)), 4, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0150 : BasePool := (.leaf ⟨((-4189, 1948, -1460), (1580,
    -35, -4580), (-1852, -4436, -605)), 4, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0151 : BasePool := (.node gPool1p42_pool42_part_0149
    gPool1p42_pool42_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0152 : BasePool := (.leaf ⟨((-539, 4748, 800), (2060,
    955,
    -4280), (-4352, -136, -2125)), 4, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0153 : BasePool := (.leaf ⟨((-3931, 2692, 880), (2180,
    1915,
    3880), (1808, 3544, -2765)), 4, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0154 : BasePool := (.node gPool1p42_pool42_part_0152
    gPool1p42_pool42_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0155 : BasePool := (.node gPool1p42_pool42_part_0151
    gPool1p42_pool42_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0156 : BasePool := (.node gPool1p42_pool42_part_0148
    gPool1p42_pool42_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0157 : BasePool := (.node gPool1p42_pool42_part_0141
    gPool1p42_pool42_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0158 : BasePool := (.leaf ⟨((-3043, -3740, -476), (1460,
    -605, -4580), (3476, -3020, 1507)),
    4, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0159 : BasePool := (.leaf ⟨((1307, 4624, -620), (3376,
    -493,
    3440), (3220, -1360, -3355)), 4, 4, 3,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0160 : BasePool := (.node gPool1p42_pool42_part_0158
    gPool1p42_pool42_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0161 : BasePool := (.leaf ⟨((-4037, 2516, 920), (2284,
    2363,
    3560), (1400, 3400, -3155)), 4, 4, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0162 : BasePool := (.leaf ⟨((-173, -3736, 3080), (-136,
    -3077, -3740), (4840, -220, 5)), 4, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0163 : BasePool := (.node gPool1p42_pool42_part_0161
    gPool1p42_pool42_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0164 : BasePool := (.node gPool1p42_pool42_part_0160
    gPool1p42_pool42_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0165 : BasePool := (.leaf ⟨((-1019, -4708, -520), (-4580,
    1115, -1120), (1208, 256, -4685)), 4, 4,
    12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0166 : BasePool := (.leaf ⟨((1445, 4540, 880), (-68,
    -901,
    4760), (4624, -1432, -205)), 4, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0167 : BasePool := (.node gPool1p42_pool42_part_0165
    gPool1p42_pool42_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0168 : BasePool := (.leaf ⟨((1955, -3740, 2380), (4148,
    2461, 460), (-1564, 1852, 4195)), 4, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0169 : BasePool := (.leaf ⟨((-4685, 1088, 584), (1120,
    4709,
    212), (-520, 340, -4805)), 4, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0170 : BasePool := (.node gPool1p42_pool42_part_0168
    gPool1p42_pool42_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0171 : BasePool := (.node gPool1p42_pool42_part_0167
    gPool1p42_pool42_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0172 : BasePool := (.node gPool1p42_pool42_part_0164
    gPool1p42_pool42_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0173 : BasePool := (.leaf ⟨((2875, 3896, -172), (-1720,
    1075, -4400), (-3500, 2672, 2021)), 4, 5,
    10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0174 : BasePool := (.leaf ⟨((1565, -2924, 3532), (-4420,
    -1955, 340), (1220, -3332, -3299)), 4, 6, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0175 : BasePool := (.node gPool1p42_pool42_part_0173
    gPool1p42_pool42_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0176 : BasePool := (.leaf ⟨((485, 3808, 2956), (-2720,
    2669,
    -2992), (-3980, -1360, 2405)), 4, 6, 2,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0177 : BasePool := (.leaf ⟨((2915, 2788, -2684), (2420,
    1309, 3988), (3020, -3740, -605)), 4, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0178 : BasePool := (.node gPool1p42_pool42_part_0176
    gPool1p42_pool42_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0179 : BasePool := (.node gPool1p42_pool42_part_0175
    gPool1p42_pool42_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0180 : BasePool := (.leaf ⟨((1075, -4552, -1264), (200,
    1339, -4652), (4720, 980, 485)), 4, 6, 12,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0181 : BasePool := (.leaf ⟨((4655, -1330, -190), (-950,
    -3743, 2926), (-950, -2774, -3857)), 1, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0182 : BasePool := (.node gPool1p42_pool42_part_0180
    gPool1p42_pool42_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0183 : BasePool := (.leaf ⟨((-205, 3920, 2840), (880,
    -2765,
    3880), (4760, 680, -595)), 1, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0184 : BasePool := (.leaf ⟨((4545, -1470, -810), (-1638,
    -3375, -3066), (366, 3150, -3663)), 0, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0185 : BasePool := (.node gPool1p42_pool42_part_0183
    gPool1p42_pool42_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0186 : BasePool := (.node gPool1p42_pool42_part_0182
    gPool1p42_pool42_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0187 : BasePool := (.node gPool1p42_pool42_part_0179
    gPool1p42_pool42_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0188 : BasePool := (.node gPool1p42_pool42_part_0172
    gPool1p42_pool42_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0189 : BasePool := (.node gPool1p42_pool42_part_0157
    gPool1p42_pool42_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0190 : BasePool := (.leaf ⟨((1983, -4410, 306), (-3906,
    -1905, -2142), (2070,
    630, -4335)), 0, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0191 : BasePool := (.leaf ⟨((2097, -3546, -2550), (-3390,
    -3105, 1530), (-2754, 1122,
    -3825)), 0, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0192 : BasePool := (.node gPool1p42_pool42_part_0190
    gPool1p42_pool42_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0193 : BasePool := (.leaf ⟨((3519, 3258, -690), (2958,
    -3519, -1530), (-1530, 690,
    -4545)), 0, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0194 : BasePool := (.leaf ⟨((3995, -1360, -2380), (80,
    -4147, 2504), (-2740, -2104,
    -3397)), 1, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0195 : BasePool := (.node gPool1p42_pool42_part_0193
    gPool1p42_pool42_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0196 : BasePool := (.node gPool1p42_pool42_part_0192
    gPool1p42_pool42_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0197 : BasePool := (.leaf ⟨((-805, -4480, -1660), (-2240,
    -1133, 4144),
    (-4220, 1456, -1883)), 1, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0198 : BasePool := (.leaf ⟨((485, -3616, -3188), (-4480,
    845, -1640), (1780,
    3112, -3259)), 2, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0199 : BasePool := (.node gPool1p42_pool42_part_0197
    gPool1p42_pool42_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0200 : BasePool := (.leaf ⟨((2125, -2168, 3776), (-3400,
    -3451, -68),
    (2720, -2620, -3035)), 2, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0201 : BasePool := (.leaf ⟨((-3917, 2720, 856), (-2560,
    -3995, 980), (1256,
    340, 4667)), 3, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0202 : BasePool := (.node gPool1p42_pool42_part_0200
    gPool1p42_pool42_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0203 : BasePool := (.node gPool1p42_pool42_part_0199
    gPool1p42_pool42_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0204 : BasePool := (.node gPool1p42_pool42_part_0196
    gPool1p42_pool42_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0205 : BasePool := (.leaf ⟨((4253, -1460, -1804), (2180,
    3805,
    2060), (796, -2620, 3997)), 3, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0206 : BasePool := (.leaf ⟨((187, 2600, 4084), (4760,
    -845,
    320), (884,
    4000, -2587)), 3, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0207 : BasePool := (.node gPool1p42_pool42_part_0205
    gPool1p42_pool42_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0208 : BasePool := (.leaf ⟨((-2125, -4280, 800), (-136,
    955,
    4748), (-4352,
    2060, -539)), 3, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0209 : BasePool := (.leaf ⟨((-595, -2312, -4216), (1640,
    -4091, 2012), (-4520,
    -1180, 1285)), 3, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0210 : BasePool := (.node gPool1p42_pool42_part_0208
    gPool1p42_pool42_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0211 : BasePool := (.node gPool1p42_pool42_part_0207
    gPool1p42_pool42_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0212 : BasePool := (.leaf ⟨((-4195, 1060, 2180), (2420,
    2083, 3644),
    (-140, 4244, -2333)), 3, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0213 : BasePool := (.leaf ⟨((493, -4624, -1360), (-976,
    1243, -4580), (4720,
    740, -805)), 4, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0214 : BasePool := (.node gPool1p42_pool42_part_0212
    gPool1p42_pool42_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0215 : BasePool := (.leaf ⟨((-2395, -3332, -2576),
    (-1540,
    3451, -3032),
    (3920, -680, -2765)), 4, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0216 : BasePool := (.leaf ⟨((1075, -1264, -4552), (4720,
    485, 980), (200,
    -4652, 1339)), 4, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0217 : BasePool := (.node gPool1p42_pool42_part_0215
    gPool1p42_pool42_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0218 : BasePool := (.node gPool1p42_pool42_part_0214
    gPool1p42_pool42_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0219 : BasePool := (.node gPool1p42_pool42_part_0211
    gPool1p42_pool42_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0220 : BasePool := (.node gPool1p42_pool42_part_0204
    gPool1p42_pool42_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0221 : BasePool := (.leaf ⟨((4165, -2248, -1036),
    (680, 2989, -3752), (2380, 3080, 2885)), 4, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0222 : BasePool := (.leaf ⟨((-639, 3402, -3390), (1902,
    -2961, -3330), (-4410, -1770, -945)), 0, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0223 : BasePool := (.node gPool1p42_pool42_part_0221
    gPool1p42_pool42_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0224 : BasePool := (.leaf ⟨((2125, 2944, -3208),
    (-2720, 3685, 1580), (3400, 1108, 3269)), 2, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0225 : BasePool := (.leaf ⟨((2363, -4184, 620), (-4216,
    -2387, -40), (340, -520, -4805)), 3, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0226 : BasePool := (.node gPool1p42_pool42_part_0224
    gPool1p42_pool42_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0227 : BasePool := (.node gPool1p42_pool42_part_0223
    gPool1p42_pool42_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0228 : BasePool := (.leaf ⟨((495, -4230, 2310),
    (-1470, 2079, 4122), (-4590, -1122, -1071)), 0, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0229 : BasePool := (.leaf ⟨((-2405, -884, -4112),
    (2420, -4165, -520), (-3440, -2312, 2509)), 1, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0230 : BasePool := (.node gPool1p42_pool42_part_0228
    gPool1p42_pool42_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0231 : BasePool := (.leaf ⟨((-3565, 464, 3248),
    (-2320, 3035, -2980), (-2320, -3748, -2011)), 1, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0232 : BasePool := (.leaf ⟨((2611, -4048, -520),
    (1360, 1445, -4420), (3848, 2236, 1915)), 4, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0233 : BasePool := (.node gPool1p42_pool42_part_0231
    gPool1p42_pool42_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0234 : BasePool := (.node gPool1p42_pool42_part_0230
    gPool1p42_pool42_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0235 : BasePool := (.node gPool1p42_pool42_part_0227
    gPool1p42_pool42_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0236 : BasePool := (.leaf ⟨((-1565, 2804, -3628), (220,
    3875, 2900), (4580, 772, -1379)), 4, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0237 : BasePool := (.leaf ⟨((-3485, 3332, 476), (2380,
    1955,
    3740), (2380, 2924, -3043)), 4, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0238 : BasePool := (.node gPool1p42_pool42_part_0236
    gPool1p42_pool42_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0239 : BasePool := (.leaf ⟨((4069, 340, 2608), (1708,
    -3995,
    -2144), (2000, 2720, -3475)), 1, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0240 : BasePool := (.leaf ⟨((-2531, 2740, -3092), (-508,
    -3805, -2956), (-4100, -1220, 2275)), 1, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0241 : BasePool := (.node gPool1p42_pool42_part_0239
    gPool1p42_pool42_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0242 : BasePool := (.node gPool1p42_pool42_part_0238
    gPool1p42_pool42_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0243 : BasePool := (.leaf ⟨((-4805, -620, 40), (340,
    -2363,
    4216), (-520, 4184, 2387)), 1, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0244 : BasePool := (.leaf ⟨((4165, 680, 2380), (-2456,
    1715,
    3808), (-308, -4480, 1819)), 3, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0245 : BasePool := (.node gPool1p42_pool42_part_0243
    gPool1p42_pool42_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0246 : BasePool := (.leaf ⟨((2655, 1278, -3846), (-3930,
    1935, -2070), (990, 4254, 2097)), 0, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0247 : BasePool := (.leaf ⟨((-2845, -1300, -3700),
    (-3700,
    2405, 2000), (1300, 4000, -2405)), 1, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0248 : BasePool := (.node gPool1p42_pool42_part_0246
    gPool1p42_pool42_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0249 : BasePool := (.node gPool1p42_pool42_part_0245
    gPool1p42_pool42_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0250 : BasePool := (.node gPool1p42_pool42_part_0242
    gPool1p42_pool42_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0251 : BasePool := (.node gPool1p42_pool42_part_0235
    gPool1p42_pool42_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0252 : BasePool := (.node gPool1p42_pool42_part_0220
    gPool1p42_pool42_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0253 : BasePool := (.node gPool1p42_pool42_part_0189
    gPool1p42_pool42_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0254 : BasePool := (.node gPool1p42_pool42_part_0126
    gPool1p42_pool42_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0255 : BasePool := (.leaf ⟨((-4575, -558, -1494), (-1530,
    255,
    4590), (-450, 4806, -417)), 0, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0256 : BasePool := (.leaf ⟨((-495, -126, 4818), (-2310,
    4257, -126),
    (-4230, -2310, -495)), 0, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0257 : BasePool := (.node gPool1p42_pool42_part_0255
    gPool1p42_pool42_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0258 : BasePool := (.leaf ⟨((-1885, 620, -4420), (-772,
    -4771,
    -340), (-4396, 572, 1955)), 1, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0259 : BasePool := (.leaf ⟨((3869, -2908, -220), (-2900,
    -3875, 220),
    (-308, -44, -4835)), 1, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0260 : BasePool := (.node gPool1p42_pool42_part_0258
    gPool1p42_pool42_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0261 : BasePool := (.node gPool1p42_pool42_part_0257
    gPool1p42_pool42_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0262 : BasePool := (.leaf ⟨((1573, 964, 4480), (2236,
    3973,
    -1640), (-4000, 2600, 845)), 1, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0263 : BasePool := (.leaf ⟨((-827, 4564, -1400), (364,
    1477,
    4600),
    (4760, 680, -595)), 1, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0264 : BasePool := (.node gPool1p42_pool42_part_0262
    gPool1p42_pool42_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0265 : BasePool := (.leaf ⟨((805, 1360, -4580), (4720,
    493,
    976),
    (740, -4624, -1243)), 1, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0266 : BasePool := (.leaf ⟨((2779, -3428, 2000), (-3740,
    -1445, 2720),
    (-1328, -3104, -3475)), 2, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0267 : BasePool := (.node gPool1p42_pool42_part_0265
    gPool1p42_pool42_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0268 : BasePool := (.node gPool1p42_pool42_part_0264
    gPool1p42_pool42_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0269 : BasePool := (.node gPool1p42_pool42_part_0261
    gPool1p42_pool42_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0270 : BasePool := (.leaf ⟨((-2915, -620, -3820),
    (3748, 739, -2980), (964, -4748, 35)), 2, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0271 : BasePool := (.leaf ⟨((3685, 3124, 368), (-3020,
    3355, 1760), (880, -1568, 4499)), 2, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0272 : BasePool := (.node gPool1p42_pool42_part_0270
    gPool1p42_pool42_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0273 : BasePool := (.leaf ⟨((845, -4760, 320), (-4568,
    -901, -1340), (1376, -68, -4645)), 3, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0274 : BasePool := (.leaf ⟨((-4091, 2588, -200), (740,
    805,
    -4720), (-2488, -4016, -1075)), 3, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0275 : BasePool := (.node gPool1p42_pool42_part_0273
    gPool1p42_pool42_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0276 : BasePool := (.node gPool1p42_pool42_part_0272
    gPool1p42_pool42_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0277 : BasePool := (.leaf ⟨((-739, -4748, 620),
    (2980, 35, 3820), (-3748, 964, 2915)), 3, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0278 : BasePool := (.leaf ⟨((2245, 4232, 724), (-2840,
    851,
    3832), (3220, -2200, 2875)), 3, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0279 : BasePool := (.node gPool1p42_pool42_part_0277
    gPool1p42_pool42_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0280 : BasePool := (.leaf ⟨((1955, 1564, 4148), (-1780,
    -3875, 2300), (4060, -2452, -989)), 3, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0281 : BasePool := (.leaf ⟨((-3685, -3020, 880), (1228,
    -2629,
    -3880), (2896, -2728, 2765)), 4, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0282 : BasePool := (.node gPool1p42_pool42_part_0280
    gPool1p42_pool42_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0283 : BasePool := (.node gPool1p42_pool42_part_0279
    gPool1p42_pool42_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0284 : BasePool := (.node gPool1p42_pool42_part_0276
    gPool1p42_pool42_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0285 : BasePool := (.node gPool1p42_pool42_part_0269
    gPool1p42_pool42_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0286 : BasePool := (.leaf ⟨((2875,
    172, 3896), (3500, 2021, -2672), (-1720, 4400, 1075)), 2, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0287 : BasePool := (.leaf ⟨((-2245, 4216,
    -812), (-4280, -2125, 800), (340, 1088, 4709)), 4, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0288 : BasePool := (.node gPool1p42_pool42_part_0286
    gPool1p42_pool42_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0289 : BasePool := (.leaf ⟨((-3155, -2872,
    -2296), (3160, -571, -3628), (1880, -3860, 2245)), 4, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0290 : BasePool := (.leaf ⟨((635, -2408, 4156),
    (4280, -1619, -1592), (2180, 3880, 1915)), 4, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0291 : BasePool := (.node gPool1p42_pool42_part_0289
    gPool1p42_pool42_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0292 : BasePool := (.node gPool1p42_pool42_part_0288
    gPool1p42_pool42_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0293 : BasePool := (.leaf ⟨((205, -880,
    -4760), (-3920, 2765, -680), (2840, 3880, -595)), 3, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0294 : BasePool := (.leaf ⟨((1531, 2908, -3560),
    (4580, -1285, 920), (-392, -3656, -3155)), 1, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0295 : BasePool := (.node gPool1p42_pool42_part_0293
    gPool1p42_pool42_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0296 : BasePool := (.leaf ⟨((1571, -172, 4580),
    (-4540, 605, 1580), (-628, -4804, 35)), 1, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0297 : BasePool := (.leaf ⟨((4147, 1360, 2104), (80,
    3995,
    -2740), (-2504, 2380, 3397)), 1, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0298 : BasePool := (.node gPool1p42_pool42_part_0296
    gPool1p42_pool42_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0299 : BasePool := (.node gPool1p42_pool42_part_0295
    gPool1p42_pool42_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0300 : BasePool := (.node gPool1p42_pool42_part_0292
    gPool1p42_pool42_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0301 : BasePool := (.leaf ⟨((-35, -4220,
    2380), (1484, -2275, -4012), (4612, 700, 1309)), 1, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0302 : BasePool := (.leaf ⟨((221, -3820, 2972),
    (-4828, 35, 404), (-340, -2980, -3805)), 1, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0303 : BasePool := (.node gPool1p42_pool42_part_0301
    gPool1p42_pool42_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0304 : BasePool := (.leaf ⟨((4165, -1868, 1624),
    (-2380, -2149, 3632), (-680, -3920, -2765)), 1, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0305 : BasePool := (.leaf ⟨((-2467, 3980, -1244),
    (-2620, -355, 4060), (3244, 2740, 2333)), 2, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0306 : BasePool := (.node gPool1p42_pool42_part_0304
    gPool1p42_pool42_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0307 : BasePool := (.node gPool1p42_pool42_part_0303
    gPool1p42_pool42_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0308 : BasePool := (.leaf ⟨((-1741,
    -4312, 1360), (1880, 635, 4420), (-4112, 2116, 1445)), 2, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0309 : BasePool := (.leaf ⟨((5, 4004, 2728),
    (-220, -2725, 4000), (4840, -128, 179)), 2, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0310 : BasePool := (.node gPool1p42_pool42_part_0308
    gPool1p42_pool42_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0311 : BasePool := (.leaf ⟨((-3101, -1660, -3332),
    (1868, -4445, 476), (-3220, -980, 3485)), 3, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0312 : BasePool := (.leaf ⟨((-1571, -4540, 628), (172,
    605, 4804), (-4580, 1580, -35)), 3, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0313 : BasePool := (.node gPool1p42_pool42_part_0311
    gPool1p42_pool42_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0314 : BasePool := (.node gPool1p42_pool42_part_0310
    gPool1p42_pool42_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0315 : BasePool := (.node gPool1p42_pool42_part_0307
    gPool1p42_pool42_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0316 : BasePool := (.node gPool1p42_pool42_part_0300
    gPool1p42_pool42_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0317 : BasePool := (.node gPool1p42_pool42_part_0285
    gPool1p42_pool42_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0318 : BasePool := (.leaf ⟨((3259, 1640, 3188), (3112,
    845,
    -3616), (-1780, 4480, -485)), 4, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0319 : BasePool := (.leaf ⟨((-2915,
    -620, 3820), (124, 4765, 868), (-3868, 620, -2851)), 1, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0320 : BasePool := (.node gPool1p42_pool42_part_0318
    gPool1p42_pool42_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0321 : BasePool := (.leaf ⟨((-2405,
    2368, 3476), (-4160, -749, -2368), (-620, -4160, 2405)), 2, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0322 : BasePool := (.leaf ⟨((3873, 2214,
    1890), (1890, -4305, 1170), (2214, -198, -4305)), 0, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0323 : BasePool := (.node gPool1p42_pool42_part_0321
    gPool1p42_pool42_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0324 : BasePool := (.node gPool1p42_pool42_part_0320
    gPool1p42_pool42_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0325 : BasePool := (.leaf ⟨((-4805, -620, 40), (404,
    -3355,
    -3472), (472, -3440, 3379)), 1, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0326 : BasePool := (.leaf ⟨((-3077,
    3400, -1564), (1640, -595, -4520), (-3364, -3400, -773)), 2, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0327 : BasePool := (.node gPool1p42_pool42_part_0325
    gPool1p42_pool42_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0328 : BasePool := (.leaf ⟨((-173,
    -4280, 2264), (4520, -955, -1460), (1736, 2060, 4027)), 2, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0329 : BasePool := (.leaf ⟨((989, -2452,
    4060), (-2300, -3875, -1780), (4148, -1564, -1955)), 2, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0330 : BasePool := (.node gPool1p42_pool42_part_0328
    gPool1p42_pool42_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0331 : BasePool := (.node gPool1p42_pool42_part_0327
    gPool1p42_pool42_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0332 : BasePool := (.node gPool1p42_pool42_part_0324
    gPool1p42_pool42_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0333 : BasePool := (.leaf ⟨((91, 4412, 2000), (-1220,
    -1915,
    4280), (4688, -584, 1075)), 4, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0334 : BasePool := (.leaf ⟨((-3259, 2740, 2312), (-2188,
    955, -4216), (-2840, -3880, 595)), 3, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0335 : BasePool := (.node gPool1p42_pool42_part_0333
    gPool1p42_pool42_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0336 : BasePool := (.leaf ⟨((187, -4216, -2380), (4760,
    595,
    -680), (884, -2312, 4165)), 4, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0337 : BasePool := (.leaf ⟨((4195,
    2180, -1060), (-2284, 2845, -3188), (-812, 3260, 3491)), 4, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0338 : BasePool := (.node gPool1p42_pool42_part_0336
    gPool1p42_pool42_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0339 : BasePool := (.node gPool1p42_pool42_part_0335
    gPool1p42_pool42_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0340 : BasePool := (.leaf ⟨((485, 3980, 2720), (-4820,
    355,
    340), (80, -2740, 3995)), 1, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0341 : BasePool := (.leaf ⟨((2275, -700,
    -4220), (-1220, 4475, -1400), (4100, 1720, 1925)), 3, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0342 : BasePool := (.node gPool1p42_pool42_part_0340
    gPool1p42_pool42_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0343 : BasePool := (.leaf ⟨((2125,
    -2720, 3400), (-4000, 275, 2720), (-1720, -4000, -2125)), 1, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0344 : BasePool := (.leaf ⟨((801, 3930,
    -2718), (4770, -495, 690), (282, -2790, -3951)), 0, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0345 : BasePool := (.node gPool1p42_pool42_part_0343
    gPool1p42_pool42_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0346 : BasePool := (.node gPool1p42_pool42_part_0342
    gPool1p42_pool42_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0347 : BasePool := (.node gPool1p42_pool42_part_0339
    gPool1p42_pool42_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0348 : BasePool := (.node gPool1p42_pool42_part_0332
    gPool1p42_pool42_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0349 : BasePool := (.leaf ⟨((-3519, 1530, 2958), (-690,
    -4545, 1530), (3258, 690, 3519)), 0, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0350 : BasePool := (.leaf ⟨((-1041, 810, 4662), (1890,
    -4305, 1170), (4338, 2070, 609)), 0, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0351 : BasePool := (.node gPool1p42_pool42_part_0349
    gPool1p42_pool42_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0352 : BasePool := (.leaf ⟨((4095, -1770, 1890), (450,
    3969,
    2742), (-2550, -2142, 3519)), 0, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0353 : BasePool := (.leaf ⟨((-1215, -4554, 1122), (3630,
    -1647, -2754), (2970, 150, 3825)), 0, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0354 : BasePool := (.node gPool1p42_pool42_part_0352
    gPool1p42_pool42_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0355 : BasePool := (.node gPool1p42_pool42_part_0351
    gPool1p42_pool42_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0356 : BasePool := (.leaf ⟨((2385, -3582, 2226), (-4170,
    -2385, 630), (630, -2226, -4257)), 0, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0357 : BasePool := (.leaf ⟨((-739, 620, 4748), (-3748,
    2915,
    -964), (-2980, -3820, 35)), 1, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0358 : BasePool := (.node gPool1p42_pool42_part_0356
    gPool1p42_pool42_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0359 : BasePool := (.leaf ⟨((-901, 4760, 68), (-1432,
    -205,
    -4624), (-4540, -880, 1445)), 1, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0360 : BasePool := (.leaf ⟨((-2275,
    1220, 4100), (3796, -1565, 2572), (1972, 4420, -221)), 1, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0361 : BasePool := (.node gPool1p42_pool42_part_0359
    gPool1p42_pool42_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0362 : BasePool := (.node gPool1p42_pool42_part_0358
    gPool1p42_pool42_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0363 : BasePool := (.node gPool1p42_pool42_part_0355
    gPool1p42_pool42_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0364 : BasePool := (.leaf ⟨((805, -2240, -4220), (2848,
    3661, -1400), (3836, -2248, 1925)), 1, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0365 : BasePool := (.leaf ⟨((1285, 3484, 3112), (-1180,
    3365, -3280), (-4520, 112, 1741)), 1, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0366 : BasePool := (.node gPool1p42_pool42_part_0364
    gPool1p42_pool42_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0367 : BasePool := (.leaf ⟨((-4315, 1088, 1916), (-320,
    3859, -2912), (-2180, -2720, -3365)), 1, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0368 : BasePool := (.leaf ⟨((-1115, 2620, 3920), (3644,
    3035, -992), (-2992, 2720, -2669)), 2, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0369 : BasePool := (.node gPool1p42_pool42_part_0367
    gPool1p42_pool42_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0370 : BasePool := (.node gPool1p42_pool42_part_0366
    gPool1p42_pool42_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0371 : BasePool := (.leaf ⟨((-2405, -4160, 620), (-2368,
    749, -4160), (3476, -2368, -2405)), 2, 4, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0372 : BasePool := (.leaf ⟨((1565, -220, -4580), (-4268,
    1699, -1540), (1676, 4532, 355)), 2, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0373 : BasePool := (.node gPool1p42_pool42_part_0371
    gPool1p42_pool42_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0374 : BasePool := (.leaf ⟨((-947, 2296, 4160), (-3896,
    2053, -2020), (-2720, -3740, 1445)), 2, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0375 : BasePool := (.leaf ⟨((187, 4084, 2600), (884,
    -2587,
    4000), (4760, 320, -845)), 2, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0376 : BasePool := (.node gPool1p42_pool42_part_0374
    gPool1p42_pool42_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0377 : BasePool := (.node gPool1p42_pool42_part_0373
    gPool1p42_pool42_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0378 : BasePool := (.node gPool1p42_pool42_part_0370
    gPool1p42_pool42_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0379 : BasePool := (.node gPool1p42_pool42_part_0363
    gPool1p42_pool42_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0380 : BasePool := (.node gPool1p42_pool42_part_0348
    gPool1p42_pool42_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0381 : BasePool := (.node gPool1p42_pool42_part_0317
    gPool1p42_pool42_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0382 : BasePool := (.leaf ⟨((2845, -3188, -2284), (3260,
    3491, -812), (2180,
    -1060, 4195)), 2, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0383 : BasePool := (.leaf ⟨((-595, 4808, -56), (-4760,
    -581,
    692), (680, 140,
    4795)), 2, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0384 : BasePool := (.node gPool1p42_pool42_part_0382
    gPool1p42_pool42_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0385 : BasePool := (.leaf ⟨((-4165, 2380, 680), (2444,
    4165,
    392), (-392, 680,
    -4781)), 3, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0386 : BasePool := (.leaf ⟨((-187, -4760, 884), (2600,
    -845,
    -4000), (4084, 320, 2587)), 3,
    2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0387 : BasePool := (.node gPool1p42_pool42_part_0385
    gPool1p42_pool42_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0388 : BasePool := (.node gPool1p42_pool42_part_0384
    gPool1p42_pool42_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0389 : BasePool := (.leaf ⟨((901, -4420, 1768), (4732,
    635,
    -824), (520, 1880, 4435)),
    3, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0390 : BasePool := (.leaf ⟨((667, 2420, 4144), (-3700,
    -2405, 2000), (3056, -3440, 1517)), 3, 3,
    10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0391 : BasePool := (.node gPool1p42_pool42_part_0389
    gPool1p42_pool42_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0392 : BasePool := (.leaf ⟨((-3421, -140, 3428), (1628,
    4195, 1796), (-3020, 2420, -2915)), 3, 3,
    11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0393 : BasePool := (.leaf ⟨((-4699, 1180, 32), (868,
    3365,
    3376), (800, 3280, -3475)), 3, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0394 : BasePool := (.node gPool1p42_pool42_part_0392
    gPool1p42_pool42_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0395 : BasePool := (.node gPool1p42_pool42_part_0391
    gPool1p42_pool42_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0396 : BasePool := (.node gPool1p42_pool42_part_0388
    gPool1p42_pool42_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0397 : BasePool := (.leaf ⟨((1565, -1220, -4420), (3532,
    3299, 340), (2924, -3332, 1955)),
    3, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0398 : BasePool := (.leaf ⟨((-4195, 1852, -1564), (460,
    -2461, -4148), (-2380, -3740, 1955)), 3, 5,
    4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0399 : BasePool := (.node gPool1p42_pool42_part_0397
    gPool1p42_pool42_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0400 : BasePool := (.leaf ⟨((2725, 4004, -128), (-220,
    -5,
    -4840), (-4000, 2728, 179)), 3, 5, 6,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0401 : BasePool := (.leaf ⟨((605, 1852, 4436), (1460,
    4189,
    -1948), (-4580, 1580, -35)), 3, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0402 : BasePool := (.node gPool1p42_pool42_part_0400
    gPool1p42_pool42_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0403 : BasePool := (.node gPool1p42_pool42_part_0399
    gPool1p42_pool42_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0404 : BasePool := (.leaf ⟨((3355, 368, -3476), (-1360,
    -4301, -1768), (-3220, 2200, -2875)), 3, 5,
    13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0405 : BasePool := (.leaf ⟨((4165, -2248, 1036), (680,
    2989,
    3752), (-2380, -3080, 2885)), 3, 5, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0406 : BasePool := (.node gPool1p42_pool42_part_0404
    gPool1p42_pool42_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0407 : BasePool := (.leaf ⟨((-1669, -4520, 508), (-3992,
    1715, 2144), (-2180, 320, -4315)), 4, 2, 7,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0408 : BasePool := (.leaf ⟨((605, -3740, -3020), (1460,
    3043, -3476), (4580, -476, 1507)), 4, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0409 : BasePool := (.node gPool1p42_pool42_part_0407
    gPool1p42_pool42_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0410 : BasePool := (.node gPool1p42_pool42_part_0406
    gPool1p42_pool42_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0411 : BasePool := (.node gPool1p42_pool42_part_0403
    gPool1p42_pool42_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0412 : BasePool := (.node gPool1p42_pool42_part_0396
    gPool1p42_pool42_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0413 : BasePool := (.leaf ⟨((1445, 4624, -68), (-3280,
    1075,
    3400), (3260, -968,
    3451)), 4, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0414 : BasePool := (.leaf ⟨((-955, 4660, -920), (-2740,
    -1307, -3776), (-3880, -224,
    2893)), 4, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0415 : BasePool := (.node gPool1p42_pool42_part_0413
    gPool1p42_pool42_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0416 : BasePool := (.leaf ⟨((-4765, 868, 124), (-620,
    -2851,
    -3868), (-620, -3820,
    2915)), 4, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0417 : BasePool := (.leaf ⟨((-485, 2048, 4364), (-4480,
    -1811, 352), (1780, -4000, 2075)),
    4, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0418 : BasePool := (.node gPool1p42_pool42_part_0416
    gPool1p42_pool42_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0419 : BasePool := (.node gPool1p42_pool42_part_0415
    gPool1p42_pool42_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0420 : BasePool := (.leaf ⟨((1885, 3908, 2156), (-3980,
    2531, -1108), (-2020,
    -1340, 4195)), 4, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0421 : BasePool := (.leaf ⟨((-5, -3080, -3740), (-3080,
    -2885, 2380), (-3740, 2380,
    -1955)), 1, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0422 : BasePool := (.node gPool1p42_pool42_part_0420
    gPool1p42_pool42_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0423 : BasePool := (.leaf ⟨((-485, -1780, 4480), (980,
    -4445, -1660), (4720, 740,
    805)), 3, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0424 : BasePool := (.leaf ⟨((-1915, -3068, -3224),
    (-4420,
    901, 1768), (-520, 3640,
    -3155)), 4, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0425 : BasePool := (.node gPool1p42_pool42_part_0423
    gPool1p42_pool42_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0426 : BasePool := (.node gPool1p42_pool42_part_0422
    gPool1p42_pool42_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0427 : BasePool := (.node gPool1p42_pool42_part_0419
    gPool1p42_pool42_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0428 : BasePool := (.leaf ⟨((4795, -520, -460), (-520,
    -563,
    -4784), (460, 4784, -613)), 4, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0429 : BasePool := (.leaf ⟨((-4655, 646, -1178), (-1330,
    -1615, 4370),
    (190, 4522, 1729)), 1, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0430 : BasePool := (.node gPool1p42_pool42_part_0428
    gPool1p42_pool42_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0431 : BasePool := (.leaf ⟨((-2395, -1540, 3920), (1540,
    3877, 2464),
    (-3920, 2464, -1427)), 1, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0432 : BasePool := (.leaf ⟨((-2125, -4352, 136), (-2720,
    1445, 3740), (-3400,
    1564, -3077)), 4, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0433 : BasePool := (.node gPool1p42_pool42_part_0431
    gPool1p42_pool42_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0434 : BasePool := (.node gPool1p42_pool42_part_0430
    gPool1p42_pool42_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0435 : BasePool := (.leaf ⟨((4301, -1768, -1360), (-1768,
    -901,
    -4420), (1360, 4420, -1445)), 1, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0436 : BasePool := (.leaf ⟨((1071, -4590, 1122), (4710,
    945,
    -630),
    (378, 1230, 4671)), 0, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0437 : BasePool := (.node gPool1p42_pool42_part_0435
    gPool1p42_pool42_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0438 : BasePool := (.leaf ⟨((-927, -2550, -4014), (2286,
    -3825, 1902),
    (-4170, -1530, 1935)), 0, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0439 : BasePool := (.leaf ⟨((1521, -3978, -2310), (-4578,
    -1071, -1170),
    (450, 2550, -4095)), 0, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0440 : BasePool := (.node gPool1p42_pool42_part_0438
    gPool1p42_pool42_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0441 : BasePool := (.node gPool1p42_pool42_part_0437
    gPool1p42_pool42_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0442 : BasePool := (.node gPool1p42_pool42_part_0434
    gPool1p42_pool42_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0443 : BasePool := (.node gPool1p42_pool42_part_0427
    gPool1p42_pool42_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0444 : BasePool := (.node gPool1p42_pool42_part_0412
    gPool1p42_pool42_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0445 : BasePool := (.leaf ⟨((-3043,
    2180, -3076), (2380, -1955, -3740), (-2924, -3860, 157)), 1, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0446 : BasePool := (.leaf ⟨((-595, 2840,
    -3880), (3400, 3013, 1684), (3400, -2516, -2363)), 1, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0447 : BasePool := (.node gPool1p42_pool42_part_0445
    gPool1p42_pool42_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0448 : BasePool := (.leaf ⟨((845, 320,
    -4760), (-1376, 4645, 68), (4568, 1340, 901)), 2, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0449 : BasePool := (.leaf ⟨((-2467, -3244, 2620),
    (1244, 2333, 4060), (-3980, 2740, -355)), 2, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0450 : BasePool := (.node gPool1p42_pool42_part_0448
    gPool1p42_pool42_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0451 : BasePool := (.node gPool1p42_pool42_part_0447
    gPool1p42_pool42_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0452 : BasePool := (.leaf ⟨((-1459,
    1720, 4288), (-2312, -4165, 884), (4000, -1780, 2075)), 4, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0453 : BasePool := (.leaf ⟨((3485, 3220,
    -980), (-476, -925, -4732), (-3332, 3500, -349)), 4, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0454 : BasePool := (.node gPool1p42_pool42_part_0452
    gPool1p42_pool42_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0455 : BasePool := (.leaf ⟨((-605, -4580,
    -1460), (4436, 35, -1948), (1852, -1580, 4189)), 1, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0456 : BasePool := (.leaf ⟨((-2651, 3740, 1568),
    (-668, 1445, -4576), (-4000, -2720, -275)), 4, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0457 : BasePool := (.node gPool1p42_pool42_part_0455
    gPool1p42_pool42_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0458 : BasePool := (.node gPool1p42_pool42_part_0454
    gPool1p42_pool42_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0459 : BasePool := (.node gPool1p42_pool42_part_0451
    gPool1p42_pool42_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0460 : BasePool := (.leaf ⟨((2995, -3640, 1120), (-3640,
    -3155, -520), (1120, -520, -4685)), 3, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0461 : BasePool := (.leaf ⟨((4189, -1580, 1852), (1948,
    -35,
    -4436), (1460, 4580, 605)), 1, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0462 : BasePool := (.node gPool1p42_pool42_part_0460
    gPool1p42_pool42_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0463 : BasePool := (.leaf ⟨((4037, 1400, -2284), (-920,
    -3155, -3560), (-2516, 3400, -2363)), 1, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0464 : BasePool := (.leaf ⟨((3293, -460, 3524), (-2020,
    -4195, 1340), (2924, -2380, -3043)), 1, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0465 : BasePool := (.node gPool1p42_pool42_part_0463
    gPool1p42_pool42_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0466 : BasePool := (.node gPool1p42_pool42_part_0462
    gPool1p42_pool42_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0467 : BasePool := (.leaf ⟨((-3227, 1120, 3436), (-2240,
    2995, -3080), (-2836, -3640, -1477)), 1, 3, 7,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0468 : BasePool := (.leaf ⟨((-1955, 1564, -4148), (-2380,
    -4195, -460), (-3740, 1852, 2461)), 1, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0469 : BasePool := (.node gPool1p42_pool42_part_0467
    gPool1p42_pool42_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0470 : BasePool := (.leaf ⟨((4805, 404, -472), (620,
    -3355,
    3440), (-40, -3472, -3379)), 1, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0471 : BasePool := (.leaf ⟨((3365, -1180, 3280), (3484,
    1285, -3112), (-112, 4520, 1741)), 2, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0472 : BasePool := (.node gPool1p42_pool42_part_0470
    gPool1p42_pool42_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0473 : BasePool := (.node gPool1p42_pool42_part_0469
    gPool1p42_pool42_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0474 : BasePool := (.node gPool1p42_pool42_part_0466
    gPool1p42_pool42_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0475 : BasePool := (.node gPool1p42_pool42_part_0459
    gPool1p42_pool42_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0476 : BasePool := (.leaf ⟨((-4763, 80, -884), (-880,
    205,
    4760), (116, 4840, -187)),
    3, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0477 : BasePool := (.leaf ⟨((-3043, 3700, -724), (-3740,
    -2845, 1180), (476, 1300, 4643)), 3, 2,
    17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0478 : BasePool := (.node gPool1p42_pool42_part_0476
    gPool1p42_pool42_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0479 : BasePool := (.leaf ⟨((-3877, 1540, -2464), (-1540,
    2395, 3920), (2464, 3920, -1427)), 3,
    3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0480 : BasePool := (.leaf ⟨((-4435, 1768, 824), (520,
    -901,
    4732), (1880, 4420, 635)), 3, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0481 : BasePool := (.node gPool1p42_pool42_part_0479
    gPool1p42_pool42_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0482 : BasePool := (.node gPool1p42_pool42_part_0478
    gPool1p42_pool42_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0483 : BasePool := (.leaf ⟨((3805, -1516, -2588), (-2620,
    355, -4060), (1460, 4588, -541)), 3, 5,
    12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0484 : BasePool := (.leaf ⟨((-4645, -548, 1264), (-1060,
    4261, -2048), (-880, -2240, -4205)), 4, 6, 12,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0485 : BasePool := (.node gPool1p42_pool42_part_0483
    gPool1p42_pool42_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0486 : BasePool := (.leaf ⟨((-1905, -630, -4410), (3150,
    3201, -1818), (3150, -3582, -849)), 0, 6,
    12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0487 : BasePool := (.leaf ⟨((-4315, 1564, -1552), (-2020,
    -1445, 4160), (880, 4352, 1939)), 3, 6, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0488 : BasePool := (.node gPool1p42_pool42_part_0486
    gPool1p42_pool42_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0489 : BasePool := (.node gPool1p42_pool42_part_0485
    gPool1p42_pool42_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0490 : BasePool := (.node gPool1p42_pool42_part_0482
    gPool1p42_pool42_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0491 : BasePool := (.leaf ⟨((4805, -472, 404), (-40,
    -3379,
    -3472), (620, 3440,
    -3355)), 1, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0492 : BasePool := (.leaf ⟨((4685, -1208, 256), (520,
    1019,
    -4708), (1120, 4580, 1115)),
    4, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0493 : BasePool := (.node gPool1p42_pool42_part_0491
    gPool1p42_pool42_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0494 : BasePool := (.leaf ⟨((4525, -872, -1496), (200,
    4421,
    -1972), (1720, 1780, 4165)), 1,
    5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0495 : BasePool := (.leaf ⟨((1445, 1360, -4420), (640,
    -4645, -1220), (-4580, -220, -1565)), 3, 0, 6,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0496 : BasePool := (.node gPool1p42_pool42_part_0494
    gPool1p42_pool42_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0497 : BasePool := (.node gPool1p42_pool42_part_0493
    gPool1p42_pool42_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0498 : BasePool := (.leaf ⟨((1071, -3150, -3522), (2550,
    -2655, 3150), (-3978, -2550,
    1071)), 0, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0499 : BasePool := (.leaf ⟨((-945, -2322, 4146), (-1770,
    4095, 1890), (-4410, -1146,
    -1647)), 0, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0500 : BasePool := (.node gPool1p42_pool42_part_0498
    gPool1p42_pool42_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0501 : BasePool := (.leaf ⟨((849, -4518, -1530), (18,
    -1551,
    4590), (-4770, -810,
    -255)), 0, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0502 : BasePool := (.leaf ⟨((4113, -2466, -690), (-2550,
    -3825, -1530), (234, 1662,
    -4545)), 0, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0503 : BasePool := (.node gPool1p42_pool42_part_0501
    gPool1p42_pool42_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0504 : BasePool := (.node gPool1p42_pool42_part_0500
    gPool1p42_pool42_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0505 : BasePool := (.node gPool1p42_pool42_part_0497
    gPool1p42_pool42_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0506 : BasePool := (.node gPool1p42_pool42_part_0490
    gPool1p42_pool42_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0507 : BasePool := (.node gPool1p42_pool42_part_0475
    gPool1p42_pool42_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0508 : BasePool := (.node gPool1p42_pool42_part_0444
    gPool1p42_pool42_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0509 : BasePool := (.node gPool1p42_pool42_part_0381
    gPool1p42_pool42_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p42_pool42_part_0510 : BasePool := (.node gPool1p42_pool42_part_0254
    gPool1p42_pool42_part_0509)

/-- Generated certificate root. -/
noncomputable def pool42 : BasePool := gPool1p42_pool42_part_0510

theorem pool42_ok : poolValid 17 19 dirs17 dirs19 pool42 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
