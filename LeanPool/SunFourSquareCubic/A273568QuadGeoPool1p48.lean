/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p48 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool48` for the quad geo pool1p48 case. -/
noncomputable abbrev gPool1p48_pool48_part_0000 : BasePool := (.leaf ⟨((3995, 2320, -1460), (-1904,
    4205, 1472), (1972, -640, 4379)), 4, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0001 : BasePool := (.leaf ⟨((-2125, 2720, -3400), (-4352,
    -1445,
    1564), (-136, 3740, 3077)), 1, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0002 : BasePool := (.node gPool1p48_pool48_part_0000
    gPool1p48_pool48_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0003 : BasePool := (.leaf ⟨((355, -2620, 4060), (-4580,
    1115,
    1120), (-1540, -3920, -2395)), 3, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0004 : BasePool := (.leaf ⟨((-59, 488, 4820), (4840,
    -205,
    80),
    (212, 4816, -485)), 4, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0005 : BasePool := (.node gPool1p48_pool48_part_0003
    gPool1p48_pool48_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0006 : BasePool := (.node gPool1p48_pool48_part_0002
    gPool1p48_pool48_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0007 : BasePool := (.leaf ⟨((2053, -2020, 3896), (3740,
    -1445,
    -2720), (2296, 4160, 947)), 4, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0008 : BasePool := (.leaf ⟨((1925, -1400, -4220), (4312,
    1709, 1400),
    (1084, -4312, 1925)), 4, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0009 : BasePool := (.node gPool1p48_pool48_part_0007
    gPool1p48_pool48_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0010 : BasePool := (.leaf ⟨((1565, -220, 4580), (-4268,
    1699, 1540),
    (-1676, -4532, 355)), 1, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0011 : BasePool := (.leaf ⟨((-1955, -3860, -2180),
    (-3332,
    2851, -2060),
    (2924, 668, -3805)), 1, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0012 : BasePool := (.node gPool1p48_pool48_part_0010
    gPool1p48_pool48_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0013 : BasePool := (.node gPool1p48_pool48_part_0009
    gPool1p48_pool48_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0014 : BasePool := (.node gPool1p48_pool48_part_0006
    gPool1p48_pool48_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0015 : BasePool := (.leaf ⟨((3245, -3560, 520),
    (3272, 2629, -2420), (1496, 1972, 4165)), 4, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0016 : BasePool := (.leaf ⟨((-1309, -4012, -2380), (-700,
    -2275, 4220), (-4612, 1484, 35)), 1, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0017 : BasePool := (.node gPool1p48_pool48_part_0015
    gPool1p48_pool48_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0018 : BasePool := (.leaf ⟨((2405, 1360, -3980), (-2992,
    -2669, -2720), (-2956, 3808, -485)), 4, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0019 : BasePool := (.leaf ⟨((-4655, -950, -950), (190,
    -3857,
    2926), (-1330, 2774, 3743)), 1, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0020 : BasePool := (.node gPool1p48_pool48_part_0018
    gPool1p48_pool48_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0021 : BasePool := (.node gPool1p48_pool48_part_0017
    gPool1p48_pool48_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0022 : BasePool := (.leaf ⟨((-2385, -4170, -630),
    (-3930, 1935, 2070), (-1530, 1530, -4335)), 0, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0023 : BasePool := (.leaf ⟨((2079, -4122, -1470),
    (1122, -1071, 4590), (-4230, -2310, 495)), 0, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0024 : BasePool := (.node gPool1p48_pool48_part_0022
    gPool1p48_pool48_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0025 : BasePool := (.leaf ⟨((3565, 2320, 2320),
    (-3248, 2011, 2980), (464, -3748, 3035)), 1, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0026 : BasePool := (.leaf ⟨((1925, 1400, 4220), (-4312,
    1709, 1400), (-1084, -4312, 1925)), 1, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0027 : BasePool := (.node gPool1p48_pool48_part_0025
    gPool1p48_pool48_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0028 : BasePool := (.node gPool1p48_pool48_part_0024
    gPool1p48_pool48_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0029 : BasePool := (.node gPool1p48_pool48_part_0021
    gPool1p48_pool48_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0030 : BasePool := (.node gPool1p48_pool48_part_0014
    gPool1p48_pool48_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0031 : BasePool := (.leaf ⟨((-901, 4232, 2180), (-3400,
    -2125, 2720), (3332, -1024, 3365)), 1, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0032 : BasePool := (.leaf ⟨((4453, -1904, 140), (1904,
    4403,
    -680), (140, 680, 4795)), 2, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0033 : BasePool := (.node gPool1p48_pool48_part_0031
    gPool1p48_pool48_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0034 : BasePool := (.leaf ⟨((3565, 3280, 80), (2672,
    -2971,
    2740), (1904, -1972, -3995)), 2, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0035 : BasePool := (.leaf ⟨((-3875,
    2300, 1780), (-2188, -4259, 740), (1916, -212, 4445)), 3, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0036 : BasePool := (.node gPool1p48_pool48_part_0034
    gPool1p48_pool48_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0037 : BasePool := (.node gPool1p48_pool48_part_0033
    gPool1p48_pool48_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0038 : BasePool := (.leaf ⟨((-595, 2840, -3880), (2312,
    -3259, -2740), (-4216, -2188, -955)), 1, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0039 : BasePool := (.leaf ⟨((845, 2600, -4000), (-1640,
    3973, 2236), (4480, 964, 1573)), 1, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0040 : BasePool := (.node gPool1p48_pool48_part_0038
    gPool1p48_pool48_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0041 : BasePool := (.leaf ⟨((3485, 3164, 1148), (2380,
    -3485, 2380), (2380, -1148, -4061)), 1, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0042 : BasePool := (.leaf ⟨((1925, -1400, 4220), (-2248,
    3661, 2240), (-3836, -2848, 805)), 3, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0043 : BasePool := (.node gPool1p48_pool48_part_0041
    gPool1p48_pool48_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0044 : BasePool := (.node gPool1p48_pool48_part_0040
    gPool1p48_pool48_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0045 : BasePool := (.node gPool1p48_pool48_part_0037
    gPool1p48_pool48_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0046 : BasePool := (.leaf ⟨((2125, -4000, -1720), (4352,
    2011, 700), (136, -1852, 4475)), 4, 1, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0047 : BasePool := (.leaf ⟨((493, -1360, -4624), (4624,
    1445, 68), (1360, -4420, 1445)), 4, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0048 : BasePool := (.node gPool1p48_pool48_part_0046
    gPool1p48_pool48_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0049 : BasePool := (.leaf ⟨((-4763, -884, -80), (-116,
    187,
    4840), (-880, 4760, -205)), 1, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0050 : BasePool := (.leaf ⟨((2221, -4072, 1400), (4280,
    1915, -1220), (472, 1796, 4475)), 4, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0051 : BasePool := (.node gPool1p48_pool48_part_0049
    gPool1p48_pool48_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0052 : BasePool := (.node gPool1p48_pool48_part_0048
    gPool1p48_pool48_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0053 : BasePool := (.leaf ⟨((3805, 340, 2980), (-2972,
    -221,
    3820), (404, -4828, 35)), 1, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0054 : BasePool := (.leaf ⟨((3421, -1628, -3020), (140,
    -4195, 2420), (-3428, -1796, -2915)), 1, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0055 : BasePool := (.node gPool1p48_pool48_part_0053
    gPool1p48_pool48_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0056 : BasePool := (.leaf ⟨((-635, 4280, 2180), (2408,
    -1619, 3880), (4156, 1592, -1915)), 4, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0057 : BasePool := (.leaf ⟨((3485, 2380, 2380), (-1988,
    -1309, 4220), (2716, -4012, 35)), 4, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0058 : BasePool := (.node gPool1p48_pool48_part_0056
    gPool1p48_pool48_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0059 : BasePool := (.node gPool1p48_pool48_part_0055
    gPool1p48_pool48_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0060 : BasePool := (.node gPool1p48_pool48_part_0052
    gPool1p48_pool48_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0061 : BasePool := (.node gPool1p48_pool48_part_0045
    gPool1p48_pool48_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0062 : BasePool := (.node gPool1p48_pool48_part_0030
    gPool1p48_pool48_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0063 : BasePool := (.leaf ⟨((-1885, 3980, -2020), (-620,
    -2405, -4160),
    (-4420, -1360, 1445)), 1, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0064 : BasePool := (.leaf ⟨((3519, -2142, 2550), (-2742,
    -3969, 450),
    (1890, -1770, -4095)), 0, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0065 : BasePool := (.node gPool1p48_pool48_part_0063
    gPool1p48_pool48_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0066 : BasePool := (.leaf ⟨((-2851, 3332, 2060), (3860,
    1955, 2180),
    (668, 2924, -3805)), 1, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0067 : BasePool := (.leaf ⟨((4261, -752, -2180), (2000,
    -1075, 4280), (-1148,
    -4664, -635)), 1, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0068 : BasePool := (.node gPool1p48_pool48_part_0066
    gPool1p48_pool48_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0069 : BasePool := (.node gPool1p48_pool48_part_0065
    gPool1p48_pool48_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0070 : BasePool := (.leaf ⟨((3461, -2152, -2620), (-2840,
    205,
    -3920), (1852, 4336, -1115)), 1, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0071 : BasePool := (.leaf ⟨((3661, -1400, 2848), (-2248,
    1925,
    3836), (-2240, -4220, 805)), 1, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0072 : BasePool := (.node gPool1p48_pool48_part_0070
    gPool1p48_pool48_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0073 : BasePool := (.leaf ⟨((-3355, -2380, -2560), (-844,
    3995, -2608), (3392, -1360, -3181)), 1, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0074 : BasePool := (.leaf ⟨((-563, 1360, -4616), (-2320,
    3995,
    1460), (4216, 2380, 187)), 1, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0075 : BasePool := (.node gPool1p48_pool48_part_0073
    gPool1p48_pool48_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0076 : BasePool := (.node gPool1p48_pool48_part_0072
    gPool1p48_pool48_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0077 : BasePool := (.node gPool1p48_pool48_part_0069
    gPool1p48_pool48_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0078 : BasePool := (.leaf ⟨((275, 2720, -4000),
    (4576, -1445, -668), (-1568, -3740, -2651)), 1, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0079 : BasePool := (.leaf ⟨((2125, -2720, 3400),
    (-2944, -3685, -1108), (3208, -1580, -3269)), 1, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0080 : BasePool := (.node gPool1p48_pool48_part_0078
    gPool1p48_pool48_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0081 : BasePool := (.leaf ⟨((4573, 1540, 436),
    (340, 355, -4820), (-1564, 4580, 227)), 1, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0082 : BasePool := (.leaf ⟨((-2125, 4280, 800), (136,
    955,
    -4748), (-4352, -2060, -539)), 1, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0083 : BasePool := (.node gPool1p48_pool48_part_0081
    gPool1p48_pool48_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0084 : BasePool := (.node gPool1p48_pool48_part_0080
    gPool1p48_pool48_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0085 : BasePool := (.leaf ⟨((-4301, 1768, 1360),
    (920, -1285, 4580), (2032, 4324, 805)), 1, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0086 : BasePool := (.leaf ⟨((-2875, 3692, 1256), (3500,
    3131, -1192), (-1720, 200, -4525)), 1, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0087 : BasePool := (.node gPool1p48_pool48_part_0085
    gPool1p48_pool48_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0088 : BasePool := (.leaf ⟨((-1075, 4664, 752), (-4280,
    -635, -2180), (-2000, -1148, 4261)), 1, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0089 : BasePool := (.leaf ⟨((101, -340, -4832), (-2732,
    -3995,
    224), (-4000, 2720, -275)), 2, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0090 : BasePool := (.node gPool1p48_pool48_part_0088
    gPool1p48_pool48_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0091 : BasePool := (.node gPool1p48_pool48_part_0087
    gPool1p48_pool48_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0092 : BasePool := (.node gPool1p48_pool48_part_0084
    gPool1p48_pool48_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0093 : BasePool := (.node gPool1p48_pool48_part_0077
    gPool1p48_pool48_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0094 : BasePool := (.leaf ⟨((-4165, 680,
    2380), (-1624, 2765, -3632), (-1868, -3920, -2149)), 2, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0095 : BasePool := (.leaf ⟨((4165, 520, 2420),
    (-1496, -3245, 3272), (1972, -3560, -2629)), 2, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0096 : BasePool := (.node gPool1p48_pool48_part_0094
    gPool1p48_pool48_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0097 : BasePool := (.leaf ⟨((-2893, 2240,
    -3176), (2720, 3995, 340), (2776, -1580, -3643)), 2, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0098 : BasePool := (.leaf ⟨((1309, -4220, 1988),
    (4012, -35, -2716), (2380, 2380, 3485)), 2, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0099 : BasePool := (.node gPool1p48_pool48_part_0097
    gPool1p48_pool48_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0100 : BasePool := (.node gPool1p48_pool48_part_0096
    gPool1p48_pool48_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0101 : BasePool := (.leaf ⟨((-4795, 140,
    -680), (140, -4453, -1904), (-680, -1904, 4403)), 2, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0102 : BasePool := (.leaf ⟨((2885, 2380, 3080),
    (3892, -1819, -2240), (56, 3808, -2995)), 3, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0103 : BasePool := (.node gPool1p48_pool48_part_0101
    gPool1p48_pool48_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0104 : BasePool := (.leaf ⟨((-1445, 3740, -2720),
    (668, -2651, -4000), (-4576, -1568, 275)), 3, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0105 : BasePool := (.leaf ⟨((-605, 3020, -3740), (2684,
    -2915, -2788), (-3988, -2420, -1309)), 3, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0106 : BasePool := (.node gPool1p48_pool48_part_0104
    gPool1p48_pool48_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0107 : BasePool := (.node gPool1p48_pool48_part_0103
    gPool1p48_pool48_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0108 : BasePool := (.node gPool1p48_pool48_part_0100
    gPool1p48_pool48_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0109 : BasePool := (.leaf ⟨((4685,
    1120, -520), (-256, -1115, -4708), (-1208, 4580, -1019)), 3, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0110 : BasePool := (.leaf ⟨((-3635,
    -880, -3080), (1936, -4315, -1052), (-2552, -2020, 3589)), 3, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0111 : BasePool := (.node gPool1p48_pool48_part_0109
    gPool1p48_pool48_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0112 : BasePool := (.leaf ⟨((3869, -2900, 308), (2908,
    3875,
    -44), (-220, 220, 4835)), 3, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0113 : BasePool := (.leaf ⟨((3805,
    -340, 2980), (1220, 4573, -1036), (-2740, 1564, 3677)), 3, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0114 : BasePool := (.node gPool1p48_pool48_part_0112
    gPool1p48_pool48_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0115 : BasePool := (.node gPool1p48_pool48_part_0111
    gPool1p48_pool48_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0116 : BasePool := (.leaf ⟨((-3355, 1360, 3220), (-368,
    4301, -2200), (-3476, -1768, -2875)), 4, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0117 : BasePool := (.leaf ⟨((3397, -2104, -2740), (-2504,
    -4147, 80), (-2380, 1360, -3995)), 4, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0118 : BasePool := (.node gPool1p48_pool48_part_0116
    gPool1p48_pool48_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0119 : BasePool := (.leaf ⟨((187, -4084, 2600), (-884,
    -2587, -4000), (4760, -320, -845)), 4, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0120 : BasePool := (.leaf ⟨((-1531, -392, -4580), (-3560,
    3155, 920), (2908, 3656, -1285)), 4, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0121 : BasePool := (.node gPool1p48_pool48_part_0119
    gPool1p48_pool48_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0122 : BasePool := (.node gPool1p48_pool48_part_0118
    gPool1p48_pool48_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0123 : BasePool := (.node gPool1p48_pool48_part_0115
    gPool1p48_pool48_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0124 : BasePool := (.node gPool1p48_pool48_part_0108
    gPool1p48_pool48_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0125 : BasePool := (.node gPool1p48_pool48_part_0093
    gPool1p48_pool48_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0126 : BasePool := (.node gPool1p48_pool48_part_0062
    gPool1p48_pool48_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0127 : BasePool := (.leaf ⟨((3365, -3332, 1024), (2180,
    901,
    -4232), (2720,
    3400, 2125)), 4, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0128 : BasePool := (.leaf ⟨((-35, 4844, 92), (3620, -35,
    3220), (3220, 92, -3619)), 4,
    5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0129 : BasePool := (.node gPool1p48_pool48_part_0127
    gPool1p48_pool48_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0130 : BasePool := (.leaf ⟨((-2395, 2212, -3584), (4060,
    2309, -1288), (1120, -3640, -2995)),
    4, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0131 : BasePool := (.leaf ⟨((3155, -3640, 520), (1768,
    901,
    -4420), (3224, 3068, 1915)), 2, 4, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0132 : BasePool := (.node gPool1p48_pool48_part_0130
    gPool1p48_pool48_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0133 : BasePool := (.node gPool1p48_pool48_part_0129
    gPool1p48_pool48_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0134 : BasePool := (.leaf ⟨((485, 4720, 980), (-4112,
    -109,
    2560), (2516, -1088, 3995)), 3,
    4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0135 : BasePool := (.leaf ⟨((-35, -4828, -404), (-3820,
    -221, 2972), (-2980, 340, -3805)), 3, 5, 2,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0136 : BasePool := (.node gPool1p48_pool48_part_0134
    gPool1p48_pool48_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0137 : BasePool := (.leaf ⟨((59, 488, -4820), (-4840,
    -205,
    -80), (-212, 4816, 485)), 2, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0138 : BasePool := (.leaf ⟨((1123, -4420, 1636), (1780,
    1955, 4060), (-4364, -340, 2077)), 3, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0139 : BasePool := (.node gPool1p48_pool48_part_0137
    gPool1p48_pool48_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0140 : BasePool := (.node gPool1p48_pool48_part_0136
    gPool1p48_pool48_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0141 : BasePool := (.node gPool1p48_pool48_part_0133
    gPool1p48_pool48_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0142 : BasePool := (.leaf ⟨((-947, 2296, -4160), (-3896,
    2053, 2020), (2720, 3740, 1445)), 1, 4,
    15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0143 : BasePool := (.leaf ⟨((-2221, -4072, -1400),
    (-4280,
    1915, 1220), (-472, 1796, -4475)), 2, 4, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0144 : BasePool := (.node gPool1p48_pool48_part_0142
    gPool1p48_pool48_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0145 : BasePool := (.leaf ⟨((4499, -368, 1760), (880,
    -3685,
    -3020), (1568, 3124, -3355)), 3, 1, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0146 : BasePool := (.leaf ⟨((-947, -2296, 4160), (3896,
    2053, 2020), (-2720, 3740, 1445)), 4, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0147 : BasePool := (.node gPool1p48_pool48_part_0145
    gPool1p48_pool48_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0148 : BasePool := (.node gPool1p48_pool48_part_0144
    gPool1p48_pool48_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0149 : BasePool := (.leaf ⟨((581, -4808, -140), (4760,
    595,
    -680), (692, -56, 4795)), 4, 4, 11,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0150 : BasePool := (.leaf ⟨((-1459, 2312, -4000), (1720,
    4165, 1780), (4288, -884, -2075)), 1, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0151 : BasePool := (.node gPool1p48_pool48_part_0149
    gPool1p48_pool48_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0152 : BasePool := (.leaf ⟨((-1883, -1856, 4060), (-1856,
    4333, 1120), (-4060, -1120, -2395)), 1, 4, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0153 : BasePool := (.leaf ⟨((4205, 2240, 880), (2048,
    -4261,
    1060), (1264, -548, -4645)), 2, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0154 : BasePool := (.node gPool1p48_pool48_part_0152
    gPool1p48_pool48_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0155 : BasePool := (.node gPool1p48_pool48_part_0151
    gPool1p48_pool48_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0156 : BasePool := (.node gPool1p48_pool48_part_0148
    gPool1p48_pool48_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0157 : BasePool := (.node gPool1p48_pool48_part_0141
    gPool1p48_pool48_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0158 : BasePool := (.leaf ⟨((-3421, -1628, 3020), (-140,
    -4195, -2420), (3428, -1796,
    2915)), 3, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0159 : BasePool := (.leaf ⟨((157, 3124, -3700), (-4324,
    1757, 1300), (2180, 3260, 2845)),
    2, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0160 : BasePool := (.node gPool1p48_pool48_part_0158
    gPool1p48_pool48_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0161 : BasePool := (.leaf ⟨((2847, 2754, -2790), (3510,
    -255, 3330), (1746, -3978, -2145)),
    0, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0162 : BasePool := (.leaf ⟨((1713, 4266, -1530), (4050,
    -2175, -1530), (-2034, -738, -4335)), 0, 4,
    1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0163 : BasePool := (.node gPool1p48_pool48_part_0161
    gPool1p48_pool48_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0164 : BasePool := (.node gPool1p48_pool48_part_0160
    gPool1p48_pool48_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0165 : BasePool := (.leaf ⟨((-3875, 2900, 220), (772,
    1379,
    -4580), (-2804, -3628,
    -1565)), 3, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0166 : BasePool := (.leaf ⟨((-221, -4420, -1972), (-1972,
    1885, -4004), (4420, 620,
    -1885)), 4, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0167 : BasePool := (.node gPool1p48_pool48_part_0165
    gPool1p48_pool48_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0168 : BasePool := (.leaf ⟨((-1915, -2236, -3848), (4420,
    -1445, -1360), (-520,
    -4048, 2611)), 2, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0169 : BasePool := (.leaf ⟨((3995, -2240, 1580), (-1088,
    -3859, -2720), (2516,
    1888, -3685)), 3, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0170 : BasePool := (.node gPool1p48_pool48_part_0168
    gPool1p48_pool48_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0171 : BasePool := (.node gPool1p48_pool48_part_0167
    gPool1p48_pool48_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0172 : BasePool := (.node gPool1p48_pool48_part_0164
    gPool1p48_pool48_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0173 : BasePool := (.leaf ⟨((-2405, -3700, -2000),
    (-1300,
    2845, -3700), (4000, -1300, -2405)), 3, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0174 : BasePool := (.leaf ⟨((-2395, -4060, -1120), (2212,
    -2309, 3640), (-3584, 1288, 2995)), 1, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0175 : BasePool := (.node gPool1p48_pool48_part_0173
    gPool1p48_pool48_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0176 : BasePool := (.leaf ⟨((-3181, -1360, 3392), (2608,
    -3995, 844), (2560, 2380, 3355)), 1, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0177 : BasePool := (.leaf ⟨((1075, 200, 4720), (-2488,
    -4091,
    740), (4016, -2588, -805)), 3, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0178 : BasePool := (.node gPool1p48_pool48_part_0176
    gPool1p48_pool48_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0179 : BasePool := (.node gPool1p48_pool48_part_0175
    gPool1p48_pool48_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0180 : BasePool := (.leaf ⟨((1709, -4088, 1960),
    (-1960, -2555, -3620), (4088, 484, -2555)), 4, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0181 : BasePool := (.leaf ⟨((-763, -1316, 4600), (484,
    4613, 1400), (-4760, 680, -595)), 4, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0182 : BasePool := (.node gPool1p48_pool48_part_0180
    gPool1p48_pool48_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0183 : BasePool := (.leaf ⟨((-667, 4244, 2240), (-4756,
    -283, -880), (-640, -2320, 4205)), 1, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0184 : BasePool := (.leaf ⟨((805, 2240, -4220), (-1360,
    -3995,
    -2380), (-4580, 1580, -35)), 3, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0185 : BasePool := (.node gPool1p48_pool48_part_0183
    gPool1p48_pool48_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0186 : BasePool := (.node gPool1p48_pool48_part_0182
    gPool1p48_pool48_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0187 : BasePool := (.node gPool1p48_pool48_part_0179
    gPool1p48_pool48_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0188 : BasePool := (.node gPool1p48_pool48_part_0172
    gPool1p48_pool48_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0189 : BasePool := (.node gPool1p48_pool48_part_0157
    gPool1p48_pool48_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0190 : BasePool := (.leaf ⟨((925, 3220, -3500), (4676,
    35,
    1268), (868, -3620, -3101)), 1, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0191 : BasePool := (.leaf ⟨((1115,
    3920, -2620), (-4336, -205, -2152), (-1852, 2840, 3461)), 1, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0192 : BasePool := (.node gPool1p48_pool48_part_0190
    gPool1p48_pool48_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0193 : BasePool := (.leaf ⟨((-4645, 1220, -640), (956,
    4475,
    1592), (992, 1400, -4531)), 1, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0194 : BasePool := (.leaf ⟨((-1339,
    200, 4652), (-4552, -1075, -1264), (980, -4720, 485)), 1, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0195 : BasePool := (.node gPool1p48_pool48_part_0193
    gPool1p48_pool48_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0196 : BasePool := (.node gPool1p48_pool48_part_0192
    gPool1p48_pool48_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0197 : BasePool := (.leaf ⟨((3397, 2740, 2104), (2380,
    -3995, 1360), (2504, 80, -4147)), 1, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0198 : BasePool := (.leaf ⟨((-2971,
    -1972, -3280), (2740, -3995, -80), (-2672, -1904, 3565)), 1, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0199 : BasePool := (.node gPool1p48_pool48_part_0197
    gPool1p48_pool48_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0200 : BasePool := (.leaf ⟨((-1571, 628, 4540), (-4580,
    -35,
    -1580), (-172, -4804, 605)), 1, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0201 : BasePool := (.leaf ⟨((-845,
    -2600, 4000), (4760, -187, 884), (-320, 4084, 2587)), 1, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0202 : BasePool := (.node gPool1p48_pool48_part_0200
    gPool1p48_pool48_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0203 : BasePool := (.node gPool1p48_pool48_part_0199
    gPool1p48_pool48_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0204 : BasePool := (.node gPool1p48_pool48_part_0196
    gPool1p48_pool48_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0205 : BasePool := (.leaf ⟨((-1075, 584, 4688), (-4280,
    1915, -1220), (-2000, -4412, 91)), 1, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0206 : BasePool := (.leaf ⟨((1925, -1720, -4100), (-2536,
    3245, -2552), (3652, 3160, 389)), 2, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0207 : BasePool := (.node gPool1p48_pool48_part_0205
    gPool1p48_pool48_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0208 : BasePool := (.leaf ⟨((-4709, -1088, -340), (800,
    -2125, -4280), (812, -4216, 2245)), 2, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0209 : BasePool := (.leaf ⟨((3365, 2912, -1916), (-2720,
    3859, 1088), (2180, 320, 4315)), 2, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0210 : BasePool := (.node gPool1p48_pool48_part_0208
    gPool1p48_pool48_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0211 : BasePool := (.node gPool1p48_pool48_part_0207
    gPool1p48_pool48_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0212 : BasePool := (.leaf ⟨((157, -3124, 3700), (4324,
    1757,
    1300), (-2180, 3260, 2845)), 3, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0213 : BasePool := (.leaf ⟨((3995, 340, 2720), (-1580,
    -3643, 2776), (2240, -3176, -2893)), 3, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0214 : BasePool := (.node gPool1p48_pool48_part_0212
    gPool1p48_pool48_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0215 : BasePool := (.leaf ⟨((-4795, -56, 692), (-680,
    -595,
    -4760), (140, -4808, 581)), 3, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0216 : BasePool := (.leaf ⟨((1445,
    4540, -880), (4420, -1627, -1136), (-1360, -464, -4627)), 3, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0217 : BasePool := (.node gPool1p48_pool48_part_0215
    gPool1p48_pool48_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0218 : BasePool := (.node gPool1p48_pool48_part_0214
    gPool1p48_pool48_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0219 : BasePool := (.node gPool1p48_pool48_part_0211
    gPool1p48_pool48_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0220 : BasePool := (.node gPool1p48_pool48_part_0204
    gPool1p48_pool48_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0221 : BasePool := (.leaf ⟨((-2971, 1972, 3280), (-2740,
    -3995, -80), (2672, -1904, 3565)), 4, 1,
    3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0222 : BasePool := (.leaf ⟨((-4301, -1768, -1360), (-920,
    -1285, 4580), (-2032, 4324, 805)), 4, 1, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0223 : BasePool := (.node gPool1p48_pool48_part_0221
    gPool1p48_pool48_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0224 : BasePool := (.leaf ⟨((4445, -980, 1660), (-476,
    3485,
    3332), (-1868, -3220, 3101)), 4, 2, 7,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0225 : BasePool := (.leaf ⟨((1309, 3740, -2788), (212,
    2845,
    3916), (4660, -1180, 605)), 4, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0226 : BasePool := (.node gPool1p48_pool48_part_0224
    gPool1p48_pool48_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0227 : BasePool := (.node gPool1p48_pool48_part_0223
    gPool1p48_pool48_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0228 : BasePool := (.leaf ⟨((-3875, -220, 2900), (44,
    -4835,
    -308), (2908, -220, 3869)), 4, 2, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0229 : BasePool := (.leaf ⟨((4261, 752, 2180), (-2000,
    -1075, 4280), (1148, -4664, -635)), 4, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0230 : BasePool := (.node gPool1p48_pool48_part_0228
    gPool1p48_pool48_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0231 : BasePool := (.leaf ⟨((3565, -2320, -2320), (3248,
    2011, 2980), (-464, -3748, 3035)), 4, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0232 : BasePool := (.leaf ⟨((2125, 4232, -1024), (3400,
    -901, 3332), (2720, -2180, -3365)), 4, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0233 : BasePool := (.node gPool1p48_pool48_part_0231
    gPool1p48_pool48_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0234 : BasePool := (.node gPool1p48_pool48_part_0230
    gPool1p48_pool48_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0235 : BasePool := (.node gPool1p48_pool48_part_0227
    gPool1p48_pool48_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0236 : BasePool := (.leaf ⟨((355, -3980, 2740), (3164,
    -1885, -3148), (3652, 2020, 2461)),
    1, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0237 : BasePool := (.leaf ⟨((-4667, -620, 1144), (-1300,
    2405, -4000), (-56, -4160, -2483)), 1, 2,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0238 : BasePool := (.node gPool1p48_pool48_part_0236
    gPool1p48_pool48_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0239 : BasePool := (.leaf ⟨((-1253, 2704, 3820), (-4496,
    403, -1760), (-1300, -4000, 2405)), 1,
    4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0240 : BasePool := (.leaf ⟨((3805, -2588, 1516), (1460,
    -541, -4588), (2620, 4060, 355)), 1, 5, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0241 : BasePool := (.node gPool1p48_pool48_part_0239
    gPool1p48_pool48_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0242 : BasePool := (.node gPool1p48_pool48_part_0238
    gPool1p48_pool48_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0243 : BasePool := (.leaf ⟨((4645, 1360, -220), (592,
    -2669,
    -4000), (-1244, 3808, -2725)),
    2, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0244 : BasePool := (.leaf ⟨((4315, -320, 2180), (-1088,
    3859, 2720), (-1916, -2912, 3365)), 2, 4,
    13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0245 : BasePool := (.node gPool1p48_pool48_part_0243
    gPool1p48_pool48_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0246 : BasePool := (.leaf ⟨((-595, -3400, 3400), (3880,
    -2363, -1684), (2840, 2516, 3013)), 2,
    5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0247 : BasePool := (.leaf ⟨((-35, -628, -4804), (-4580,
    1571, -172), (1580, 4540, -605)), 4, 5, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0248 : BasePool := (.node gPool1p48_pool48_part_0246
    gPool1p48_pool48_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0249 : BasePool := (.node gPool1p48_pool48_part_0245
    gPool1p48_pool48_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0250 : BasePool := (.node gPool1p48_pool48_part_0242
    gPool1p48_pool48_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0251 : BasePool := (.node gPool1p48_pool48_part_0235
    gPool1p48_pool48_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0252 : BasePool := (.node gPool1p48_pool48_part_0220
    gPool1p48_pool48_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0253 : BasePool := (.node gPool1p48_pool48_part_0189
    gPool1p48_pool48_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0254 : BasePool := (.node gPool1p48_pool48_part_0126
    gPool1p48_pool48_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0255 : BasePool := (.leaf ⟨((-3355, -3020, -1760),
    (-2380, 187, 4216), (-2560, 3784, -1613)), 4, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0256 : BasePool := (.leaf ⟨((-3355, 2380, 2560),
    (-3020, -187, -3784), (-1760, -4216, 1613)), 4, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0257 : BasePool := (.node gPool1p48_pool48_part_0255
    gPool1p48_pool48_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0258 : BasePool := (.leaf ⟨((3565, -80, 3280),
    (-1904, -3995, 1972), (2672, -2740, -2971)), 1, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0259 : BasePool := (.leaf ⟨((-35, -4436, 1948), (4580,
    605, 1460), (-1580, 1852, 4189)), 1, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0260 : BasePool := (.node gPool1p48_pool48_part_0258
    gPool1p48_pool48_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0261 : BasePool := (.node gPool1p48_pool48_part_0257
    gPool1p48_pool48_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0262 : BasePool := (.leaf ⟨((-2995, 2240, 3080),
    (-1120, 3227, -3436), (-3640, -2836, -1477)), 1, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0263 : BasePool := (.leaf ⟨((-955, 4216, 2188),
    (-3880, 595, -2840), (-2740, -2312, 3259)), 4, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0264 : BasePool := (.node gPool1p48_pool48_part_0262
    gPool1p48_pool48_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0265 : BasePool := (.leaf ⟨((2275, 700, -4220),
    (-4012, -1309, -2380), (-1484, 4612, -35)), 1, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0266 : BasePool := (.leaf ⟨((-635, -4280, -2180),
    (-2408, -1619, 3880), (-4156, 1592, -1915)), 1, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0267 : BasePool := (.node gPool1p48_pool48_part_0265
    gPool1p48_pool48_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0268 : BasePool := (.node gPool1p48_pool48_part_0264
    gPool1p48_pool48_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0269 : BasePool := (.node gPool1p48_pool48_part_0261
    gPool1p48_pool48_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0270 : BasePool := (.leaf ⟨((-2587, -4084, 320), (884,
    -187,
    4760), (-4000, 2600, 845)), 1, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0271 : BasePool := (.leaf ⟨((845,
    -4760, -320), (-2600, -187, -4084), (4000, 884, -2587)), 4, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0272 : BasePool := (.node gPool1p48_pool48_part_0270
    gPool1p48_pool48_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0273 : BasePool := (.leaf ⟨((-667,
    -3700, 3056), (-2420, -2405, -3440), (4144, -2000, -1517)), 1, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0274 : BasePool := (.leaf ⟨((-2747,
    -1496, 3700), (296, 4403, 2000), (-3980, 1360, -2405)), 1, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0275 : BasePool := (.node gPool1p48_pool48_part_0273
    gPool1p48_pool48_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0276 : BasePool := (.node gPool1p48_pool48_part_0272
    gPool1p48_pool48_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0277 : BasePool := (.leaf ⟨((-1309, -4012, 2380), (2788,
    1309, 3740), (-3740, 2380, 1955)), 2, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0278 : BasePool := (.leaf ⟨((4253, 2180, -796), (-1460,
    3805, 2620), (1804, -2060, 3997)), 1, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0279 : BasePool := (.node gPool1p48_pool48_part_0277
    gPool1p48_pool48_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0280 : BasePool := (.leaf ⟨((-3931, 2180, 1808), (-2692,
    -1915, -3544), (-880, -3880, 2765)), 1, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0281 : BasePool := (.leaf ⟨((613, -4784, 460), (-4784,
    -563,
    520), (-460, -520, -4795)), 1, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0282 : BasePool := (.node gPool1p48_pool48_part_0280
    gPool1p48_pool48_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0283 : BasePool := (.node gPool1p48_pool48_part_0279
    gPool1p48_pool48_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0284 : BasePool := (.node gPool1p48_pool48_part_0276
    gPool1p48_pool48_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0285 : BasePool := (.node gPool1p48_pool48_part_0269
    gPool1p48_pool48_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0286 : BasePool := (.leaf ⟨((1709, 4088, -1960), (1960,
    -2555, -3620), (-4088, 484, -2555)), 1, 4,
    14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0287 : BasePool := (.leaf ⟨((-3227, 3436, -1120), (-2836,
    -1477, 3640), (2240, 3080, 2995)), 2, 4, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0288 : BasePool := (.node gPool1p48_pool48_part_0286
    gPool1p48_pool48_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0289 : BasePool := (.leaf ⟨((-4475, 700, -1720), (388,
    4741,
    920), (1816, 712, -4435)), 2, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0290 : BasePool := (.leaf ⟨((-4195, 2020, -1340), (460,
    3293, 3524), (2380, 2924, -3043)), 4, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0291 : BasePool := (.node gPool1p48_pool48_part_0289
    gPool1p48_pool48_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0292 : BasePool := (.node gPool1p48_pool48_part_0288
    gPool1p48_pool48_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0293 : BasePool := (.leaf ⟨((-2275, 1972, 3796), (4100,
    -221, 2572), (1220, 4420, -1565)), 4, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0294 : BasePool := (.leaf ⟨((4805, -340, 520), (-212,
    -4709,
    -1120), (584, 1088, -4685)), 2, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0295 : BasePool := (.node gPool1p48_pool48_part_0293
    gPool1p48_pool48_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0296 : BasePool := (.leaf ⟨((4613, 484, -1400), (-1316,
    -763, -4600), (-680, 4760, -595)), 4, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0297 : BasePool := (.leaf ⟨((-2555, 3620, -1960), (4060,
    2597, -496), (680, -1904, -4403)), 4, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0298 : BasePool := (.node gPool1p48_pool48_part_0296
    gPool1p48_pool48_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0299 : BasePool := (.node gPool1p48_pool48_part_0295
    gPool1p48_pool48_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0300 : BasePool := (.node gPool1p48_pool48_part_0292
    gPool1p48_pool48_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0301 : BasePool := (.leaf ⟨((-1615, 4522, 646), (1330,
    1121,
    -4522), (-4370, -1330, -1615)), 4, 5,
    4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0302 : BasePool := (.leaf ⟨((1955, -340, 4420), (-340,
    4805,
    520), (-4420, -520, 1915)), 2, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0303 : BasePool := (.node gPool1p48_pool48_part_0301
    gPool1p48_pool48_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0304 : BasePool := (.leaf ⟨((3155, 1400, 3400), (-3400,
    -595, 3400), (1400, -4600, 595)), 2, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0305 : BasePool := (.leaf ⟨((2333, 2180, 3644), (-140,
    4195,
    -2420), (-4244, 1060, 2083)), 1, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0306 : BasePool := (.node gPool1p48_pool48_part_0304
    gPool1p48_pool48_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0307 : BasePool := (.node gPool1p48_pool48_part_0303
    gPool1p48_pool48_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0308 : BasePool := (.leaf ⟨((2395, 1120, 4060), (3584,
    -2995, -1288), (2212, 3640, -2309)), 1, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0309 : BasePool := (.leaf ⟨((901, -2180, -4232), (3332,
    3365, -1024), (3400, -2720, 2125)), 1, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0310 : BasePool := (.node gPool1p48_pool48_part_0308
    gPool1p48_pool48_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0311 : BasePool := (.leaf ⟨((2333, -3244, -2740), (-1244,
    2467, -3980), (4060, 2620, 355)), 1, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0312 : BasePool := (.leaf ⟨((-4067, -2444, -980), (-2044,
    4067, -1660), (1660, -980, -4445)), 1, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0313 : BasePool := (.node gPool1p48_pool48_part_0311
    gPool1p48_pool48_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0314 : BasePool := (.node gPool1p48_pool48_part_0310
    gPool1p48_pool48_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0315 : BasePool := (.node gPool1p48_pool48_part_0307
    gPool1p48_pool48_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0316 : BasePool := (.node gPool1p48_pool48_part_0300
    gPool1p48_pool48_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0317 : BasePool := (.node gPool1p48_pool48_part_0285
    gPool1p48_pool48_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0318 : BasePool := (.leaf ⟨((-355, 4532, 1676), (-1540,
    -1699, 4268), (4580, -220,
    1565)), 1, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0319 : BasePool := (.leaf ⟨((1565, 1676, 4268), (4580,
    -355,
    -1540), (-220, 4532, -1699)),
    1, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0320 : BasePool := (.node gPool1p48_pool48_part_0318
    gPool1p48_pool48_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0321 : BasePool := (.leaf ⟨((2915, -3868, -124), (-3820,
    -2851, -868), (620, 620, -4765)),
    1, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0322 : BasePool := (.leaf ⟨((805, 4720, -740), (-1360,
    -493,
    -4624), (-4580, 976, 1243)), 1, 5, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0323 : BasePool := (.node gPool1p48_pool48_part_0321
    gPool1p48_pool48_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0324 : BasePool := (.node gPool1p48_pool48_part_0320
    gPool1p48_pool48_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0325 : BasePool := (.leaf ⟨((-2395, -2212, 3584), (-4060,
    2309, -1288), (-1120, -3640,
    -2995)), 1, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0326 : BasePool := (.leaf ⟨((1565, -3796, -2572), (-1220,
    2275, -4100), (4420, 1972,
    -221)), 1, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0327 : BasePool := (.node gPool1p48_pool48_part_0325
    gPool1p48_pool48_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0328 : BasePool := (.leaf ⟨((1445, -1360, -4420), (880,
    4627, -1136), (4540, -464,
    1627)), 1, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0329 : BasePool := (.leaf ⟨((-1115, 4708, 256), (-4580,
    -1019, -1208), (-1120, -520,
    4685)), 1, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0330 : BasePool := (.node gPool1p48_pool48_part_0328
    gPool1p48_pool48_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0331 : BasePool := (.node gPool1p48_pool48_part_0327
    gPool1p48_pool48_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0332 : BasePool := (.node gPool1p48_pool48_part_0324
    gPool1p48_pool48_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0333 : BasePool := (.leaf ⟨((-4195, -2284, 812), (-2180,
    2845,
    -3260), (1060, -3188, -3491)), 1, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0334 : BasePool := (.leaf ⟨((1925, -3652, 2536), (-4100,
    -389,
    2552), (-1720, -3160, -3245)), 2, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0335 : BasePool := (.node gPool1p48_pool48_part_0333
    gPool1p48_pool48_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0336 : BasePool := (.leaf ⟨((-355, -3652, -3164), (-2740,
    -2461, 3148), (-3980, 2020, -1885)), 2, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0337 : BasePool := (.leaf ⟨((1445, 3428, -3104), (-3740,
    2779, 1328), (2720, 2000, 3475)), 2, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0338 : BasePool := (.node gPool1p48_pool48_part_0336
    gPool1p48_pool48_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0339 : BasePool := (.node gPool1p48_pool48_part_0335
    gPool1p48_pool48_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0340 : BasePool := (.leaf ⟨((-1955, -3860,
    2180), (-3740, 157, -3076), (2380, -2924, -3043)), 2, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0341 : BasePool := (.leaf ⟨((2125, -3400,
    -2720), (-2168, -3451, 2620), (-3776, 68, -3035)), 3, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0342 : BasePool := (.node gPool1p48_pool48_part_0340
    gPool1p48_pool48_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0343 : BasePool := (.leaf ⟨((4205, 880,
    2240), (2320, -283, -4244), (-640, 4756, -667)), 3, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0344 : BasePool := (.leaf ⟨((2765, 3544, 1808),
    (-3880, 1915, 2180), (880, -2692, 3931)), 3, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0345 : BasePool := (.node gPool1p48_pool48_part_0343
    gPool1p48_pool48_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0346 : BasePool := (.node gPool1p48_pool48_part_0342
    gPool1p48_pool48_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0347 : BasePool := (.node gPool1p48_pool48_part_0339
    gPool1p48_pool48_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0348 : BasePool := (.node gPool1p48_pool48_part_0332
    gPool1p48_pool48_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0349 : BasePool := (.leaf ⟨((-3995, -2608, 844), (1360,
    -3181, -3392), (2380, -2560, 3355)), 3, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0350 : BasePool := (.leaf ⟨((1019, -4580, -1208), (4708,
    1115, -256), (520, -1120, 4685)), 4, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0351 : BasePool := (.node gPool1p48_pool48_part_0349
    gPool1p48_pool48_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0352 : BasePool := (.leaf ⟨((-2587, 4000, -884), (-320,
    845,
    4760), (4084, 2600, -187)), 4, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0353 : BasePool := (.leaf ⟨((901,
    -4420, -1768), (-3068, -1915, 3224), (-3640, 520, -3155)), 4, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0354 : BasePool := (.node gPool1p48_pool48_part_0352
    gPool1p48_pool48_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0355 : BasePool := (.node gPool1p48_pool48_part_0351
    gPool1p48_pool48_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0356 : BasePool := (.leaf ⟨((-4475, -1720, -700), (136,
    -2125, 4352), (-1852, 4000, 2011)), 4, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0357 : BasePool := (.leaf ⟨((-763, 4600, -1316), (4760,
    595,
    -680), (-484, -1400, -4613)), 4, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0358 : BasePool := (.node gPool1p48_pool48_part_0356
    gPool1p48_pool48_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0359 : BasePool := (.leaf ⟨((2053, 3896, -2020), (-2296,
    -947, -4160), (-3740, 2720, 1445)), 4, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0360 : BasePool := (.leaf ⟨((3461, 2152, 2620), (2840,
    205,
    -3920), (-1852, 4336, -1115)), 4, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0361 : BasePool := (.node gPool1p48_pool48_part_0359
    gPool1p48_pool48_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0362 : BasePool := (.node gPool1p48_pool48_part_0358
    gPool1p48_pool48_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0363 : BasePool := (.node gPool1p48_pool48_part_0355
    gPool1p48_pool48_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0364 : BasePool := (.leaf ⟨((3035, -3776, -68), (-2720,
    -2125, -3400), (2620, 2168, -3451)), 4, 5,
    1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0365 : BasePool := (.leaf ⟨((485, -4652, 1264), (-980,
    -1339, -4552), (4720, 200, -1075)), 4, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0366 : BasePool := (.node gPool1p48_pool48_part_0364
    gPool1p48_pool48_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0367 : BasePool := (.leaf ⟨((-35, -4612, 1484), (2380,
    -1309, -4012), (4220, 700, 2275)), 4, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0368 : BasePool := (.leaf ⟨((805, -4720, 740), (1360,
    -493,
    -4624), (4580, 976, 1243)), 4, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0369 : BasePool := (.node gPool1p48_pool48_part_0367
    gPool1p48_pool48_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0370 : BasePool := (.node gPool1p48_pool48_part_0366
    gPool1p48_pool48_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0371 : BasePool := (.leaf ⟨((485, -2516, -4112), (-980,
    3995, -2560), (4720, 1088, -109)), 4, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0372 : BasePool := (.leaf ⟨((-1115, -4708, -256), (4580,
    -1019, -1208), (1120, -520, 4685)), 4, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0373 : BasePool := (.node gPool1p48_pool48_part_0371
    gPool1p48_pool48_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0374 : BasePool := (.leaf ⟨((845, 4480, -1640), (4000,
    -1573, -2236), (-2600, -964, -3973)), 4, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0375 : BasePool := (.leaf ⟨((1445, 1360, 4420), (-880,
    4627,
    -1136), (-4540, -464, 1627)), 4, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0376 : BasePool := (.node gPool1p48_pool48_part_0374
    gPool1p48_pool48_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0377 : BasePool := (.node gPool1p48_pool48_part_0373
    gPool1p48_pool48_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0378 : BasePool := (.node gPool1p48_pool48_part_0370
    gPool1p48_pool48_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0379 : BasePool := (.node gPool1p48_pool48_part_0363
    gPool1p48_pool48_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0380 : BasePool := (.node gPool1p48_pool48_part_0348
    gPool1p48_pool48_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0381 : BasePool := (.node gPool1p48_pool48_part_0317
    gPool1p48_pool48_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0382 : BasePool := (.leaf ⟨((-35, -4804, -628), (1580,
    -605,
    4540),
    (-4580, -172, 1571)), 4, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0383 : BasePool := (.leaf ⟨((2245, -3628, -2296), (3860,
    571, 2872), (-1880,
    -3160, 3155)), 4, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0384 : BasePool := (.node gPool1p48_pool48_part_0382
    gPool1p48_pool48_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0385 : BasePool := (.leaf ⟨((3355, 368, 3476), (-1360,
    -4301, 1768), (3220,
    -2200, -2875)), 4, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0386 : BasePool := (.leaf ⟨((-3995, -844, -2608), (-2380,
    3355, 2560), (1360,
    3392, -3181)), 4, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0387 : BasePool := (.node gPool1p48_pool48_part_0385
    gPool1p48_pool48_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0388 : BasePool := (.node gPool1p48_pool48_part_0384
    gPool1p48_pool48_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0389 : BasePool := (.leaf ⟨((2693, 2600, 3076), (-3640,
    3155, 520),
    (-1724, -2600, 3707)), 2, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0390 : BasePool := (.leaf ⟨((485, -3980, -2720), (-2956,
    -2405, 2992),
    (-3808, 1360, -2669)), 4, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0391 : BasePool := (.node gPool1p48_pool48_part_0389
    gPool1p48_pool48_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0392 : BasePool := (.leaf ⟨((-2483, -4000, -1144), (4160,
    -2405,
    -620), (-56, -1300, 4667)), 4, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0393 : BasePool := (.leaf ⟨((1627, 4540, 464), (-4420,
    1445,
    1360),
    (1136, -880, 4627)), 2, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0394 : BasePool := (.node gPool1p48_pool48_part_0392
    gPool1p48_pool48_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0395 : BasePool := (.node gPool1p48_pool48_part_0391
    gPool1p48_pool48_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0396 : BasePool := (.node gPool1p48_pool48_part_0388
    gPool1p48_pool48_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0397 : BasePool := (.leaf ⟨((-1377, 3150, 3414),
    (714, -3375, 3402), (4590, 1470, 495)), 0, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0398 : BasePool := (.leaf ⟨((3299, -3532, 340), (1220,
    1565, 4420), (-3332, -2924, 1955)), 2, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0399 : BasePool := (.node gPool1p48_pool48_part_0397
    gPool1p48_pool48_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0400 : BasePool := (.leaf ⟨((-37, 4420, 1984), (-3260,
    1445, -3280), (-3584, -1360, 2963)), 4, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0401 : BasePool := (.leaf ⟨((2395, 3920, -1540), (-2576,
    2765,
    3032), (3332, -680, 3451)), 4, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0402 : BasePool := (.node gPool1p48_pool48_part_0400
    gPool1p48_pool48_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0403 : BasePool := (.node gPool1p48_pool48_part_0399
    gPool1p48_pool48_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0404 : BasePool := (.leaf ⟨((1445, -640, -4580), (-2720,
    3763, -1384), (3740, 2984, 763)), 2, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0405 : BasePool := (.leaf ⟨((275, -2720, 4000), (-4576,
    -1445,
    -668), (1568, -3740, -2651)), 4, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0406 : BasePool := (.node gPool1p48_pool48_part_0404
    gPool1p48_pool48_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0407 : BasePool := (.leaf ⟨((-3931, -2180, -1808), (2692,
    -1915, -3544), (880, -3880, 2765)), 4, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0408 : BasePool := (.leaf ⟨((-2909, 3740, -1012), (-1012,
    -1955, -4316), (-3740, -2380, 1955)), 4, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0409 : BasePool := (.node gPool1p48_pool48_part_0407
    gPool1p48_pool48_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0410 : BasePool := (.node gPool1p48_pool48_part_0406
    gPool1p48_pool48_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0411 : BasePool := (.node gPool1p48_pool48_part_0403
    gPool1p48_pool48_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0412 : BasePool := (.node gPool1p48_pool48_part_0396
    gPool1p48_pool48_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0413 : BasePool := (.leaf ⟨((-2125, -4280, -800), (-136,
    955, -4748), (4352, -2060, -539)), 4, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0414 : BasePool := (.leaf ⟨((-2509, 3440, -2312), (-4112,
    -2405, 884), (-520, 2420, 4165)), 2, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0415 : BasePool := (.node gPool1p48_pool48_part_0413
    gPool1p48_pool48_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0416 : BasePool := (.leaf ⟨((-3035, 2620, 2720), (3644,
    1115, 2992), (992, 3920, -2669)), 2, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0417 : BasePool := (.leaf ⟨((-955,
    4520, -1460), (-4280, -173, 2264), (2060, 1736, 4027)), 2, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0418 : BasePool := (.node gPool1p48_pool48_part_0416
    gPool1p48_pool48_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0419 : BasePool := (.node gPool1p48_pool48_part_0415
    gPool1p48_pool48_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0420 : BasePool := (.leaf ⟨((-4655, 950, 950), (-190,
    -3857,
    2926), (1330, 2774, 3743)), 4, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0421 : BasePool := (.leaf ⟨((-3763,
    2984, -640), (-1384, -763, 4580), (2720, 3740, 1445)), 1, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0422 : BasePool := (.node gPool1p48_pool48_part_0420
    gPool1p48_pool48_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0423 : BasePool := (.leaf ⟨((2669,
    -592, -4000), (-1360, -4645, -220), (-3808, 1244, -2725)), 1, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0424 : BasePool := (.leaf ⟨((-563, 4784,
    520), (4784, 613, -460), (-520, 460, -4795)), 3, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0425 : BasePool := (.node gPool1p48_pool48_part_0423
    gPool1p48_pool48_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0426 : BasePool := (.node gPool1p48_pool48_part_0422
    gPool1p48_pool48_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0427 : BasePool := (.node gPool1p48_pool48_part_0419
    gPool1p48_pool48_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0428 : BasePool := (.leaf ⟨((-3355, 2380, 2560), (844,
    3995,
    -2608), (-3392, -1360, -3181)), 4, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0429 : BasePool := (.leaf ⟨((-2309, -3640, -2212),
    (-1288,
    2995, -3584), (4060, -1120, -2395)), 4, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0430 : BasePool := (.node gPool1p48_pool48_part_0428
    gPool1p48_pool48_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0431 : BasePool := (.leaf ⟨((2669, 4000, 592), (3808,
    -2725,
    1244), (1360, -220, -4645)), 4, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0432 : BasePool := (.leaf ⟨((187, -4216, -2380), (3784,
    1613, -2560), (3020, -1760, 3355)), 4, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0433 : BasePool := (.node gPool1p48_pool48_part_0431
    gPool1p48_pool48_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0434 : BasePool := (.node gPool1p48_pool48_part_0430
    gPool1p48_pool48_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0435 : BasePool := (.leaf ⟨((2817, 3006, -2550), (3930,
    -2385, 1530), (-306, -2958, -3825)), 0, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0436 : BasePool := (.leaf ⟨((-2725, -3280, -2300),
    (-2224,
    -1075, 4168), (-3332, 3400, -901)), 2, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0437 : BasePool := (.node gPool1p48_pool48_part_0435
    gPool1p48_pool48_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0438 : BasePool := (.leaf ⟨((-35, 4012, -2716), (-4220,
    1309, 1988), (2380, 2380, 3485)), 2, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0439 : BasePool := (.leaf ⟨((-955, -4660, -920), (2740,
    -1307, 3776), (-3880, 224, 2893)), 2, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0440 : BasePool := (.node gPool1p48_pool48_part_0438
    gPool1p48_pool48_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0441 : BasePool := (.node gPool1p48_pool48_part_0437
    gPool1p48_pool48_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0442 : BasePool := (.node gPool1p48_pool48_part_0434
    gPool1p48_pool48_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0443 : BasePool := (.node gPool1p48_pool48_part_0427
    gPool1p48_pool48_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0444 : BasePool := (.node gPool1p48_pool48_part_0412
    gPool1p48_pool48_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0445 : BasePool := (.leaf ⟨((1285, -3112, 3484), (4520,
    1741, -112), (-1180,
    3280, 3365)), 3, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0446 : BasePool := (.leaf ⟨((2075, -4364, -352), (1780,
    485,
    4480), (-4000, -2048,
    1811)), 3, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0447 : BasePool := (.node gPool1p48_pool48_part_0445
    gPool1p48_pool48_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0448 : BasePool := (.leaf ⟨((-1075, 2224, -4168), (3280,
    -2725, -2300), (-3400,
    -3332, -901)), 3, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0449 : BasePool := (.leaf ⟨((1445, 2236, -4048), (4420,
    -1915, 520), (-1360, -3848,
    -2611)), 3, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0450 : BasePool := (.node gPool1p48_pool48_part_0448
    gPool1p48_pool48_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0451 : BasePool := (.node gPool1p48_pool48_part_0447
    gPool1p48_pool48_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0452 : BasePool := (.leaf ⟨((-1307, -2740, 3776), (4660,
    -955, 920), (224,
    3880, 2893)), 4, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0453 : BasePool := (.leaf ⟨((3461, 2620, 2152), (-1852,
    -1115, 4336), (2840, -3920,
    205)), 4, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0454 : BasePool := (.node gPool1p48_pool48_part_0452
    gPool1p48_pool48_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0455 : BasePool := (.leaf ⟨((-3923, -136, 2840), (2264,
    -3077, 2980), (1720, 3740,
    2555)), 4, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0456 : BasePool := (.leaf ⟨((-851, -3832, 2840), (2200,
    -2875, -3220), (4232, 724, 2245)),
    4, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0457 : BasePool := (.node gPool1p48_pool48_part_0455
    gPool1p48_pool48_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0458 : BasePool := (.node gPool1p48_pool48_part_0454
    gPool1p48_pool48_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0459 : BasePool := (.node gPool1p48_pool48_part_0451
    gPool1p48_pool48_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0460 : BasePool := (.leaf ⟨((-1115, 3644, -2992), (2620,
    3035, 2720),
    (3920, -992, -2669)), 4, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0461 : BasePool := (.leaf ⟨((-1243, 4624, -740), (-976,
    493,
    4720), (4580,
    1360, 805)), 4, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0462 : BasePool := (.node gPool1p48_pool48_part_0460
    gPool1p48_pool48_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0463 : BasePool := (.leaf ⟨((2527, 2014, -3610), (3914,
    -2527, 1330), (-1330,
    -3610, -2945)), 2, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0464 : BasePool := (.leaf ⟨((4165, 1496, 1972), (-1720,
    4525, 200), (-1780, -872,
    4421)), 3, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0465 : BasePool := (.node gPool1p48_pool48_part_0463
    gPool1p48_pool48_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0466 : BasePool := (.node gPool1p48_pool48_part_0462
    gPool1p48_pool48_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0467 : BasePool := (.leaf ⟨((-595, -2840, -3880), (-3400,
    3013, -1684),
    (3400, 2516, -2363)), 3, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0468 : BasePool := (.leaf ⟨((1445, -3104, 3428), (2720,
    3475, 2000), (-3740,
    1328, 2779)), 3, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0469 : BasePool := (.node gPool1p48_pool48_part_0467
    gPool1p48_pool48_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0470 : BasePool := (.leaf ⟨((-3875, -2300, -1780), (2188,
    -4259, 740),
    (-1916, -212, 4445)), 2, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0471 : BasePool := (.leaf ⟨((925, -3220, 3500), (-4676,
    35,
    1268), (-868,
    -3620, -3101)), 4, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0472 : BasePool := (.node gPool1p48_pool48_part_0470
    gPool1p48_pool48_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0473 : BasePool := (.node gPool1p48_pool48_part_0469
    gPool1p48_pool48_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0474 : BasePool := (.node gPool1p48_pool48_part_0466
    gPool1p48_pool48_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0475 : BasePool := (.node gPool1p48_pool48_part_0459
    gPool1p48_pool48_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0476 : BasePool := (.leaf ⟨((-1955, 3860, -2180),
    (3740, 157, -3076), (-2380, -2924, -3043)), 3, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0477 : BasePool := (.leaf ⟨((731, -4400, -1892),
    (-2992, 1075, -3656), (3740, 1720, -2555)), 4, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0478 : BasePool := (.node gPool1p48_pool48_part_0476
    gPool1p48_pool48_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0479 : BasePool := (.leaf ⟨((-4061, -2380,
    1148), (-1148, 3485, 3164), (-2380, 2380, -3485)), 4, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0480 : BasePool := (.leaf ⟨((-955, -1460, -4520),
    (2060, 4027, -1736), (4280, -2264, -173)), 4, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0481 : BasePool := (.node gPool1p48_pool48_part_0479
    gPool1p48_pool48_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0482 : BasePool := (.node gPool1p48_pool48_part_0478
    gPool1p48_pool48_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0483 : BasePool := (.leaf ⟨((3365, 2720,
    -2180), (-1024, -2125, -4232), (-3332, 3400, -901)), 2, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0484 : BasePool := (.leaf ⟨((3013, -3400,
    1684), (-2840, -595, 3880), (-2516, -3400, -2363)), 3, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0485 : BasePool := (.node gPool1p48_pool48_part_0483
    gPool1p48_pool48_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0486 : BasePool := (.leaf ⟨((157,
    -3700, 3124), (2180, 2845, 3260), (-4324, 1300, 1757)), 3, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0487 : BasePool := (.leaf ⟨((-1915, -3848,
    -2236), (-520, 2611, -4048), (4420, -1360, -1445)), 3, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0488 : BasePool := (.node gPool1p48_pool48_part_0486
    gPool1p48_pool48_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0489 : BasePool := (.node gPool1p48_pool48_part_0485
    gPool1p48_pool48_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0490 : BasePool := (.node gPool1p48_pool48_part_0482
    gPool1p48_pool48_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0491 : BasePool := (.leaf ⟨((-1339, -200, -4652), (4552,
    -1075, -1264), (-980, -4720, 485)), 4, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0492 : BasePool := (.leaf ⟨((-3421, -140, -3428), (1628,
    4195, -1796), (3020, -2420, -2915)), 4, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0493 : BasePool := (.node gPool1p48_pool48_part_0491
    gPool1p48_pool48_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0494 : BasePool := (.leaf ⟨((-4699, 1180, -32), (868,
    3365,
    -3376), (-800, -3280, -3475)), 4, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0495 : BasePool := (.leaf ⟨((2765, 3880, 880), (2728,
    -2629,
    3020), (2896, -1228, -3685)), 4, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0496 : BasePool := (.node gPool1p48_pool48_part_0494
    gPool1p48_pool48_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0497 : BasePool := (.node gPool1p48_pool48_part_0493
    gPool1p48_pool48_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0498 : BasePool := (.leaf ⟨((2725, 2300, -3280), (-3068,
    3749, 80), (2576, 2032, 3565)), 4, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0499 : BasePool := (.leaf ⟨((-901, -4232, -2180), (3400,
    -2125, 2720), (-3332, -1024, 3365)), 4, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0500 : BasePool := (.node gPool1p48_pool48_part_0498
    gPool1p48_pool48_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0501 : BasePool := (.leaf ⟨((5, -4004, 2728), (220,
    -2725,
    -4000), (4840, 128, 179)), 4, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0502 : BasePool := (.leaf ⟨((-2875, -3692, -1256),
    (-3500,
    3131, -1192), (1720, 200, -4525)), 4, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0503 : BasePool := (.node gPool1p48_pool48_part_0501
    gPool1p48_pool48_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0504 : BasePool := (.node gPool1p48_pool48_part_0500
    gPool1p48_pool48_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0505 : BasePool := (.node gPool1p48_pool48_part_0497
    gPool1p48_pool48_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0506 : BasePool := (.node gPool1p48_pool48_part_0490
    gPool1p48_pool48_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0507 : BasePool := (.node gPool1p48_pool48_part_0475
    gPool1p48_pool48_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0508 : BasePool := (.node gPool1p48_pool48_part_0444
    gPool1p48_pool48_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0509 : BasePool := (.node gPool1p48_pool48_part_0381
    gPool1p48_pool48_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p48_pool48_part_0510 : BasePool := (.node gPool1p48_pool48_part_0254
    gPool1p48_pool48_part_0509)

/-- Generated certificate root. -/
noncomputable def pool48 : BasePool := gPool1p48_pool48_part_0510

theorem pool48_ok : poolValid 17 19 dirs17 dirs19 pool48 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
