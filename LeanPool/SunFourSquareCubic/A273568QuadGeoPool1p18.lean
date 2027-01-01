/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p18 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool18` for the quad geo pool1p18 case. -/
noncomputable abbrev gPool1p18_pool18_part_0000 : BasePool := (.leaf ⟨((-849, -4770, 18), (-1530,
    255,
    -4590), (4518, -810, -1551)), 0, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0001 : BasePool := (.leaf ⟨((1521, 2310, -3978), (-450,
    -4095,
    -2550), (-4578, 1170, -1071)), 0, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0002 : BasePool := (.node gPool1p18_pool18_part_0000
    gPool1p18_pool18_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0003 : BasePool := (.leaf ⟨((1935, 2070, -3930), (2418,
    3105, 2826), (3726, -3090, 207)), 0, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0004 : BasePool := (.leaf ⟨((-879, 3222, -3510), (-1278,
    3279,
    3330), (4590, 1530, 255)), 0, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0005 : BasePool := (.node gPool1p18_pool18_part_0003
    gPool1p18_pool18_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0006 : BasePool := (.node gPool1p18_pool18_part_0002
    gPool1p18_pool18_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0007 : BasePool := (.leaf ⟨((-495, -1998, 4386), (3930,
    2385, 1530), (-2790, 3714, 1377)), 0, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0008 : BasePool := (.leaf ⟨((-2655, 3150, 2550), (2310,
    3681,
    -2142), (-3330, 42, -3519)), 0, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0009 : BasePool := (.node gPool1p18_pool18_part_0007
    gPool1p18_pool18_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0010 : BasePool := (.leaf ⟨((945, 4146, -2322), (4410,
    -1647,
    -1146), (-1770, -1890, -4095)), 0, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0011 : BasePool := (.leaf ⟨((945, 2934, -3738), (-3390,
    3087,
    1566), (3330, 2310, 2655)), 0, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0012 : BasePool := (.node gPool1p18_pool18_part_0010
    gPool1p18_pool18_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0013 : BasePool := (.node gPool1p18_pool18_part_0009
    gPool1p18_pool18_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0014 : BasePool := (.node gPool1p18_pool18_part_0006
    gPool1p18_pool18_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0015 : BasePool := (.leaf ⟨((2385, -3582,
    -2226), (-4170, -2385, -630), (-630, 2226, -4257)), 0, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0016 : BasePool := (.leaf ⟨((-495, 2790,
    -3930), (690, 3951, 2718), (4770, -282, -801)), 0, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0017 : BasePool := (.node gPool1p18_pool18_part_0015
    gPool1p18_pool18_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0018 : BasePool := (.leaf ⟨((-4095, 2310,
    -1170), (-450, 1521, 4578), (2550, 3978, -1071)), 0, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0019 : BasePool := (.leaf ⟨((-2655, -3930, 990),
    (-4050, 2529, -822), (150, -1278, -4671)), 0, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0020 : BasePool := (.node gPool1p18_pool18_part_0018
    gPool1p18_pool18_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0021 : BasePool := (.node gPool1p18_pool18_part_0017
    gPool1p18_pool18_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0022 : BasePool := (.leaf ⟨((945,
    -3738, 2934), (-3330, -2655, -2310), (3390, -1566, -3087)), 0, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0023 : BasePool := (.leaf ⟨((-3299,
    -3332, 1220), (-340, 1955, 4420), (-3532, 2924, -1565)), 2, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0024 : BasePool := (.node gPool1p18_pool18_part_0022
    gPool1p18_pool18_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0025 : BasePool := (.leaf ⟨((563,
    -4216, 2320), (-4616, 187, 1460), (-1360, -2380, -3995)), 2, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0026 : BasePool := (.leaf ⟨((635, -4420,
    -1880), (4732, 901, -520), (824, -1768, 4435)), 2, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0027 : BasePool := (.node gPool1p18_pool18_part_0025
    gPool1p18_pool18_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0028 : BasePool := (.node gPool1p18_pool18_part_0024
    gPool1p18_pool18_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0029 : BasePool := (.node gPool1p18_pool18_part_0021
    gPool1p18_pool18_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0030 : BasePool := (.node gPool1p18_pool18_part_0014
    gPool1p18_pool18_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0031 : BasePool := (.leaf ⟨((-3859, 1088, -2720), (2240,
    3995, -1580), (1888, -2516, -3685)), 2, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0032 : BasePool := (.leaf ⟨((581, 4808, -140), (-4760,
    595,
    680), (692, 56, 4795)), 2, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0033 : BasePool := (.node gPool1p18_pool18_part_0031
    gPool1p18_pool18_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0034 : BasePool := (.leaf ⟨((3355, -1760, 3020), (-1568,
    -4499, -880), (3124, -368, -3685)), 2, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0035 : BasePool := (.leaf ⟨((-221, 1972, -4420), (4420,
    1885, 620), (1972, -4004, -1885)), 2, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0036 : BasePool := (.node gPool1p18_pool18_part_0034
    gPool1p18_pool18_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0037 : BasePool := (.node gPool1p18_pool18_part_0033
    gPool1p18_pool18_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0038 : BasePool := (.leaf ⟨((901, 4168, 2300), (3400,
    1075,
    -3280), (-3332, 2224, -2725)), 2, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0039 : BasePool := (.leaf ⟨((1075, 3280, -3400), (2224,
    2725, 3332), (4168, -2300, -901)), 2, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0040 : BasePool := (.node gPool1p18_pool18_part_0038
    gPool1p18_pool18_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0041 : BasePool := (.leaf ⟨((2747, 2840, -2804), (-3560,
    205, -3280), (-1804, 3920, 2203)), 2, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0042 : BasePool := (.leaf ⟨((1379,
    4580, 772), (3628, -1565, 2804), (2900, -220, -3875)), 2, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0043 : BasePool := (.node gPool1p18_pool18_part_0041
    gPool1p18_pool18_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0044 : BasePool := (.node gPool1p18_pool18_part_0040
    gPool1p18_pool18_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0045 : BasePool := (.node gPool1p18_pool18_part_0037
    gPool1p18_pool18_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0046 : BasePool := (.leaf ⟨((3421, -3020, 1628), (-3428,
    -2915, 1796), (-140, -2420, -4195)), 2, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0047 : BasePool := (.leaf ⟨((1925, 4220, -1400), (-3836,
    805, -2848), (-2248, 2240, 3661)), 2, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0048 : BasePool := (.node gPool1p18_pool18_part_0046
    gPool1p18_pool18_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0049 : BasePool := (.leaf ⟨((-667, -3700, -3056), (-2420,
    -2405, 3440), (-4144, 2000, -1517)), 2, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0050 : BasePool := (.leaf ⟨((-3643, 1580, 2776), (340,
    -3995, 2720), (3176, 2240, 2893)), 2, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0051 : BasePool := (.node gPool1p18_pool18_part_0049
    gPool1p18_pool18_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0052 : BasePool := (.node gPool1p18_pool18_part_0048
    gPool1p18_pool18_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0053 : BasePool := (.leaf ⟨((3451, -3260, 968), (68,
    1445,
    4624), (-3400, -3280, 1075)), 2, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0054 : BasePool := (.leaf ⟨((-3685, 1580, -2720), (-2516,
    -3995, 1088), (-1888, 2240, 3859)), 2, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0055 : BasePool := (.node gPool1p18_pool18_part_0053
    gPool1p18_pool18_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0056 : BasePool := (.leaf ⟨((4261, -2180, 752), (1148,
    635,
    -4664), (2000, 4280, 1075)), 2, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0057 : BasePool := (.leaf ⟨((2275, -1220, 4100), (2956,
    3805, -508), (-3092, 2740, 2531)), 2, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0058 : BasePool := (.node gPool1p18_pool18_part_0056
    gPool1p18_pool18_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0059 : BasePool := (.node gPool1p18_pool18_part_0055
    gPool1p18_pool18_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0060 : BasePool := (.node gPool1p18_pool18_part_0052
    gPool1p18_pool18_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0061 : BasePool := (.node gPool1p18_pool18_part_0045
    gPool1p18_pool18_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0062 : BasePool := (.node gPool1p18_pool18_part_0030
    gPool1p18_pool18_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0063 : BasePool := (.leaf ⟨((-2555, 2980, 2840), (604,
    -3035, 3728), (4072,
    2320, 1229)), 2, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0064 : BasePool := (.leaf ⟨((-1477, -3640, 2836), (3080,
    -2995, -2240), (3436, 1120,
    3227)), 2, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0065 : BasePool := (.node gPool1p18_pool18_part_0063
    gPool1p18_pool18_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0066 : BasePool := (.leaf ⟨((3043, -1460, 3476), (3740,
    605,
    -3020), (476, 4580,
    1507)), 2, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0067 : BasePool := (.leaf ⟨((-763, 2984, -3740), (1384,
    3763, 2720), (4580, -640, -1445)),
    2, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0068 : BasePool := (.node gPool1p18_pool18_part_0066
    gPool1p18_pool18_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0069 : BasePool := (.node gPool1p18_pool18_part_0065
    gPool1p18_pool18_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0070 : BasePool := (.leaf ⟨((2149, -3632, -2380), (-3920,
    -2765, 680), (-1868, 1624,
    -4165)), 2, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0071 : BasePool := (.leaf ⟨((-349, 3332, -3500), (980,
    3485,
    3220), (4732, -476, -925)),
    2, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0072 : BasePool := (.node gPool1p18_pool18_part_0070
    gPool1p18_pool18_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0073 : BasePool := (.leaf ⟨((-2083, 4244, 1060), (3644,
    2333, -2180), (-2420, -140, -4195)),
    2, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0074 : BasePool := (.leaf ⟨((1741, 3112, -3280), (-4520,
    1285, -1180), (112, 3484, 3365)), 2, 4, 8,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0075 : BasePool := (.node gPool1p18_pool18_part_0073
    gPool1p18_pool18_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0076 : BasePool := (.node gPool1p18_pool18_part_0072
    gPool1p18_pool18_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0077 : BasePool := (.node gPool1p18_pool18_part_0069
    gPool1p18_pool18_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0078 : BasePool := (.leaf ⟨((-3749, 2032, 2300), (80,
    -3565,
    3280), (3068, 2576,
    2725)), 2, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0079 : BasePool := (.leaf ⟨((901, -68, 4760), (-1340,
    4645,
    320), (-4568, -1376, 845)), 2,
    4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0080 : BasePool := (.node gPool1p18_pool18_part_0078
    gPool1p18_pool18_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0081 : BasePool := (.leaf ⟨((-2587, -4084, -320), (884,
    -187, -4760), (4000, -2600, 845)), 2,
    4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0082 : BasePool := (.leaf ⟨((1565, 4580, 220), (-3628,
    1379,
    -2900), (-2804, 772, 3875)), 2, 4, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0083 : BasePool := (.node gPool1p18_pool18_part_0081
    gPool1p18_pool18_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0084 : BasePool := (.node gPool1p18_pool18_part_0080
    gPool1p18_pool18_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0085 : BasePool := (.leaf ⟨((-3995, 2560, 980), (1088,
    -109,
    4720), (2516, 4112, -485)), 2,
    4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0086 : BasePool := (.leaf ⟨((901, -3068, -3640), (-4420,
    -1915, 520), (-1768, 3224, -3155)), 2, 4, 17,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0087 : BasePool := (.node gPool1p18_pool18_part_0085
    gPool1p18_pool18_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0088 : BasePool := (.leaf ⟨((4165, -2420, -520), (-1972,
    -2629, -3560), (1496, 3272, -3245)), 2, 4,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0089 : BasePool := (.leaf ⟨((5, 3740, -3080), (-220,
    3077,
    3736), (4840, 136, 173)), 2, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0090 : BasePool := (.node gPool1p18_pool18_part_0088
    gPool1p18_pool18_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0091 : BasePool := (.node gPool1p18_pool18_part_0087
    gPool1p18_pool18_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0092 : BasePool := (.node gPool1p18_pool18_part_0084
    gPool1p18_pool18_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0093 : BasePool := (.node gPool1p18_pool18_part_0077
    gPool1p18_pool18_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0094 : BasePool := (.leaf ⟨((2725, -3068, 2576), (-2300,
    -3749, -2032), (3280, -80,
    -3565)), 2, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0095 : BasePool := (.leaf ⟨((-4315, 1052, 1936), (2020,
    3589, 2552), (-880, 3080, -3635)),
    2, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0096 : BasePool := (.node gPool1p18_pool18_part_0094
    gPool1p18_pool18_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0097 : BasePool := (.leaf ⟨((2405, -3700, -2000), (-2420,
    667, -4144), (3440, 3056, -1517)),
    2, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0098 : BasePool := (.leaf ⟨((-805, -2032, 4324), (-1360,
    4301, 1768), (-4580, -920, -1285)), 2, 5,
    10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0099 : BasePool := (.node gPool1p18_pool18_part_0097
    gPool1p18_pool18_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0100 : BasePool := (.node gPool1p18_pool18_part_0096
    gPool1p18_pool18_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0101 : BasePool := (.leaf ⟨((-35, 4804, -628), (-1580,
    -605,
    -4540), (-4580, 172,
    1571)), 2, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0102 : BasePool := (.leaf ⟨((-485, 1552, -4564), (-80,
    -4589, -1552), (-4820, -80, 485)),
    2, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0103 : BasePool := (.node gPool1p18_pool18_part_0101
    gPool1p18_pool18_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0104 : BasePool := (.leaf ⟨((-1955, -3332, 2924), (340,
    -3299, -3532), (4420, -1220,
    1565)), 2, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0105 : BasePool := (.leaf ⟨((-1955, 1780, -4060), (-4420,
    -1123, 1636), (-340, 4364,
    2077)), 2, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0106 : BasePool := (.node gPool1p18_pool18_part_0104
    gPool1p18_pool18_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0107 : BasePool := (.node gPool1p18_pool18_part_0103
    gPool1p18_pool18_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0108 : BasePool := (.node gPool1p18_pool18_part_0100
    gPool1p18_pool18_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0109 : BasePool := (.leaf ⟨((3485, -2716, -1988), (2380,
    -35,
    4220), (-2380, -4012, 1309)), 2, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0110 : BasePool := (.leaf ⟨((1445, 4580, 640), (-3740,
    763,
    2984),
    (2720, -1384, 3763)), 2, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0111 : BasePool := (.node gPool1p18_pool18_part_0109
    gPool1p18_pool18_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0112 : BasePool := (.leaf ⟨((595, 4600, 1400), (-680,
    1477,
    -4564),
    (-4760, 364, 827)), 2, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0113 : BasePool := (.leaf ⟨((-1955, -4148, -1564),
    (-3740,
    2461, -1852), (2380,
    460, -4195)), 2, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0114 : BasePool := (.node gPool1p18_pool18_part_0112
    gPool1p18_pool18_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0115 : BasePool := (.node gPool1p18_pool18_part_0111
    gPool1p18_pool18_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0116 : BasePool := (.leaf ⟨((485, 4112, -2516), (4720,
    109,
    1088),
    (980, -2560, -3995)), 2, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0117 : BasePool := (.leaf ⟨((805, -4580, -1360), (-740,
    1243, -4624), (4720,
    976, -493)), 2, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0118 : BasePool := (.node gPool1p18_pool18_part_0116
    gPool1p18_pool18_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0119 : BasePool := (.leaf ⟨((4525, -872, 1496), (200,
    4421,
    1972), (-1720,
    -1780, 4165)), 2, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0120 : BasePool := (.leaf ⟨((-605, 4660, -1180), (-4540,
    -163, 1684), (1580, 1316,
    4387)), 2, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0121 : BasePool := (.node gPool1p18_pool18_part_0119
    gPool1p18_pool18_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0122 : BasePool := (.node gPool1p18_pool18_part_0118
    gPool1p18_pool18_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0123 : BasePool := (.node gPool1p18_pool18_part_0115
    gPool1p18_pool18_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0124 : BasePool := (.node gPool1p18_pool18_part_0108
    gPool1p18_pool18_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0125 : BasePool := (.node gPool1p18_pool18_part_0093
    gPool1p18_pool18_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0126 : BasePool := (.node gPool1p18_pool18_part_0062
    gPool1p18_pool18_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0127 : BasePool := (.leaf ⟨((4205, -640,
    2320), (-2240, 667, 4244), (-880, -4756, 283)), 2, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0128 : BasePool := (.leaf ⟨((-955, 3176, 3532),
    (-4520, -1715, 320), (1460, -3232, 3301)), 2, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0129 : BasePool := (.node gPool1p18_pool18_part_0127
    gPool1p18_pool18_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0130 : BasePool := (.leaf ⟨((955, -2060, 4280),
    (-1460, 4027, 2264), (-4520, -1736, 173)), 2, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0131 : BasePool := (.leaf ⟨((2915, -3748, 964), (620,
    -739, -4748), (3820, 2980, 35)), 2, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0132 : BasePool := (.node gPool1p18_pool18_part_0130
    gPool1p18_pool18_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0133 : BasePool := (.node gPool1p18_pool18_part_0129
    gPool1p18_pool18_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0134 : BasePool := (.leaf ⟨((205, -2840, 3920),
    (-3560, -2747, -1804), (3280, -2804, -2203)), 2, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0135 : BasePool := (.leaf ⟨((485, 2048, -4364),
    (-4480, 1811, 352), (1780, 4000, 2075)), 2, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0136 : BasePool := (.node gPool1p18_pool18_part_0134
    gPool1p18_pool18_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0137 : BasePool := (.leaf ⟨((-4165, 1496, 1972),
    (-520, 3245, -3560), (-2420, -3272, -2629)), 2, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0138 : BasePool := (.leaf ⟨((-2875, 3896, 172),
    (-1720, -1075, -4400), (-3500, -2672, 2021)), 2, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0139 : BasePool := (.node gPool1p18_pool18_part_0137
    gPool1p18_pool18_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0140 : BasePool := (.node gPool1p18_pool18_part_0136
    gPool1p18_pool18_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0141 : BasePool := (.node gPool1p18_pool18_part_0133
    gPool1p18_pool18_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0142 : BasePool := (.leaf ⟨((-4165, 884, -2312), (2420,
    2405, -3440), (520, -4112, -2509)), 2, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0143 : BasePool := (.leaf ⟨((2125, 3208, -2944), (-3400,
    3269, 1108), (2720, 1580, 3685)), 2, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0144 : BasePool := (.node gPool1p18_pool18_part_0142
    gPool1p18_pool18_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0145 : BasePool := (.leaf ⟨((-349, -3332, 3500), (-980,
    3485, 3220), (-4732, -476, -925)), 3, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0146 : BasePool := (.leaf ⟨((-1507,
    -476, 4580), (3476, 3043, 1460), (-3020, 3740, -605)), 3, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0147 : BasePool := (.node gPool1p18_pool18_part_0145
    gPool1p18_pool18_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0148 : BasePool := (.node gPool1p18_pool18_part_0144
    gPool1p18_pool18_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0149 : BasePool := (.leaf ⟨((-1075, 3400, -3280), (-4168,
    901, 2300), (2224, 3332, 2725)), 3, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0150 : BasePool := (.leaf ⟨((1477,
    -4564, -680), (-364, -827, 4760), (-4600, -1400, -595)), 3, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0151 : BasePool := (.node gPool1p18_pool18_part_0149
    gPool1p18_pool18_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0152 : BasePool := (.leaf ⟨((-1915, 3880, 2180), (1592,
    -1619, 4280), (4156, 2408, -635)), 3, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0153 : BasePool := (.leaf ⟨((-35,
    -2980, 3820), (4748, 739, 620), (-964, 3748, 2915)), 3, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0154 : BasePool := (.node gPool1p18_pool18_part_0152
    gPool1p18_pool18_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0155 : BasePool := (.node gPool1p18_pool18_part_0151
    gPool1p18_pool18_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0156 : BasePool := (.node gPool1p18_pool18_part_0148
    gPool1p18_pool18_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0157 : BasePool := (.node gPool1p18_pool18_part_0141
    gPool1p18_pool18_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0158 : BasePool := (.leaf ⟨((-173, 1736, -4520), (-2264,
    -4027, -1460), (-4280, 2060, 955)), 3, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0159 : BasePool := (.leaf ⟨((3293, -3476, 740), (3076,
    3293,
    1780), (-1780, -740, 4445)), 3, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0160 : BasePool := (.node gPool1p18_pool18_part_0158
    gPool1p18_pool18_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0161 : BasePool := (.leaf ⟨((1019, -1208, 4580), (520,
    4685,
    1120), (-4708, 256, 1115)), 3, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0162 : BasePool := (.leaf ⟨((2893, 224, 3880), (3776,
    -1307,
    -2740), (920, 4660, -955)), 3, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0163 : BasePool := (.node gPool1p18_pool18_part_0161
    gPool1p18_pool18_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0164 : BasePool := (.node gPool1p18_pool18_part_0160
    gPool1p18_pool18_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0165 : BasePool := (.leaf ⟨((-4387, 1684, -1180), (-1316,
    -163, 4660), (1580, 4540, 605)), 3, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0166 : BasePool := (.leaf ⟨((3643, -2776, -1580), (3176,
    2893, 2240), (-340, -2720, 3995)), 3, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0167 : BasePool := (.node gPool1p18_pool18_part_0165
    gPool1p18_pool18_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0168 : BasePool := (.leaf ⟨((-3077, -3736, 220), (136,
    173,
    4840), (-3740, 3080, -5)), 3, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0169 : BasePool := (.leaf ⟨((-355, -4820, -340), (196,
    -355,
    4828), (-4828, 340, 221)), 3, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0170 : BasePool := (.node gPool1p18_pool18_part_0168
    gPool1p18_pool18_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0171 : BasePool := (.node gPool1p18_pool18_part_0167
    gPool1p18_pool18_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0172 : BasePool := (.node gPool1p18_pool18_part_0164
    gPool1p18_pool18_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0173 : BasePool := (.leaf ⟨((3995, -2720, -340), (-2144,
    -3475, 2608), (-1708, -2000, -4069)), 3, 2, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0174 : BasePool := (.leaf ⟨((-667, 640, -4756), (-2240,
    4205, 880), (4244, 2320, -283)), 3, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0175 : BasePool := (.node gPool1p18_pool18_part_0173
    gPool1p18_pool18_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0176 : BasePool := (.leaf ⟨((581, -140, 4808), (-692,
    -4795,
    -56), (4760, -680, -595)), 3, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0177 : BasePool := (.leaf ⟨((2995, 3080, -2240), (56,
    -2885,
    -3892), (-3808, 2380, -1819)), 3, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0178 : BasePool := (.node gPool1p18_pool18_part_0176
    gPool1p18_pool18_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0179 : BasePool := (.node gPool1p18_pool18_part_0175
    gPool1p18_pool18_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0180 : BasePool := (.leaf ⟨((2341, -4000, -1412), (-1088,
    -2125, 4216), (-4100, -1720, -1925)), 3,
    2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0181 : BasePool := (.leaf ⟨((3875, 220, 2900), (2804,
    -1565,
    -3628), (772, 4580, -1379)), 3, 2, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0182 : BasePool := (.node gPool1p18_pool18_part_0180
    gPool1p18_pool18_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0183 : BasePool := (.leaf ⟨((4525, -1720, -200), (1496,
    4165, -1972), (872, 1780, 4421)), 3, 2, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0184 : BasePool := (.leaf ⟨((3485, 2380, -2380), (3164,
    -3485, 1148), (-1148, -2380, -4061)), 3, 3, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0185 : BasePool := (.node gPool1p18_pool18_part_0183
    gPool1p18_pool18_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0186 : BasePool := (.node gPool1p18_pool18_part_0182
    gPool1p18_pool18_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0187 : BasePool := (.node gPool1p18_pool18_part_0179
    gPool1p18_pool18_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0188 : BasePool := (.node gPool1p18_pool18_part_0172
    gPool1p18_pool18_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0189 : BasePool := (.node gPool1p18_pool18_part_0157
    gPool1p18_pool18_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0190 : BasePool := (.leaf ⟨((773, 3400, -3364), (4520,
    595,
    1640),
    (1564, -3400, -3077)), 3, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0191 : BasePool := (.leaf ⟨((1819, -2380, 3808), (-308,
    -4165, -2456),
    (4480, 680, -1715)), 3, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0192 : BasePool := (.node gPool1p18_pool18_part_0190
    gPool1p18_pool18_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0193 : BasePool := (.leaf ⟨((-2053, -3740, -2296),
    (-2020,
    -1445,
    4160), (-3896, 2720, -947)), 3, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0194 : BasePool := (.leaf ⟨((-2483, 4160, -56), (-4000,
    -2405, -1300),
    (-1144, -620, 4667)), 3, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0195 : BasePool := (.node gPool1p18_pool18_part_0193
    gPool1p18_pool18_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0196 : BasePool := (.node gPool1p18_pool18_part_0192
    gPool1p18_pool18_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0197 : BasePool := (.leaf ⟨((1669, 4520, 508), (-3992,
    1715,
    -2144), (-2180, 320, 4315)), 3, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0198 : BasePool := (.leaf ⟨((-3077, 3740, 136), (2980,
    2555,
    -2840),
    (-2264, -1720, -3923)), 3, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0199 : BasePool := (.node gPool1p18_pool18_part_0197
    gPool1p18_pool18_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0200 : BasePool := (.leaf ⟨((-485, -4480, 1780), (3616,
    845,
    3112), (-3188, 1640, 3259)), 3, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0201 : BasePool := (.leaf ⟨((3565, 80, 3280), (1904,
    -3995,
    -1972),
    (2672, 2740, -2971)), 3, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0202 : BasePool := (.node gPool1p18_pool18_part_0200
    gPool1p18_pool18_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0203 : BasePool := (.node gPool1p18_pool18_part_0199
    gPool1p18_pool18_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0204 : BasePool := (.node gPool1p18_pool18_part_0196
    gPool1p18_pool18_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0205 : BasePool := (.leaf ⟨((-1115, 4580, 1120),
    (1564, 1445, -4352), (-4448, -640, -1811)), 3, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0206 : BasePool := (.leaf ⟨((-187, -1460, 4616),
    (2380, 3995, 1360), (-4216, 2320, 563)), 3, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0207 : BasePool := (.node gPool1p18_pool18_part_0205
    gPool1p18_pool18_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0208 : BasePool := (.leaf ⟨((-635, 2180, -4280),
    (-1148, -4261, -2000), (-4664, 752, 1075)), 3, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0209 : BasePool := (.leaf ⟨((2149, -3232, -2900), (-800,
    -3475, 3280), (-4268, -976, -2075)), 3, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0210 : BasePool := (.node gPool1p18_pool18_part_0208
    gPool1p18_pool18_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0211 : BasePool := (.node gPool1p18_pool18_part_0207
    gPool1p18_pool18_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0212 : BasePool := (.leaf ⟨((-3491, 3188,
    1060), (3260, 2845, 2180), (812, 2284, -4195)), 3, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0213 : BasePool := (.leaf ⟨((-221, -1972, 4420),
    (-4420, 1885, 620), (-1972, -4004, -1885)), 3, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0214 : BasePool := (.node gPool1p18_pool18_part_0212
    gPool1p18_pool18_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0215 : BasePool := (.leaf ⟨((-3451, 2968,
    -1660), (680, -1715, -4480), (-3332, -3424, 805)), 3, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0216 : BasePool := (.leaf ⟨((205, 4760, 880),
    (-4840, 187, 116), (80, -884, 4763)), 3, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0217 : BasePool := (.node gPool1p18_pool18_part_0215
    gPool1p18_pool18_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0218 : BasePool := (.node gPool1p18_pool18_part_0214
    gPool1p18_pool18_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0219 : BasePool := (.node gPool1p18_pool18_part_0211
    gPool1p18_pool18_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0220 : BasePool := (.node gPool1p18_pool18_part_0204
    gPool1p18_pool18_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0221 : BasePool := (.leaf ⟨((805, 4220, -2240), (-1660,
    -1883, -4144), (-4480, 1456, 1133)), 3, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0222 : BasePool := (.leaf ⟨((2405, 3700, 2000), (2420,
    667,
    -4144), (-3440, 3056, -1517)), 3, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0223 : BasePool := (.node gPool1p18_pool18_part_0221
    gPool1p18_pool18_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0224 : BasePool := (.leaf ⟨((2245, -4204, -872), (3820,
    2405, -1760), (1960, 128, 4429)), 3, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0225 : BasePool := (.leaf ⟨((-1925,
    -2536, 3652), (1720, 3245, 3160), (-4100, 2552, -389)), 3, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0226 : BasePool := (.node gPool1p18_pool18_part_0224
    gPool1p18_pool18_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0227 : BasePool := (.node gPool1p18_pool18_part_0223
    gPool1p18_pool18_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0228 : BasePool := (.leaf ⟨((1955, -4148, -1564), (-4060,
    -989, -2452), (1780, 2300, -3875)), 3, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0229 : BasePool := (.leaf ⟨((2405, -3476, -2368), (620,
    -2405, 4160), (-4160, -2368, -749)), 3, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0230 : BasePool := (.node gPool1p18_pool18_part_0228
    gPool1p18_pool18_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0231 : BasePool := (.leaf ⟨((-805, 2032, -4324), (1360,
    4301, 1768), (4580, -920, -1285)), 3, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0232 : BasePool := (.leaf ⟨((3475, 32, 3376), (800, 4699,
    -868), (-3280, 1180, 3365)), 3, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0233 : BasePool := (.node gPool1p18_pool18_part_0231
    gPool1p18_pool18_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0234 : BasePool := (.node gPool1p18_pool18_part_0230
    gPool1p18_pool18_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0235 : BasePool := (.node gPool1p18_pool18_part_0227
    gPool1p18_pool18_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0236 : BasePool := (.leaf ⟨((635, 4156, 2408), (2180,
    1915,
    -3880), (-4280, 1592, -1619)), 3, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0237 : BasePool := (.leaf ⟨((-1955, -1780, 4060), (4420,
    -1123, 1636), (340, 4364, 2077)), 3, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0238 : BasePool := (.node gPool1p18_pool18_part_0236
    gPool1p18_pool18_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0239 : BasePool := (.leaf ⟨((-1445, -4048, 2236), (-1360,
    2611, 3848), (-4420, 520, -1915)), 3, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0240 : BasePool := (.leaf ⟨((1955, -2180, 3860), (2380,
    -3043, -2924), (3740, 3076, -157)), 3, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0241 : BasePool := (.node gPool1p18_pool18_part_0239
    gPool1p18_pool18_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0242 : BasePool := (.node gPool1p18_pool18_part_0238
    gPool1p18_pool18_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0243 : BasePool := (.leaf ⟨((1955, -3740, -2380), (3860,
    157, 2924), (-2180, -3076, 3043)), 3, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0244 : BasePool := (.leaf ⟨((2845, -1300, 3700), (-3260,
    1757, 3124), (-2180, -4324, 157)), 3, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0245 : BasePool := (.node gPool1p18_pool18_part_0243
    gPool1p18_pool18_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0246 : BasePool := (.leaf ⟨((5, 4708, -1144), (-3740,
    731,
    2992), (3080, 880, 3635)), 3, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0247 : BasePool := (.leaf ⟨((-805, 1660, -4480), (4220,
    -1883, -1456), (-2240, -4144, -1133)), 3, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0248 : BasePool := (.node gPool1p18_pool18_part_0246
    gPool1p18_pool18_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0249 : BasePool := (.node gPool1p18_pool18_part_0245
    gPool1p18_pool18_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0250 : BasePool := (.node gPool1p18_pool18_part_0242
    gPool1p18_pool18_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0251 : BasePool := (.node gPool1p18_pool18_part_0235
    gPool1p18_pool18_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0252 : BasePool := (.node gPool1p18_pool18_part_0220
    gPool1p18_pool18_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0253 : BasePool := (.node gPool1p18_pool18_part_0189
    gPool1p18_pool18_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0254 : BasePool := (.node gPool1p18_pool18_part_0126
    gPool1p18_pool18_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0255 : BasePool := (.leaf ⟨((955, 2060, -4280), (1460,
    4027,
    2264), (4520, -1736, 173)), 3, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0256 : BasePool := (.leaf ⟨((-4435, 1192, 1544), (1720,
    581,
    4492),
    (920, 4660, -955)), 3, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0257 : BasePool := (.node gPool1p18_pool18_part_0255
    gPool1p18_pool18_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0258 : BasePool := (.leaf ⟨((485, -2048, 4364), (4480,
    1811,
    352),
    (-1780, 4000, 2075)), 3, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0259 : BasePool := (.leaf ⟨((-4435, 712, -1816), (-920,
    -4741, 388), (-1720,
    700, 4475)), 3, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0260 : BasePool := (.node gPool1p18_pool18_part_0258
    gPool1p18_pool18_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0261 : BasePool := (.node gPool1p18_pool18_part_0257
    gPool1p18_pool18_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0262 : BasePool := (.leaf ⟨((-485, 3188, 3616), (1780,
    -3259, 3112),
    (4480, 1640, -845)), 3, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0263 : BasePool := (.leaf ⟨((485, 4564, -1552), (-4820,
    485,
    -80), (80, 1552,
    4589)), 3, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0264 : BasePool := (.node gPool1p18_pool18_part_0262
    gPool1p18_pool18_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0265 : BasePool := (.leaf ⟨((205, -2152, 4336), (2840,
    -3461, -1852), (3920, 2620,
    1115)), 3, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0266 : BasePool := (.leaf ⟨((635, -1148, 4664), (2180,
    4261,
    752), (-4280, 2000, 1075)), 3,
    6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0267 : BasePool := (.node gPool1p18_pool18_part_0265
    gPool1p18_pool18_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0268 : BasePool := (.node gPool1p18_pool18_part_0264
    gPool1p18_pool18_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0269 : BasePool := (.node gPool1p18_pool18_part_0261
    gPool1p18_pool18_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0270 : BasePool := (.leaf ⟨((3995, -1580, 2240), (-340,
    3643, 3176), (-2720,
    -2776, 2893)), 3, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0271 : BasePool := (.leaf ⟨((1565, 4420, -1220), (2572,
    221,
    4100), (3796, -1972,
    -2275)), 4, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0272 : BasePool := (.node gPool1p18_pool18_part_0270
    gPool1p18_pool18_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0273 : BasePool := (.leaf ⟨((-571, 2872, -3860), (3160,
    3155, 1880), (3628, -2296,
    -2245)), 4, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0274 : BasePool := (.leaf ⟨((-2461, 3652, 2020), (-2740,
    355, -3980), (-3148, -3164,
    1885)), 4, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0275 : BasePool := (.node gPool1p18_pool18_part_0273
    gPool1p18_pool18_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0276 : BasePool := (.node gPool1p18_pool18_part_0272
    gPool1p18_pool18_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0277 : BasePool := (.leaf ⟨((4445, -740, 1780), (212,
    -4259,
    -2300), (1916,
    2188, -3875)), 4, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0278 : BasePool := (.leaf ⟨((4741, -712, -700), (920,
    4435,
    1720), (388, -1816,
    4475)), 4, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0279 : BasePool := (.node gPool1p18_pool18_part_0277
    gPool1p18_pool18_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0280 : BasePool := (.leaf ⟨((2669, 2992, -2720), (3920,
    -1115, 2620), (992, -3644,
    -3035)), 4, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0281 : BasePool := (.leaf ⟨((-1669, -3992, -2180), (4520,
    -1715, -320), (-508, -2144,
    4315)), 4, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0282 : BasePool := (.node gPool1p18_pool18_part_0280
    gPool1p18_pool18_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0283 : BasePool := (.node gPool1p18_pool18_part_0279
    gPool1p18_pool18_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0284 : BasePool := (.node gPool1p18_pool18_part_0276
    gPool1p18_pool18_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0285 : BasePool := (.node gPool1p18_pool18_part_0269
    gPool1p18_pool18_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0286 : BasePool := (.leaf ⟨((-187, -4616, -1460), (4216,
    563, -2320), (2380, -1360, 3995)), 4, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0287 : BasePool := (.leaf ⟨((-4531, 640, -1592), (-992,
    -4645,
    956), (-1400, 1220, 4475)), 4, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0288 : BasePool := (.node gPool1p18_pool18_part_0286
    gPool1p18_pool18_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0289 : BasePool := (.leaf ⟨((-4475, 1220, 1400), (-1796,
    -1915,
    -4072), (-472, -4280, 2221)), 4, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0290 : BasePool := (.leaf ⟨((-4525, 1720, -200), (-1496,
    -4165,
    -1972), (-872, -1780, 4421)), 4, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0291 : BasePool := (.node gPool1p18_pool18_part_0289
    gPool1p18_pool18_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0292 : BasePool := (.node gPool1p18_pool18_part_0288
    gPool1p18_pool18_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0293 : BasePool := (.leaf ⟨((-2597, 1220, -3904),
    (-1220, -4645, -640), (-3904, 640, 2797)), 4, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0294 : BasePool := (.leaf ⟨((-2125, -2720, 3400),
    (3904, 485, 2828), (-1928, 3980, 1979)), 4, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0295 : BasePool := (.node gPool1p18_pool18_part_0293
    gPool1p18_pool18_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0296 : BasePool := (.leaf ⟨((1819, -4480, 308),
    (-3808, -1715, -2456), (2380, 680, -4165)), 4, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0297 : BasePool := (.leaf ⟨((-1445, -3280, 3260),
    (-4624, 1075, -968), (-68, -3400, -3451)), 4, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0298 : BasePool := (.node gPool1p18_pool18_part_0296
    gPool1p18_pool18_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0299 : BasePool := (.node gPool1p18_pool18_part_0295
    gPool1p18_pool18_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0300 : BasePool := (.node gPool1p18_pool18_part_0292
    gPool1p18_pool18_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0301 : BasePool := (.leaf ⟨((-275, -4000, 2720), (4832,
    -101, 340), (-224, 2732, 3995)), 4, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0302 : BasePool := (.leaf ⟨((-227,
    -1564, 4580), (436, -4573, -1540), (4820, 340, 355)), 4, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0303 : BasePool := (.node gPool1p18_pool18_part_0301
    gPool1p18_pool18_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0304 : BasePool := (.leaf ⟨((-3299,
    3332, 1220), (340, 1955, -4420), (-3532, -2924, -1565)), 4, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0305 : BasePool := (.leaf ⟨((1157, -4676,
    520), (-3076, -1157, -3560), (3560, 520, -3245)), 4, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0306 : BasePool := (.node gPool1p18_pool18_part_0304
    gPool1p18_pool18_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0307 : BasePool := (.node gPool1p18_pool18_part_0303
    gPool1p18_pool18_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0308 : BasePool := (.leaf ⟨((-59,
    212, -4840), (4820, -485, -80), (-488, -4816, -205)), 4, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0309 : BasePool := (.leaf ⟨((3661, -2848,
    1400), (2240, 805, -4220), (2248, 3836, 1925)), 4, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0310 : BasePool := (.node gPool1p18_pool18_part_0308
    gPool1p18_pool18_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0311 : BasePool := (.leaf ⟨((205, 3560,
    -3280), (2968, 2501, 2900), (3824, -2132, -2075)), 4, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0312 : BasePool := (.leaf ⟨((3259, -3112,
    -1780), (1640, -845, 4480), (-3188, -3616, 485)), 4, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0313 : BasePool := (.node gPool1p18_pool18_part_0311
    gPool1p18_pool18_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0314 : BasePool := (.node gPool1p18_pool18_part_0310
    gPool1p18_pool18_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0315 : BasePool := (.node gPool1p18_pool18_part_0307
    gPool1p18_pool18_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0316 : BasePool := (.node gPool1p18_pool18_part_0300
    gPool1p18_pool18_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0317 : BasePool := (.node gPool1p18_pool18_part_0285
    gPool1p18_pool18_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0318 : BasePool := (.leaf ⟨((-2275, 3796, 1972), (1220,
    -1565, 4420), (4100, 2572, -221)), 4, 6, 1,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0319 : BasePool := (.leaf ⟨((2845, -1180, 3740), (1300,
    4643, 476), (-3700, 724, 3043)), 4, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0320 : BasePool := (.node gPool1p18_pool18_part_0318
    gPool1p18_pool18_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0321 : BasePool := (.leaf ⟨((-1285, 4324, 1768), (-4580,
    -805, -1360), (-920, -2032, 4301)), 4, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0322 : BasePool := (.leaf ⟨((205, 4760, -880), (-4840,
    187,
    -116), (-80, 884, 4763)), 4, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0323 : BasePool := (.node gPool1p18_pool18_part_0321
    gPool1p18_pool18_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0324 : BasePool := (.node gPool1p18_pool18_part_0320
    gPool1p18_pool18_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0325 : BasePool := (.leaf ⟨((205, -4816, 488), (80, -485,
    -4820), (4840, 212, 59)), 4, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0326 : BasePool := (.leaf ⟨((-1115, -4336, -1852), (3920,
    205, -2840), (2620, -2152, 3461)), 4, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0327 : BasePool := (.node gPool1p18_pool18_part_0325
    gPool1p18_pool18_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0328 : BasePool := (.leaf ⟨((2845, 3188, -2284), (-3260,
    3491, 812), (2180, 1060, 4195)), 4, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0329 : BasePool := (.leaf ⟨((-4435, 1816, 712), (1720,
    4475,
    -700), (-920, -388, -4741)), 4, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0330 : BasePool := (.node gPool1p18_pool18_part_0328
    gPool1p18_pool18_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0331 : BasePool := (.node gPool1p18_pool18_part_0327
    gPool1p18_pool18_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0332 : BasePool := (.node gPool1p18_pool18_part_0324
    gPool1p18_pool18_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0333 : BasePool := (.leaf ⟨((-2945, -1330, -3610), (3230,
    1615, -3230), (2090, -4370, -95)), 4, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0334 : BasePool := (.leaf ⟨((1445, -4420, 1360), (-3740,
    -1955, -2380), (2720, -340, -3995)), 2, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0335 : BasePool := (.node gPool1p18_pool18_part_0333
    gPool1p18_pool18_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0336 : BasePool := (.leaf ⟨((95, 4750, 950), (4750, 95,
    -950), (-950, 950, -4655)), 3, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0337 : BasePool := (.leaf ⟨((1445, 4420, -1360), (3740,
    -1955, -2380), (-2720, -340, -3995)), 3, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0338 : BasePool := (.node gPool1p18_pool18_part_0336
    gPool1p18_pool18_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0339 : BasePool := (.node gPool1p18_pool18_part_0335
    gPool1p18_pool18_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0340 : BasePool := (.leaf ⟨((-1445, -2720, 3740), (1360,
    -3995, -2380), (4420, 340, 1955)), 2, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0341 : BasePool := (.leaf ⟨((1071, 1122, -4590), (2550,
    3825, 1530), (3978, -2754, 255)), 0, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0342 : BasePool := (.node gPool1p18_pool18_part_0340
    gPool1p18_pool18_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0343 : BasePool := (.leaf ⟨((255, -1530, 4590), (4590,
    -1377, -714), (1530, 4386, 1377)), 0, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0344 : BasePool := (.leaf ⟨((3825, 1122, 2754), (-2550,
    -1071, 3978), (1530, -4590, -255)), 0, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0345 : BasePool := (.node gPool1p18_pool18_part_0343
    gPool1p18_pool18_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0346 : BasePool := (.node gPool1p18_pool18_part_0342
    gPool1p18_pool18_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0347 : BasePool := (.node gPool1p18_pool18_part_0339
    gPool1p18_pool18_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0348 : BasePool := (.node gPool1p18_pool18_part_0332
    gPool1p18_pool18_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0349 : BasePool := (.leaf ⟨((-3825, 1530, -2550), (2754,
    255, -3978), (-1122, -4590,
    -1071)), 0, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0350 : BasePool := (.leaf ⟨((-3439, -1102, -3230),
    (-2090,
    -2945, 3230), (-2698, 3686,
    1615)), 2, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0351 : BasePool := (.node gPool1p18_pool18_part_0349
    gPool1p18_pool18_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0352 : BasePool := (.leaf ⟨((95, 418, 4826), (-2090,
    -4351,
    418), (4370, -2090,
    95)), 3, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0353 : BasePool := (.leaf ⟨((-2669, -1360, -3808), (1360,
    3995, -2380), (3808, -2380,
    -1819)), 4, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0354 : BasePool := (.node gPool1p18_pool18_part_0352
    gPool1p18_pool18_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0355 : BasePool := (.node gPool1p18_pool18_part_0351
    gPool1p18_pool18_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0356 : BasePool := (.leaf ⟨((-1615, 4522, -646), (4370,
    1729, 1178),
    (1330, -190, -4655)), 3, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0357 : BasePool := (.leaf ⟨((-3077, 1564, -3400), (-3740,
    -1445, 2720), (-136,
    4352, 2125)), 2, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0358 : BasePool := (.node gPool1p18_pool18_part_0356
    gPool1p18_pool18_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0359 : BasePool := (.leaf ⟨((1071, -4590, -1122), (3978,
    255, 2754), (-2550,
    -1530, 3825)), 0, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0360 : BasePool := (.leaf ⟨((4575, -450, -1530), (-450,
    4095, -2550), (1530, 2550,
    3825)), 0, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0361 : BasePool := (.node gPool1p18_pool18_part_0359
    gPool1p18_pool18_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0362 : BasePool := (.node gPool1p18_pool18_part_0358
    gPool1p18_pool18_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0363 : BasePool := (.node gPool1p18_pool18_part_0355
    gPool1p18_pool18_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0364 : BasePool := (.leaf ⟨((3995, -1904, 1972), (-1360,
    -4403,
    -1496), (2380, 680, -4165)), 4, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0365 : BasePool := (.leaf ⟨((-4301, 1768, -1360), (1768,
    901, -4420),
    (-1360, -4420, -1445)), 2, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0366 : BasePool := (.node gPool1p18_pool18_part_0364
    gPool1p18_pool18_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0367 : BasePool := (.leaf ⟨((-2125, 3400, -2720), (-4216,
    -2363,
    340), (-1088, 2516, 3995)), 4, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0368 : BasePool := (.leaf ⟨((3805, -2980, -340), (-2620,
    -3035, -2720),
    (1460, 2320, -3995)), 4, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0369 : BasePool := (.node gPool1p18_pool18_part_0367
    gPool1p18_pool18_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0370 : BasePool := (.node gPool1p18_pool18_part_0366
    gPool1p18_pool18_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0371 : BasePool := (.leaf ⟨((4095, 1770, -1890), (-2310,
    4095, -1170), (1170, 1890, 4305)), 0, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0372 : BasePool := (.leaf ⟨((4335, -630, 2070), (1530,
    -2385,
    -3930), (1530, 4170, -1935)), 0, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0373 : BasePool := (.node gPool1p18_pool18_part_0371
    gPool1p18_pool18_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0374 : BasePool := (.leaf ⟨((901, 1768, -4420), (-1768,
    4301,
    1360), (4420, 1360, 1445)), 2, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0375 : BasePool := (.leaf ⟨((2555, 680, 4060), (-1720,
    -4165, 1780),
    (3740, -2380, -1955)), 2, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0376 : BasePool := (.node gPool1p18_pool18_part_0374
    gPool1p18_pool18_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0377 : BasePool := (.node gPool1p18_pool18_part_0373
    gPool1p18_pool18_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0378 : BasePool := (.node gPool1p18_pool18_part_0370
    gPool1p18_pool18_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0379 : BasePool := (.node gPool1p18_pool18_part_0363
    gPool1p18_pool18_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0380 : BasePool := (.node gPool1p18_pool18_part_0348
    gPool1p18_pool18_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0381 : BasePool := (.node gPool1p18_pool18_part_0317
    gPool1p18_pool18_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0382 : BasePool := (.leaf ⟨((4685, -520, 1120), (-520,
    3155,
    3640), (-1120, -3640, 2995)), 2, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0383 : BasePool := (.leaf ⟨((-1565, -220, 4580), (-1220,
    -4645, -640), (4420, -1360, 1445)), 4, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0384 : BasePool := (.node gPool1p18_pool18_part_0382
    gPool1p18_pool18_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0385 : BasePool := (.leaf ⟨((-255, -1530, 4590), (-3510,
    -3105, -1230), (3330, -3390, -945)), 0, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0386 : BasePool := (.leaf ⟨((-4335, -1530, -1530),
    (-2070,
    1935, 3930), (-630, 4170, -2385)), 0, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0387 : BasePool := (.node gPool1p18_pool18_part_0385
    gPool1p18_pool18_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0388 : BasePool := (.node gPool1p18_pool18_part_0384
    gPool1p18_pool18_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0389 : BasePool := (.leaf ⟨((4095, 2310, 1170), (-1770,
    4095, -1890), (-1890, 1170, 4305)), 0, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0390 : BasePool := (.leaf ⟨((-2831, 3610, -1558), (2242,
    -95, -4294), (-3230, -3230, -1615)), 2, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0391 : BasePool := (.node gPool1p18_pool18_part_0389
    gPool1p18_pool18_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0392 : BasePool := (.leaf ⟨((4315, -320, 2180), (-880,
    -4645, 1060), (2020, -1340, -4195)), 2, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0393 : BasePool := (.leaf ⟨((-595, 3400, -3400), (-4600,
    595, 1400), (1400, 3400, 3155)), 3, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0394 : BasePool := (.node gPool1p18_pool18_part_0392
    gPool1p18_pool18_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0395 : BasePool := (.node gPool1p18_pool18_part_0391
    gPool1p18_pool18_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0396 : BasePool := (.node gPool1p18_pool18_part_0388
    gPool1p18_pool18_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0397 : BasePool := (.leaf ⟨((-595, 3400, -3400), (-1400,
    3155, 3400), (4600, 1400, 595)), 3, 0, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0398 : BasePool := (.leaf ⟨((-485, -4720, -980), (-4480,
    805, -1660), (1780, 740, -4445)), 3, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0399 : BasePool := (.node gPool1p18_pool18_part_0397
    gPool1p18_pool18_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0400 : BasePool := (.leaf ⟨((-3565, 3280, 80), (80, 205,
    -4840), (-3280, -3560, -205)), 3, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0401 : BasePool := (.leaf ⟨((205, 3920, -2840), (880,
    2765,
    3880), (4760, -680, -595)), 3, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0402 : BasePool := (.node gPool1p18_pool18_part_0400
    gPool1p18_pool18_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0403 : BasePool := (.node gPool1p18_pool18_part_0399
    gPool1p18_pool18_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0404 : BasePool := (.leaf ⟨((-2125, 4000, -1720), (-2720,
    275, 4000), (3400, 2720, 2125)), 3, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0405 : BasePool := (.leaf ⟨((4645, 1340, 320), (1060,
    -4195,
    2180), (880, -2020, -4315)), 4, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0406 : BasePool := (.node gPool1p18_pool18_part_0404
    gPool1p18_pool18_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0407 : BasePool := (.leaf ⟨((-1925, 4100, -1720), (-4220,
    -2275, -700), (-1400, 1220, 4475)), 4, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0408 : BasePool := (.leaf ⟨((2765, 880, 3880), (-3920,
    -205,
    2840), (680, -4760, 595)), 4, 0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0409 : BasePool := (.node gPool1p18_pool18_part_0407
    gPool1p18_pool18_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0410 : BasePool := (.node gPool1p18_pool18_part_0406
    gPool1p18_pool18_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0411 : BasePool := (.node gPool1p18_pool18_part_0403
    gPool1p18_pool18_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0412 : BasePool := (.node gPool1p18_pool18_part_0396
    gPool1p18_pool18_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0413 : BasePool := (.leaf ⟨((-3035, -2320, -2980), (2720,
    -3995, 340), (-2620, -1460,
    3805)), 4, 0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0414 : BasePool := (.leaf ⟨((-4575, -1530, 450), (1278,
    -4335, -1746), (954, -1530,
    4497)), 0, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0415 : BasePool := (.node gPool1p18_pool18_part_0413
    gPool1p18_pool18_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0416 : BasePool := (.leaf ⟨((-2385, 3930, -1530), (3006,
    2817, 2550), (2958, 306,
    -3825)), 0, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0417 : BasePool := (.leaf ⟨((4497, 954, -1530), (450,
    -4575,
    -1530), (-1746, 1278, -4335)),
    0, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0418 : BasePool := (.node gPool1p18_pool18_part_0416
    gPool1p18_pool18_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0419 : BasePool := (.node gPool1p18_pool18_part_0415
    gPool1p18_pool18_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0420 : BasePool := (.leaf ⟨((3633, -594, 3150), (-2970,
    -2415, 2970), (1206, -4158,
    -2175)), 0, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0421 : BasePool := (.leaf ⟨((-2145, 1746, -3978), (2790,
    -2847, -2754), (-3330, -3510,
    255)), 0, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0422 : BasePool := (.node gPool1p18_pool18_part_0420
    gPool1p18_pool18_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0423 : BasePool := (.leaf ⟨((-255, 4806, -558), (4590,
    417,
    1494), (1530, -450,
    -4575)), 0, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0424 : BasePool := (.leaf ⟨((945, 630, -4710), (-4410,
    1905,
    -630), (1770, 4410, 945)),
    0, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0425 : BasePool := (.node gPool1p18_pool18_part_0423
    gPool1p18_pool18_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0426 : BasePool := (.node gPool1p18_pool18_part_0422
    gPool1p18_pool18_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0427 : BasePool := (.node gPool1p18_pool18_part_0419
    gPool1p18_pool18_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0428 : BasePool := (.leaf ⟨((485, 2720, -3980), (80,
    3995,
    2740), (4820,
    -340, 355)), 2, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0429 : BasePool := (.leaf ⟨((485, 980, 4720), (1780,
    -4445,
    740), (4480, 1660, -805)),
    2, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0430 : BasePool := (.node gPool1p18_pool18_part_0428
    gPool1p18_pool18_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0431 : BasePool := (.leaf ⟨((2995, 2240, -3080), (-2240,
    4205, 880), (3080, 880, 3635)), 3,
    0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0432 : BasePool := (.leaf ⟨((-595, -4520, 1640), (-680,
    1715, 4480), (-4760, 320, -845)), 3, 0, 18,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0433 : BasePool := (.node gPool1p18_pool18_part_0431
    gPool1p18_pool18_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0434 : BasePool := (.node gPool1p18_pool18_part_0430
    gPool1p18_pool18_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0435 : BasePool := (.leaf ⟨((-1955, -2380, -3740),
    (-2380,
    -2885, 3080), (-3740, 3080, -5)),
    3, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0436 : BasePool := (.leaf ⟨((-3245, 3560, -520), (3160,
    3155, 1880), (1720, 920, -4435)), 4, 0, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0437 : BasePool := (.node gPool1p18_pool18_part_0435
    gPool1p18_pool18_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0438 : BasePool := (.leaf ⟨((-2725, 3280, -2300), (4000,
    2075, -1780), (-220, -2900, -3875)), 4, 0,
    15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0439 : BasePool := (.leaf ⟨((1473, -486, 4590), (4050,
    -2175, -1530), (2214, 4302, -255)), 0, 1, 1,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0440 : BasePool := (.node gPool1p18_pool18_part_0438
    gPool1p18_pool18_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0441 : BasePool := (.node gPool1p18_pool18_part_0437
    gPool1p18_pool18_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0442 : BasePool := (.node gPool1p18_pool18_part_0434
    gPool1p18_pool18_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0443 : BasePool := (.node gPool1p18_pool18_part_0427
    gPool1p18_pool18_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0444 : BasePool := (.node gPool1p18_pool18_part_0412
    gPool1p18_pool18_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0445 : BasePool := (.leaf ⟨((801, 2718, 3930), (-282,
    -3951,
    2790),
    (4770, -690, -495)), 0, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0446 : BasePool := (.leaf ⟨((-1041, 4662, -810), (4338,
    609,
    -2070), (-1890,
    -1170, -4305)), 0, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0447 : BasePool := (.node gPool1p18_pool18_part_0445
    gPool1p18_pool18_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0448 : BasePool := (.leaf ⟨((3105, -810, 3630), (-3714,
    -927, 2970), (198,
    -4686, -1215)), 0, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0449 : BasePool := (.leaf ⟨((2145, 3330, -2790), (-3978,
    255, -2754), (-1746,
    3510, 2847)), 0, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0450 : BasePool := (.node gPool1p18_pool18_part_0448
    gPool1p18_pool18_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0451 : BasePool := (.node gPool1p18_pool18_part_0447
    gPool1p18_pool18_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0452 : BasePool := (.leaf ⟨((-2175, -2970, 3150), (-4158,
    2415,
    -594), (-1206, -2970, -3633)), 0, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0453 : BasePool := (.leaf ⟨((-2655, 3930, -990), (1278,
    1935, 4254),
    (3846, 2070, -2097)), 0, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0454 : BasePool := (.node gPool1p18_pool18_part_0452
    gPool1p18_pool18_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0455 : BasePool := (.leaf ⟨((-81, 150, -4842), (-4050,
    2655,
    150),
    (2658, 4050, 81)), 0, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0456 : BasePool := (.leaf ⟨((-2529, -1278, -3930), (822,
    -4671, 990), (-4050,
    -150, 2655)), 0, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0457 : BasePool := (.node gPool1p18_pool18_part_0455
    gPool1p18_pool18_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0458 : BasePool := (.node gPool1p18_pool18_part_0454
    gPool1p18_pool18_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0459 : BasePool := (.node gPool1p18_pool18_part_0451
    gPool1p18_pool18_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0460 : BasePool := (.leaf ⟨((-639, 1902, 4410), (-3402,
    2961,
    -1770), (-3390, -3330, 945)), 0, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0461 : BasePool := (.leaf ⟨((-495, 4386, -1998), (2790,
    -1377,
    -3714), (-3930, -1530, -2385)), 0, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0462 : BasePool := (.node gPool1p18_pool18_part_0460
    gPool1p18_pool18_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0463 : BasePool := (.leaf ⟨((-255, -3978, 2754), (-4770,
    -255, -810), (810, -2754, -3903)), 0, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0464 : BasePool := (.leaf ⟨((-3105, -1230, -3510), (810,
    4239,
    -2202), (3630, -1998, -2511)), 0, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0465 : BasePool := (.node gPool1p18_pool18_part_0463
    gPool1p18_pool18_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0466 : BasePool := (.node gPool1p18_pool18_part_0462
    gPool1p18_pool18_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0467 : BasePool := (.leaf ⟨((-2655, 3930, -990),
    (4050, 2529, -822), (-150, -1278, -4671)), 0, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0468 : BasePool := (.leaf ⟨((-4335, -1278, -1746),
    (1530, -4575, -450), (-1530, -954, 4497)), 0, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0469 : BasePool := (.node gPool1p18_pool18_part_0467
    gPool1p18_pool18_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0470 : BasePool := (.leaf ⟨((2765, -880, 3880),
    (1808, -3931, -2180), (3544, 2692, -1915)), 2, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0471 : BasePool := (.leaf ⟨((4403, -1360, -1496),
    (-1360, -4645, 220), (-1496, 220, -4603)), 2, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0472 : BasePool := (.node gPool1p18_pool18_part_0470
    gPool1p18_pool18_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0473 : BasePool := (.node gPool1p18_pool18_part_0469
    gPool1p18_pool18_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0474 : BasePool := (.node gPool1p18_pool18_part_0466
    gPool1p18_pool18_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0475 : BasePool := (.node gPool1p18_pool18_part_0459
    gPool1p18_pool18_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0476 : BasePool := (.leaf ⟨((3485, -2380, 2380), (-1148,
    -4061, -2380), (3164, 1148, -3485)), 2, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0477 : BasePool := (.leaf ⟨((251, -868, -4760), (-4060,
    2555, -680), (2632, 4024, -595)), 2, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0478 : BasePool := (.node gPool1p18_pool18_part_0476
    gPool1p18_pool18_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0479 : BasePool := (.leaf ⟨((1819, 3808, -2380), (2240,
    -2995, -3080), (-3892, 56, -2885)), 2, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0480 : BasePool := (.leaf ⟨((-1285, -1768, 4324), (920,
    4301, 2032), (-4580, 1360, -805)), 2, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0481 : BasePool := (.node gPool1p18_pool18_part_0479
    gPool1p18_pool18_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0482 : BasePool := (.node gPool1p18_pool18_part_0478
    gPool1p18_pool18_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0483 : BasePool := (.leaf ⟨((1445, -4624, -68), (880,
    205,
    4760), (-4540, -1432, 901)), 2, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0484 : BasePool := (.leaf ⟨((3181, -2560, 2608), (-3392,
    -3355, 844), (1360, -2380, -3995)), 3, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0485 : BasePool := (.node gPool1p18_pool18_part_0483
    gPool1p18_pool18_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0486 : BasePool := (.leaf ⟨((-3973, -1640, -2236), (2600,
    -845, -4000), (964, -4480, 1573)), 3, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0487 : BasePool := (.leaf ⟨((2893, -3880, -224), (-920,
    -955, 4660), (-3776, -2740, -1307)), 3, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0488 : BasePool := (.node gPool1p18_pool18_part_0486
    gPool1p18_pool18_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0489 : BasePool := (.node gPool1p18_pool18_part_0485
    gPool1p18_pool18_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0490 : BasePool := (.node gPool1p18_pool18_part_0482
    gPool1p18_pool18_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0491 : BasePool := (.leaf ⟨((485, -980, -4720), (-4652,
    -1339, -200), (-1264, 4552, -1075)), 3, 4,
    5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0492 : BasePool := (.leaf ⟨((595, 56, -4808), (680, 4795,
    140), (4760, -692, 581)), 3, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0493 : BasePool := (.node gPool1p18_pool18_part_0491
    gPool1p18_pool18_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0494 : BasePool := (.leaf ⟨((-3365, 2180, 2720), (-1916,
    -4315, 1088), (2912, -320, 3859)), 4, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0495 : BasePool := (.leaf ⟨((2893, 920, 3776), (-3880,
    955,
    2740), (-224, -4660, 1307)), 4, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0496 : BasePool := (.node gPool1p18_pool18_part_0494
    gPool1p18_pool18_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0497 : BasePool := (.node gPool1p18_pool18_part_0493
    gPool1p18_pool18_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0498 : BasePool := (.leaf ⟨((-773, 4664, -1060), (4664,
    973,
    880), (1060, -880, -4645)), 4, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0499 : BasePool := (.leaf ⟨((-355, 2740, -3980), (3652,
    -2461, -2020), (-3164, -3148, -1885)), 4, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0500 : BasePool := (.node gPool1p18_pool18_part_0498
    gPool1p18_pool18_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0501 : BasePool := (.leaf ⟨((-2915, 620, -3820), (-3748,
    739, 2980), (964, 4748, 35)), 4, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0502 : BasePool := (.leaf ⟨((-1699, -4268, 1540), (-220,
    -1565, -4580), (4532, -1676, 355)), 4, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0503 : BasePool := (.node gPool1p18_pool18_part_0501
    gPool1p18_pool18_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0504 : BasePool := (.node gPool1p18_pool18_part_0500
    gPool1p18_pool18_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0505 : BasePool := (.node gPool1p18_pool18_part_0497
    gPool1p18_pool18_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0506 : BasePool := (.node gPool1p18_pool18_part_0490
    gPool1p18_pool18_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0507 : BasePool := (.node gPool1p18_pool18_part_0475
    gPool1p18_pool18_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0508 : BasePool := (.node gPool1p18_pool18_part_0444
    gPool1p18_pool18_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0509 : BasePool := (.node gPool1p18_pool18_part_0381
    gPool1p18_pool18_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18_part_0510 : BasePool := (.node gPool1p18_pool18_part_0254
    gPool1p18_pool18_part_0509)

/-- Generated certificate root. -/
noncomputable def pool18 : BasePool := gPool1p18_pool18_part_0510

theorem pool18_ok : poolValid 17 19 dirs17 dirs19 pool18 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
