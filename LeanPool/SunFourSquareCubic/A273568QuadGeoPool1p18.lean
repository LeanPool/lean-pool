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
noncomputable abbrev gPool1p18_pool18Part0000 : BasePool := (.leaf ⟨((-849, -4770, 18), (-1530,
    255,
    -4590), (4518, -810, -1551)), 0, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0001 : BasePool := (.leaf ⟨((1521, 2310, -3978), (-450,
    -4095,
    -2550), (-4578, 1170, -1071)), 0, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0002 : BasePool := (.node gPool1p18_pool18Part0000
    gPool1p18_pool18Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0003 : BasePool := (.leaf ⟨((1935, 2070, -3930), (2418,
    3105, 2826), (3726, -3090, 207)), 0, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0004 : BasePool := (.leaf ⟨((-879, 3222, -3510), (-1278,
    3279,
    3330), (4590, 1530, 255)), 0, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0005 : BasePool := (.node gPool1p18_pool18Part0003
    gPool1p18_pool18Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0006 : BasePool := (.node gPool1p18_pool18Part0002
    gPool1p18_pool18Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0007 : BasePool := (.leaf ⟨((-495, -1998, 4386), (3930,
    2385, 1530), (-2790, 3714, 1377)), 0, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0008 : BasePool := (.leaf ⟨((-2655, 3150, 2550), (2310,
    3681,
    -2142), (-3330, 42, -3519)), 0, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0009 : BasePool := (.node gPool1p18_pool18Part0007
    gPool1p18_pool18Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0010 : BasePool := (.leaf ⟨((945, 4146, -2322), (4410,
    -1647,
    -1146), (-1770, -1890, -4095)), 0, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0011 : BasePool := (.leaf ⟨((945, 2934, -3738), (-3390,
    3087,
    1566), (3330, 2310, 2655)), 0, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0012 : BasePool := (.node gPool1p18_pool18Part0010
    gPool1p18_pool18Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0013 : BasePool := (.node gPool1p18_pool18Part0009
    gPool1p18_pool18Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0014 : BasePool := (.node gPool1p18_pool18Part0006
    gPool1p18_pool18Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0015 : BasePool := (.leaf ⟨((2385, -3582,
    -2226), (-4170, -2385, -630), (-630, 2226, -4257)), 0, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0016 : BasePool := (.leaf ⟨((-495, 2790,
    -3930), (690, 3951, 2718), (4770, -282, -801)), 0, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0017 : BasePool := (.node gPool1p18_pool18Part0015
    gPool1p18_pool18Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0018 : BasePool := (.leaf ⟨((-4095, 2310,
    -1170), (-450, 1521, 4578), (2550, 3978, -1071)), 0, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0019 : BasePool := (.leaf ⟨((-2655, -3930, 990),
    (-4050, 2529, -822), (150, -1278, -4671)), 0, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0020 : BasePool := (.node gPool1p18_pool18Part0018
    gPool1p18_pool18Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0021 : BasePool := (.node gPool1p18_pool18Part0017
    gPool1p18_pool18Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0022 : BasePool := (.leaf ⟨((945,
    -3738, 2934), (-3330, -2655, -2310), (3390, -1566, -3087)), 0, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0023 : BasePool := (.leaf ⟨((-3299,
    -3332, 1220), (-340, 1955, 4420), (-3532, 2924, -1565)), 2, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0024 : BasePool := (.node gPool1p18_pool18Part0022
    gPool1p18_pool18Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0025 : BasePool := (.leaf ⟨((563,
    -4216, 2320), (-4616, 187, 1460), (-1360, -2380, -3995)), 2, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0026 : BasePool := (.leaf ⟨((635, -4420,
    -1880), (4732, 901, -520), (824, -1768, 4435)), 2, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0027 : BasePool := (.node gPool1p18_pool18Part0025
    gPool1p18_pool18Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0028 : BasePool := (.node gPool1p18_pool18Part0024
    gPool1p18_pool18Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0029 : BasePool := (.node gPool1p18_pool18Part0021
    gPool1p18_pool18Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0030 : BasePool := (.node gPool1p18_pool18Part0014
    gPool1p18_pool18Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0031 : BasePool := (.leaf ⟨((-3859, 1088, -2720), (2240,
    3995, -1580), (1888, -2516, -3685)), 2, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0032 : BasePool := (.leaf ⟨((581, 4808, -140), (-4760,
    595,
    680), (692, 56, 4795)), 2, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0033 : BasePool := (.node gPool1p18_pool18Part0031
    gPool1p18_pool18Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0034 : BasePool := (.leaf ⟨((3355, -1760, 3020), (-1568,
    -4499, -880), (3124, -368, -3685)), 2, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0035 : BasePool := (.leaf ⟨((-221, 1972, -4420), (4420,
    1885, 620), (1972, -4004, -1885)), 2, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0036 : BasePool := (.node gPool1p18_pool18Part0034
    gPool1p18_pool18Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0037 : BasePool := (.node gPool1p18_pool18Part0033
    gPool1p18_pool18Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0038 : BasePool := (.leaf ⟨((901, 4168, 2300), (3400,
    1075,
    -3280), (-3332, 2224, -2725)), 2, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0039 : BasePool := (.leaf ⟨((1075, 3280, -3400), (2224,
    2725, 3332), (4168, -2300, -901)), 2, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0040 : BasePool := (.node gPool1p18_pool18Part0038
    gPool1p18_pool18Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0041 : BasePool := (.leaf ⟨((2747, 2840, -2804), (-3560,
    205, -3280), (-1804, 3920, 2203)), 2, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0042 : BasePool := (.leaf ⟨((1379,
    4580, 772), (3628, -1565, 2804), (2900, -220, -3875)), 2, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0043 : BasePool := (.node gPool1p18_pool18Part0041
    gPool1p18_pool18Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0044 : BasePool := (.node gPool1p18_pool18Part0040
    gPool1p18_pool18Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0045 : BasePool := (.node gPool1p18_pool18Part0037
    gPool1p18_pool18Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0046 : BasePool := (.leaf ⟨((3421, -3020, 1628), (-3428,
    -2915, 1796), (-140, -2420, -4195)), 2, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0047 : BasePool := (.leaf ⟨((1925, 4220, -1400), (-3836,
    805, -2848), (-2248, 2240, 3661)), 2, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0048 : BasePool := (.node gPool1p18_pool18Part0046
    gPool1p18_pool18Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0049 : BasePool := (.leaf ⟨((-667, -3700, -3056), (-2420,
    -2405, 3440), (-4144, 2000, -1517)), 2, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0050 : BasePool := (.leaf ⟨((-3643, 1580, 2776), (340,
    -3995, 2720), (3176, 2240, 2893)), 2, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0051 : BasePool := (.node gPool1p18_pool18Part0049
    gPool1p18_pool18Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0052 : BasePool := (.node gPool1p18_pool18Part0048
    gPool1p18_pool18Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0053 : BasePool := (.leaf ⟨((3451, -3260, 968), (68,
    1445,
    4624), (-3400, -3280, 1075)), 2, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0054 : BasePool := (.leaf ⟨((-3685, 1580, -2720), (-2516,
    -3995, 1088), (-1888, 2240, 3859)), 2, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0055 : BasePool := (.node gPool1p18_pool18Part0053
    gPool1p18_pool18Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0056 : BasePool := (.leaf ⟨((4261, -2180, 752), (1148,
    635,
    -4664), (2000, 4280, 1075)), 2, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0057 : BasePool := (.leaf ⟨((2275, -1220, 4100), (2956,
    3805, -508), (-3092, 2740, 2531)), 2, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0058 : BasePool := (.node gPool1p18_pool18Part0056
    gPool1p18_pool18Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0059 : BasePool := (.node gPool1p18_pool18Part0055
    gPool1p18_pool18Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0060 : BasePool := (.node gPool1p18_pool18Part0052
    gPool1p18_pool18Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0061 : BasePool := (.node gPool1p18_pool18Part0045
    gPool1p18_pool18Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0062 : BasePool := (.node gPool1p18_pool18Part0030
    gPool1p18_pool18Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0063 : BasePool := (.leaf ⟨((-2555, 2980, 2840), (604,
    -3035, 3728), (4072,
    2320, 1229)), 2, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0064 : BasePool := (.leaf ⟨((-1477, -3640, 2836), (3080,
    -2995, -2240), (3436, 1120,
    3227)), 2, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0065 : BasePool := (.node gPool1p18_pool18Part0063
    gPool1p18_pool18Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0066 : BasePool := (.leaf ⟨((3043, -1460, 3476), (3740,
    605,
    -3020), (476, 4580,
    1507)), 2, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0067 : BasePool := (.leaf ⟨((-763, 2984, -3740), (1384,
    3763, 2720), (4580, -640, -1445)),
    2, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0068 : BasePool := (.node gPool1p18_pool18Part0066
    gPool1p18_pool18Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0069 : BasePool := (.node gPool1p18_pool18Part0065
    gPool1p18_pool18Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0070 : BasePool := (.leaf ⟨((2149, -3632, -2380), (-3920,
    -2765, 680), (-1868, 1624,
    -4165)), 2, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0071 : BasePool := (.leaf ⟨((-349, 3332, -3500), (980,
    3485,
    3220), (4732, -476, -925)),
    2, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0072 : BasePool := (.node gPool1p18_pool18Part0070
    gPool1p18_pool18Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0073 : BasePool := (.leaf ⟨((-2083, 4244, 1060), (3644,
    2333, -2180), (-2420, -140, -4195)),
    2, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0074 : BasePool := (.leaf ⟨((1741, 3112, -3280), (-4520,
    1285, -1180), (112, 3484, 3365)), 2, 4, 8,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0075 : BasePool := (.node gPool1p18_pool18Part0073
    gPool1p18_pool18Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0076 : BasePool := (.node gPool1p18_pool18Part0072
    gPool1p18_pool18Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0077 : BasePool := (.node gPool1p18_pool18Part0069
    gPool1p18_pool18Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0078 : BasePool := (.leaf ⟨((-3749, 2032, 2300), (80,
    -3565,
    3280), (3068, 2576,
    2725)), 2, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0079 : BasePool := (.leaf ⟨((901, -68, 4760), (-1340,
    4645,
    320), (-4568, -1376, 845)), 2,
    4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0080 : BasePool := (.node gPool1p18_pool18Part0078
    gPool1p18_pool18Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0081 : BasePool := (.leaf ⟨((-2587, -4084, -320), (884,
    -187, -4760), (4000, -2600, 845)), 2,
    4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0082 : BasePool := (.leaf ⟨((1565, 4580, 220), (-3628,
    1379,
    -2900), (-2804, 772, 3875)), 2, 4, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0083 : BasePool := (.node gPool1p18_pool18Part0081
    gPool1p18_pool18Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0084 : BasePool := (.node gPool1p18_pool18Part0080
    gPool1p18_pool18Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0085 : BasePool := (.leaf ⟨((-3995, 2560, 980), (1088,
    -109,
    4720), (2516, 4112, -485)), 2,
    4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0086 : BasePool := (.leaf ⟨((901, -3068, -3640), (-4420,
    -1915, 520), (-1768, 3224, -3155)), 2, 4, 17,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0087 : BasePool := (.node gPool1p18_pool18Part0085
    gPool1p18_pool18Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0088 : BasePool := (.leaf ⟨((4165, -2420, -520), (-1972,
    -2629, -3560), (1496, 3272, -3245)), 2, 4,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0089 : BasePool := (.leaf ⟨((5, 3740, -3080), (-220,
    3077,
    3736), (4840, 136, 173)), 2, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0090 : BasePool := (.node gPool1p18_pool18Part0088
    gPool1p18_pool18Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0091 : BasePool := (.node gPool1p18_pool18Part0087
    gPool1p18_pool18Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0092 : BasePool := (.node gPool1p18_pool18Part0084
    gPool1p18_pool18Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0093 : BasePool := (.node gPool1p18_pool18Part0077
    gPool1p18_pool18Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0094 : BasePool := (.leaf ⟨((2725, -3068, 2576), (-2300,
    -3749, -2032), (3280, -80,
    -3565)), 2, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0095 : BasePool := (.leaf ⟨((-4315, 1052, 1936), (2020,
    3589, 2552), (-880, 3080, -3635)),
    2, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0096 : BasePool := (.node gPool1p18_pool18Part0094
    gPool1p18_pool18Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0097 : BasePool := (.leaf ⟨((2405, -3700, -2000), (-2420,
    667, -4144), (3440, 3056, -1517)),
    2, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0098 : BasePool := (.leaf ⟨((-805, -2032, 4324), (-1360,
    4301, 1768), (-4580, -920, -1285)), 2, 5,
    10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0099 : BasePool := (.node gPool1p18_pool18Part0097
    gPool1p18_pool18Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0100 : BasePool := (.node gPool1p18_pool18Part0096
    gPool1p18_pool18Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0101 : BasePool := (.leaf ⟨((-35, 4804, -628), (-1580,
    -605,
    -4540), (-4580, 172,
    1571)), 2, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0102 : BasePool := (.leaf ⟨((-485, 1552, -4564), (-80,
    -4589, -1552), (-4820, -80, 485)),
    2, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0103 : BasePool := (.node gPool1p18_pool18Part0101
    gPool1p18_pool18Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0104 : BasePool := (.leaf ⟨((-1955, -3332, 2924), (340,
    -3299, -3532), (4420, -1220,
    1565)), 2, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0105 : BasePool := (.leaf ⟨((-1955, 1780, -4060), (-4420,
    -1123, 1636), (-340, 4364,
    2077)), 2, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0106 : BasePool := (.node gPool1p18_pool18Part0104
    gPool1p18_pool18Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0107 : BasePool := (.node gPool1p18_pool18Part0103
    gPool1p18_pool18Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0108 : BasePool := (.node gPool1p18_pool18Part0100
    gPool1p18_pool18Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0109 : BasePool := (.leaf ⟨((3485, -2716, -1988), (2380,
    -35,
    4220), (-2380, -4012, 1309)), 2, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0110 : BasePool := (.leaf ⟨((1445, 4580, 640), (-3740,
    763,
    2984),
    (2720, -1384, 3763)), 2, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0111 : BasePool := (.node gPool1p18_pool18Part0109
    gPool1p18_pool18Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0112 : BasePool := (.leaf ⟨((595, 4600, 1400), (-680,
    1477,
    -4564),
    (-4760, 364, 827)), 2, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0113 : BasePool := (.leaf ⟨((-1955, -4148, -1564),
    (-3740,
    2461, -1852), (2380,
    460, -4195)), 2, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0114 : BasePool := (.node gPool1p18_pool18Part0112
    gPool1p18_pool18Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0115 : BasePool := (.node gPool1p18_pool18Part0111
    gPool1p18_pool18Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0116 : BasePool := (.leaf ⟨((485, 4112, -2516), (4720,
    109,
    1088),
    (980, -2560, -3995)), 2, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0117 : BasePool := (.leaf ⟨((805, -4580, -1360), (-740,
    1243, -4624), (4720,
    976, -493)), 2, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0118 : BasePool := (.node gPool1p18_pool18Part0116
    gPool1p18_pool18Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0119 : BasePool := (.leaf ⟨((4525, -872, 1496), (200,
    4421,
    1972), (-1720,
    -1780, 4165)), 2, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0120 : BasePool := (.leaf ⟨((-605, 4660, -1180), (-4540,
    -163, 1684), (1580, 1316,
    4387)), 2, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0121 : BasePool := (.node gPool1p18_pool18Part0119
    gPool1p18_pool18Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0122 : BasePool := (.node gPool1p18_pool18Part0118
    gPool1p18_pool18Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0123 : BasePool := (.node gPool1p18_pool18Part0115
    gPool1p18_pool18Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0124 : BasePool := (.node gPool1p18_pool18Part0108
    gPool1p18_pool18Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0125 : BasePool := (.node gPool1p18_pool18Part0093
    gPool1p18_pool18Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0126 : BasePool := (.node gPool1p18_pool18Part0062
    gPool1p18_pool18Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0127 : BasePool := (.leaf ⟨((4205, -640,
    2320), (-2240, 667, 4244), (-880, -4756, 283)), 2, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0128 : BasePool := (.leaf ⟨((-955, 3176, 3532),
    (-4520, -1715, 320), (1460, -3232, 3301)), 2, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0129 : BasePool := (.node gPool1p18_pool18Part0127
    gPool1p18_pool18Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0130 : BasePool := (.leaf ⟨((955, -2060, 4280),
    (-1460, 4027, 2264), (-4520, -1736, 173)), 2, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0131 : BasePool := (.leaf ⟨((2915, -3748, 964), (620,
    -739, -4748), (3820, 2980, 35)), 2, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0132 : BasePool := (.node gPool1p18_pool18Part0130
    gPool1p18_pool18Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0133 : BasePool := (.node gPool1p18_pool18Part0129
    gPool1p18_pool18Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0134 : BasePool := (.leaf ⟨((205, -2840, 3920),
    (-3560, -2747, -1804), (3280, -2804, -2203)), 2, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0135 : BasePool := (.leaf ⟨((485, 2048, -4364),
    (-4480, 1811, 352), (1780, 4000, 2075)), 2, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0136 : BasePool := (.node gPool1p18_pool18Part0134
    gPool1p18_pool18Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0137 : BasePool := (.leaf ⟨((-4165, 1496, 1972),
    (-520, 3245, -3560), (-2420, -3272, -2629)), 2, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0138 : BasePool := (.leaf ⟨((-2875, 3896, 172),
    (-1720, -1075, -4400), (-3500, -2672, 2021)), 2, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0139 : BasePool := (.node gPool1p18_pool18Part0137
    gPool1p18_pool18Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0140 : BasePool := (.node gPool1p18_pool18Part0136
    gPool1p18_pool18Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0141 : BasePool := (.node gPool1p18_pool18Part0133
    gPool1p18_pool18Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0142 : BasePool := (.leaf ⟨((-4165, 884, -2312), (2420,
    2405, -3440), (520, -4112, -2509)), 2, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0143 : BasePool := (.leaf ⟨((2125, 3208, -2944), (-3400,
    3269, 1108), (2720, 1580, 3685)), 2, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0144 : BasePool := (.node gPool1p18_pool18Part0142
    gPool1p18_pool18Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0145 : BasePool := (.leaf ⟨((-349, -3332, 3500), (-980,
    3485, 3220), (-4732, -476, -925)), 3, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0146 : BasePool := (.leaf ⟨((-1507,
    -476, 4580), (3476, 3043, 1460), (-3020, 3740, -605)), 3, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0147 : BasePool := (.node gPool1p18_pool18Part0145
    gPool1p18_pool18Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0148 : BasePool := (.node gPool1p18_pool18Part0144
    gPool1p18_pool18Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0149 : BasePool := (.leaf ⟨((-1075, 3400, -3280), (-4168,
    901, 2300), (2224, 3332, 2725)), 3, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0150 : BasePool := (.leaf ⟨((1477,
    -4564, -680), (-364, -827, 4760), (-4600, -1400, -595)), 3, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0151 : BasePool := (.node gPool1p18_pool18Part0149
    gPool1p18_pool18Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0152 : BasePool := (.leaf ⟨((-1915, 3880, 2180), (1592,
    -1619, 4280), (4156, 2408, -635)), 3, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0153 : BasePool := (.leaf ⟨((-35,
    -2980, 3820), (4748, 739, 620), (-964, 3748, 2915)), 3, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0154 : BasePool := (.node gPool1p18_pool18Part0152
    gPool1p18_pool18Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0155 : BasePool := (.node gPool1p18_pool18Part0151
    gPool1p18_pool18Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0156 : BasePool := (.node gPool1p18_pool18Part0148
    gPool1p18_pool18Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0157 : BasePool := (.node gPool1p18_pool18Part0141
    gPool1p18_pool18Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0158 : BasePool := (.leaf ⟨((-173, 1736, -4520), (-2264,
    -4027, -1460), (-4280, 2060, 955)), 3, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0159 : BasePool := (.leaf ⟨((3293, -3476, 740), (3076,
    3293,
    1780), (-1780, -740, 4445)), 3, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0160 : BasePool := (.node gPool1p18_pool18Part0158
    gPool1p18_pool18Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0161 : BasePool := (.leaf ⟨((1019, -1208, 4580), (520,
    4685,
    1120), (-4708, 256, 1115)), 3, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0162 : BasePool := (.leaf ⟨((2893, 224, 3880), (3776,
    -1307,
    -2740), (920, 4660, -955)), 3, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0163 : BasePool := (.node gPool1p18_pool18Part0161
    gPool1p18_pool18Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0164 : BasePool := (.node gPool1p18_pool18Part0160
    gPool1p18_pool18Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0165 : BasePool := (.leaf ⟨((-4387, 1684, -1180), (-1316,
    -163, 4660), (1580, 4540, 605)), 3, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0166 : BasePool := (.leaf ⟨((3643, -2776, -1580), (3176,
    2893, 2240), (-340, -2720, 3995)), 3, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0167 : BasePool := (.node gPool1p18_pool18Part0165
    gPool1p18_pool18Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0168 : BasePool := (.leaf ⟨((-3077, -3736, 220), (136,
    173,
    4840), (-3740, 3080, -5)), 3, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0169 : BasePool := (.leaf ⟨((-355, -4820, -340), (196,
    -355,
    4828), (-4828, 340, 221)), 3, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0170 : BasePool := (.node gPool1p18_pool18Part0168
    gPool1p18_pool18Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0171 : BasePool := (.node gPool1p18_pool18Part0167
    gPool1p18_pool18Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0172 : BasePool := (.node gPool1p18_pool18Part0164
    gPool1p18_pool18Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0173 : BasePool := (.leaf ⟨((3995, -2720, -340), (-2144,
    -3475, 2608), (-1708, -2000, -4069)), 3, 2, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0174 : BasePool := (.leaf ⟨((-667, 640, -4756), (-2240,
    4205, 880), (4244, 2320, -283)), 3, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0175 : BasePool := (.node gPool1p18_pool18Part0173
    gPool1p18_pool18Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0176 : BasePool := (.leaf ⟨((581, -140, 4808), (-692,
    -4795,
    -56), (4760, -680, -595)), 3, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0177 : BasePool := (.leaf ⟨((2995, 3080, -2240), (56,
    -2885,
    -3892), (-3808, 2380, -1819)), 3, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0178 : BasePool := (.node gPool1p18_pool18Part0176
    gPool1p18_pool18Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0179 : BasePool := (.node gPool1p18_pool18Part0175
    gPool1p18_pool18Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0180 : BasePool := (.leaf ⟨((2341, -4000, -1412), (-1088,
    -2125, 4216), (-4100, -1720, -1925)), 3,
    2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0181 : BasePool := (.leaf ⟨((3875, 220, 2900), (2804,
    -1565,
    -3628), (772, 4580, -1379)), 3, 2, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0182 : BasePool := (.node gPool1p18_pool18Part0180
    gPool1p18_pool18Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0183 : BasePool := (.leaf ⟨((4525, -1720, -200), (1496,
    4165, -1972), (872, 1780, 4421)), 3, 2, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0184 : BasePool := (.leaf ⟨((3485, 2380, -2380), (3164,
    -3485, 1148), (-1148, -2380, -4061)), 3, 3, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0185 : BasePool := (.node gPool1p18_pool18Part0183
    gPool1p18_pool18Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0186 : BasePool := (.node gPool1p18_pool18Part0182
    gPool1p18_pool18Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0187 : BasePool := (.node gPool1p18_pool18Part0179
    gPool1p18_pool18Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0188 : BasePool := (.node gPool1p18_pool18Part0172
    gPool1p18_pool18Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0189 : BasePool := (.node gPool1p18_pool18Part0157
    gPool1p18_pool18Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0190 : BasePool := (.leaf ⟨((773, 3400, -3364), (4520,
    595,
    1640),
    (1564, -3400, -3077)), 3, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0191 : BasePool := (.leaf ⟨((1819, -2380, 3808), (-308,
    -4165, -2456),
    (4480, 680, -1715)), 3, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0192 : BasePool := (.node gPool1p18_pool18Part0190
    gPool1p18_pool18Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0193 : BasePool := (.leaf ⟨((-2053, -3740, -2296),
    (-2020,
    -1445,
    4160), (-3896, 2720, -947)), 3, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0194 : BasePool := (.leaf ⟨((-2483, 4160, -56), (-4000,
    -2405, -1300),
    (-1144, -620, 4667)), 3, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0195 : BasePool := (.node gPool1p18_pool18Part0193
    gPool1p18_pool18Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0196 : BasePool := (.node gPool1p18_pool18Part0192
    gPool1p18_pool18Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0197 : BasePool := (.leaf ⟨((1669, 4520, 508), (-3992,
    1715,
    -2144), (-2180, 320, 4315)), 3, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0198 : BasePool := (.leaf ⟨((-3077, 3740, 136), (2980,
    2555,
    -2840),
    (-2264, -1720, -3923)), 3, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0199 : BasePool := (.node gPool1p18_pool18Part0197
    gPool1p18_pool18Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0200 : BasePool := (.leaf ⟨((-485, -4480, 1780), (3616,
    845,
    3112), (-3188, 1640, 3259)), 3, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0201 : BasePool := (.leaf ⟨((3565, 80, 3280), (1904,
    -3995,
    -1972),
    (2672, 2740, -2971)), 3, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0202 : BasePool := (.node gPool1p18_pool18Part0200
    gPool1p18_pool18Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0203 : BasePool := (.node gPool1p18_pool18Part0199
    gPool1p18_pool18Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0204 : BasePool := (.node gPool1p18_pool18Part0196
    gPool1p18_pool18Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0205 : BasePool := (.leaf ⟨((-1115, 4580, 1120),
    (1564, 1445, -4352), (-4448, -640, -1811)), 3, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0206 : BasePool := (.leaf ⟨((-187, -1460, 4616),
    (2380, 3995, 1360), (-4216, 2320, 563)), 3, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0207 : BasePool := (.node gPool1p18_pool18Part0205
    gPool1p18_pool18Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0208 : BasePool := (.leaf ⟨((-635, 2180, -4280),
    (-1148, -4261, -2000), (-4664, 752, 1075)), 3, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0209 : BasePool := (.leaf ⟨((2149, -3232, -2900), (-800,
    -3475, 3280), (-4268, -976, -2075)), 3, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0210 : BasePool := (.node gPool1p18_pool18Part0208
    gPool1p18_pool18Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0211 : BasePool := (.node gPool1p18_pool18Part0207
    gPool1p18_pool18Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0212 : BasePool := (.leaf ⟨((-3491, 3188,
    1060), (3260, 2845, 2180), (812, 2284, -4195)), 3, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0213 : BasePool := (.leaf ⟨((-221, -1972, 4420),
    (-4420, 1885, 620), (-1972, -4004, -1885)), 3, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0214 : BasePool := (.node gPool1p18_pool18Part0212
    gPool1p18_pool18Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0215 : BasePool := (.leaf ⟨((-3451, 2968,
    -1660), (680, -1715, -4480), (-3332, -3424, 805)), 3, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0216 : BasePool := (.leaf ⟨((205, 4760, 880),
    (-4840, 187, 116), (80, -884, 4763)), 3, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0217 : BasePool := (.node gPool1p18_pool18Part0215
    gPool1p18_pool18Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0218 : BasePool := (.node gPool1p18_pool18Part0214
    gPool1p18_pool18Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0219 : BasePool := (.node gPool1p18_pool18Part0211
    gPool1p18_pool18Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0220 : BasePool := (.node gPool1p18_pool18Part0204
    gPool1p18_pool18Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0221 : BasePool := (.leaf ⟨((805, 4220, -2240), (-1660,
    -1883, -4144), (-4480, 1456, 1133)), 3, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0222 : BasePool := (.leaf ⟨((2405, 3700, 2000), (2420,
    667,
    -4144), (-3440, 3056, -1517)), 3, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0223 : BasePool := (.node gPool1p18_pool18Part0221
    gPool1p18_pool18Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0224 : BasePool := (.leaf ⟨((2245, -4204, -872), (3820,
    2405, -1760), (1960, 128, 4429)), 3, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0225 : BasePool := (.leaf ⟨((-1925,
    -2536, 3652), (1720, 3245, 3160), (-4100, 2552, -389)), 3, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0226 : BasePool := (.node gPool1p18_pool18Part0224
    gPool1p18_pool18Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0227 : BasePool := (.node gPool1p18_pool18Part0223
    gPool1p18_pool18Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0228 : BasePool := (.leaf ⟨((1955, -4148, -1564), (-4060,
    -989, -2452), (1780, 2300, -3875)), 3, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0229 : BasePool := (.leaf ⟨((2405, -3476, -2368), (620,
    -2405, 4160), (-4160, -2368, -749)), 3, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0230 : BasePool := (.node gPool1p18_pool18Part0228
    gPool1p18_pool18Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0231 : BasePool := (.leaf ⟨((-805, 2032, -4324), (1360,
    4301, 1768), (4580, -920, -1285)), 3, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0232 : BasePool := (.leaf ⟨((3475, 32, 3376), (800, 4699,
    -868), (-3280, 1180, 3365)), 3, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0233 : BasePool := (.node gPool1p18_pool18Part0231
    gPool1p18_pool18Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0234 : BasePool := (.node gPool1p18_pool18Part0230
    gPool1p18_pool18Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0235 : BasePool := (.node gPool1p18_pool18Part0227
    gPool1p18_pool18Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0236 : BasePool := (.leaf ⟨((635, 4156, 2408), (2180,
    1915,
    -3880), (-4280, 1592, -1619)), 3, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0237 : BasePool := (.leaf ⟨((-1955, -1780, 4060), (4420,
    -1123, 1636), (340, 4364, 2077)), 3, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0238 : BasePool := (.node gPool1p18_pool18Part0236
    gPool1p18_pool18Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0239 : BasePool := (.leaf ⟨((-1445, -4048, 2236), (-1360,
    2611, 3848), (-4420, 520, -1915)), 3, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0240 : BasePool := (.leaf ⟨((1955, -2180, 3860), (2380,
    -3043, -2924), (3740, 3076, -157)), 3, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0241 : BasePool := (.node gPool1p18_pool18Part0239
    gPool1p18_pool18Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0242 : BasePool := (.node gPool1p18_pool18Part0238
    gPool1p18_pool18Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0243 : BasePool := (.leaf ⟨((1955, -3740, -2380), (3860,
    157, 2924), (-2180, -3076, 3043)), 3, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0244 : BasePool := (.leaf ⟨((2845, -1300, 3700), (-3260,
    1757, 3124), (-2180, -4324, 157)), 3, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0245 : BasePool := (.node gPool1p18_pool18Part0243
    gPool1p18_pool18Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0246 : BasePool := (.leaf ⟨((5, 4708, -1144), (-3740,
    731,
    2992), (3080, 880, 3635)), 3, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0247 : BasePool := (.leaf ⟨((-805, 1660, -4480), (4220,
    -1883, -1456), (-2240, -4144, -1133)), 3, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0248 : BasePool := (.node gPool1p18_pool18Part0246
    gPool1p18_pool18Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0249 : BasePool := (.node gPool1p18_pool18Part0245
    gPool1p18_pool18Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0250 : BasePool := (.node gPool1p18_pool18Part0242
    gPool1p18_pool18Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0251 : BasePool := (.node gPool1p18_pool18Part0235
    gPool1p18_pool18Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0252 : BasePool := (.node gPool1p18_pool18Part0220
    gPool1p18_pool18Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0253 : BasePool := (.node gPool1p18_pool18Part0189
    gPool1p18_pool18Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0254 : BasePool := (.node gPool1p18_pool18Part0126
    gPool1p18_pool18Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0255 : BasePool := (.leaf ⟨((955, 2060, -4280), (1460,
    4027,
    2264), (4520, -1736, 173)), 3, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0256 : BasePool := (.leaf ⟨((-4435, 1192, 1544), (1720,
    581,
    4492),
    (920, 4660, -955)), 3, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0257 : BasePool := (.node gPool1p18_pool18Part0255
    gPool1p18_pool18Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0258 : BasePool := (.leaf ⟨((485, -2048, 4364), (4480,
    1811,
    352),
    (-1780, 4000, 2075)), 3, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0259 : BasePool := (.leaf ⟨((-4435, 712, -1816), (-920,
    -4741, 388), (-1720,
    700, 4475)), 3, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0260 : BasePool := (.node gPool1p18_pool18Part0258
    gPool1p18_pool18Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0261 : BasePool := (.node gPool1p18_pool18Part0257
    gPool1p18_pool18Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0262 : BasePool := (.leaf ⟨((-485, 3188, 3616), (1780,
    -3259, 3112),
    (4480, 1640, -845)), 3, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0263 : BasePool := (.leaf ⟨((485, 4564, -1552), (-4820,
    485,
    -80), (80, 1552,
    4589)), 3, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0264 : BasePool := (.node gPool1p18_pool18Part0262
    gPool1p18_pool18Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0265 : BasePool := (.leaf ⟨((205, -2152, 4336), (2840,
    -3461, -1852), (3920, 2620,
    1115)), 3, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0266 : BasePool := (.leaf ⟨((635, -1148, 4664), (2180,
    4261,
    752), (-4280, 2000, 1075)), 3,
    6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0267 : BasePool := (.node gPool1p18_pool18Part0265
    gPool1p18_pool18Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0268 : BasePool := (.node gPool1p18_pool18Part0264
    gPool1p18_pool18Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0269 : BasePool := (.node gPool1p18_pool18Part0261
    gPool1p18_pool18Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0270 : BasePool := (.leaf ⟨((3995, -1580, 2240), (-340,
    3643, 3176), (-2720,
    -2776, 2893)), 3, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0271 : BasePool := (.leaf ⟨((1565, 4420, -1220), (2572,
    221,
    4100), (3796, -1972,
    -2275)), 4, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0272 : BasePool := (.node gPool1p18_pool18Part0270
    gPool1p18_pool18Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0273 : BasePool := (.leaf ⟨((-571, 2872, -3860), (3160,
    3155, 1880), (3628, -2296,
    -2245)), 4, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0274 : BasePool := (.leaf ⟨((-2461, 3652, 2020), (-2740,
    355, -3980), (-3148, -3164,
    1885)), 4, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0275 : BasePool := (.node gPool1p18_pool18Part0273
    gPool1p18_pool18Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0276 : BasePool := (.node gPool1p18_pool18Part0272
    gPool1p18_pool18Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0277 : BasePool := (.leaf ⟨((4445, -740, 1780), (212,
    -4259,
    -2300), (1916,
    2188, -3875)), 4, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0278 : BasePool := (.leaf ⟨((4741, -712, -700), (920,
    4435,
    1720), (388, -1816,
    4475)), 4, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0279 : BasePool := (.node gPool1p18_pool18Part0277
    gPool1p18_pool18Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0280 : BasePool := (.leaf ⟨((2669, 2992, -2720), (3920,
    -1115, 2620), (992, -3644,
    -3035)), 4, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0281 : BasePool := (.leaf ⟨((-1669, -3992, -2180), (4520,
    -1715, -320), (-508, -2144,
    4315)), 4, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0282 : BasePool := (.node gPool1p18_pool18Part0280
    gPool1p18_pool18Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0283 : BasePool := (.node gPool1p18_pool18Part0279
    gPool1p18_pool18Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0284 : BasePool := (.node gPool1p18_pool18Part0276
    gPool1p18_pool18Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0285 : BasePool := (.node gPool1p18_pool18Part0269
    gPool1p18_pool18Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0286 : BasePool := (.leaf ⟨((-187, -4616, -1460), (4216,
    563, -2320), (2380, -1360, 3995)), 4, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0287 : BasePool := (.leaf ⟨((-4531, 640, -1592), (-992,
    -4645,
    956), (-1400, 1220, 4475)), 4, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0288 : BasePool := (.node gPool1p18_pool18Part0286
    gPool1p18_pool18Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0289 : BasePool := (.leaf ⟨((-4475, 1220, 1400), (-1796,
    -1915,
    -4072), (-472, -4280, 2221)), 4, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0290 : BasePool := (.leaf ⟨((-4525, 1720, -200), (-1496,
    -4165,
    -1972), (-872, -1780, 4421)), 4, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0291 : BasePool := (.node gPool1p18_pool18Part0289
    gPool1p18_pool18Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0292 : BasePool := (.node gPool1p18_pool18Part0288
    gPool1p18_pool18Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0293 : BasePool := (.leaf ⟨((-2597, 1220, -3904),
    (-1220, -4645, -640), (-3904, 640, 2797)), 4, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0294 : BasePool := (.leaf ⟨((-2125, -2720, 3400),
    (3904, 485, 2828), (-1928, 3980, 1979)), 4, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0295 : BasePool := (.node gPool1p18_pool18Part0293
    gPool1p18_pool18Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0296 : BasePool := (.leaf ⟨((1819, -4480, 308),
    (-3808, -1715, -2456), (2380, 680, -4165)), 4, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0297 : BasePool := (.leaf ⟨((-1445, -3280, 3260),
    (-4624, 1075, -968), (-68, -3400, -3451)), 4, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0298 : BasePool := (.node gPool1p18_pool18Part0296
    gPool1p18_pool18Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0299 : BasePool := (.node gPool1p18_pool18Part0295
    gPool1p18_pool18Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0300 : BasePool := (.node gPool1p18_pool18Part0292
    gPool1p18_pool18Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0301 : BasePool := (.leaf ⟨((-275, -4000, 2720), (4832,
    -101, 340), (-224, 2732, 3995)), 4, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0302 : BasePool := (.leaf ⟨((-227,
    -1564, 4580), (436, -4573, -1540), (4820, 340, 355)), 4, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0303 : BasePool := (.node gPool1p18_pool18Part0301
    gPool1p18_pool18Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0304 : BasePool := (.leaf ⟨((-3299,
    3332, 1220), (340, 1955, -4420), (-3532, -2924, -1565)), 4, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0305 : BasePool := (.leaf ⟨((1157, -4676,
    520), (-3076, -1157, -3560), (3560, 520, -3245)), 4, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0306 : BasePool := (.node gPool1p18_pool18Part0304
    gPool1p18_pool18Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0307 : BasePool := (.node gPool1p18_pool18Part0303
    gPool1p18_pool18Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0308 : BasePool := (.leaf ⟨((-59,
    212, -4840), (4820, -485, -80), (-488, -4816, -205)), 4, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0309 : BasePool := (.leaf ⟨((3661, -2848,
    1400), (2240, 805, -4220), (2248, 3836, 1925)), 4, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0310 : BasePool := (.node gPool1p18_pool18Part0308
    gPool1p18_pool18Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0311 : BasePool := (.leaf ⟨((205, 3560,
    -3280), (2968, 2501, 2900), (3824, -2132, -2075)), 4, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0312 : BasePool := (.leaf ⟨((3259, -3112,
    -1780), (1640, -845, 4480), (-3188, -3616, 485)), 4, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0313 : BasePool := (.node gPool1p18_pool18Part0311
    gPool1p18_pool18Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0314 : BasePool := (.node gPool1p18_pool18Part0310
    gPool1p18_pool18Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0315 : BasePool := (.node gPool1p18_pool18Part0307
    gPool1p18_pool18Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0316 : BasePool := (.node gPool1p18_pool18Part0300
    gPool1p18_pool18Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0317 : BasePool := (.node gPool1p18_pool18Part0285
    gPool1p18_pool18Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0318 : BasePool := (.leaf ⟨((-2275, 3796, 1972), (1220,
    -1565, 4420), (4100, 2572, -221)), 4, 6, 1,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0319 : BasePool := (.leaf ⟨((2845, -1180, 3740), (1300,
    4643, 476), (-3700, 724, 3043)), 4, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0320 : BasePool := (.node gPool1p18_pool18Part0318
    gPool1p18_pool18Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0321 : BasePool := (.leaf ⟨((-1285, 4324, 1768), (-4580,
    -805, -1360), (-920, -2032, 4301)), 4, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0322 : BasePool := (.leaf ⟨((205, 4760, -880), (-4840,
    187,
    -116), (-80, 884, 4763)), 4, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0323 : BasePool := (.node gPool1p18_pool18Part0321
    gPool1p18_pool18Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0324 : BasePool := (.node gPool1p18_pool18Part0320
    gPool1p18_pool18Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0325 : BasePool := (.leaf ⟨((205, -4816, 488), (80, -485,
    -4820), (4840, 212, 59)), 4, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0326 : BasePool := (.leaf ⟨((-1115, -4336, -1852), (3920,
    205, -2840), (2620, -2152, 3461)), 4, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0327 : BasePool := (.node gPool1p18_pool18Part0325
    gPool1p18_pool18Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0328 : BasePool := (.leaf ⟨((2845, 3188, -2284), (-3260,
    3491, 812), (2180, 1060, 4195)), 4, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0329 : BasePool := (.leaf ⟨((-4435, 1816, 712), (1720,
    4475,
    -700), (-920, -388, -4741)), 4, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0330 : BasePool := (.node gPool1p18_pool18Part0328
    gPool1p18_pool18Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0331 : BasePool := (.node gPool1p18_pool18Part0327
    gPool1p18_pool18Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0332 : BasePool := (.node gPool1p18_pool18Part0324
    gPool1p18_pool18Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0333 : BasePool := (.leaf ⟨((-2945, -1330, -3610), (3230,
    1615, -3230), (2090, -4370, -95)), 4, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0334 : BasePool := (.leaf ⟨((1445, -4420, 1360), (-3740,
    -1955, -2380), (2720, -340, -3995)), 2, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0335 : BasePool := (.node gPool1p18_pool18Part0333
    gPool1p18_pool18Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0336 : BasePool := (.leaf ⟨((95, 4750, 950), (4750, 95,
    -950), (-950, 950, -4655)), 3, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0337 : BasePool := (.leaf ⟨((1445, 4420, -1360), (3740,
    -1955, -2380), (-2720, -340, -3995)), 3, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0338 : BasePool := (.node gPool1p18_pool18Part0336
    gPool1p18_pool18Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0339 : BasePool := (.node gPool1p18_pool18Part0335
    gPool1p18_pool18Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0340 : BasePool := (.leaf ⟨((-1445, -2720, 3740), (1360,
    -3995, -2380), (4420, 340, 1955)), 2, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0341 : BasePool := (.leaf ⟨((1071, 1122, -4590), (2550,
    3825, 1530), (3978, -2754, 255)), 0, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0342 : BasePool := (.node gPool1p18_pool18Part0340
    gPool1p18_pool18Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0343 : BasePool := (.leaf ⟨((255, -1530, 4590), (4590,
    -1377, -714), (1530, 4386, 1377)), 0, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0344 : BasePool := (.leaf ⟨((3825, 1122, 2754), (-2550,
    -1071, 3978), (1530, -4590, -255)), 0, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0345 : BasePool := (.node gPool1p18_pool18Part0343
    gPool1p18_pool18Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0346 : BasePool := (.node gPool1p18_pool18Part0342
    gPool1p18_pool18Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0347 : BasePool := (.node gPool1p18_pool18Part0339
    gPool1p18_pool18Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0348 : BasePool := (.node gPool1p18_pool18Part0332
    gPool1p18_pool18Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0349 : BasePool := (.leaf ⟨((-3825, 1530, -2550), (2754,
    255, -3978), (-1122, -4590,
    -1071)), 0, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0350 : BasePool := (.leaf ⟨((-3439, -1102, -3230),
    (-2090,
    -2945, 3230), (-2698, 3686,
    1615)), 2, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0351 : BasePool := (.node gPool1p18_pool18Part0349
    gPool1p18_pool18Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0352 : BasePool := (.leaf ⟨((95, 418, 4826), (-2090,
    -4351,
    418), (4370, -2090,
    95)), 3, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0353 : BasePool := (.leaf ⟨((-2669, -1360, -3808), (1360,
    3995, -2380), (3808, -2380,
    -1819)), 4, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0354 : BasePool := (.node gPool1p18_pool18Part0352
    gPool1p18_pool18Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0355 : BasePool := (.node gPool1p18_pool18Part0351
    gPool1p18_pool18Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0356 : BasePool := (.leaf ⟨((-1615, 4522, -646), (4370,
    1729, 1178),
    (1330, -190, -4655)), 3, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0357 : BasePool := (.leaf ⟨((-3077, 1564, -3400), (-3740,
    -1445, 2720), (-136,
    4352, 2125)), 2, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0358 : BasePool := (.node gPool1p18_pool18Part0356
    gPool1p18_pool18Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0359 : BasePool := (.leaf ⟨((1071, -4590, -1122), (3978,
    255, 2754), (-2550,
    -1530, 3825)), 0, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0360 : BasePool := (.leaf ⟨((4575, -450, -1530), (-450,
    4095, -2550), (1530, 2550,
    3825)), 0, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0361 : BasePool := (.node gPool1p18_pool18Part0359
    gPool1p18_pool18Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0362 : BasePool := (.node gPool1p18_pool18Part0358
    gPool1p18_pool18Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0363 : BasePool := (.node gPool1p18_pool18Part0355
    gPool1p18_pool18Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0364 : BasePool := (.leaf ⟨((3995, -1904, 1972), (-1360,
    -4403,
    -1496), (2380, 680, -4165)), 4, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0365 : BasePool := (.leaf ⟨((-4301, 1768, -1360), (1768,
    901, -4420),
    (-1360, -4420, -1445)), 2, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0366 : BasePool := (.node gPool1p18_pool18Part0364
    gPool1p18_pool18Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0367 : BasePool := (.leaf ⟨((-2125, 3400, -2720), (-4216,
    -2363,
    340), (-1088, 2516, 3995)), 4, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0368 : BasePool := (.leaf ⟨((3805, -2980, -340), (-2620,
    -3035, -2720),
    (1460, 2320, -3995)), 4, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0369 : BasePool := (.node gPool1p18_pool18Part0367
    gPool1p18_pool18Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0370 : BasePool := (.node gPool1p18_pool18Part0366
    gPool1p18_pool18Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0371 : BasePool := (.leaf ⟨((4095, 1770, -1890), (-2310,
    4095, -1170), (1170, 1890, 4305)), 0, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0372 : BasePool := (.leaf ⟨((4335, -630, 2070), (1530,
    -2385,
    -3930), (1530, 4170, -1935)), 0, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0373 : BasePool := (.node gPool1p18_pool18Part0371
    gPool1p18_pool18Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0374 : BasePool := (.leaf ⟨((901, 1768, -4420), (-1768,
    4301,
    1360), (4420, 1360, 1445)), 2, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0375 : BasePool := (.leaf ⟨((2555, 680, 4060), (-1720,
    -4165, 1780),
    (3740, -2380, -1955)), 2, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0376 : BasePool := (.node gPool1p18_pool18Part0374
    gPool1p18_pool18Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0377 : BasePool := (.node gPool1p18_pool18Part0373
    gPool1p18_pool18Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0378 : BasePool := (.node gPool1p18_pool18Part0370
    gPool1p18_pool18Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0379 : BasePool := (.node gPool1p18_pool18Part0363
    gPool1p18_pool18Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0380 : BasePool := (.node gPool1p18_pool18Part0348
    gPool1p18_pool18Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0381 : BasePool := (.node gPool1p18_pool18Part0317
    gPool1p18_pool18Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0382 : BasePool := (.leaf ⟨((4685, -520, 1120), (-520,
    3155,
    3640), (-1120, -3640, 2995)), 2, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0383 : BasePool := (.leaf ⟨((-1565, -220, 4580), (-1220,
    -4645, -640), (4420, -1360, 1445)), 4, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0384 : BasePool := (.node gPool1p18_pool18Part0382
    gPool1p18_pool18Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0385 : BasePool := (.leaf ⟨((-255, -1530, 4590), (-3510,
    -3105, -1230), (3330, -3390, -945)), 0, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0386 : BasePool := (.leaf ⟨((-4335, -1530, -1530),
    (-2070,
    1935, 3930), (-630, 4170, -2385)), 0, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0387 : BasePool := (.node gPool1p18_pool18Part0385
    gPool1p18_pool18Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0388 : BasePool := (.node gPool1p18_pool18Part0384
    gPool1p18_pool18Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0389 : BasePool := (.leaf ⟨((4095, 2310, 1170), (-1770,
    4095, -1890), (-1890, 1170, 4305)), 0, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0390 : BasePool := (.leaf ⟨((-2831, 3610, -1558), (2242,
    -95, -4294), (-3230, -3230, -1615)), 2, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0391 : BasePool := (.node gPool1p18_pool18Part0389
    gPool1p18_pool18Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0392 : BasePool := (.leaf ⟨((4315, -320, 2180), (-880,
    -4645, 1060), (2020, -1340, -4195)), 2, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0393 : BasePool := (.leaf ⟨((-595, 3400, -3400), (-4600,
    595, 1400), (1400, 3400, 3155)), 3, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0394 : BasePool := (.node gPool1p18_pool18Part0392
    gPool1p18_pool18Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0395 : BasePool := (.node gPool1p18_pool18Part0391
    gPool1p18_pool18Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0396 : BasePool := (.node gPool1p18_pool18Part0388
    gPool1p18_pool18Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0397 : BasePool := (.leaf ⟨((-595, 3400, -3400), (-1400,
    3155, 3400), (4600, 1400, 595)), 3, 0, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0398 : BasePool := (.leaf ⟨((-485, -4720, -980), (-4480,
    805, -1660), (1780, 740, -4445)), 3, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0399 : BasePool := (.node gPool1p18_pool18Part0397
    gPool1p18_pool18Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0400 : BasePool := (.leaf ⟨((-3565, 3280, 80), (80, 205,
    -4840), (-3280, -3560, -205)), 3, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0401 : BasePool := (.leaf ⟨((205, 3920, -2840), (880,
    2765,
    3880), (4760, -680, -595)), 3, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0402 : BasePool := (.node gPool1p18_pool18Part0400
    gPool1p18_pool18Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0403 : BasePool := (.node gPool1p18_pool18Part0399
    gPool1p18_pool18Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0404 : BasePool := (.leaf ⟨((-2125, 4000, -1720), (-2720,
    275, 4000), (3400, 2720, 2125)), 3, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0405 : BasePool := (.leaf ⟨((4645, 1340, 320), (1060,
    -4195,
    2180), (880, -2020, -4315)), 4, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0406 : BasePool := (.node gPool1p18_pool18Part0404
    gPool1p18_pool18Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0407 : BasePool := (.leaf ⟨((-1925, 4100, -1720), (-4220,
    -2275, -700), (-1400, 1220, 4475)), 4, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0408 : BasePool := (.leaf ⟨((2765, 880, 3880), (-3920,
    -205,
    2840), (680, -4760, 595)), 4, 0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0409 : BasePool := (.node gPool1p18_pool18Part0407
    gPool1p18_pool18Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0410 : BasePool := (.node gPool1p18_pool18Part0406
    gPool1p18_pool18Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0411 : BasePool := (.node gPool1p18_pool18Part0403
    gPool1p18_pool18Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0412 : BasePool := (.node gPool1p18_pool18Part0396
    gPool1p18_pool18Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0413 : BasePool := (.leaf ⟨((-3035, -2320, -2980), (2720,
    -3995, 340), (-2620, -1460,
    3805)), 4, 0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0414 : BasePool := (.leaf ⟨((-4575, -1530, 450), (1278,
    -4335, -1746), (954, -1530,
    4497)), 0, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0415 : BasePool := (.node gPool1p18_pool18Part0413
    gPool1p18_pool18Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0416 : BasePool := (.leaf ⟨((-2385, 3930, -1530), (3006,
    2817, 2550), (2958, 306,
    -3825)), 0, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0417 : BasePool := (.leaf ⟨((4497, 954, -1530), (450,
    -4575,
    -1530), (-1746, 1278, -4335)),
    0, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0418 : BasePool := (.node gPool1p18_pool18Part0416
    gPool1p18_pool18Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0419 : BasePool := (.node gPool1p18_pool18Part0415
    gPool1p18_pool18Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0420 : BasePool := (.leaf ⟨((3633, -594, 3150), (-2970,
    -2415, 2970), (1206, -4158,
    -2175)), 0, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0421 : BasePool := (.leaf ⟨((-2145, 1746, -3978), (2790,
    -2847, -2754), (-3330, -3510,
    255)), 0, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0422 : BasePool := (.node gPool1p18_pool18Part0420
    gPool1p18_pool18Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0423 : BasePool := (.leaf ⟨((-255, 4806, -558), (4590,
    417,
    1494), (1530, -450,
    -4575)), 0, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0424 : BasePool := (.leaf ⟨((945, 630, -4710), (-4410,
    1905,
    -630), (1770, 4410, 945)),
    0, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0425 : BasePool := (.node gPool1p18_pool18Part0423
    gPool1p18_pool18Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0426 : BasePool := (.node gPool1p18_pool18Part0422
    gPool1p18_pool18Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0427 : BasePool := (.node gPool1p18_pool18Part0419
    gPool1p18_pool18Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0428 : BasePool := (.leaf ⟨((485, 2720, -3980), (80,
    3995,
    2740), (4820,
    -340, 355)), 2, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0429 : BasePool := (.leaf ⟨((485, 980, 4720), (1780,
    -4445,
    740), (4480, 1660, -805)),
    2, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0430 : BasePool := (.node gPool1p18_pool18Part0428
    gPool1p18_pool18Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0431 : BasePool := (.leaf ⟨((2995, 2240, -3080), (-2240,
    4205, 880), (3080, 880, 3635)), 3,
    0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0432 : BasePool := (.leaf ⟨((-595, -4520, 1640), (-680,
    1715, 4480), (-4760, 320, -845)), 3, 0, 18,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0433 : BasePool := (.node gPool1p18_pool18Part0431
    gPool1p18_pool18Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0434 : BasePool := (.node gPool1p18_pool18Part0430
    gPool1p18_pool18Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0435 : BasePool := (.leaf ⟨((-1955, -2380, -3740),
    (-2380,
    -2885, 3080), (-3740, 3080, -5)),
    3, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0436 : BasePool := (.leaf ⟨((-3245, 3560, -520), (3160,
    3155, 1880), (1720, 920, -4435)), 4, 0, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0437 : BasePool := (.node gPool1p18_pool18Part0435
    gPool1p18_pool18Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0438 : BasePool := (.leaf ⟨((-2725, 3280, -2300), (4000,
    2075, -1780), (-220, -2900, -3875)), 4, 0,
    15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0439 : BasePool := (.leaf ⟨((1473, -486, 4590), (4050,
    -2175, -1530), (2214, 4302, -255)), 0, 1, 1,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0440 : BasePool := (.node gPool1p18_pool18Part0438
    gPool1p18_pool18Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0441 : BasePool := (.node gPool1p18_pool18Part0437
    gPool1p18_pool18Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0442 : BasePool := (.node gPool1p18_pool18Part0434
    gPool1p18_pool18Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0443 : BasePool := (.node gPool1p18_pool18Part0427
    gPool1p18_pool18Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0444 : BasePool := (.node gPool1p18_pool18Part0412
    gPool1p18_pool18Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0445 : BasePool := (.leaf ⟨((801, 2718, 3930), (-282,
    -3951,
    2790),
    (4770, -690, -495)), 0, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0446 : BasePool := (.leaf ⟨((-1041, 4662, -810), (4338,
    609,
    -2070), (-1890,
    -1170, -4305)), 0, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0447 : BasePool := (.node gPool1p18_pool18Part0445
    gPool1p18_pool18Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0448 : BasePool := (.leaf ⟨((3105, -810, 3630), (-3714,
    -927, 2970), (198,
    -4686, -1215)), 0, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0449 : BasePool := (.leaf ⟨((2145, 3330, -2790), (-3978,
    255, -2754), (-1746,
    3510, 2847)), 0, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0450 : BasePool := (.node gPool1p18_pool18Part0448
    gPool1p18_pool18Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0451 : BasePool := (.node gPool1p18_pool18Part0447
    gPool1p18_pool18Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0452 : BasePool := (.leaf ⟨((-2175, -2970, 3150), (-4158,
    2415,
    -594), (-1206, -2970, -3633)), 0, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0453 : BasePool := (.leaf ⟨((-2655, 3930, -990), (1278,
    1935, 4254),
    (3846, 2070, -2097)), 0, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0454 : BasePool := (.node gPool1p18_pool18Part0452
    gPool1p18_pool18Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0455 : BasePool := (.leaf ⟨((-81, 150, -4842), (-4050,
    2655,
    150),
    (2658, 4050, 81)), 0, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0456 : BasePool := (.leaf ⟨((-2529, -1278, -3930), (822,
    -4671, 990), (-4050,
    -150, 2655)), 0, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0457 : BasePool := (.node gPool1p18_pool18Part0455
    gPool1p18_pool18Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0458 : BasePool := (.node gPool1p18_pool18Part0454
    gPool1p18_pool18Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0459 : BasePool := (.node gPool1p18_pool18Part0451
    gPool1p18_pool18Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0460 : BasePool := (.leaf ⟨((-639, 1902, 4410), (-3402,
    2961,
    -1770), (-3390, -3330, 945)), 0, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0461 : BasePool := (.leaf ⟨((-495, 4386, -1998), (2790,
    -1377,
    -3714), (-3930, -1530, -2385)), 0, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0462 : BasePool := (.node gPool1p18_pool18Part0460
    gPool1p18_pool18Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0463 : BasePool := (.leaf ⟨((-255, -3978, 2754), (-4770,
    -255, -810), (810, -2754, -3903)), 0, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0464 : BasePool := (.leaf ⟨((-3105, -1230, -3510), (810,
    4239,
    -2202), (3630, -1998, -2511)), 0, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0465 : BasePool := (.node gPool1p18_pool18Part0463
    gPool1p18_pool18Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0466 : BasePool := (.node gPool1p18_pool18Part0462
    gPool1p18_pool18Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0467 : BasePool := (.leaf ⟨((-2655, 3930, -990),
    (4050, 2529, -822), (-150, -1278, -4671)), 0, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0468 : BasePool := (.leaf ⟨((-4335, -1278, -1746),
    (1530, -4575, -450), (-1530, -954, 4497)), 0, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0469 : BasePool := (.node gPool1p18_pool18Part0467
    gPool1p18_pool18Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0470 : BasePool := (.leaf ⟨((2765, -880, 3880),
    (1808, -3931, -2180), (3544, 2692, -1915)), 2, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0471 : BasePool := (.leaf ⟨((4403, -1360, -1496),
    (-1360, -4645, 220), (-1496, 220, -4603)), 2, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0472 : BasePool := (.node gPool1p18_pool18Part0470
    gPool1p18_pool18Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0473 : BasePool := (.node gPool1p18_pool18Part0469
    gPool1p18_pool18Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0474 : BasePool := (.node gPool1p18_pool18Part0466
    gPool1p18_pool18Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0475 : BasePool := (.node gPool1p18_pool18Part0459
    gPool1p18_pool18Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0476 : BasePool := (.leaf ⟨((3485, -2380, 2380), (-1148,
    -4061, -2380), (3164, 1148, -3485)), 2, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0477 : BasePool := (.leaf ⟨((251, -868, -4760), (-4060,
    2555, -680), (2632, 4024, -595)), 2, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0478 : BasePool := (.node gPool1p18_pool18Part0476
    gPool1p18_pool18Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0479 : BasePool := (.leaf ⟨((1819, 3808, -2380), (2240,
    -2995, -3080), (-3892, 56, -2885)), 2, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0480 : BasePool := (.leaf ⟨((-1285, -1768, 4324), (920,
    4301, 2032), (-4580, 1360, -805)), 2, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0481 : BasePool := (.node gPool1p18_pool18Part0479
    gPool1p18_pool18Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0482 : BasePool := (.node gPool1p18_pool18Part0478
    gPool1p18_pool18Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0483 : BasePool := (.leaf ⟨((1445, -4624, -68), (880,
    205,
    4760), (-4540, -1432, 901)), 2, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0484 : BasePool := (.leaf ⟨((3181, -2560, 2608), (-3392,
    -3355, 844), (1360, -2380, -3995)), 3, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0485 : BasePool := (.node gPool1p18_pool18Part0483
    gPool1p18_pool18Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0486 : BasePool := (.leaf ⟨((-3973, -1640, -2236), (2600,
    -845, -4000), (964, -4480, 1573)), 3, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0487 : BasePool := (.leaf ⟨((2893, -3880, -224), (-920,
    -955, 4660), (-3776, -2740, -1307)), 3, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0488 : BasePool := (.node gPool1p18_pool18Part0486
    gPool1p18_pool18Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0489 : BasePool := (.node gPool1p18_pool18Part0485
    gPool1p18_pool18Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0490 : BasePool := (.node gPool1p18_pool18Part0482
    gPool1p18_pool18Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0491 : BasePool := (.leaf ⟨((485, -980, -4720), (-4652,
    -1339, -200), (-1264, 4552, -1075)), 3, 4,
    5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0492 : BasePool := (.leaf ⟨((595, 56, -4808), (680, 4795,
    140), (4760, -692, 581)), 3, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0493 : BasePool := (.node gPool1p18_pool18Part0491
    gPool1p18_pool18Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0494 : BasePool := (.leaf ⟨((-3365, 2180, 2720), (-1916,
    -4315, 1088), (2912, -320, 3859)), 4, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0495 : BasePool := (.leaf ⟨((2893, 920, 3776), (-3880,
    955,
    2740), (-224, -4660, 1307)), 4, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0496 : BasePool := (.node gPool1p18_pool18Part0494
    gPool1p18_pool18Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0497 : BasePool := (.node gPool1p18_pool18Part0493
    gPool1p18_pool18Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0498 : BasePool := (.leaf ⟨((-773, 4664, -1060), (4664,
    973,
    880), (1060, -880, -4645)), 4, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0499 : BasePool := (.leaf ⟨((-355, 2740, -3980), (3652,
    -2461, -2020), (-3164, -3148, -1885)), 4, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0500 : BasePool := (.node gPool1p18_pool18Part0498
    gPool1p18_pool18Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0501 : BasePool := (.leaf ⟨((-2915, 620, -3820), (-3748,
    739, 2980), (964, 4748, 35)), 4, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0502 : BasePool := (.leaf ⟨((-1699, -4268, 1540), (-220,
    -1565, -4580), (4532, -1676, 355)), 4, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0503 : BasePool := (.node gPool1p18_pool18Part0501
    gPool1p18_pool18Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0504 : BasePool := (.node gPool1p18_pool18Part0500
    gPool1p18_pool18Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0505 : BasePool := (.node gPool1p18_pool18Part0497
    gPool1p18_pool18Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0506 : BasePool := (.node gPool1p18_pool18Part0490
    gPool1p18_pool18Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0507 : BasePool := (.node gPool1p18_pool18Part0475
    gPool1p18_pool18Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0508 : BasePool := (.node gPool1p18_pool18Part0444
    gPool1p18_pool18Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0509 : BasePool := (.node gPool1p18_pool18Part0381
    gPool1p18_pool18Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p18_pool18Part0510 : BasePool := (.node gPool1p18_pool18Part0254
    gPool1p18_pool18Part0509)

/-- Generated certificate root. -/
noncomputable def pool18 : BasePool := gPool1p18_pool18Part0510

theorem pool18_ok : poolValid 17 19 dirs17 dirs19 pool18 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
