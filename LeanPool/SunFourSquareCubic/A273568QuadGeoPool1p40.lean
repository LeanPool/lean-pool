/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p40 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool40` for the quad geo pool1p40 case. -/
noncomputable abbrev gPool1p40_pool40Part0000 : BasePool := (.leaf ⟨((4645, 640, 1220), (640,
    2797,
    -3904), (-1220, 3904, 2597)), 2, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0001 : BasePool := (.leaf ⟨((-2053, 2296, 3740), (3896,
    -947, 2720),
    (2020, 4160, -1445)), 3, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0002 : BasePool := (.node gPool1p40_pool40Part0000
    gPool1p40_pool40Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0003 : BasePool := (.leaf ⟨((-4091, 2312, 1180), (1640,
    595,
    4520),
    (2012, 4216, -1285)), 3, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0004 : BasePool := (.leaf ⟨((4069, -1708, -2000), (340,
    3995, -2720), (2608,
    2144, 3475)), 3, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0005 : BasePool := (.node gPool1p40_pool40Part0003
    gPool1p40_pool40Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0006 : BasePool := (.node gPool1p40_pool40Part0002
    gPool1p40_pool40Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0007 : BasePool := (.leaf ⟨((3749, -3068, 80), (2300,
    2725,
    -3280),
    (2032, 2576, 3565)), 3, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0008 : BasePool := (.leaf ⟨((901, 4568, -1340), (4760,
    -845,
    320), (68,
    -1376, -4645)), 3, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0009 : BasePool := (.node gPool1p40_pool40Part0007
    gPool1p40_pool40Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0010 : BasePool := (.leaf ⟨((-2669, -2992, -2720), (1360,
    2405, -3980),
    (3808, -2956, -485)), 3, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0011 : BasePool := (.leaf ⟨((2245, 4280, 340), (-4216,
    2125,
    1088), (812,
    -800, 4709)), 3, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0012 : BasePool := (.node gPool1p40_pool40Part0010
    gPool1p40_pool40Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0013 : BasePool := (.node gPool1p40_pool40Part0009
    gPool1p40_pool40Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0014 : BasePool := (.node gPool1p40_pool40Part0006
    gPool1p40_pool40Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0015 : BasePool := (.leaf ⟨((2893, 2720, 2776), (2240,
    -3995,
    1580), (3176, 340, -3643)), 3, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0016 : BasePool := (.leaf ⟨((-4643, -1300, -476), (1180,
    -2845, -3740),
    (724, -3700, 3043)), 3, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0017 : BasePool := (.node gPool1p40_pool40Part0015
    gPool1p40_pool40Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0018 : BasePool := (.leaf ⟨((2221, 4280, 472), (4072,
    -1915,
    -1796),
    (-1400, 1220, -4475)), 3, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0019 : BasePool := (.leaf ⟨((1445, 4420, -1360), (-2236,
    1915, 3848), (4048,
    -520, 2611)), 3, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0020 : BasePool := (.node gPool1p40_pool40Part0018
    gPool1p40_pool40Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0021 : BasePool := (.node gPool1p40_pool40Part0017
    gPool1p40_pool40Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0022 : BasePool := (.leaf ⟨((-4499, -880, -1568), (-368,
    -3685,
    3124), (-1760, 3020, 3355)), 3, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0023 : BasePool := (.leaf ⟨((3101, -3620, -868), (-1268,
    35,
    -4676),
    (3500, 3220, -925)), 3, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0024 : BasePool := (.node gPool1p40_pool40Part0022
    gPool1p40_pool40Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0025 : BasePool := (.leaf ⟨((-1307, -3220, 3376), (-620,
    -3355,
    -3440), (4624, -1360, 493)), 3, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0026 : BasePool := (.leaf ⟨((-3707, 2600, -1724), (-520,
    -3155,
    -3640), (-3076, -2600, 2693)), 3, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0027 : BasePool := (.node gPool1p40_pool40Part0025
    gPool1p40_pool40Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0028 : BasePool := (.node gPool1p40_pool40Part0024
    gPool1p40_pool40Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0029 : BasePool := (.node gPool1p40_pool40Part0021
    gPool1p40_pool40Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0030 : BasePool := (.node gPool1p40_pool40Part0014
    gPool1p40_pool40Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0031 : BasePool := (.leaf ⟨((-2275,
    -1220, 4100), (-3796, -1565, -2572), (1972, -4420, -221)), 3, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0032 : BasePool := (.leaf ⟨((-1715,
    -4480, -680), (-3808, 1819, -2380), (2456, -308, -4165)), 3, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0033 : BasePool := (.node gPool1p40_pool40Part0031
    gPool1p40_pool40Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0034 : BasePool := (.leaf ⟨((-4667, 1256, 340), (856,
    3917,
    -2720), (-980, -2560, -3995)), 3, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0035 : BasePool := (.leaf ⟨((-3475, -2000, 2720), (-2608,
    4069, -340), (-2144, -1708, -3995)), 3, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0036 : BasePool := (.node gPool1p40_pool40Part0034
    gPool1p40_pool40Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0037 : BasePool := (.node gPool1p40_pool40Part0033
    gPool1p40_pool40Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0038 : BasePool := (.leaf ⟨((-2075, -4000, 1780), (4288,
    -1459, 1720), (-884, 2312, 4165)), 3, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0039 : BasePool := (.leaf ⟨((-4573, 1564, -340), (-436,
    -227, 4820), (1540, 4580, 355)), 3, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0040 : BasePool := (.node gPool1p40_pool40Part0038
    gPool1p40_pool40Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0041 : BasePool := (.leaf ⟨((4645, -1360, 220), (-1360,
    -4403, 1496), (-220, -1496, -4603)), 3, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0042 : BasePool := (.leaf ⟨((485, 3808, -2956), (-2720,
    2669, 2992), (3980, 1360, 2405)), 3, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0043 : BasePool := (.node gPool1p40_pool40Part0041
    gPool1p40_pool40Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0044 : BasePool := (.node gPool1p40_pool40Part0040
    gPool1p40_pool40Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0045 : BasePool := (.node gPool1p40_pool40Part0037
    gPool1p40_pool40Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0046 : BasePool := (.leaf ⟨((2875, 3476, 1768), (-3220,
    3355, -1360), (-2200, -368, 4301)), 3, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0047 : BasePool := (.leaf ⟨((-3875, 1916, 2188), (1780,
    4445, -740), (-2300, 212, -4259)), 3, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0048 : BasePool := (.node gPool1p40_pool40Part0046
    gPool1p40_pool40Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0049 : BasePool := (.leaf ⟨((-4195, 2284, 812), (2180,
    2845,
    3260), (1060, 3188, -3491)), 3, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0050 : BasePool := (.leaf ⟨((-3043, -2924, 2380), (-3076,
    157, -3740), (2180, -3860, -1955)), 4, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0051 : BasePool := (.node gPool1p40_pool40Part0049
    gPool1p40_pool40Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0052 : BasePool := (.node gPool1p40_pool40Part0048
    gPool1p40_pool40Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0053 : BasePool := (.leaf ⟨((1379, 772, -4580), (2900,
    -3875, 220), (-3628, -2804, -1565)), 4, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0054 : BasePool := (.leaf ⟨((-4499, 368, 1760), (-880,
    3685,
    -3020), (-1568, -3124, -3355)), 4, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0055 : BasePool := (.node gPool1p40_pool40Part0053
    gPool1p40_pool40Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0056 : BasePool := (.leaf ⟨((-571, -3860, 2872), (3628,
    -2245, -2296), (3160, 1880, 3155)), 4, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0057 : BasePool := (.leaf ⟨((-4763, -880, 116), (-80,
    -205,
    -4840), (884, -4760, 187)), 4, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0058 : BasePool := (.node gPool1p40_pool40Part0056
    gPool1p40_pool40Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0059 : BasePool := (.node gPool1p40_pool40Part0055
    gPool1p40_pool40Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0060 : BasePool := (.node gPool1p40_pool40Part0052
    gPool1p40_pool40Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0061 : BasePool := (.node gPool1p40_pool40Part0045
    gPool1p40_pool40Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0062 : BasePool := (.node gPool1p40_pool40Part0030
    gPool1p40_pool40Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0063 : BasePool := (.leaf ⟨((1363, 4280, -1816), (1960,
    -2245, -3820), (-4216, 340,
    -2363)), 4, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0064 : BasePool := (.leaf ⟨((1309, 3740, -2788), (3988,
    605,
    2684), (2420, -3020, -2915)),
    4, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0065 : BasePool := (.node gPool1p40_pool40Part0063
    gPool1p40_pool40Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0066 : BasePool := (.leaf ⟨((3397, -1720, 2996), (-3160,
    -3245, 1720), (1396, -3160,
    -3397)), 4, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0067 : BasePool := (.leaf ⟨((493, 3440, -3376), (-1360,
    3355, 3220), (4624, 620, 1307)),
    4, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0068 : BasePool := (.node gPool1p40_pool40Part0066
    gPool1p40_pool40Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0069 : BasePool := (.node gPool1p40_pool40Part0065
    gPool1p40_pool40Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0070 : BasePool := (.leaf ⟨((845, -320, -4760), (1376,
    4645,
    -68), (4568, -1340,
    901)), 4, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0071 : BasePool := (.leaf ⟨((-1955, -2380, 3740), (-4316,
    1955, -1012), (-1012, -3740,
    -2909)), 4, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0072 : BasePool := (.node gPool1p40_pool40Part0070
    gPool1p40_pool40Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0073 : BasePool := (.leaf ⟨((2963, 1360, -3584), (-3280,
    -1445, -3260), (-1984,
    4420, 37)), 4, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0074 : BasePool := (.leaf ⟨((-3491, -1060, 3188), (-812,
    -4195, -2284), (3260, -2180,
    2845)), 4, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0075 : BasePool := (.node gPool1p40_pool40Part0073
    gPool1p40_pool40Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0076 : BasePool := (.node gPool1p40_pool40Part0072
    gPool1p40_pool40Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0077 : BasePool := (.node gPool1p40_pool40Part0069
    gPool1p40_pool40Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0078 : BasePool := (.leaf ⟨((-4573, 340, 1564), (1540,
    -355,
    4580), (436, 4820, 227)), 4, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0079 : BasePool := (.leaf ⟨((-827, -364, 4760), (-4564,
    1477, -680),
    (-1400, -4600, -595)), 4, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0080 : BasePool := (.node gPool1p40_pool40Part0078
    gPool1p40_pool40Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0081 : BasePool := (.leaf ⟨((485, 4720, -980), (-4112,
    -109,
    -2560),
    (-2516, 1088, 3995)), 4, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0082 : BasePool := (.leaf ⟨((-1883, -1456, 4220), (4144,
    1133, 2240), (-1660,
    4480, 805)), 4, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0083 : BasePool := (.node gPool1p40_pool40Part0081
    gPool1p40_pool40Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0084 : BasePool := (.node gPool1p40_pool40Part0080
    gPool1p40_pool40Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0085 : BasePool := (.leaf ⟨((3043, 3476, 1460), (-476,
    -1507, 4580),
    (3740, -3020, -605)), 4, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0086 : BasePool := (.leaf ⟨((2725, 1244, -3808), (-220,
    4645, 1360), (4000,
    -592, 2669)), 4, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0087 : BasePool := (.node gPool1p40_pool40Part0085
    gPool1p40_pool40Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0088 : BasePool := (.leaf ⟨((-4475, -1816, -388), (1720,
    -4435, 920), (-700,
    712, 4741)), 4, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0089 : BasePool := (.leaf ⟨((2845, -1300, -3700), (-3260,
    1757, -3124), (2180, 4324,
    157)), 4, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0090 : BasePool := (.node gPool1p40_pool40Part0088
    gPool1p40_pool40Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0091 : BasePool := (.node gPool1p40_pool40Part0087
    gPool1p40_pool40Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0092 : BasePool := (.node gPool1p40_pool40Part0084
    gPool1p40_pool40Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0093 : BasePool := (.node gPool1p40_pool40Part0077
    gPool1p40_pool40Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0094 : BasePool := (.leaf ⟨((5, 4840, 220), (-3080, 173,
    -3736), (-3740, -136, 3077)), 4, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0095 : BasePool := (.leaf ⟨((-4195, -140, -2420), (2180,
    -2333,
    -3644), (-1060, -4244, 2083)), 4, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0096 : BasePool := (.node gPool1p40_pool40Part0094
    gPool1p40_pool40Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0097 : BasePool := (.leaf ⟨((-3805, -404, -2972), (2980,
    35,
    -3820), (340, -4828, 221)), 4, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0098 : BasePool := (.leaf ⟨((2405, 2368, -3476), (4160,
    -749, 2368),
    (620, -4160, -2405)), 4, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0099 : BasePool := (.node gPool1p40_pool40Part0097
    gPool1p40_pool40Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0100 : BasePool := (.node gPool1p40_pool40Part0096
    gPool1p40_pool40Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0101 : BasePool := (.leaf ⟨((-3105, -3510, -1230),
    (-1530,
    -255, 4590), (-3390, 3330, -945)), 0, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0102 : BasePool := (.leaf ⟨((-901, 1768, 4420), (1768,
    4301,
    -1360), (-4420, 1360, -1445)), 4, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0103 : BasePool := (.node gPool1p40_pool40Part0101
    gPool1p40_pool40Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0104 : BasePool := (.leaf ⟨((1075, -3400, 3280), (-4280,
    -2125, -800), (2000, -2720, -3475)), 3, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0105 : BasePool := (.leaf ⟨((801, 282, -4770), (2718,
    3951,
    690), (3930, -2790, 495)), 0, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0106 : BasePool := (.node gPool1p40_pool40Part0104
    gPool1p40_pool40Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0107 : BasePool := (.node gPool1p40_pool40Part0103
    gPool1p40_pool40Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0108 : BasePool := (.node gPool1p40_pool40Part0100
    gPool1p40_pool40Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0109 : BasePool := (.leaf ⟨((4435, -520, -1880),
    (-1720, -3245, -3160), (-920, 3560, -3155)), 3, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0110 : BasePool := (.leaf ⟨((1955, -2180, 3860),
    (-4420, -635, 1880), (-340, -4280, -2245)), 3, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0111 : BasePool := (.node gPool1p40_pool40Part0109
    gPool1p40_pool40Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0112 : BasePool := (.leaf ⟨((-1551, 4230,
    -1782), (-990, -2145, -4230), (-4482, -990, 1551)), 0, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0113 : BasePool := (.leaf ⟨((-2385, -4170,
    -630), (1134, 63, -4710), (4062, -2466, 945)), 0, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0114 : BasePool := (.node gPool1p40_pool40Part0112
    gPool1p40_pool40Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0115 : BasePool := (.node gPool1p40_pool40Part0111
    gPool1p40_pool40Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0116 : BasePool := (.leaf ⟨((4257,
    -126, -2310), (2310, 495, 4230), (126, -4818, 495)), 0, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0117 : BasePool := (.leaf ⟨((955, 4660,
    -920), (1460, 605, 4580), (4520, -1180, -1285)), 1, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0118 : BasePool := (.node gPool1p40_pool40Part0116
    gPool1p40_pool40Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0119 : BasePool := (.leaf ⟨((-1285, 1180,
    4520), (-4580, 605, -1460), (-920, -4660, 955)), 3, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0120 : BasePool := (.leaf ⟨((-849, 1818, 4410),
    (3582, 3201, -630), (-3150, 3150, -1905)), 0, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0121 : BasePool := (.node gPool1p40_pool40Part0119
    gPool1p40_pool40Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0122 : BasePool := (.node gPool1p40_pool40Part0118
    gPool1p40_pool40Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0123 : BasePool := (.node gPool1p40_pool40Part0115
    gPool1p40_pool40Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0124 : BasePool := (.node gPool1p40_pool40Part0108
    gPool1p40_pool40Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0125 : BasePool := (.node gPool1p40_pool40Part0093
    gPool1p40_pool40Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0126 : BasePool := (.node gPool1p40_pool40Part0062
    gPool1p40_pool40Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0127 : BasePool := (.leaf ⟨((-2175, -1530, 4050), (4302,
    -255, 2214), (-486, 4590, 1473)), 0, 3, 3,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0128 : BasePool := (.leaf ⟨((-879, -1278, -4590), (-3222,
    -3279, 1530), (-3510, 3330, -255)), 0, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0129 : BasePool := (.node gPool1p40_pool40Part0127
    gPool1p40_pool40Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0130 : BasePool := (.leaf ⟨((417, 1494, -4590), (-450,
    -4575, -1530), (-4806, 558, -255)), 0, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0131 : BasePool := (.leaf ⟨((-571, -3628, -3160), (-3860,
    2245, -1880), (2872, 2296, -3155)), 1, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0132 : BasePool := (.node gPool1p40_pool40Part0130
    gPool1p40_pool40Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0133 : BasePool := (.node gPool1p40_pool40Part0129
    gPool1p40_pool40Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0134 : BasePool := (.leaf ⟨((-3995, -1460, 2320), (2380,
    187, 4216), (-1360, 4616, 563)), 1, 5, 18,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0135 : BasePool := (.leaf ⟨((-3917, -1256, -2560), (856,
    -4667, 980), (-2720, 340, 3995)), 2, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0136 : BasePool := (.node gPool1p40_pool40Part0134
    gPool1p40_pool40Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0137 : BasePool := (.leaf ⟨((3365, 2180, -2720), (-1916,
    4315, 1088), (2912, 320, 3859)), 2, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0138 : BasePool := (.leaf ⟨((3485, 3164, -1148), (2380,
    -3485, -2380), (-2380, 1148, -4061)), 2, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0139 : BasePool := (.node gPool1p40_pool40Part0137
    gPool1p40_pool40Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0140 : BasePool := (.node gPool1p40_pool40Part0136
    gPool1p40_pool40Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0141 : BasePool := (.node gPool1p40_pool40Part0133
    gPool1p40_pool40Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0142 : BasePool := (.leaf ⟨((-389, -3652, 3160), (-4100,
    1925, 1720), (-2552, -2536,
    -3245)), 3, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0143 : BasePool := (.leaf ⟨((3355, 620, -3440), (404,
    -4805,
    -472), (-3472, 40, -3379)),
    3, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0144 : BasePool := (.node gPool1p40_pool40Part0142
    gPool1p40_pool40Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0145 : BasePool := (.leaf ⟨((2669, 4000, -592), (3808,
    -2725, -1244), (-1360, 220,
    -4645)), 3, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0146 : BasePool := (.leaf ⟨((4315, 2180, -320), (508,
    -1669,
    -4520), (-2144, 3992,
    -1715)), 3, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0147 : BasePool := (.node gPool1p40_pool40Part0145
    gPool1p40_pool40Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0148 : BasePool := (.node gPool1p40_pool40Part0144
    gPool1p40_pool40Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0149 : BasePool := (.leaf ⟨((-1811, 2048, 4000), (4480,
    485,
    1780), (352,
    4364, -2075)), 3, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0150 : BasePool := (.leaf ⟨((-955, 2740, -3880), (2188,
    -3259, -2840), (-4216,
    -2312, -595)), 3, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0151 : BasePool := (.node gPool1p40_pool40Part0149
    gPool1p40_pool40Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0152 : BasePool := (.leaf ⟨((485, 1264, 4652), (-4720,
    1075,
    200), (-980,
    -4552, 1339)), 3, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0153 : BasePool := (.leaf ⟨((-3635, 2552, 1936), (-3080,
    -3589, -1052), (880, -2020,
    4315)), 3, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0154 : BasePool := (.node gPool1p40_pool40Part0152
    gPool1p40_pool40Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0155 : BasePool := (.node gPool1p40_pool40Part0151
    gPool1p40_pool40Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0156 : BasePool := (.node gPool1p40_pool40Part0148
    gPool1p40_pool40Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0157 : BasePool := (.node gPool1p40_pool40Part0141
    gPool1p40_pool40Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0158 : BasePool := (.leaf ⟨((1243, -976, 4580), (-4624,
    493,
    1360), (-740, -4720, -805)), 4, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0159 : BasePool := (.leaf ⟨((-1615, -3230, -3230), (2698,
    -3439,
    2090), (-3686, -1102, 2945)), 4, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0160 : BasePool := (.node gPool1p40_pool40Part0158
    gPool1p40_pool40Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0161 : BasePool := (.leaf ⟨((-2405, 1300, -4000), (-3700,
    -2845, 1300), (-2000, 3700, 2405)), 2, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0162 : BasePool := (.leaf ⟨((1565, 2924, 3532), (4420,
    -1955,
    -340), (1220, 3332, -3299)), 2, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0163 : BasePool := (.node gPool1p40_pool40Part0161
    gPool1p40_pool40Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0164 : BasePool := (.node gPool1p40_pool40Part0160
    gPool1p40_pool40Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0165 : BasePool := (.leaf ⟨((1445, -68, -4624),
    (-3260, -3451, -968), (-3280, 3400, -1075)), 3, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0166 : BasePool := (.leaf ⟨((2125, 3400, 2720),
    (-1720, -2125, 4000), (4000, -2720, 275)), 2, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0167 : BasePool := (.node gPool1p40_pool40Part0165
    gPool1p40_pool40Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0168 : BasePool := (.leaf ⟨((-2531, -3908,
    -1340), (3980, -1885, -2020), (1108, -2156, 4195)), 1, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0169 : BasePool := (.leaf ⟨((3181, 2560,
    2608), (3392, -3355, -844), (1360, 2380, -3995)), 1, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0170 : BasePool := (.node gPool1p40_pool40Part0168
    gPool1p40_pool40Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0171 : BasePool := (.node gPool1p40_pool40Part0167
    gPool1p40_pool40Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0172 : BasePool := (.node gPool1p40_pool40Part0164
    gPool1p40_pool40Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0173 : BasePool := (.leaf ⟨((733, -4156, 2380), (1844,
    2467,
    3740), (-4420, 340, 1955)), 3, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0174 : BasePool := (.leaf ⟨((4709,
    340, 1088), (-212, 4805, -584), (-1120, 520, 4685)), 3, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0175 : BasePool := (.node gPool1p40_pool40Part0173
    gPool1p40_pool40Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0176 : BasePool := (.leaf ⟨((805,
    -4720, -740), (-4016, -1075, 2488), (-2588, 200, -4091)), 3, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0177 : BasePool := (.leaf ⟨((-2971,
    2672, 2740), (3280, 3565, 80), (-1972, 1904, -3995)), 2, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0178 : BasePool := (.node gPool1p40_pool40Part0176
    gPool1p40_pool40Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0179 : BasePool := (.node gPool1p40_pool40Part0175
    gPool1p40_pool40Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0180 : BasePool := (.leaf ⟨((-1915, 2180, -3880), (4156,
    -635, -2408), (-1592, -4280, -1619)), 1, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0181 : BasePool := (.leaf ⟨((-2203, 1804, 3920), (-2804,
    2747, -2840), (-3280, -3560, -205)), 3, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0182 : BasePool := (.node gPool1p40_pool40Part0180
    gPool1p40_pool40Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0183 : BasePool := (.leaf ⟨((2915, 620, -3820), (3020,
    -3355, 1760), (-2420, -3440, -2405)), 1, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0184 : BasePool := (.leaf ⟨((-2875, -3220, 2200), (-3500,
    925, -3220), (1720, -3500, -2875)), 2, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0185 : BasePool := (.node gPool1p40_pool40Part0183
    gPool1p40_pool40Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0186 : BasePool := (.node gPool1p40_pool40Part0182
    gPool1p40_pool40Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0187 : BasePool := (.node gPool1p40_pool40Part0179
    gPool1p40_pool40Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0188 : BasePool := (.node gPool1p40_pool40Part0172
    gPool1p40_pool40Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0189 : BasePool := (.node gPool1p40_pool40Part0157
    gPool1p40_pool40Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0190 : BasePool := (.leaf ⟨((-3375, 1470, -3150), (-3402,
    -495, 3414), (714,
    4590, 1377)), 0, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0191 : BasePool := (.leaf ⟨((-63, -4170, 2466), (-1134,
    -2385, -4062), (4710, -630,
    -945)), 0, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0192 : BasePool := (.node gPool1p40_pool40Part0190
    gPool1p40_pool40Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0193 : BasePool := (.leaf ⟨((81, 4050, 2658), (-150,
    -2655,
    4050), (4842, -150,
    81)), 0, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0194 : BasePool := (.leaf ⟨((-495, -4230, 2310), (-4818,
    495, -126), (-126, -2310, -4257)),
    0, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0195 : BasePool := (.node gPool1p40_pool40Part0193
    gPool1p40_pool40Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0196 : BasePool := (.node gPool1p40_pool40Part0192
    gPool1p40_pool40Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0197 : BasePool := (.leaf ⟨((-3441, -1962, 2790), (738,
    3441, 3330), (-3330, 2790,
    -2145)), 0, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0198 : BasePool := (.leaf ⟨((2149, -4268, -800), (-2900,
    -2075, 3280), (-3232, -976,
    -3475)), 1, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0199 : BasePool := (.node gPool1p40_pool40Part0197
    gPool1p40_pool40Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0200 : BasePool := (.leaf ⟨((-3259, -2740, 2312), (2188,
    955, 4216), (-2840, 3880,
    595)), 1, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0201 : BasePool := (.leaf ⟨((-2083, 4244, -1060), (3644,
    2333, 2180), (2420, 140, -4195)),
    1, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0202 : BasePool := (.node gPool1p40_pool40Part0200
    gPool1p40_pool40Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0203 : BasePool := (.node gPool1p40_pool40Part0199
    gPool1p40_pool40Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0204 : BasePool := (.node gPool1p40_pool40Part0196
    gPool1p40_pool40Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0205 : BasePool := (.leaf ⟨((-4627, 464, 1360), (1136,
    -1627, 4420), (880,
    4540, 1445)), 2, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0206 : BasePool := (.leaf ⟨((3763, 1384, 2720), (2984,
    -763,
    -3740), (-640, 4580,
    -1445)), 2, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0207 : BasePool := (.node gPool1p40_pool40Part0205
    gPool1p40_pool40Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0208 : BasePool := (.leaf ⟨((-2693, -1724, -3640),
    (-3076,
    3707, 520), (2600,
    2600, -3155)), 2, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0209 : BasePool := (.leaf ⟨((-1427, -3920, -2464), (3920,
    -2395, 1540), (-2464,
    -1540, 3877)), 2, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0210 : BasePool := (.node gPool1p40_pool40Part0208
    gPool1p40_pool40Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0211 : BasePool := (.node gPool1p40_pool40Part0207
    gPool1p40_pool40Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0212 : BasePool := (.leaf ⟨((-4435, 520, 1880), (-296,
    -4795, 628),
    (1928, 460, 4421)), 3, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0213 : BasePool := (.leaf ⟨((4333, 320, -2144), (-320,
    -4645, -1340), (-2144,
    1340, -4133)), 3, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0214 : BasePool := (.node gPool1p40_pool40Part0212
    gPool1p40_pool40Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0215 : BasePool := (.leaf ⟨((4421, -1928, -460), (-1880,
    -4435, 520), (-628,
    -296, -4795)), 3, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0216 : BasePool := (.leaf ⟨((3553, -3230, 646), (-2090,
    -2945, -3230), (2546, 2090,
    -3553)), 1, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0217 : BasePool := (.node gPool1p40_pool40Part0215
    gPool1p40_pool40Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0218 : BasePool := (.node gPool1p40_pool40Part0214
    gPool1p40_pool40Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0219 : BasePool := (.node gPool1p40_pool40Part0211
    gPool1p40_pool40Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0220 : BasePool := (.node gPool1p40_pool40Part0204
    gPool1p40_pool40Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0221 : BasePool := (.leaf ⟨((-95, 4750, -950), (3610,
    703,
    3154), (3230, -646, -3553)), 1, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0222 : BasePool := (.leaf ⟨((801, -282, -4770), (-2718,
    3951, -690),
    (3930, 2790, 495)), 0, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0223 : BasePool := (.node gPool1p40_pool40Part0221
    gPool1p40_pool40Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0224 : BasePool := (.leaf ⟨((-955, 1460, -4520), (4660,
    -605, -1180),
    (-920, -4580, -1285)), 2, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0225 : BasePool := (.leaf ⟨((1157, -3076, 3560), (-4676,
    -1157, 520), (520,
    -3560, -3245)), 1, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0226 : BasePool := (.node gPool1p40_pool40Part0224
    gPool1p40_pool40Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0227 : BasePool := (.node gPool1p40_pool40Part0223
    gPool1p40_pool40Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0228 : BasePool := (.leaf ⟨((4189, 1852, 1580), (-1460,
    -605,
    4580), (1948, -4436, 35)), 2, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0229 : BasePool := (.leaf ⟨((2333, -2740, 3244), (4060,
    355,
    -2620),
    (1244, 3980, 2467)), 2, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0230 : BasePool := (.node gPool1p40_pool40Part0228
    gPool1p40_pool40Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0231 : BasePool := (.leaf ⟨((-539, -2060, 4352), (4748,
    -955, 136),
    (800, 4280, 2125)), 2, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0232 : BasePool := (.leaf ⟨((-4667, 1300, 56), (-620,
    -2405,
    4160), (1144,
    4000, 2483)), 2, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0233 : BasePool := (.node gPool1p40_pool40Part0231
    gPool1p40_pool40Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0234 : BasePool := (.node gPool1p40_pool40Part0230
    gPool1p40_pool40Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0235 : BasePool := (.node gPool1p40_pool40Part0227
    gPool1p40_pool40Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0236 : BasePool := (.leaf ⟨((-4387, 1580, -1316), (-1180,
    605, 4660), (1684, 4540, -163)), 2, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0237 : BasePool := (.leaf ⟨((1285, 4520, 1180), (-3112,
    1741,
    -3280), (-3484, 112, 3365)), 3, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0238 : BasePool := (.node gPool1p40_pool40Part0236
    gPool1p40_pool40Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0239 : BasePool := (.leaf ⟨((-95, -3610, -3230), (2242,
    2831,
    -3230), (4294, -1558, 1615)), 3, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0240 : BasePool := (.leaf ⟨((1229, -2840, 3728), (4072,
    2555, 604),
    (-2320, 2980, 3035)), 3, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0241 : BasePool := (.node gPool1p40_pool40Part0239
    gPool1p40_pool40Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0242 : BasePool := (.node gPool1p40_pool40Part0238
    gPool1p40_pool40Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0243 : BasePool := (.leaf ⟨((-3451, -2968, -1660), (-680,
    -1715, 4480), (-3332, 3424, 805)), 1, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0244 : BasePool := (.leaf ⟨((-4301, 2200, -368), (1768,
    2875,
    -3476), (-1360, -3220, -3355)), 1, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0245 : BasePool := (.node gPool1p40_pool40Part0243
    gPool1p40_pool40Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0246 : BasePool := (.leaf ⟨((-3035, -3644, -992), (2620,
    -1115, -3920), (2720, -2992, 2669)), 1, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0247 : BasePool := (.leaf ⟨((2075, 352, -4364), (4000,
    1811,
    2048), (1780, -4480, 485)), 4, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0248 : BasePool := (.node gPool1p40_pool40Part0246
    gPool1p40_pool40Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0249 : BasePool := (.node gPool1p40_pool40Part0245
    gPool1p40_pool40Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0250 : BasePool := (.node gPool1p40_pool40Part0242
    gPool1p40_pool40Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0251 : BasePool := (.node gPool1p40_pool40Part0235
    gPool1p40_pool40Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0252 : BasePool := (.node gPool1p40_pool40Part0220
    gPool1p40_pool40Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0253 : BasePool := (.node gPool1p40_pool40Part0189
    gPool1p40_pool40Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0254 : BasePool := (.node gPool1p40_pool40Part0126
    gPool1p40_pool40Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0255 : BasePool := (.leaf ⟨((-4435, -712, -1816), (920,
    -4741, -388), (-1720, -700, 4475)), 1, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0256 : BasePool := (.leaf ⟨((2893, -3776, 920), (-224,
    -1307, -4660), (3880, 2740, -955)), 2, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0257 : BasePool := (.node gPool1p40_pool40Part0255
    gPool1p40_pool40Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0258 : BasePool := (.leaf ⟨((-2405, 1300, -4000), (-3820,
    1253, 2704), (1760, 4496, 403)), 2, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0259 : BasePool := (.leaf ⟨((-1309, -212, -4660), (-3740,
    -2845, 1180), (-2788, 3916, 605)), 3, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0260 : BasePool := (.node gPool1p40_pool40Part0258
    gPool1p40_pool40Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0261 : BasePool := (.node gPool1p40_pool40Part0257
    gPool1p40_pool40Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0262 : BasePool := (.leaf ⟨((-763, 1384, -4580), (-2984,
    -3763, -640), (-3740, 2720, 1445)), 4, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0263 : BasePool := (.leaf ⟨((4475, 1400, 1220), (-1592,
    4531, 640), (-956, -992, 4645)), 1, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0264 : BasePool := (.node gPool1p40_pool40Part0262
    gPool1p40_pool40Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0265 : BasePool := (.leaf ⟨((-205, 4336, -2152), (3920,
    -1115, -2620), (-2840, -1852, -3461)), 3, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0266 : BasePool := (.leaf ⟨((2245, -4232, 724), (2840,
    851,
    -3832), (3220, 2200, 2875)), 1, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0267 : BasePool := (.node gPool1p40_pool40Part0265
    gPool1p40_pool40Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0268 : BasePool := (.node gPool1p40_pool40Part0264
    gPool1p40_pool40Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0269 : BasePool := (.node gPool1p40_pool40Part0261
    gPool1p40_pool40Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0270 : BasePool := (.leaf ⟨((-95, 2090, -4370), (418,
    -4351,
    -2090), (-4826, -418, -95)), 3, 1, 5,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0271 : BasePool := (.leaf ⟨((-763, -1316, -4600), (484,
    4613, -1400), (4760, -680, -595)), 3, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0272 : BasePool := (.node gPool1p40_pool40Part0270
    gPool1p40_pool40Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0273 : BasePool := (.leaf ⟨((2765, 3880, -880), (2728,
    -2629, -3020), (-2896, 1228, -3685)), 3, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0274 : BasePool := (.leaf ⟨((1075, -4720, 200), (4016,
    805,
    -2588), (2488, 740, 4091)), 4, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0275 : BasePool := (.node gPool1p40_pool40Part0273
    gPool1p40_pool40Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0276 : BasePool := (.node gPool1p40_pool40Part0272
    gPool1p40_pool40Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0277 : BasePool := (.leaf ⟨((945, -1770, -4410), (-2322,
    -4095, 1146), (-4146, 1890, -1647)), 0, 3, 9,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0278 : BasePool := (.leaf ⟨((-207, -3930, 2826), (-3726,
    1935, 2418), (-3090, -2070, -3105)), 0, 3, 11,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0279 : BasePool := (.node gPool1p40_pool40Part0277
    gPool1p40_pool40Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0280 : BasePool := (.leaf ⟨((3633, 2970, 1206), (-594,
    2415,
    -4158), (-3150, 2970, 2175)), 0, 3, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0281 : BasePool := (.leaf ⟨((2385, 2958, -3006), (1530,
    -3825, -2550), (-3930, 306, -2817)), 0, 5, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0282 : BasePool := (.node gPool1p40_pool40Part0280
    gPool1p40_pool40Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0283 : BasePool := (.node gPool1p40_pool40Part0279
    gPool1p40_pool40Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0284 : BasePool := (.node gPool1p40_pool40Part0276
    gPool1p40_pool40Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0285 : BasePool := (.node gPool1p40_pool40Part0269
    gPool1p40_pool40Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0286 : BasePool := (.leaf ⟨((-495, -3930, -2790), (-4770,
    801, -282), (690,
    2718, -3951)), 0, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0287 : BasePool := (.leaf ⟨((-355, 4820, -340), (-196,
    -355,
    -4828), (-4828, -340,
    221)), 1, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0288 : BasePool := (.node gPool1p40_pool40Part0286
    gPool1p40_pool40Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0289 : BasePool := (.leaf ⟨((-3077, -3740, -136), (220,
    -5,
    -4840), (3736, -3080,
    173)), 2, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0290 : BasePool := (.leaf ⟨((-901, -3640, -3068), (1768,
    -3155, 3224), (-4420, -520, 1915)),
    2, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0291 : BasePool := (.node gPool1p40_pool40Part0289
    gPool1p40_pool40Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0292 : BasePool := (.node gPool1p40_pool40Part0288
    gPool1p40_pool40Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0293 : BasePool := (.leaf ⟨((-4403, -2000, 296), (1360,
    -2405, 3980), (-1496, 3700,
    2747)), 2, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0294 : BasePool := (.leaf ⟨((3269, -3400, 1108), (3208,
    2125, -2944), (1580, 2720, 3685)),
    2, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0295 : BasePool := (.node gPool1p40_pool40Part0293
    gPool1p40_pool40Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0296 : BasePool := (.leaf ⟨((2363, 3400, 2516), (-3880,
    595,
    2840), (1684, -3400, 3013)), 3,
    3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0297 : BasePool := (.leaf ⟨((493, -4624, 1360), (-3376,
    -1307, -3220), (3440, -620, -3355)), 3, 4, 10,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0298 : BasePool := (.node gPool1p40_pool40Part0296
    gPool1p40_pool40Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0299 : BasePool := (.node gPool1p40_pool40Part0295
    gPool1p40_pool40Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0300 : BasePool := (.node gPool1p40_pool40Part0292
    gPool1p40_pool40Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0301 : BasePool := (.leaf ⟨((-59, -4840, 212), (488, 205,
    4816), (-4820, 80, 485)),
    4, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0302 : BasePool := (.leaf ⟨((173, 136, 4840), (-3736,
    -3077,
    220), (3080, -3740, -5)), 4, 4, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0303 : BasePool := (.node gPool1p40_pool40Part0301
    gPool1p40_pool40Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0304 : BasePool := (.leaf ⟨((1565, -1220, 4420), (3532,
    3299, -340), (-2924, 3332, 1955)), 4, 4, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0305 : BasePool := (.leaf ⟨((-485, 80, 4820), (-1552,
    -4589,
    -80), (4564, -1552, 485)), 4, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0306 : BasePool := (.node gPool1p40_pool40Part0304
    gPool1p40_pool40Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0307 : BasePool := (.node gPool1p40_pool40Part0303
    gPool1p40_pool40Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0308 : BasePool := (.leaf ⟨((-2747, -1804, 3560), (-2804,
    -2203, -3280), (2840, -3920, 205)), 4, 4,
    15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0309 : BasePool := (.leaf ⟨((-1615, 646, -4522), (1330,
    4655, 190), (4370, -1178, -1729)), 3, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0310 : BasePool := (.node gPool1p40_pool40Part0308
    gPool1p40_pool40Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0311 : BasePool := (.leaf ⟨((3805, 1460, 2620), (-340,
    -3995, 2720), (2980, -2320, -3035)), 3, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0312 : BasePool := (.leaf ⟨((2275, 4100, -1220), (-4220,
    1925, -1400), (-700, 1720, 4475)), 3, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0313 : BasePool := (.node gPool1p40_pool40Part0311
    gPool1p40_pool40Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0314 : BasePool := (.node gPool1p40_pool40Part0310
    gPool1p40_pool40Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0315 : BasePool := (.node gPool1p40_pool40Part0307
    gPool1p40_pool40Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0316 : BasePool := (.node gPool1p40_pool40Part0300
    gPool1p40_pool40Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0317 : BasePool := (.node gPool1p40_pool40Part0285
    gPool1p40_pool40Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0318 : BasePool := (.leaf ⟨((-3035, 2620, -2720), (3644,
    1115, -2992), (-992,
    -3920, -2669)), 1, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0319 : BasePool := (.leaf ⟨((-2669, -3808, -1360),
    (-3808,
    1819, 2380), (-1360,
    2380, -3995)), 4, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0320 : BasePool := (.node gPool1p40_pool40Part0318
    gPool1p40_pool40Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0321 : BasePool := (.leaf ⟨((-2125, -1720, 4000), (3400,
    2125, 2720),
    (-2720, 4000, 275)), 2, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0322 : BasePool := (.leaf ⟨((1075, 4280, 2000), (-3400,
    2125, -2720), (-3280,
    -800, 3475)), 4, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0323 : BasePool := (.node gPool1p40_pool40Part0321
    gPool1p40_pool40Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0324 : BasePool := (.node gPool1p40_pool40Part0320
    gPool1p40_pool40Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0325 : BasePool := (.leaf ⟨((-1507, 4580, -476), (-3020,
    -605,
    3740), (3476, 1460, 3043)), 2, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0326 : BasePool := (.leaf ⟨((-4655, -1178, 646), (190,
    1729,
    4522),
    (-1330, 4370, -1615)), 1, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0327 : BasePool := (.node gPool1p40_pool40Part0325
    gPool1p40_pool40Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0328 : BasePool := (.leaf ⟨((3995, 2720, -340), (1088,
    -2125, -4216),
    (-2516, 3400, -2363)), 1, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0329 : BasePool := (.leaf ⟨((2275, 700, 4220), (1220,
    4475,
    -1400), (-4100,
    1720, 1925)), 2, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0330 : BasePool := (.node gPool1p40_pool40Part0328
    gPool1p40_pool40Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0331 : BasePool := (.node gPool1p40_pool40Part0327
    gPool1p40_pool40Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0332 : BasePool := (.node gPool1p40_pool40Part0324
    gPool1p40_pool40Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0333 : BasePool := (.leaf ⟨((485, -3980, -2720), (4820,
    355,
    340), (-80, -2740, 3995)), 4, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0334 : BasePool := (.leaf ⟨((-2245, 3860, 1880), (340,
    -1955, 4420),
    (4280, 2180, 635)), 1, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0335 : BasePool := (.node gPool1p40_pool40Part0333
    gPool1p40_pool40Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0336 : BasePool := (.leaf ⟨((2125, 2720, -3400), (4000,
    275,
    2720),
    (1720, -4000, -2125)), 4, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0337 : BasePool := (.leaf ⟨((801, -3930, 2718), (-4770,
    -495, 690), (-282,
    -2790, -3951)), 0, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0338 : BasePool := (.node gPool1p40_pool40Part0336
    gPool1p40_pool40Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0339 : BasePool := (.node gPool1p40_pool40Part0335
    gPool1p40_pool40Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0340 : BasePool := (.leaf ⟨((495, 4230, -2310), (1470,
    2079,
    4122),
    (4590, -1122, -1071)), 0, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0341 : BasePool := (.leaf ⟨((-1955, 3740, 2380), (4060,
    2555, -680),
    (-1780, 1720, -4165)), 3, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0342 : BasePool := (.node gPool1p40_pool40Part0340
    gPool1p40_pool40Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0343 : BasePool := (.leaf ⟨((-3519, -1530, -2958), (690,
    -4545,
    1530), (-3258, 690, 3519)), 0, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0344 : BasePool := (.leaf ⟨((-1041, -810, -4662), (-1890,
    -4305, 1170),
    (-4338, 2070, 609)), 0, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0345 : BasePool := (.node gPool1p40_pool40Part0343
    gPool1p40_pool40Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0346 : BasePool := (.node gPool1p40_pool40Part0342
    gPool1p40_pool40Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0347 : BasePool := (.node gPool1p40_pool40Part0339
    gPool1p40_pool40Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0348 : BasePool := (.node gPool1p40_pool40Part0332
    gPool1p40_pool40Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0349 : BasePool := (.leaf ⟨((4095, 1770,
    -1890), (-450, 3969, 2742), (2550, -2142, 3519)), 0, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0350 : BasePool := (.leaf ⟨((927, -4014, -2550),
    (4170, 1935, -1530), (2286, -1902, 3825)), 0, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0351 : BasePool := (.node gPool1p40_pool40Part0349
    gPool1p40_pool40Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0352 : BasePool := (.leaf ⟨((-1215, 4554, -1122),
    (-3630, -1647, -2754), (-2970, 150, 3825)), 0, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0353 : BasePool := (.leaf ⟨((2385, 3582, -2226), (4170,
    -2385, 630), (-630, -2226, -4257)), 0, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0354 : BasePool := (.node gPool1p40_pool40Part0352
    gPool1p40_pool40Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0355 : BasePool := (.node gPool1p40_pool40Part0351
    gPool1p40_pool40Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0356 : BasePool := (.leaf ⟨((1955, 4420, -340),
    (2180, -635, 4280), (3860, -1880, -2245)), 3, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0357 : BasePool := (.leaf ⟨((1041, -4662, -810), (-4338,
    -609, -2070), (1890, 1170, -4305)), 0, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0358 : BasePool := (.node gPool1p40_pool40Part0356
    gPool1p40_pool40Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0359 : BasePool := (.leaf ⟨((-3043, 3740, 476),
    (-1460, -605, -4580), (-3476, -3020, 1507)), 1, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0360 : BasePool := (.leaf ⟨((-1669, 4520, -508), (3992,
    1715, 2144), (2180, 320, -4315)), 1, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0361 : BasePool := (.node gPool1p40_pool40Part0359
    gPool1p40_pool40Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0362 : BasePool := (.node gPool1p40_pool40Part0358
    gPool1p40_pool40Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0363 : BasePool := (.node gPool1p40_pool40Part0355
    gPool1p40_pool40Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0364 : BasePool := (.leaf ⟨((1445, -4624,
    68), (3280, 1075, 3400), (-3260, -968, 3451)), 1, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0365 : BasePool := (.leaf ⟨((605, 3740, 3020),
    (-1460, 3043, -3476), (-4580, -476, 1507)), 1, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0366 : BasePool := (.node gPool1p40_pool40Part0364
    gPool1p40_pool40Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0367 : BasePool := (.leaf ⟨((-2395, 3332, 2576),
    (1540, 3451, -3032), (-3920, -680, -2765)), 1, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0368 : BasePool := (.leaf ⟨((-2995, -3808, 56), (-2240,
    1819, 3892), (-3080, 2380, -2885)), 1, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0369 : BasePool := (.node gPool1p40_pool40Part0367
    gPool1p40_pool40Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0370 : BasePool := (.node gPool1p40_pool40Part0366
    gPool1p40_pool40Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0371 : BasePool := (.leaf ⟨((-955, -4660, 920),
    (2740, -1307, -3776), (3880, -224, 2893)), 1, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0372 : BasePool := (.leaf ⟨((-485, -2048, -4364), (4480,
    -1811, 352), (-1780, -4000, 2075)), 1, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0373 : BasePool := (.node gPool1p40_pool40Part0371
    gPool1p40_pool40Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0374 : BasePool := (.leaf ⟨((-4765, -868, -124), (620,
    -2851, -3868), (620, -3820, 2915)), 1, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0375 : BasePool := (.leaf ⟨((1885, -3908, -2156), (3980,
    2531,
    -1108), (2020, -1340, 4195)), 1, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0376 : BasePool := (.node gPool1p40_pool40Part0374
    gPool1p40_pool40Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0377 : BasePool := (.node gPool1p40_pool40Part0373
    gPool1p40_pool40Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0378 : BasePool := (.node gPool1p40_pool40Part0370
    gPool1p40_pool40Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0379 : BasePool := (.node gPool1p40_pool40Part0363
    gPool1p40_pool40Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0380 : BasePool := (.node gPool1p40_pool40Part0348
    gPool1p40_pool40Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0381 : BasePool := (.node gPool1p40_pool40Part0317
    gPool1p40_pool40Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0382 : BasePool := (.leaf ⟨((1445, -4048, -2236), (-1360,
    -2611, 3848), (-4420, -520, -1915)), 1, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0383 : BasePool := (.leaf ⟨((1565, 1220, 4420), (-3532,
    3299, 340), (-2924, -3332, 1955)), 2, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0384 : BasePool := (.node gPool1p40_pool40Part0382
    gPool1p40_pool40Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0385 : BasePool := (.leaf ⟨((-1715, -4520, 320), (-3992,
    1669, 2180), (-2144, 508, -4315)), 2, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0386 : BasePool := (.leaf ⟨((-1571, 4540, -628), (-172,
    605,
    4804), (4580, 1580, -35)), 2, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0387 : BasePool := (.node gPool1p40_pool40Part0385
    gPool1p40_pool40Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0388 : BasePool := (.node gPool1p40_pool40Part0384
    gPool1p40_pool40Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0389 : BasePool := (.leaf ⟨((-4699, -1180, -32), (-868,
    3365, 3376), (-800, 3280, -3475)), 2, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0390 : BasePool := (.leaf ⟨((-3421, 140, -3428), (-1628,
    4195, 1796), (3020, 2420, -2915)), 2, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0391 : BasePool := (.node gPool1p40_pool40Part0389
    gPool1p40_pool40Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0392 : BasePool := (.leaf ⟨((667, -2420, -4144), (3700,
    -2405, 2000), (-3056, -3440, 1517)), 2, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0393 : BasePool := (.leaf ⟨((187, -2600, -4084), (-4760,
    -845, 320), (-884, 4000, -2587)), 2, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0394 : BasePool := (.node gPool1p40_pool40Part0392
    gPool1p40_pool40Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0395 : BasePool := (.node gPool1p40_pool40Part0391
    gPool1p40_pool40Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0396 : BasePool := (.node gPool1p40_pool40Part0388
    gPool1p40_pool40Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0397 : BasePool := (.leaf ⟨((-2125, 4280, -800), (136,
    955,
    4748), (4352, 2060, -539)), 2, 2, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0398 : BasePool := (.leaf ⟨((-4165, -2380, -680), (-2444,
    4165, 392), (392, 680, -4781)), 2, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0399 : BasePool := (.node gPool1p40_pool40Part0397
    gPool1p40_pool40Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0400 : BasePool := (.leaf ⟨((-187, 4760, -884), (-2600,
    -845, -4000), (-4084, 320, 2587)), 2, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0401 : BasePool := (.leaf ⟨((4429, 1960, 128), (-872,
    2245,
    -4204), (-1760, 3820, 2405)), 2, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0402 : BasePool := (.node gPool1p40_pool40Part0400
    gPool1p40_pool40Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0403 : BasePool := (.node gPool1p40_pool40Part0399
    gPool1p40_pool40Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0404 : BasePool := (.leaf ⟨((901, 4420, -1768), (-4732,
    635,
    -824), (-520, 1880, 4435)), 2, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0405 : BasePool := (.leaf ⟨((4253, 2180, 796), (-1460,
    3805,
    -2620), (-1804, 2060, 3997)), 2, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0406 : BasePool := (.node gPool1p40_pool40Part0404
    gPool1p40_pool40Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0407 : BasePool := (.leaf ⟨((1517, 2000, 4144), (3440,
    2405,
    -2420), (-3056, 3700, -667)), 2, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0408 : BasePool := (.leaf ⟨((-4195, -1852, 1564), (-460,
    -2461, -4148), (2380, -3740, 1955)), 2, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0409 : BasePool := (.node gPool1p40_pool40Part0407
    gPool1p40_pool40Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0410 : BasePool := (.node gPool1p40_pool40Part0406
    gPool1p40_pool40Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0411 : BasePool := (.node gPool1p40_pool40Part0403
    gPool1p40_pool40Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0412 : BasePool := (.node gPool1p40_pool40Part0396
    gPool1p40_pool40Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0413 : BasePool := (.leaf ⟨((-595, 2312, 4216), (-1640,
    -4091, 2012), (4520, -1180, 1285)),
    2, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0414 : BasePool := (.leaf ⟨((605, -1852, -4436), (-1460,
    4189, -1948), (4580, 1580, -35)), 2, 5, 5,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0415 : BasePool := (.node gPool1p40_pool40Part0413
    gPool1p40_pool40Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0416 : BasePool := (.leaf ⟨((2725, -4004, 128), (220, -5,
    -4840), (4000, 2728, 179)), 2, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0417 : BasePool := (.leaf ⟨((3355, -368, 3476), (1360,
    -4301, -1768), (3220, 2200, -2875)), 2, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0418 : BasePool := (.node gPool1p40_pool40Part0416
    gPool1p40_pool40Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0419 : BasePool := (.node gPool1p40_pool40Part0415
    gPool1p40_pool40Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0420 : BasePool := (.leaf ⟨((-955, 4280, -2060), (-4520,
    -173, 1736), (1460, 2264, 4027)), 2, 5,
    15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0421 : BasePool := (.leaf ⟨((-4195, -1060, -2180),
    (-2420,
    2083, 3644), (140, 4244, -2333)), 2, 5, 16,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0422 : BasePool := (.node gPool1p40_pool40Part0420
    gPool1p40_pool40Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0423 : BasePool := (.leaf ⟨((4165, 2248, -1036), (-680,
    2989, 3752), (2380, -3080, 2885)), 2, 5, 17,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0424 : BasePool := (.leaf ⟨((-635, 4732, 824), (-4420,
    -901,
    1768), (1880, -520, 4435)), 2, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0425 : BasePool := (.node gPool1p40_pool40Part0423
    gPool1p40_pool40Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0426 : BasePool := (.node gPool1p40_pool40Part0422
    gPool1p40_pool40Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0427 : BasePool := (.node gPool1p40_pool40Part0419
    gPool1p40_pool40Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0428 : BasePool := (.leaf ⟨((-1955, 4396, 572), (-4420,
    -1885, -620), (-340, -772, 4771)),
    2, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0429 : BasePool := (.leaf ⟨((-947, -2296, -4160), (3896,
    2053, -2020), (2720, -3740, 1445)), 3, 1,
    9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0430 : BasePool := (.node gPool1p40_pool40Part0428
    gPool1p40_pool40Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0431 : BasePool := (.leaf ⟨((1565, 220, 4580), (4268,
    1699,
    -1540), (-1676, 4532, 355)), 3, 1, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0432 : BasePool := (.leaf ⟨((-2405, 4160, -620), (2368,
    749,
    -4160), (-3476, -2368, -2405)), 3, 1, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0433 : BasePool := (.node gPool1p40_pool40Part0431
    gPool1p40_pool40Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0434 : BasePool := (.node gPool1p40_pool40Part0430
    gPool1p40_pool40Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0435 : BasePool := (.leaf ⟨((187, -4084, -2600), (-884,
    -2587, 4000), (-4760, 320, -845)),
    3, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0436 : BasePool := (.leaf ⟨((1517, -2000, -4144), (-3440,
    2405, -2420), (3056, 3700, -667)), 3, 2,
    9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0437 : BasePool := (.node gPool1p40_pool40Part0435
    gPool1p40_pool40Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0438 : BasePool := (.leaf ⟨((-1115, -2620, -3920),
    (-3644,
    3035, -992), (2992, 2720, -2669)), 3,
    2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0439 : BasePool := (.leaf ⟨((-173, 4280, -2264), (-4520,
    -955, -1460), (-1736, 2060, 4027)), 3, 2, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0440 : BasePool := (.node gPool1p40_pool40Part0438
    gPool1p40_pool40Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0441 : BasePool := (.node gPool1p40_pool40Part0437
    gPool1p40_pool40Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0442 : BasePool := (.node gPool1p40_pool40Part0434
    gPool1p40_pool40Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0443 : BasePool := (.node gPool1p40_pool40Part0427
    gPool1p40_pool40Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0444 : BasePool := (.node gPool1p40_pool40Part0412
    gPool1p40_pool40Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0445 : BasePool := (.leaf ⟨((221, -4100, -2572), (-1972,
    2275,
    -3796), (4420, 1220, -1565)), 3, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0446 : BasePool := (.leaf ⟨((-3805, -2180, 2060), (-1460,
    4253,
    1804), (-2620, 796, -3997)), 3, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0447 : BasePool := (.node gPool1p40_pool40Part0445
    gPool1p40_pool40Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0448 : BasePool := (.leaf ⟨((2845, 3188, 2284), (-3260,
    3491,
    -812), (-2180, -1060, 4195)), 3, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0449 : BasePool := (.leaf ⟨((-595, -4808, 56), (4760,
    -581,
    692),
    (-680, 140, 4795)), 3, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0450 : BasePool := (.node gPool1p40_pool40Part0448
    gPool1p40_pool40Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0451 : BasePool := (.node gPool1p40_pool40Part0447
    gPool1p40_pool40Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0452 : BasePool := (.leaf ⟨((35, -4220, 2380), (-4012,
    1309,
    2380), (-2716, -1988, -3485)), 4, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0453 : BasePool := (.leaf ⟨((4253, 1804, -1460), (-796,
    3997, 2620),
    (2180, -2060, 3805)), 4, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0454 : BasePool := (.node gPool1p40_pool40Part0452
    gPool1p40_pool40Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0455 : BasePool := (.leaf ⟨((805, 2240, 4220), (-2848,
    3661,
    -1400),
    (-3836, -2248, 1925)), 4, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0456 : BasePool := (.leaf ⟨((3293, -3476, -740), (3076,
    3293, -1780), (1780,
    740, 4445)), 4, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0457 : BasePool := (.node gPool1p40_pool40Part0455
    gPool1p40_pool40Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0458 : BasePool := (.node gPool1p40_pool40Part0454
    gPool1p40_pool40Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0459 : BasePool := (.node gPool1p40_pool40Part0451
    gPool1p40_pool40Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0460 : BasePool := (.leaf ⟨((773, -4520, 1564), (-3400,
    595,
    3400), (-3364, -1640, -3077)), 4, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0461 : BasePool := (.leaf ⟨((-35, 4220, -2380), (-1484,
    -2275,
    -4012), (-4612, 700, 1309)), 4, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0462 : BasePool := (.node gPool1p40_pool40Part0460
    gPool1p40_pool40Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0463 : BasePool := (.leaf ⟨((-901, -4760, -68), (1432,
    -205,
    -4624), (4540, -880, 1445)), 4, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0464 : BasePool := (.leaf ⟨((-2275, -1220, -4100),
    (-3796,
    -1565,
    2572), (-1972, 4420, -221)), 4, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0465 : BasePool := (.node gPool1p40_pool40Part0463
    gPool1p40_pool40Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0466 : BasePool := (.node gPool1p40_pool40Part0462
    gPool1p40_pool40Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0467 : BasePool := (.leaf ⟨((-739, -620, -4748),
    (3748, 2915, -964), (2980, -3820, 35)), 4, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0468 : BasePool := (.leaf ⟨((2405, -3440, -2420), (-2000,
    1517, -4144), (3700, 3056, -667)), 4, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0469 : BasePool := (.node gPool1p40_pool40Part0467
    gPool1p40_pool40Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0470 : BasePool := (.leaf ⟨((1285, -3484, -3112), (1180,
    3365, -3280), (4520, 112, 1741)), 4, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0471 : BasePool := (.leaf ⟨((-4315, -1088, -1916), (320,
    3859,
    -2912), (2180, -2720, -3365)), 4, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0472 : BasePool := (.node gPool1p40_pool40Part0470
    gPool1p40_pool40Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0473 : BasePool := (.node gPool1p40_pool40Part0469
    gPool1p40_pool40Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0474 : BasePool := (.node gPool1p40_pool40Part0466
    gPool1p40_pool40Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0475 : BasePool := (.node gPool1p40_pool40Part0459
    gPool1p40_pool40Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0476 : BasePool := (.leaf ⟨((-3565,
    -464, -3248), (2320, 3035, -2980), (2320, -3748, -2011)), 4, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0477 : BasePool := (.leaf ⟨((2945, 2090,
    3230), (3230, -3553, -646), (2090, 2546, -3553)), 1, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0478 : BasePool := (.node gPool1p40_pool40Part0476
    gPool1p40_pool40Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0479 : BasePool := (.leaf ⟨((-5, 3080,
    3740), (3080, -2885, 2380), (3740, 2380, -1955)), 4, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0480 : BasePool := (.leaf ⟨((4685, 1208, -256),
    (-520, 1019, -4708), (-1120, 4580, 1115)), 1, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0481 : BasePool := (.node gPool1p40_pool40Part0479
    gPool1p40_pool40Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0482 : BasePool := (.node gPool1p40_pool40Part0478
    gPool1p40_pool40Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0483 : BasePool := (.leaf ⟨((-3035, -992,
    3644), (2720, 2669, 2992), (-2620, 3920, -1115)), 2, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0484 : BasePool := (.leaf ⟨((-2651, -4000, 668),
    (1568, -275, 4576), (-3740, 2720, 1445)), 4, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0485 : BasePool := (.node gPool1p40_pool40Part0483
    gPool1p40_pool40Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0486 : BasePool := (.leaf ⟨((4805, 472, -404),
    (40, -3379, -3472), (-620, 3440, -3355)), 4, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0487 : BasePool := (.leaf ⟨((4805, -404, 472), (-620,
    -3355, 3440), (40, -3472, -3379)), 4, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0488 : BasePool := (.node gPool1p40_pool40Part0486
    gPool1p40_pool40Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0489 : BasePool := (.node gPool1p40_pool40Part0485
    gPool1p40_pool40Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0490 : BasePool := (.node gPool1p40_pool40Part0482
    gPool1p40_pool40Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0491 : BasePool := (.leaf ⟨((4525, 872,
    1496), (-200, 4421, -1972), (-1720, 1780, 4165)), 4, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0492 : BasePool := (.leaf ⟨((-1445, 4624, -68),
    (1360, 493, 4624), (4420, 1360, -1445)), 1, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0493 : BasePool := (.node gPool1p40_pool40Part0491
    gPool1p40_pool40Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0494 : BasePool := (.leaf ⟨((-2125, 4352, -136),
    (2720, 1445, 3740), (3400, 1564, -3077)), 1, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0495 : BasePool := (.leaf ⟨((-2845, 2180, 3260), (1180,
    -3365, 3280), (3740, 2720, 1445)), 1, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0496 : BasePool := (.node gPool1p40_pool40Part0494
    gPool1p40_pool40Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0497 : BasePool := (.node gPool1p40_pool40Part0493
    gPool1p40_pool40Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0498 : BasePool := (.leaf ⟨((2629, -3560, -1972),
    (3272, 3245, -1496), (2420, -520, 4165)), 2, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0499 : BasePool := (.leaf ⟨((2945, -2090, -3230), (-3230,
    -3553, -646), (-2090, 2546, -3553)), 4, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0500 : BasePool := (.node gPool1p40_pool40Part0498
    gPool1p40_pool40Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0501 : BasePool := (.leaf ⟨((-1615, 2698, -3686),
    (-3230, -3439, -1102), (-3230, 2090, 2945)), 4, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0502 : BasePool := (.leaf ⟨((2995, 3640, -1120),
    (3640, -3155, -520), (-1120, -520, -4685)), 2, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0503 : BasePool := (.node gPool1p40_pool40Part0501
    gPool1p40_pool40Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0504 : BasePool := (.node gPool1p40_pool40Part0500
    gPool1p40_pool40Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0505 : BasePool := (.node gPool1p40_pool40Part0497
    gPool1p40_pool40Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0506 : BasePool := (.node gPool1p40_pool40Part0490
    gPool1p40_pool40Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0507 : BasePool := (.node gPool1p40_pool40Part0475
    gPool1p40_pool40Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0508 : BasePool := (.node gPool1p40_pool40Part0444
    gPool1p40_pool40Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0509 : BasePool := (.node gPool1p40_pool40Part0381
    gPool1p40_pool40Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p40_pool40Part0510 : BasePool := (.node gPool1p40_pool40Part0254
    gPool1p40_pool40Part0509)

/-- Generated certificate root. -/
noncomputable def pool40 : BasePool := gPool1p40_pool40Part0510

theorem pool40_ok : poolValid 17 19 dirs17 dirs19 pool40 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
