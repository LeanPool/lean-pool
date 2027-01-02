/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p21 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool21` for the quad geo pool1p21 case. -/
noncomputable abbrev gPool1p21_pool21Part0000 : BasePool := (.leaf ⟨((3475, -2000, -2720), (2608,
    4069, 340), (2144, -1708, 3995)), 1, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0001 : BasePool := (.leaf ⟨((4195, 1340, 2020), (1108,
    2531,
    -3980), (-2156, 3908, 1885)), 3, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0002 : BasePool := (.node gPool1p21_pool21Part0000
    gPool1p21_pool21Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0003 : BasePool := (.leaf ⟨((4435, 1720, 920), (520,
    -3245,
    3560), (1880, -3160, -3155)), 2, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0004 : BasePool := (.leaf ⟨((805, 4580, 1360), (-4220,
    35,
    2380),
    (2240, -1580, 3995)), 3, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0005 : BasePool := (.node gPool1p21_pool21Part0003
    gPool1p21_pool21Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0006 : BasePool := (.node gPool1p21_pool21Part0002
    gPool1p21_pool21Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0007 : BasePool := (.leaf ⟨((2915, 2684, 2788), (-3020,
    -605,
    3740), (2420, -3988, 1309)), 2, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0008 : BasePool := (.leaf ⟨((2405, 3980, 1360), (-2956,
    485,
    3808),
    (2992, -2720, 2669)), 2, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0009 : BasePool := (.node gPool1p21_pool21Part0007
    gPool1p21_pool21Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0010 : BasePool := (.leaf ⟨((1071, -1122, -4590), (-2550,
    3825,
    -1530), (3978, 2754, 255)), 0, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0011 : BasePool := (.leaf ⟨((-3439, 2698, 2090), (-3230,
    -1615, -3230),
    (-1102, -3686, 2945)), 3, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0012 : BasePool := (.node gPool1p21_pool21Part0010
    gPool1p21_pool21Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0013 : BasePool := (.node gPool1p21_pool21Part0009
    gPool1p21_pool21Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0014 : BasePool := (.node gPool1p21_pool21Part0006
    gPool1p21_pool21Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0015 : BasePool := (.leaf ⟨((-2125, -4216, -1088),
    (3400, -2363, 2516), (-2720, 340, 3995)), 2, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0016 : BasePool := (.leaf ⟨((-35, 1580, -4580), (2380,
    3995, 1360), (4220, -2240, -805)), 3, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0017 : BasePool := (.node gPool1p21_pool21Part0015
    gPool1p21_pool21Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0018 : BasePool := (.leaf ⟨((-2245, -340, -4280), (3860,
    1955, -2180), (1880, -4420, -635)), 2, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0019 : BasePool := (.leaf ⟨((2765, -3920, 680), (880,
    -205,
    -4760), (3880, 2840, 595)), 3, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0020 : BasePool := (.node gPool1p21_pool21Part0018
    gPool1p21_pool21Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0021 : BasePool := (.node gPool1p21_pool21Part0017
    gPool1p21_pool21Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0022 : BasePool := (.leaf ⟨((1115, -3920, -2620),
    (-1120, 2395, -4060), (4580, 1540, -355)), 3, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0023 : BasePool := (.leaf ⟨((3105, 810, 3630), (3714,
    -927, -2970), (198, 4686, -1215)), 0, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0024 : BasePool := (.node gPool1p21_pool21Part0022
    gPool1p21_pool21Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0025 : BasePool := (.leaf ⟨((2655, -150, 4050), (-990,
    4671, 822), (-3930, -1278, 2529)), 0, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0026 : BasePool := (.leaf ⟨((3105, -198, 3714), (3630,
    1215,
    -2970), (-810, 4686, 927)), 0, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0027 : BasePool := (.node gPool1p21_pool21Part0025
    gPool1p21_pool21Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0028 : BasePool := (.node gPool1p21_pool21Part0024
    gPool1p21_pool21Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0029 : BasePool := (.node gPool1p21_pool21Part0021
    gPool1p21_pool21Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0030 : BasePool := (.node gPool1p21_pool21Part0014
    gPool1p21_pool21Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0031 : BasePool := (.leaf ⟨((2655, 150,
    -4050), (990, 4671, 822), (3930, -1278, 2529)), 0, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0032 : BasePool := (.leaf ⟨((-35, 2380, 4220),
    (4612, 1309, -700), (-1484, 4012, -2275)), 2, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0033 : BasePool := (.node gPool1p21_pool21Part0031
    gPool1p21_pool21Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0034 : BasePool := (.leaf ⟨((1925, 4100, 1720),
    (-1412, 2341, -4000), (-4216, 1088, 2125)), 2, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0035 : BasePool := (.leaf ⟨((-187, 116, 4840), (884,
    4763, -80), (-4760, 880, -205)), 2, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0036 : BasePool := (.node gPool1p21_pool21Part0034
    gPool1p21_pool21Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0037 : BasePool := (.node gPool1p21_pool21Part0033
    gPool1p21_pool21Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0038 : BasePool := (.leaf ⟨((2149, 3632, 2380),
    (3920, -2765, 680), (1868, 1624, -4165)), 3, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0039 : BasePool := (.leaf ⟨((-2309, -2212, 3640), (-4060,
    2395, -1120), (-1288, -3584, -2995)), 3, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0040 : BasePool := (.node gPool1p21_pool21Part0038
    gPool1p21_pool21Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0041 : BasePool := (.leaf ⟨((1915, -520, 4420),
    (3224, -3155, -1768), (3068, 3640, -901)), 3, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0042 : BasePool := (.leaf ⟨((173, 136, -4840), (-3736,
    -3077, -220), (-3080, 3740, -5)), 3, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0043 : BasePool := (.node gPool1p21_pool21Part0041
    gPool1p21_pool21Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0044 : BasePool := (.node gPool1p21_pool21Part0040
    gPool1p21_pool21Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0045 : BasePool := (.node gPool1p21_pool21Part0037
    gPool1p21_pool21Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0046 : BasePool := (.leaf ⟨((3379, -472,
    -3440), (-40, -4805, 620), (-3472, -404, -3355)), 3, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0047 : BasePool := (.leaf ⟨((1955, -3740, -2380),
    (4148, 2461, -460), (1564, -1852, 4195)), 3, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0048 : BasePool := (.node gPool1p21_pool21Part0046
    gPool1p21_pool21Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0049 : BasePool := (.leaf ⟨((3485, 2716, 1988),
    (-2380, -35, 4220), (2380, -4012, 1309)), 3, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0050 : BasePool := (.leaf ⟨((-1955, 4148, 1564), (3740,
    2461, -1852), (-2380, 460, -4195)), 3, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0051 : BasePool := (.node gPool1p21_pool21Part0049
    gPool1p21_pool21Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0052 : BasePool := (.node gPool1p21_pool21Part0048
    gPool1p21_pool21Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0053 : BasePool := (.leaf ⟨((-1955, -2380,
    -3740), (4420, -733, -1844), (340, -4156, 2467)), 3, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0054 : BasePool := (.leaf ⟨((-3355, 3472, 404),
    (-3440, -3379, 472), (620, 40, 4805)), 3, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0055 : BasePool := (.node gPool1p21_pool21Part0053
    gPool1p21_pool21Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0056 : BasePool := (.leaf ⟨((-187, -4760, 884),
    (4216, -595, -2312), (2380, 680, 4165)), 3, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0057 : BasePool := (.leaf ⟨((-35, -1580, 4580), (4804,
    -605, -172), (628, 4540, 1571)), 2, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0058 : BasePool := (.node gPool1p21_pool21Part0056
    gPool1p21_pool21Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0059 : BasePool := (.node gPool1p21_pool21Part0055
    gPool1p21_pool21Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0060 : BasePool := (.node gPool1p21_pool21Part0052
    gPool1p21_pool21Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0061 : BasePool := (.node gPool1p21_pool21Part0045
    gPool1p21_pool21Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0062 : BasePool := (.node gPool1p21_pool21Part0030
    gPool1p21_pool21Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0063 : BasePool := (.leaf ⟨((1071, 1122, 4590), (2550,
    3825,
    -1530), (-3978, 2754, 255)), 0, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0064 : BasePool := (.leaf ⟨((-2845,
    1180, 3740), (-2180, 3365, -2720), (-3260, -3280, -1445)), 3, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0065 : BasePool := (.node gPool1p21_pool21Part0063
    gPool1p21_pool21Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0066 : BasePool := (.leaf ⟨((-35, -1580, 4580), (-2380,
    3995, 1360), (-4220, -2240, -805)), 2, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0067 : BasePool := (.leaf ⟨((-1615, -4522, 646), (-4370,
    1729, 1178), (-1330, -190, -4655)), 2, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0068 : BasePool := (.node gPool1p21_pool21Part0066
    gPool1p21_pool21Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0069 : BasePool := (.node gPool1p21_pool21Part0065
    gPool1p21_pool21Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0070 : BasePool := (.leaf ⟨((2363, -2516, -3400), (340,
    3995, -2720), (4216, 1088, 2125)), 3, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0071 : BasePool := (.leaf ⟨((2765, 3920, -680), (-880,
    -205,
    -4760), (-3880, 2840, 595)), 2, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0072 : BasePool := (.node gPool1p21_pool21Part0070
    gPool1p21_pool21Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0073 : BasePool := (.leaf ⟨((3903, 2754, 810), (-810,
    -255,
    4770), (2754, -3978, 255)), 0, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0074 : BasePool := (.leaf ⟨((1915, 520, -4420), (-3224,
    -3155, -1768), (-3068, 3640, -901)), 2, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0075 : BasePool := (.node gPool1p21_pool21Part0073
    gPool1p21_pool21Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0076 : BasePool := (.node gPool1p21_pool21Part0072
    gPool1p21_pool21Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0077 : BasePool := (.node gPool1p21_pool21Part0069
    gPool1p21_pool21Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0078 : BasePool := (.leaf ⟨((-4475, -1852, 136), (700,
    -2011, -4352), (1720, -4000, 2125)), 3, 6,
    4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0079 : BasePool := (.leaf ⟨((-1445, -4624, -68), (-3280,
    1075, -3400), (3260, -968, -3451)), 3, 6, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0080 : BasePool := (.node gPool1p21_pool21Part0078
    gPool1p21_pool21Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0081 : BasePool := (.leaf ⟨((1729, -4522, 190), (4370,
    1615,
    -1330), (1178, 646, 4655)), 3, 4, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0082 : BasePool := (.leaf ⟨((173, -136, 4840), (3736,
    -3077,
    -220), (3080, 3740, -5)), 2, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0083 : BasePool := (.node gPool1p21_pool21Part0081
    gPool1p21_pool21Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0084 : BasePool := (.node gPool1p21_pool21Part0080
    gPool1p21_pool21Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0085 : BasePool := (.leaf ⟨((2995, -3080, 2240), (-56,
    -2885, -3892), (3808, 2380, -1819)), 2, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0086 : BasePool := (.leaf ⟨((2363, 2516, 3400), (1684,
    3013,
    -3400), (-3880, 2840, 595)), 2, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0087 : BasePool := (.node gPool1p21_pool21Part0085
    gPool1p21_pool21Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0088 : BasePool := (.leaf ⟨((2405, 1760, 3820), (3440,
    -3355, -620), (2420, 3020, -2915)), 2, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0089 : BasePool := (.leaf ⟨((1521, -3978, 2310), (-4578,
    -1071, 1170), (-450, -2550, -4095)), 0, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0090 : BasePool := (.node gPool1p21_pool21Part0088
    gPool1p21_pool21Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0091 : BasePool := (.node gPool1p21_pool21Part0087
    gPool1p21_pool21Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0092 : BasePool := (.node gPool1p21_pool21Part0084
    gPool1p21_pool21Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0093 : BasePool := (.node gPool1p21_pool21Part0077
    gPool1p21_pool21Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0094 : BasePool := (.leaf ⟨((-4165, 1720, -1780), (-680,
    2555, 4060), (2380, 3740, -1955)),
    3, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0095 : BasePool := (.leaf ⟨((-3903, -2754, 810), (810,
    255,
    4770), (-2754, 3978, 255)), 0, 1, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0096 : BasePool := (.node gPool1p21_pool21Part0094
    gPool1p21_pool21Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0097 : BasePool := (.leaf ⟨((4095, -2310, 1170), (-2574,
    -3393, 2310), (-282, -2574, -4095)), 0, 4,
    13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0098 : BasePool := (.leaf ⟨((2175, -3654, 2322), (-3150,
    447, 3654), (-2970, -3150, -2175)), 0, 6, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0099 : BasePool := (.node gPool1p21_pool21Part0097
    gPool1p21_pool21Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0100 : BasePool := (.node gPool1p21_pool21Part0096
    gPool1p21_pool21Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0101 : BasePool := (.leaf ⟨((3485, -2380, 2380), (-3164,
    -3485, 1148), (1148, -2380,
    -4061)), 2, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0102 : BasePool := (.leaf ⟨((3293, -2020, -2924), (460,
    4195, -2380), (3524, 1340, 3043)),
    2, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0103 : BasePool := (.node gPool1p21_pool21Part0101
    gPool1p21_pool21Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0104 : BasePool := (.leaf ⟨((-1075, -3280, 3400), (4624,
    -1445, 68), (968, 3260, 3451)), 2,
    3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0105 : BasePool := (.leaf ⟨((-3451, 68, 3400), (3260,
    1445,
    3280), (-968, 4624, -1075)), 2, 4, 2,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0106 : BasePool := (.node gPool1p21_pool21Part0104
    gPool1p21_pool21Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0107 : BasePool := (.node gPool1p21_pool21Part0103
    gPool1p21_pool21Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0108 : BasePool := (.node gPool1p21_pool21Part0100
    gPool1p21_pool21Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0109 : BasePool := (.leaf ⟨((2845, -2180, 3260), (3700,
    157,
    -3124), (1300, 4324,
    1757)), 2, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0110 : BasePool := (.leaf ⟨((-2011, 700, 4352), (-1852,
    -4475, -136), (4000, -1720, 2125)),
    3, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0111 : BasePool := (.node gPool1p21_pool21Part0109
    gPool1p21_pool21Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0112 : BasePool := (.leaf ⟨((-3035, 2720, 2620), (3776,
    2125, 2168), (68, 3400, -3451)), 3,
    2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0113 : BasePool := (.leaf ⟨((2669, -3920, 992), (2992,
    1115,
    -3644), (2720, 2620, 3035)), 3, 2, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0114 : BasePool := (.node gPool1p21_pool21Part0112
    gPool1p21_pool21Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0115 : BasePool := (.node gPool1p21_pool21Part0111
    gPool1p21_pool21Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0116 : BasePool := (.leaf ⟨((-2405, 2000, 3700), (3440,
    -1517, 3056), (2420, 4144, -667)),
    3, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0117 : BasePool := (.leaf ⟨((-595, -2312, -4216), (-680,
    -4165, 2380), (-4760, 884, 187)), 3, 5, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0118 : BasePool := (.node gPool1p21_pool21Part0116
    gPool1p21_pool21Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0119 : BasePool := (.leaf ⟨((-1445, 4580, 640), (-4420,
    -1565, 1220), (1360, -220, 4645)), 3, 0, 18,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0120 : BasePool := (.leaf ⟨((3105, -1122, -3546), (1530,
    -3825, 2550), (-3390, -2754, -2097)), 0, 5, 2,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0121 : BasePool := (.node gPool1p21_pool21Part0119
    gPool1p21_pool21Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0122 : BasePool := (.node gPool1p21_pool21Part0118
    gPool1p21_pool21Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0123 : BasePool := (.node gPool1p21_pool21Part0115
    gPool1p21_pool21Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0124 : BasePool := (.node gPool1p21_pool21Part0108
    gPool1p21_pool21Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0125 : BasePool := (.node gPool1p21_pool21Part0093
    gPool1p21_pool21Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0126 : BasePool := (.node gPool1p21_pool21Part0062
    gPool1p21_pool21Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0127 : BasePool := (.leaf ⟨((-255, -2754, -3978), (810,
    3903, -2754), (4770, -810, 255)), 0, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0128 : BasePool := (.leaf ⟨((1521, -450, -4578), (2310,
    -4095,
    1170), (-3978, -2550, -1071)), 0, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0129 : BasePool := (.node gPool1p21_pool21Part0127
    gPool1p21_pool21Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0130 : BasePool := (.leaf ⟨((-4335, -738, -2034), (-1530,
    -2175, 4050), (-1530, 4266, 1713)), 0, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0131 : BasePool := (.leaf ⟨((275, 4000, 2720), (2720,
    2125,
    -3400), (-4000, 1720, -2125)), 3, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0132 : BasePool := (.node gPool1p21_pool21Part0130
    gPool1p21_pool21Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0133 : BasePool := (.node gPool1p21_pool21Part0129
    gPool1p21_pool21Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0134 : BasePool := (.leaf ⟨((-901, 3400, 3332),
    (4760, 595, 680), (68, 3400, -3451)), 3, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0135 : BasePool := (.leaf ⟨((-3279, 3222, -1530), (1278,
    -879, -4590), (-3330, -3510, -255)), 0, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0136 : BasePool := (.node gPool1p21_pool21Part0134
    gPool1p21_pool21Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0137 : BasePool := (.leaf ⟨((-4435, -1192, -1544),
    (-1720, 581, 4492), (-920, 4660, -955)), 2, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0138 : BasePool := (.leaf ⟨((4575, 450, 1530), (450,
    4095, -2550), (-1530, 2550, 3825)), 0, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0139 : BasePool := (.node gPool1p21_pool21Part0137
    gPool1p21_pool21Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0140 : BasePool := (.node gPool1p21_pool21Part0136
    gPool1p21_pool21Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0141 : BasePool := (.node gPool1p21_pool21Part0133
    gPool1p21_pool21Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0142 : BasePool := (.leaf ⟨((-1445,
    -2720, -3740), (-4352, 2125, 136), (1564, 3400, -3077)), 1, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0143 : BasePool := (.leaf ⟨((4403, 1496,
    1360), (680, -4165, 2380), (1904, -1972, -3995)), 2, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0144 : BasePool := (.node gPool1p21_pool21Part0142
    gPool1p21_pool21Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0145 : BasePool := (.leaf ⟨((3043, 2924,
    -2380), (-3740, 1955, -2380), (-476, 3332, 3485)), 4, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0146 : BasePool := (.leaf ⟨((187, 4760, 884),
    (4216, -595, 2312), (2380, 680, -4165)), 4, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0147 : BasePool := (.node gPool1p21_pool21Part0145
    gPool1p21_pool21Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0148 : BasePool := (.node gPool1p21_pool21Part0144
    gPool1p21_pool21Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0149 : BasePool := (.leaf ⟨((-3859, -1088,
    -2720), (-1088, 4709, -340), (2720, 340, -3995)), 4, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0150 : BasePool := (.leaf ⟨((-901, -4420, 1768),
    (-4420, 1445, 1360), (-1768, -1360, -4301)), 2, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0151 : BasePool := (.node gPool1p21_pool21Part0149
    gPool1p21_pool21Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0152 : BasePool := (.leaf ⟨((-703, -4750,
    646), (-3610, 95, -3230), (3154, -950, -3553)), 2, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0153 : BasePool := (.leaf ⟨((5, 3740, 3080), (-3740,
    -1955, 2380), (3080, -2380, 2885)), 1, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0154 : BasePool := (.node gPool1p21_pool21Part0152
    gPool1p21_pool21Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0155 : BasePool := (.node gPool1p21_pool21Part0151
    gPool1p21_pool21Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0156 : BasePool := (.node gPool1p21_pool21Part0148
    gPool1p21_pool21Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0157 : BasePool := (.node gPool1p21_pool21Part0141
    gPool1p21_pool21Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0158 : BasePool := (.leaf ⟨((-2845, 3740, -1180), (-3260,
    -1445, 3280), (2180, 2720, 3365)), 1, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0159 : BasePool := (.leaf ⟨((845, -4480, 1640), (320,
    1715,
    4520), (-4760, -680, 595)), 1, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0160 : BasePool := (.node gPool1p21_pool21Part0158
    gPool1p21_pool21Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0161 : BasePool := (.leaf ⟨((595, -4760, -680), (1640,
    845,
    -4480), (4520, 320, 1715)), 1, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0162 : BasePool := (.leaf ⟨((925,
    3220, 3500), (3500, -2875, 1720), (3220, 2200, -2875)), 2, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0163 : BasePool := (.node gPool1p21_pool21Part0161
    gPool1p21_pool21Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0164 : BasePool := (.node gPool1p21_pool21Part0160
    gPool1p21_pool21Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0165 : BasePool := (.leaf ⟨((-4445, -740, -1780), (1660,
    805, -4480), (980, -4720, -485)), 2, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0166 : BasePool := (.leaf ⟨((-595,
    -3400, 3400), (1400, 3155, 3400), (-4600, 1400, 595)), 2, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0167 : BasePool := (.node gPool1p21_pool21Part0165
    gPool1p21_pool21Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0168 : BasePool := (.leaf ⟨((4315,
    2020, -880), (2180, -4195, 1060), (-320, -1340, -4645)), 2, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0169 : BasePool := (.leaf ⟨((1715, 4520,
    -320), (-680, 595, 4760), (4480, -1640, 845)), 2, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0170 : BasePool := (.node gPool1p21_pool21Part0168
    gPool1p21_pool21Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0171 : BasePool := (.node gPool1p21_pool21Part0167
    gPool1p21_pool21Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0172 : BasePool := (.node gPool1p21_pool21Part0164
    gPool1p21_pool21Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0173 : BasePool := (.leaf ⟨((-845, -4760, -320), (1640,
    -595, 4520), (-4480, 680, 1715)), 1, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0174 : BasePool := (.leaf ⟨((3663,
    -366, 3150), (810, -4545, -1470), (3066, 1638, -3375)), 0, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0175 : BasePool := (.node gPool1p21_pool21Part0173
    gPool1p21_pool21Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0176 : BasePool := (.leaf ⟨((-3825,
    -2550, -1530), (2466, -4113, 690), (-1662, -234, 4545)), 0, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0177 : BasePool := (.leaf ⟨((-495, -4770,
    -690), (-3930, 801, -2718), (2790, 282, -3951)), 0, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0178 : BasePool := (.node gPool1p21_pool21Part0176
    gPool1p21_pool21Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0179 : BasePool := (.node gPool1p21_pool21Part0175
    gPool1p21_pool21Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0180 : BasePool := (.leaf ⟨((-3825,
    -2466, -1662), (2550, -4113, 234), (-1530, -690, 4545)), 0, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0181 : BasePool := (.leaf ⟨((2995, 2240,
    3080), (-2240, 4205, -880), (-3080, -880, 3635)), 4, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0182 : BasePool := (.node gPool1p21_pool21Part0180
    gPool1p21_pool21Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0183 : BasePool := (.leaf ⟨((-3825,
    -2550, 1530), (306, -2817, -3930), (2958, -3006, 2385)), 0, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0184 : BasePool := (.leaf ⟨((-255, 3510,
    3330), (-2754, -2847, 2790), (3978, -1746, 2145)), 0, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0185 : BasePool := (.node gPool1p21_pool21Part0183
    gPool1p21_pool21Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0186 : BasePool := (.node gPool1p21_pool21Part0182
    gPool1p21_pool21Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0187 : BasePool := (.node gPool1p21_pool21Part0179
    gPool1p21_pool21Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0188 : BasePool := (.node gPool1p21_pool21Part0172
    gPool1p21_pool21Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0189 : BasePool := (.node gPool1p21_pool21Part0157
    gPool1p21_pool21Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0190 : BasePool := (.leaf ⟨((2097, 3390, 2754), (-3546,
    3105, -1122), (-2550, -1530, 3825)), 0, 3,
    4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0191 : BasePool := (.leaf ⟨((639, -4410, -1902), (-3390,
    945, -3330), (3402, 1770, -2961)), 0, 3, 12,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0192 : BasePool := (.node gPool1p21_pool21Part0190
    gPool1p21_pool21Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0193 : BasePool := (.leaf ⟨((-4767, -594, 630), (810,
    -4305,
    2070), (306, 2142, 4335)), 0, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0194 : BasePool := (.leaf ⟨((-3231, -1242, -3390), (2958,
    -3519, -1530), (-2070, -3090, 3105)), 0, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0195 : BasePool := (.node gPool1p21_pool21Part0193
    gPool1p21_pool21Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0196 : BasePool := (.node gPool1p21_pool21Part0192
    gPool1p21_pool21Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0197 : BasePool := (.leaf ⟨((1071, 3522, 3150), (3978,
    1071,
    -2550), (-2550, 3150, -2655)), 0, 4,
    17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0198 : BasePool := (.leaf ⟨((849, -18, 4770), (4518,
    -1551,
    -810), (1530, 4590, -255)), 0, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0199 : BasePool := (.node gPool1p21_pool21Part0197
    gPool1p21_pool21Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0200 : BasePool := (.leaf ⟨((-3681, -3150, 42), (2310,
    -2655, 3330), (-2142, 2550, 3519)), 0, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0201 : BasePool := (.leaf ⟨((-3663, -3066, 810), (-3150,
    3375, -1470), (366, -1638, -4545)), 0, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0202 : BasePool := (.node gPool1p21_pool21Part0200
    gPool1p21_pool21Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0203 : BasePool := (.node gPool1p21_pool21Part0199
    gPool1p21_pool21Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0204 : BasePool := (.node gPool1p21_pool21Part0196
    gPool1p21_pool21Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0205 : BasePool := (.leaf ⟨((945, -4698, -714), (1230,
    945,
    -4590), (4590, 714, 1377)), 0,
    5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0206 : BasePool := (.leaf ⟨((-2655, -3150, -2550),
    (-2310,
    3681, -2142), (3330, 42, -3519)), 0, 5, 1,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0207 : BasePool := (.node gPool1p21_pool21Part0205
    gPool1p21_pool21Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0208 : BasePool := (.leaf ⟨((4335, -306, 2142), (-2070,
    -1983, 3906), (630, -4410, -1905)), 0, 5,
    10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0209 : BasePool := (.leaf ⟨((-4095, -2310, 1170), (450,
    1521, 4578), (-2550, 3978, -1071)), 0, 5, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0210 : BasePool := (.node gPool1p21_pool21Part0208
    gPool1p21_pool21Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0211 : BasePool := (.node gPool1p21_pool21Part0207
    gPool1p21_pool21Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0212 : BasePool := (.leaf ⟨((-495, 1998, 4386), (-3930,
    2385, -1530), (-2790, -3714, 1377)),
    0, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0213 : BasePool := (.leaf ⟨((-1935, 3726, -2418), (3930,
    207, -2826), (-2070, -3090, -3105)), 0, 6,
    11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0214 : BasePool := (.node gPool1p21_pool21Part0212
    gPool1p21_pool21Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0215 : BasePool := (.leaf ⟨((-2655, -990, -3930), (150,
    4671, -1278), (4050, -822, -2529)), 0,
    6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0216 : BasePool := (.leaf ⟨((4497, 1530, -954), (1746,
    -4335, 1278), (-450, -1530, -4575)), 0, 2, 2,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0217 : BasePool := (.node gPool1p21_pool21Part0215
    gPool1p21_pool21Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0218 : BasePool := (.node gPool1p21_pool21Part0214
    gPool1p21_pool21Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0219 : BasePool := (.node gPool1p21_pool21Part0211
    gPool1p21_pool21Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0220 : BasePool := (.node gPool1p21_pool21Part0204
    gPool1p21_pool21Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0221 : BasePool := (.leaf ⟨((-495, -690, -4770), (-2790,
    3951, -282), (3930,
    2718, -801)), 0, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0222 : BasePool := (.leaf ⟨((3105, 3510, 1230), (-3630,
    2511, 1998), (810, -2202,
    4239)), 0, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0223 : BasePool := (.node gPool1p21_pool21Part0221
    gPool1p21_pool21Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0224 : BasePool := (.leaf ⟨((4589, 752, -1360), (-1360,
    3995, -2380), (752, 2636,
    3995)), 1, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0225 : BasePool := (.leaf ⟨((2333, 3644, 2180), (4244,
    -2083, -1060), (140, 2420, -4195)),
    1, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0226 : BasePool := (.node gPool1p21_pool21Part0224
    gPool1p21_pool21Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0227 : BasePool := (.node gPool1p21_pool21Part0223
    gPool1p21_pool21Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0228 : BasePool := (.leaf ⟨((-2075, -2900, 3280), (2132,
    2501, 3560), (-3824, 2968,
    205)), 1, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0229 : BasePool := (.leaf ⟨((37, -3584, -3260), (1984,
    -2963, 3280), (-4420, -1360, 1445)),
    1, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0230 : BasePool := (.node gPool1p21_pool21Part0228
    gPool1p21_pool21Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0231 : BasePool := (.leaf ⟨((4165, 2380, -680), (-1036,
    2885, 3752), (2248, -3080, 2989)),
    1, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0232 : BasePool := (.leaf ⟨((-2971, -2740, 2672), (-1972,
    3995, 1904), (-3280, 80, -3565)), 1, 2, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0233 : BasePool := (.node gPool1p21_pool21Part0231
    gPool1p21_pool21Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0234 : BasePool := (.node gPool1p21_pool21Part0230
    gPool1p21_pool21Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0235 : BasePool := (.node gPool1p21_pool21Part0227
    gPool1p21_pool21Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0236 : BasePool := (.leaf ⟨((2611, 520, 4048), (3848,
    -1915,
    -2236), (1360, 4420,
    -1445)), 1, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0237 : BasePool := (.leaf ⟨((-4165, -1780, -1720), (884,
    2075, -4288), (2312, -4000,
    -1459)), 1, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0238 : BasePool := (.node gPool1p21_pool21Part0236
    gPool1p21_pool21Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0239 : BasePool := (.leaf ⟨((2509, -3440, -2312), (4112,
    2405, 884), (520, -2420,
    4165)), 1, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0240 : BasePool := (.leaf ⟨((-1715, 4480, -680), (-3424,
    -805, 3332), (2968, 1660, 3451)),
    1, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0241 : BasePool := (.node gPool1p21_pool21Part0239
    gPool1p21_pool21Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0242 : BasePool := (.node gPool1p21_pool21Part0238
    gPool1p21_pool21Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0243 : BasePool := (.leaf ⟨((-1741, -1360, -4312), (4112,
    1445, -2116), (1880,
    -4420, 635)), 1, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0244 : BasePool := (.leaf ⟨((-2747, -2840, -2804), (3560,
    -205, -3280), (1804, -3920,
    2203)), 1, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0245 : BasePool := (.node gPool1p21_pool21Part0243
    gPool1p21_pool21Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0246 : BasePool := (.leaf ⟨((1477, 4600, 364), (680,
    -595,
    4760), (4564, -1400,
    -827)), 1, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0247 : BasePool := (.leaf ⟨((3077, 3740, -136), (-220, 5,
    -4840), (-3736, 3080, 173)), 1,
    3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0248 : BasePool := (.node gPool1p21_pool21Part0246
    gPool1p21_pool21Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0249 : BasePool := (.node gPool1p21_pool21Part0245
    gPool1p21_pool21Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0250 : BasePool := (.node gPool1p21_pool21Part0242
    gPool1p21_pool21Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0251 : BasePool := (.node gPool1p21_pool21Part0235
    gPool1p21_pool21Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0252 : BasePool := (.node gPool1p21_pool21Part0220
    gPool1p21_pool21Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0253 : BasePool := (.node gPool1p21_pool21Part0189
    gPool1p21_pool21Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0254 : BasePool := (.node gPool1p21_pool21Part0126
    gPool1p21_pool21Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0255 : BasePool := (.leaf ⟨((1445, -4420,
    -1360), (2236, 1915, -3848), (4048, 520, 2611)), 1, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0256 : BasePool := (.leaf ⟨((-3877, -1540, -2464),
    (1540, 2395, -3920), (2464, -3920, -1427)), 1, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0257 : BasePool := (.node gPool1p21_pool21Part0255
    gPool1p21_pool21Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0258 : BasePool := (.leaf ⟨((4091, 1640, 2012),
    (-2312, 595, 4216), (1180, -4520, 1285)), 1, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0259 : BasePool := (.leaf ⟨((-1741, 4520, -112), (-3112,
    -1285, -3484), (-3280, -1180, 3365)), 1, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0260 : BasePool := (.node gPool1p21_pool21Part0258
    gPool1p21_pool21Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0261 : BasePool := (.node gPool1p21_pool21Part0257
    gPool1p21_pool21Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0262 : BasePool := (.leaf ⟨((-3869, -2900,
    -308), (2908, -3875, -44), (-220, -220, 4835)), 1, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0263 : BasePool := (.leaf ⟨((4525, 1720, -200),
    (-1256, 2875, -3692), (-1192, 3500, 3131)), 1, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0264 : BasePool := (.node gPool1p21_pool21Part0262
    gPool1p21_pool21Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0265 : BasePool := (.leaf ⟨((-3491, -812,
    -3260), (1060, 4195, -2180), (3188, -2284, -2845)), 1, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0266 : BasePool := (.leaf ⟨((-3301, -3532, 320),
    (-1460, 955, -4520), (3232, -3176, -1715)), 1, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0267 : BasePool := (.node gPool1p21_pool21Part0265
    gPool1p21_pool21Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0268 : BasePool := (.node gPool1p21_pool21Part0264
    gPool1p21_pool21Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0269 : BasePool := (.node gPool1p21_pool21Part0261
    gPool1p21_pool21Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0270 : BasePool := (.leaf ⟨((5,
    -4840, -220), (-2728, 179, -4000), (4004, 128, -2725)), 1, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0271 : BasePool := (.leaf ⟨((-2021, -2672,
    -3500), (-4400, 1075, 1720), (-172, 3896, -2875)), 1, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0272 : BasePool := (.node gPool1p21_pool21Part0270
    gPool1p21_pool21Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0273 : BasePool := (.leaf ⟨((1075, 4624,
    -968), (3280, -1445, -3260), (-3400, 68, -3451)), 1, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0274 : BasePool := (.leaf ⟨((1445, -4420, -1360),
    (4540, 1627, -464), (880, -1136, 4627)), 1, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0275 : BasePool := (.node gPool1p21_pool21Part0273
    gPool1p21_pool21Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0276 : BasePool := (.node gPool1p21_pool21Part0272
    gPool1p21_pool21Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0277 : BasePool := (.leaf ⟨((3245, 3560,
    -520), (-520, 1157, 4676), (3560, -3076, 1157)), 1, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0278 : BasePool := (.leaf ⟨((-605, 4660, 1180),
    (-4540, -163, -1684), (-1580, -1316, 4387)), 1, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0279 : BasePool := (.node gPool1p21_pool21Part0277
    gPool1p21_pool21Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0280 : BasePool := (.leaf ⟨((-1445, -4352,
    1564), (640, -1811, -4448), (4580, -1120, 1115)), 1, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0281 : BasePool := (.leaf ⟨((4475, 1796, -472),
    (-1220, 1915, -4280), (-1400, 4072, 2221)), 1, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0282 : BasePool := (.node gPool1p21_pool21Part0280
    gPool1p21_pool21Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0283 : BasePool := (.node gPool1p21_pool21Part0279
    gPool1p21_pool21Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0284 : BasePool := (.node gPool1p21_pool21Part0276
    gPool1p21_pool21Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0285 : BasePool := (.node gPool1p21_pool21Part0269
    gPool1p21_pool21Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0286 : BasePool := (.leaf ⟨((955, 4492, -1544), (-4660,
    581,
    -1192), (-920, 1720, 4435)), 1, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0287 : BasePool := (.leaf ⟨((925, 4732, -476), (-3500,
    349,
    -3332), (-3220, 980, 3485)), 1, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0288 : BasePool := (.node gPool1p21_pool21Part0286
    gPool1p21_pool21Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0289 : BasePool := (.leaf ⟨((-2395, 2576, 3332), (-3920,
    -2765, -680), (1540, -3032, 3451)), 1, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0290 : BasePool := (.leaf ⟨((-1955, -3332, -2924), (3860,
    -2851, 668), (-2180, -2060, 3805)), 1, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0291 : BasePool := (.node gPool1p21_pool21Part0289
    gPool1p21_pool21Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0292 : BasePool := (.node gPool1p21_pool21Part0288
    gPool1p21_pool21Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0293 : BasePool := (.leaf ⟨((3245, -520, 3560), (-3560,
    -1157, 3076), (520, -4676, -1157)), 1, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0294 : BasePool := (.leaf ⟨((-485, 3616, -3188), (4480,
    -845, -1640), (-1780, -3112, -3259)), 1, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0295 : BasePool := (.node gPool1p21_pool21Part0293
    gPool1p21_pool21Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0296 : BasePool := (.leaf ⟨((4165, 1972, -1496), (-1780,
    4421, 872), (1720, -200, 4525)), 1, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0297 : BasePool := (.leaf ⟨((-539, -4352, 2060), (800,
    -2125, -4280), (4748, -136, 955)), 2, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0298 : BasePool := (.node gPool1p21_pool21Part0296
    gPool1p21_pool21Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0299 : BasePool := (.node gPool1p21_pool21Part0295
    gPool1p21_pool21Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0300 : BasePool := (.node gPool1p21_pool21Part0292
    gPool1p21_pool21Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0301 : BasePool := (.leaf ⟨((-2669, 3808, -1360), (4000,
    2725, -220), (592, -1244, -4645)), 2, 1,
    12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0302 : BasePool := (.leaf ⟨((2885, 3080, 2380), (-56,
    2995,
    -3808), (-3892, 2240, 1819)), 2, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0303 : BasePool := (.node gPool1p21_pool21Part0301
    gPool1p21_pool21Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0304 : BasePool := (.leaf ⟨((1133, 2240, 4144), (4480,
    805,
    -1660), (-1456, 4220, -1883)), 2, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0305 : BasePool := (.leaf ⟨((-1123, -1780, -4364), (4420,
    -1955, -340), (-1636, -4060, 2077)), 2, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0306 : BasePool := (.node gPool1p21_pool21Part0304
    gPool1p21_pool21Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0307 : BasePool := (.node gPool1p21_pool21Part0303
    gPool1p21_pool21Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0308 : BasePool := (.leaf ⟨((4445, 980, 1660), (476,
    3485,
    -3332), (-1868, 3220, 3101)), 2, 2, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0309 : BasePool := (.leaf ⟨((3043, 2380, 2924), (-1340,
    4195, -2020), (-3524, 460, 3293)), 2, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0310 : BasePool := (.node gPool1p21_pool21Part0308
    gPool1p21_pool21Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0311 : BasePool := (.leaf ⟨((2011, 2980, 3248), (3748,
    -3035, 464), (2320, 2320, -3565)), 2, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0312 : BasePool := (.leaf ⟨((-1075, 4280, -2000), (-4664,
    -635, 1148), (752, 2180, 4261)), 2, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0313 : BasePool := (.node gPool1p21_pool21Part0311
    gPool1p21_pool21Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0314 : BasePool := (.node gPool1p21_pool21Part0310
    gPool1p21_pool21Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0315 : BasePool := (.node gPool1p21_pool21Part0307
    gPool1p21_pool21Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0316 : BasePool := (.node gPool1p21_pool21Part0300
    gPool1p21_pool21Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0317 : BasePool := (.node gPool1p21_pool21Part0285
    gPool1p21_pool21Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0318 : BasePool := (.leaf ⟨((3589, 2020, 2552), (1052,
    -4315, 1936), (3080,
    -880, -3635)), 2, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0319 : BasePool := (.leaf ⟨((205, -3920, 2840), (4336,
    -1115, -1852), (2152, 2620,
    3461)), 2, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0320 : BasePool := (.node gPool1p21_pool21Part0318
    gPool1p21_pool21Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0321 : BasePool := (.leaf ⟨((-1715, -680, -4480), (-2456,
    4165, 308), (3808, 2380,
    -1819)), 2, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0322 : BasePool := (.leaf ⟨((-2461, -2740, 3148), (3652,
    355, 3164), (-2020, 3980, 1885)),
    2, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0323 : BasePool := (.node gPool1p21_pool21Part0321
    gPool1p21_pool21Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0324 : BasePool := (.node gPool1p21_pool21Part0320
    gPool1p21_pool21Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0325 : BasePool := (.leaf ⟨((-2555, -3620, -1960), (484,
    -2555, 4088), (-4088,
    1960, 1709)), 2, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0326 : BasePool := (.leaf ⟨((2363, -340, 4216), (3820,
    2245,
    -1960), (-1816, 4280,
    1363)), 2, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0327 : BasePool := (.node gPool1p21_pool21Part0325
    gPool1p21_pool21Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0328 : BasePool := (.leaf ⟨((3101, -3220, -1868), (-3332,
    -3485, 476), (-1660, 980,
    -4445)), 2, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0329 : BasePool := (.leaf ⟨((1445, -3280, -3260), (4624,
    1075, 968), (68, -3400, 3451)),
    2, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0330 : BasePool := (.node gPool1p21_pool21Part0328
    gPool1p21_pool21Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0331 : BasePool := (.node gPool1p21_pool21Part0327
    gPool1p21_pool21Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0332 : BasePool := (.node gPool1p21_pool21Part0324
    gPool1p21_pool21Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0333 : BasePool := (.leaf ⟨((-1939, 4352, 880), (4160,
    1445,
    2020), (1552,
    1564, -4315)), 2, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0334 : BasePool := (.leaf ⟨((3293, 3476, -740), (-3076,
    3293, 1780), (1780, -740,
    4445)), 2, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0335 : BasePool := (.node gPool1p21_pool21Part0333
    gPool1p21_pool21Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0336 : BasePool := (.leaf ⟨((-845, -1640, -4480), (-3112,
    -3259, 1780), (-3616,
    3188, -485)), 2, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0337 : BasePool := (.leaf ⟨((-2629, -2728, -3020),
    (-3880,
    2765, 880), (1228, 2896,
    -3685)), 2, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0338 : BasePool := (.node gPool1p21_pool21Part0336
    gPool1p21_pool21Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0339 : BasePool := (.node gPool1p21_pool21Part0335
    gPool1p21_pool21Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0340 : BasePool := (.leaf ⟨((613, -4784, -460), (-4784,
    -563, -520), (460,
    520, -4795)), 2, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0341 : BasePool := (.leaf ⟨((3997, 1804, 2060), (796,
    -4253,
    2180), (2620, -1460,
    -3805)), 2, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0342 : BasePool := (.node gPool1p21_pool21Part0340
    gPool1p21_pool21Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0343 : BasePool := (.leaf ⟨((3643, 2776, 1580), (-3176,
    2893, 2240), (340, -2720,
    3995)), 2, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0344 : BasePool := (.leaf ⟨((-1285, 4580, -920), (2908,
    1531, 3560), (3656, 392, -3155)),
    2, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0345 : BasePool := (.node gPool1p21_pool21Part0343
    gPool1p21_pool21Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0346 : BasePool := (.node gPool1p21_pool21Part0342
    gPool1p21_pool21Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0347 : BasePool := (.node gPool1p21_pool21Part0339
    gPool1p21_pool21Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0348 : BasePool := (.node gPool1p21_pool21Part0332
    gPool1p21_pool21Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0349 : BasePool := (.leaf ⟨((-4165, -1780, 1720), (-1972,
    4421,
    -200), (-1496, -872, -4525)), 2, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0350 : BasePool := (.leaf ⟨((805, 3424, 3332), (-4480,
    1715,
    -680),
    (-1660, -2968, 3451)), 2, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0351 : BasePool := (.node gPool1p21_pool21Part0349
    gPool1p21_pool21Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0352 : BasePool := (.leaf ⟨((1715, 3992, -2144), (-4520,
    1669, -508),
    (320, 2180, 4315)), 2, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0353 : BasePool := (.leaf ⟨((-845, 4000, 2600), (-320,
    2587,
    -4084), (-4760,
    -884, -187)), 2, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0354 : BasePool := (.node gPool1p21_pool21Part0352
    gPool1p21_pool21Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0355 : BasePool := (.node gPool1p21_pool21Part0351
    gPool1p21_pool21Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0356 : BasePool := (.leaf ⟨((805, -740, -4720), (-4580,
    1243, -976),
    (1360, 4624, -493)), 2, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0357 : BasePool := (.leaf ⟨((2125, -1928, -3904), (-3400,
    1979, -2828),
    (2720, 3980, -485)), 2, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0358 : BasePool := (.node gPool1p21_pool21Part0356
    gPool1p21_pool21Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0359 : BasePool := (.leaf ⟨((-2275, -3436, 2548), (-4220,
    2275, -700),
    (-700, -2548, -4061)), 2, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0360 : BasePool := (.leaf ⟨((-2125, -136, -4352), (1720,
    -4475, -700),
    (-4000, -1852, 2011)), 2, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0361 : BasePool := (.node gPool1p21_pool21Part0359
    gPool1p21_pool21Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0362 : BasePool := (.node gPool1p21_pool21Part0358
    gPool1p21_pool21Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0363 : BasePool := (.node gPool1p21_pool21Part0355
    gPool1p21_pool21Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0364 : BasePool := (.leaf ⟨((-5, 4840, -220),
    (-3080, -173, -3736), (-3740, 136, 3077)), 2, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0365 : BasePool := (.leaf ⟨((485, -4564, 1552), (4820,
    485, -80), (-80, 1552, 4589)), 2, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0366 : BasePool := (.node gPool1p21_pool21Part0364
    gPool1p21_pool21Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0367 : BasePool := (.leaf ⟨((-2845, -3916, -212), (1180,
    -605, -4660), (3740, -2788, 1309)), 2, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0368 : BasePool := (.leaf ⟨((-3995, -1460, -2320), (2380,
    187,
    -4216), (1360, -4616, 563)), 2, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0369 : BasePool := (.node gPool1p21_pool21Part0367
    gPool1p21_pool21Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0370 : BasePool := (.node gPool1p21_pool21Part0366
    gPool1p21_pool21Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0371 : BasePool := (.leaf ⟨((3485, 1988, 2716),
    (2380, 1309, -4012), (-2380, 4220, -35)), 2, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0372 : BasePool := (.leaf ⟨((-3035, 2720, 2620), (-992,
    2669, -3920), (-3644, -2992, -1115)), 3, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0373 : BasePool := (.node gPool1p21_pool21Part0371
    gPool1p21_pool21Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0374 : BasePool := (.leaf ⟨((1819, -3808, 2380),
    (-2240, -2995, -3080), (3892, 56, -2885)), 3, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0375 : BasePool := (.leaf ⟨((-4435, -1880, -520), (-1928,
    4421, 460), (296, 628, -4795)), 3, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0376 : BasePool := (.node gPool1p21_pool21Part0374
    gPool1p21_pool21Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0377 : BasePool := (.node gPool1p21_pool21Part0373
    gPool1p21_pool21Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0378 : BasePool := (.node gPool1p21_pool21Part0370
    gPool1p21_pool21Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0379 : BasePool := (.node gPool1p21_pool21Part0363
    gPool1p21_pool21Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0380 : BasePool := (.node gPool1p21_pool21Part0348
    gPool1p21_pool21Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0381 : BasePool := (.node gPool1p21_pool21Part0317
    gPool1p21_pool21Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0382 : BasePool := (.leaf ⟨((2509, 4112, 520), (-3440,
    2405,
    -2420), (-2312, 884, 4165)), 3, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0383 : BasePool := (.leaf ⟨((581, 4660, -1192), (-4492,
    955,
    1544), (1720, 920, 4435)), 3, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0384 : BasePool := (.node gPool1p21_pool21Part0382
    gPool1p21_pool21Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0385 : BasePool := (.leaf ⟨((-763, -4580, -1384), (3740,
    -1445, 2720), (-2984, -640, 3763)), 3, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0386 : BasePool := (.leaf ⟨((4421, 460, 1928), (-628,
    4795,
    296), (-1880, -520, 4435)), 3, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0387 : BasePool := (.node gPool1p21_pool21Part0385
    gPool1p21_pool21Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0388 : BasePool := (.node gPool1p21_pool21Part0384
    gPool1p21_pool21Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0389 : BasePool := (.leaf ⟨((35, -4220, -2380), (-1484,
    -2275, 4012), (-4612, 700, -1309)), 3, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0390 : BasePool := (.leaf ⟨((2909, -3740, -1012), (-1012,
    -1955, 4316), (-3740, -2380, -1955)), 3, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0391 : BasePool := (.node gPool1p21_pool21Part0389
    gPool1p21_pool21Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0392 : BasePool := (.leaf ⟨((4709, 340, 1088), (812,
    2245,
    -4216), (-800, 4280, 2125)), 3, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0393 : BasePool := (.leaf ⟨((4421, 1780, 872), (-1972,
    4165,
    1496), (-200, -1720, 4525)), 3, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0394 : BasePool := (.node gPool1p21_pool21Part0392
    gPool1p21_pool21Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0395 : BasePool := (.node gPool1p21_pool21Part0391
    gPool1p21_pool21Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0396 : BasePool := (.node gPool1p21_pool21Part0388
    gPool1p21_pool21Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0397 : BasePool := (.leaf ⟨((-3643, -1580, -2776), (-340,
    -3995, 2720), (-3176, 2240, 2893)), 3, 3, 9,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0398 : BasePool := (.leaf ⟨((-109, 2560, 4112), (-1088,
    3995, -2516), (-4720, -980, 485)), 3, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0399 : BasePool := (.node gPool1p21_pool21Part0397
    gPool1p21_pool21Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0400 : BasePool := (.leaf ⟨((-1507, -3020, 3476), (-4580,
    605, -1460), (476, -3740, -3043)), 3, 3, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0401 : BasePool := (.leaf ⟨((-3013, -2516, 2840), (1684,
    2363, 3880), (-3400, 3400, -595)), 3, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0402 : BasePool := (.node gPool1p21_pool21Part0400
    gPool1p21_pool21Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0403 : BasePool := (.node gPool1p21_pool21Part0399
    gPool1p21_pool21Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0404 : BasePool := (.leaf ⟨((2611, -4048, 520), (1360,
    1445,
    4420), (-3848, -2236, 1915)), 3, 4, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0405 : BasePool := (.leaf ⟨((-2363, -4216, 340), (-1816,
    1363, 4280), (-3820, 1960, -2245)), 3, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0406 : BasePool := (.node gPool1p21_pool21Part0404
    gPool1p21_pool21Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0407 : BasePool := (.leaf ⟨((581, -4808, 140), (4760,
    595,
    680), (-692, 56, 4795)), 3, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0408 : BasePool := (.leaf ⟨((3155, 1768, 3224), (3640,
    -901,
    -3068), (-520, 4420, -1915)), 3, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0409 : BasePool := (.node gPool1p21_pool21Part0407
    gPool1p21_pool21Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0410 : BasePool := (.node gPool1p21_pool21Part0406
    gPool1p21_pool21Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0411 : BasePool := (.node gPool1p21_pool21Part0403
    gPool1p21_pool21Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0412 : BasePool := (.node gPool1p21_pool21Part0396
    gPool1p21_pool21Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0413 : BasePool := (.leaf ⟨((1285, 2012, 4216), (1180,
    4091,
    -2312), (-4520, 1640, 595)), 3,
    5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0414 : BasePool := (.leaf ⟨((-4315, -1052, -1936),
    (-2020,
    3589, 2552), (880, 3080, -3635)), 3, 5, 5,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0415 : BasePool := (.node gPool1p21_pool21Part0413
    gPool1p21_pool21Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0416 : BasePool := (.leaf ⟨((-35, -4804, 628), (1580,
    -605,
    -4540), (4580, 172, 1571)), 3, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0417 : BasePool := (.leaf ⟨((1885, -3148, -3164), (-2020,
    2461, -3652), (3980, 2740, -355)), 3, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0418 : BasePool := (.node gPool1p21_pool21Part0416
    gPool1p21_pool21Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0419 : BasePool := (.node gPool1p21_pool21Part0415
    gPool1p21_pool21Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0420 : BasePool := (.leaf ⟨((595, -4600, -1400), (680,
    1477,
    -4564), (4760, 364, 827)), 3, 5, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0421 : BasePool := (.leaf ⟨((3565, 1904, -2672), (-80,
    3995,
    2740), (3280, -1972, 2971)), 3, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0422 : BasePool := (.node gPool1p21_pool21Part0420
    gPool1p21_pool21Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0423 : BasePool := (.leaf ⟨((2245, -4216, -812), (4280,
    2125, 800), (-340, -1088, 4709)), 3, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0424 : BasePool := (.leaf ⟨((-355, -4820, -340), (4580,
    -227, -1564), (1540, -436, 4573)), 3, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0425 : BasePool := (.node gPool1p21_pool21Part0423
    gPool1p21_pool21Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0426 : BasePool := (.node gPool1p21_pool21Part0422
    gPool1p21_pool21Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0427 : BasePool := (.node gPool1p21_pool21Part0419
    gPool1p21_pool21Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0428 : BasePool := (.leaf ⟨((-605, -4540, -1580), (4660,
    -163, -1316), (1180, -1684, 4387)), 3, 6,
    6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0429 : BasePool := (.leaf ⟨((-35, -964, -4748), (-3820,
    -2915, 620), (-2980, 3748, -739)), 3, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0430 : BasePool := (.node gPool1p21_pool21Part0428
    gPool1p21_pool21Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0431 : BasePool := (.leaf ⟨((-2555, -484, -4088), (3620,
    -2555, -1960), (-1960, -4088, 1709)), 3, 6, 8,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0432 : BasePool := (.leaf ⟨((1285, -2908, -3656), (4580,
    1531, 392), (920, -3560, 3155)), 3, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0433 : BasePool := (.node gPool1p21_pool21Part0431
    gPool1p21_pool21Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0434 : BasePool := (.node gPool1p21_pool21Part0430
    gPool1p21_pool21Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0435 : BasePool := (.leaf ⟨((-4165, -1496, -1972), (520,
    3245, -3560), (2420, -3272, -2629)), 3, 6,
    9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0436 : BasePool := (.leaf ⟨((37, -1984, -4420), (-3584,
    2963, -1360), (3260, 3280, -1445)), 4, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0437 : BasePool := (.node gPool1p21_pool21Part0435
    gPool1p21_pool21Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0438 : BasePool := (.leaf ⟨((4453, 1904, 140), (-1904,
    4403,
    680), (140, -680, 4795)), 4, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0439 : BasePool := (.leaf ⟨((-1507, -476, -4580), (3476,
    3043, -1460), (3020, -3740, -605)), 4, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0440 : BasePool := (.node gPool1p21_pool21Part0438
    gPool1p21_pool21Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0441 : BasePool := (.node gPool1p21_pool21Part0437
    gPool1p21_pool21Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0442 : BasePool := (.node gPool1p21_pool21Part0434
    gPool1p21_pool21Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0443 : BasePool := (.node gPool1p21_pool21Part0427
    gPool1p21_pool21Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0444 : BasePool := (.node gPool1p21_pool21Part0412
    gPool1p21_pool21Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0445 : BasePool := (.leaf ⟨((3485, 2380, 2380), (1148,
    -4061, 2380), (3164, -1148,
    -3485)), 4, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0446 : BasePool := (.leaf ⟨((-739, 3748, 2980), (-620,
    2915,
    -3820), (-4748, -964, 35)), 4,
    1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0447 : BasePool := (.node gPool1p21_pool21Part0445
    gPool1p21_pool21Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0448 : BasePool := (.leaf ⟨((-3077, -3736, -220), (136,
    173,
    -4840), (3740, -3080, -5)), 4,
    1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0449 : BasePool := (.leaf ⟨((-3077, -3400, -1564),
    (-1640,
    -595, 4520), (-3364, 3400, -773)), 4, 3,
    2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0450 : BasePool := (.node gPool1p21_pool21Part0448
    gPool1p21_pool21Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0451 : BasePool := (.node gPool1p21_pool21Part0447
    gPool1p21_pool21Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0452 : BasePool := (.leaf ⟨((4261, 2180, 752), (-1148,
    635,
    4664), (2000, -4280, 1075)),
    4, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0453 : BasePool := (.leaf ⟨((2893, 2240, 3176), (-2720,
    3995, -340), (-2776, -1580, 3643)), 4, 3,
    10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0454 : BasePool := (.node gPool1p21_pool21Part0452
    gPool1p21_pool21Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0455 : BasePool := (.leaf ⟨((581, 1720, 4492), (1192,
    -4435,
    1544), (4660, 920, -955)), 4, 3,
    12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0456 : BasePool := (.leaf ⟨((1309, -2380, -4012), (4612,
    35,
    1484), (-700, -4220, 2275)), 4, 3, 15,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0457 : BasePool := (.node gPool1p21_pool21Part0455
    gPool1p21_pool21Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0458 : BasePool := (.node gPool1p21_pool21Part0454
    gPool1p21_pool21Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0459 : BasePool := (.node gPool1p21_pool21Part0451
    gPool1p21_pool21Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0460 : BasePool := (.leaf ⟨((3043, 1460, 3476), (-3740,
    605,
    3020), (476, -4580,
    1507)), 4, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0461 : BasePool := (.leaf ⟨((1915, -4420, -520), (3068,
    901,
    3640), (-3224, -1768, 3155)),
    4, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0462 : BasePool := (.node gPool1p21_pool21Part0460
    gPool1p21_pool21Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0463 : BasePool := (.leaf ⟨((-157, -2924, -3860), (-3076,
    3043, -2180), (3740, 2380,
    -1955)), 4, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0464 : BasePool := (.leaf ⟨((-1715, -4480, 680), (-3808,
    1819, 2380), (-2456, 308,
    -4165)), 4, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0465 : BasePool := (.node gPool1p21_pool21Part0463
    gPool1p21_pool21Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0466 : BasePool := (.node gPool1p21_pool21Part0462
    gPool1p21_pool21Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0467 : BasePool := (.leaf ⟨((1309, -4012, -2380), (-4220,
    35, -2380),
    (1988, 2716, -3485)), 4, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0468 : BasePool := (.leaf ⟨((-163, 1684, 4540), (-1316,
    -4387, 1580), (4660,
    -1180, 605)), 4, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0469 : BasePool := (.node gPool1p21_pool21Part0467
    gPool1p21_pool21Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0470 : BasePool := (.leaf ⟨((-3379, 3472, 40), (3440,
    3355,
    -620), (-472,
    -404, -4805)), 4, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0471 : BasePool := (.leaf ⟨((3805, 2060, 2180), (-668,
    -2851, 3860), (2924, -3332,
    -1955)), 4, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0472 : BasePool := (.node gPool1p21_pool21Part0470
    gPool1p21_pool21Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0473 : BasePool := (.node gPool1p21_pool21Part0469
    gPool1p21_pool21Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0474 : BasePool := (.node gPool1p21_pool21Part0466
    gPool1p21_pool21Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0475 : BasePool := (.node gPool1p21_pool21Part0459
    gPool1p21_pool21Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0476 : BasePool := (.leaf ⟨((1517, 4144, -2000), (3056,
    667, 3700), (3440, -2420, -2405)), 4, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0477 : BasePool := (.leaf ⟨((-1477, 2836, 3640), (3436,
    3227,
    -1120), (-3080, 2240, -2995)), 4, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0478 : BasePool := (.node gPool1p21_pool21Part0476
    gPool1p21_pool21Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0479 : BasePool := (.leaf ⟨((4027, 2264, 1460), (1736,
    -173,
    -4520), (-2060, 4280, -955)), 4, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0480 : BasePool := (.leaf ⟨((605, 2788, 3916), (-4660,
    1309,
    -212),
    (-1180, -3740, 2845)), 4, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0481 : BasePool := (.node gPool1p21_pool21Part0479
    gPool1p21_pool21Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0482 : BasePool := (.node gPool1p21_pool21Part0478
    gPool1p21_pool21Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0483 : BasePool := (.leaf ⟨((-2275, -3092, 2956), (4100,
    -2531, 508), (1220, 2740, 3805)), 4, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0484 : BasePool := (.leaf ⟨((1285, 3656, -2908), (-920,
    3155,
    3560), (4580, -392, 1531)), 4, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0485 : BasePool := (.node gPool1p21_pool21Part0483
    gPool1p21_pool21Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0486 : BasePool := (.leaf ⟨((-4435, -1928, -296), (-1880,
    4421,
    -628), (520, -460, -4795)), 4, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0487 : BasePool := (.leaf ⟨((-3355, -1760, -3020),
    (-2560,
    -1613, 3784),
    (-2380, 4216, 187)), 4, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0488 : BasePool := (.node gPool1p21_pool21Part0486
    gPool1p21_pool21Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0489 : BasePool := (.node gPool1p21_pool21Part0485
    gPool1p21_pool21Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0490 : BasePool := (.node gPool1p21_pool21Part0482
    gPool1p21_pool21Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0491 : BasePool := (.leaf ⟨((2845, -3700, -1300),
    (2180, 157, 4324), (-3260, -3124, 1757)), 4, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0492 : BasePool := (.leaf ⟨((635, 4156, -2408), (2180,
    1915, 3880), (4280, -1592, -1619)), 4, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0493 : BasePool := (.node gPool1p21_pool21Part0491
    gPool1p21_pool21Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0494 : BasePool := (.leaf ⟨((-2831, -1558, 3610),
    (-3230, -1615, -3230), (2242, -4294, -95)), 3, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0495 : BasePool := (.leaf ⟨((3995, 2380, -1360), (2380,
    -1819, 3808), (1360, -3808, -2669)), 3, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0496 : BasePool := (.node gPool1p21_pool21Part0494
    gPool1p21_pool21Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0497 : BasePool := (.node gPool1p21_pool21Part0493
    gPool1p21_pool21Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0498 : BasePool := (.leaf ⟨((1071, 4590,
    -1122), (-3978, 255, -2754), (-2550, 1530, 3825)), 0, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0499 : BasePool := (.leaf ⟨((2405, -1760,
    -3820), (-3440, -3355, -620), (-2420, 3020, -2915)), 3, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0500 : BasePool := (.node gPool1p21_pool21Part0498
    gPool1p21_pool21Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0501 : BasePool := (.leaf ⟨((-2097,
    -3546, 2550), (3390, -3105, -1530), (2754, 1122, 3825)), 0, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0502 : BasePool := (.leaf ⟨((849, -4518,
    1530), (18, -1551, -4590), (4770, 810, -255)), 0, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0503 : BasePool := (.node gPool1p21_pool21Part0501
    gPool1p21_pool21Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0504 : BasePool := (.node gPool1p21_pool21Part0500
    gPool1p21_pool21Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0505 : BasePool := (.node gPool1p21_pool21Part0497
    gPool1p21_pool21Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0506 : BasePool := (.node gPool1p21_pool21Part0490
    gPool1p21_pool21Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0507 : BasePool := (.node gPool1p21_pool21Part0475
    gPool1p21_pool21Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0508 : BasePool := (.node gPool1p21_pool21Part0444
    gPool1p21_pool21Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0509 : BasePool := (.node gPool1p21_pool21Part0381
    gPool1p21_pool21Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p21_pool21Part0510 : BasePool := (.node gPool1p21_pool21Part0254
    gPool1p21_pool21Part0509)

/-- Generated certificate root. -/
noncomputable def pool21 : BasePool := gPool1p21_pool21Part0510

theorem pool21_ok : poolValid 17 19 dirs17 dirs19 pool21 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
