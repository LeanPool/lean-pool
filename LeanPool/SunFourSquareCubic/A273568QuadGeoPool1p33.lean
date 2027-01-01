/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p33 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool33` for the quad geo pool1p33 case. -/
noncomputable abbrev gPool1p33_pool33_part_0000 : BasePool := (.leaf ⟨((-3951, 690, 2718), (2790,
    495,
    3930), (282, 4770, -801)), 0, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0001 : BasePool := (.leaf ⟨((2415, -2970, -2970), (594,
    3633, -3150),
    (4158, 1206, 2175)), 0, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0002 : BasePool := (.node gPool1p33_pool33_part_0000
    gPool1p33_pool33_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0003 : BasePool := (.leaf ⟨((-2405, 4000, 1300), (-2000,
    -2405, 3700),
    (3700, 1300, 2845)), 1, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0004 : BasePool := (.leaf ⟨((4475, 1400, 1220), (1720,
    -1925, -4100), (-700,
    4220, -2275)), 1, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0005 : BasePool := (.node gPool1p33_pool33_part_0003
    gPool1p33_pool33_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0006 : BasePool := (.node gPool1p33_pool33_part_0002
    gPool1p33_pool33_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0007 : BasePool := (.leaf ⟨((-2405, 1300, 4000), (-3700,
    -2845,
    -1300), (2000, -3700, 2405)), 1, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0008 : BasePool := (.leaf ⟨((4475, 1220, 1400), (700,
    2275,
    -4220),
    (-1720, 4100, 1925)), 1, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0009 : BasePool := (.node gPool1p33_pool33_part_0007
    gPool1p33_pool33_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0010 : BasePool := (.leaf ⟨((-4205, 640, -2320), (640,
    -4205,
    -2320), (-2320, -2320, 3565)), 2, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0011 : BasePool := (.leaf ⟨((-2125, 800, -4280), (2720,
    -3475,
    -2000), (-3400, -3280, 1075)), 2, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0012 : BasePool := (.node gPool1p33_pool33_part_0010
    gPool1p33_pool33_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0013 : BasePool := (.node gPool1p33_pool33_part_0009
    gPool1p33_pool33_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0014 : BasePool := (.node gPool1p33_pool33_part_0006
    gPool1p33_pool33_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0015 : BasePool := (.leaf ⟨((3995, -80,
    -2740), (-2720, 485, -3980), (340, 4820, 355)), 3, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0016 : BasePool := (.leaf ⟨((3245, 520, -3560),
    (1720, -4435, 920), (-3160, -1880, -3155)), 4, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0017 : BasePool := (.node gPool1p33_pool33_part_0015
    gPool1p33_pool33_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0018 : BasePool := (.leaf ⟨((3995, -980, 2560),
    (2380, 3485, -2380), (-1360, 3220, 3355)), 4, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0019 : BasePool := (.leaf ⟨((1551, 4518, -810), (18,
    849, 4770), (4590, -1530, 255)), 0, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0020 : BasePool := (.node gPool1p33_pool33_part_0018
    gPool1p33_pool33_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0021 : BasePool := (.node gPool1p33_pool33_part_0017
    gPool1p33_pool33_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0022 : BasePool := (.leaf ⟨((-2915, -3020, -2420),
    (3428, -3421, 140), (-1796, -1628, 4195)), 1, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0023 : BasePool := (.leaf ⟨((-2915, -2420, -3020),
    (1796, -4195, 1628), (-3428, -140, 3421)), 1, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0024 : BasePool := (.node gPool1p33_pool33_part_0022
    gPool1p33_pool33_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0025 : BasePool := (.leaf ⟨((-2075, 3280,
    -2900), (3824, -205, -2968), (-2132, -3560, -2501)), 1, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0026 : BasePool := (.leaf ⟨((2461, 3148,
    -2740), (-2020, -1885, -3980), (-3652, 3164, 355)), 2, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0027 : BasePool := (.node gPool1p33_pool33_part_0025
    gPool1p33_pool33_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0028 : BasePool := (.node gPool1p33_pool33_part_0024
    gPool1p33_pool33_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0029 : BasePool := (.node gPool1p33_pool33_part_0021
    gPool1p33_pool33_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0030 : BasePool := (.node gPool1p33_pool33_part_0014
    gPool1p33_pool33_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0031 : BasePool := (.leaf ⟨((2405, 3440, -2420), (-4112,
    2509, -520), (884, 2312, 4165)), 2, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0032 : BasePool := (.leaf ⟨((-3685, -880, -3020), (2896,
    -2765, -2728), (-1228, -3880, 2629)), 2, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0033 : BasePool := (.node gPool1p33_pool33_part_0031
    gPool1p33_pool33_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0034 : BasePool := (.leaf ⟨((-4403, 1960, -496), (680,
    2555,
    4060), (1904, 3620, -2597)), 2, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0035 : BasePool := (.leaf ⟨((-1883, 4144, -1660), (-1456,
    1133, 4480), (4220, 2240, 805)), 2, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0036 : BasePool := (.node gPool1p33_pool33_part_0034
    gPool1p33_pool33_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0037 : BasePool := (.node gPool1p33_pool33_part_0033
    gPool1p33_pool33_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0038 : BasePool := (.leaf ⟨((-1883, -1660, 4144), (4220,
    805, 2240), (-1456, 4480, 1133)), 3, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0039 : BasePool := (.leaf ⟨((1955, 4420, -340), (2924,
    -1565, -3532), (-3332, 1220, -3299)), 3, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0040 : BasePool := (.node gPool1p33_pool33_part_0038
    gPool1p33_pool33_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0041 : BasePool := (.leaf ⟨((3685, 3020, 880), (1228,
    -2629,
    3880), (2896, -2728, -2765)), 3, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0042 : BasePool := (.leaf ⟨((-2875, 2200, 3220), (-3832,
    -851, -2840), (-724, -4232, 2245)), 4, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0043 : BasePool := (.node gPool1p33_pool33_part_0041
    gPool1p33_pool33_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0044 : BasePool := (.node gPool1p33_pool33_part_0040
    gPool1p33_pool33_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0045 : BasePool := (.node gPool1p33_pool33_part_0037
    gPool1p33_pool33_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0046 : BasePool := (.leaf ⟨((-2875, 3220, 2200), (724,
    -2245, 4232), (3832, 2840, 851)), 4,
    2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0047 : BasePool := (.leaf ⟨((-2915, 3020, 2420), (2684,
    -605, 3988), (2788, 3740, -1309)), 4, 3, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0048 : BasePool := (.node gPool1p33_pool33_part_0046
    gPool1p33_pool33_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0049 : BasePool := (.leaf ⟨((4737, 234, 990), (990,
    -2145,
    -4230), (234, 4338, -2145)), 0, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0050 : BasePool := (.leaf ⟨((2021, 3500, 2672), (172,
    2875,
    -3896), (-4400, 1720, 1075)), 1, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0051 : BasePool := (.node gPool1p33_pool33_part_0049
    gPool1p33_pool33_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0052 : BasePool := (.node gPool1p33_pool33_part_0048
    gPool1p33_pool33_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0053 : BasePool := (.leaf ⟨((4069, -2000, 1708), (2608,
    3475, -2144), (-340, 2720, 3995)), 1, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0054 : BasePool := (.leaf ⟨((-4069, -1708, 2000), (-340,
    3995, 2720), (-2608, 2144, -3475)), 1, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0055 : BasePool := (.node gPool1p33_pool33_part_0053
    gPool1p33_pool33_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0056 : BasePool := (.leaf ⟨((4835, 220, 220), (44, -3875,
    2908), (308, -2900, -3869)), 4, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0057 : BasePool := (.leaf ⟨((3805, 2620, -1460), (2980,
    -3035, 2320), (340, -2720, -3995)), 1, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0058 : BasePool := (.node gPool1p33_pool33_part_0056
    gPool1p33_pool33_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0059 : BasePool := (.node gPool1p33_pool33_part_0055
    gPool1p33_pool33_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0060 : BasePool := (.node gPool1p33_pool33_part_0052
    gPool1p33_pool33_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0061 : BasePool := (.node gPool1p33_pool33_part_0045
    gPool1p33_pool33_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0062 : BasePool := (.node gPool1p33_pool33_part_0030
    gPool1p33_pool33_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0063 : BasePool := (.leaf ⟨((4257, 630, 2226), (-2226,
    2385,
    3582), (-630,
    -4170, 2385)), 0, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0064 : BasePool := (.leaf ⟨((2415, -2970, 2970), (-4158,
    -2175, 1206), (594, -3150,
    -3633)), 0, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0065 : BasePool := (.node gPool1p33_pool33_part_0063
    gPool1p33_pool33_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0066 : BasePool := (.leaf ⟨((2097, -990, -4254), (-3846,
    -2655, -1278), (-2070,
    3930, -1935)), 0, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0067 : BasePool := (.leaf ⟨((3393, 2310, -2574), (2574,
    -4095, -282), (-2310, -1170,
    -4095)), 0, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0068 : BasePool := (.node gPool1p33_pool33_part_0066
    gPool1p33_pool33_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0069 : BasePool := (.node gPool1p33_pool33_part_0065
    gPool1p33_pool33_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0070 : BasePool := (.leaf ⟨((3355, -620, -3440), (-3020,
    -2915, -2420),
    (-1760, 3820, -2405)), 1, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0071 : BasePool := (.leaf ⟨((4805, -340, 520), (-340,
    1955,
    4420), (-520,
    -4420, 1915)), 2, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0072 : BasePool := (.node gPool1p33_pool33_part_0070
    gPool1p33_pool33_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0073 : BasePool := (.leaf ⟨((3995, -2560, -980), (1360,
    3355, -3220), (2380,
    2380, 3485)), 2, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0074 : BasePool := (.leaf ⟨((3805, -340, 2980), (1460,
    -3995, -2320), (2620, 2720,
    -3035)), 3, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0075 : BasePool := (.node gPool1p33_pool33_part_0073
    gPool1p33_pool33_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0076 : BasePool := (.node gPool1p33_pool33_part_0072
    gPool1p33_pool33_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0077 : BasePool := (.node gPool1p33_pool33_part_0069
    gPool1p33_pool33_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0078 : BasePool := (.leaf ⟨((4805, 520, -340), (-520,
    1915,
    -4420), (-340, 4420, 1955)), 3, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0079 : BasePool := (.leaf ⟨((-4525, -200, -1720), (1720,
    -1075, -4400),
    (-200, -4720, 1075)), 3, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0080 : BasePool := (.node gPool1p33_pool33_part_0078
    gPool1p33_pool33_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0081 : BasePool := (.leaf ⟨((3155, 520, -3640), (520,
    4685,
    1120),
    (3640, -1120, 2995)), 3, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0082 : BasePool := (.leaf ⟨((-2847, -1746, 3510), (-2790,
    -2145, -3330),
    (2754, -3978, 255)), 0, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0083 : BasePool := (.node gPool1p33_pool33_part_0081
    gPool1p33_pool33_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0084 : BasePool := (.node gPool1p33_pool33_part_0080
    gPool1p33_pool33_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0085 : BasePool := (.leaf ⟨((-1647, -150, 4554), (2754,
    3825,
    1122), (-3630, 2970, -1215)), 0, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0086 : BasePool := (.leaf ⟨((3131, -1192, -3500), (200,
    -4525, 1720),
    (-3692, -1256, -2875)), 2, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0087 : BasePool := (.node gPool1p33_pool33_part_0085
    gPool1p33_pool33_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0088 : BasePool := (.leaf ⟨((1133, -4480, 1456), (-2240,
    805, 4220),
    (-4144, -1660, -1883)), 2, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0089 : BasePool := (.leaf ⟨((4147, -1360, 2104), (-80,
    3995,
    2740), (-2504,
    -2380, 3397)), 3, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0090 : BasePool := (.node gPool1p33_pool33_part_0088
    gPool1p33_pool33_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0091 : BasePool := (.node gPool1p33_pool33_part_0087
    gPool1p33_pool33_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0092 : BasePool := (.node gPool1p33_pool33_part_0084
    gPool1p33_pool33_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0093 : BasePool := (.node gPool1p33_pool33_part_0077
    gPool1p33_pool33_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0094 : BasePool := (.leaf ⟨((-1915, 4420, -520),
    (3068, 901, -3640), (-3224, -1768, -3155)), 3, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0095 : BasePool := (.leaf ⟨((595, -4760, 680), (4216,
    187, -2380), (2312, 884, 4165)), 2, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0096 : BasePool := (.node gPool1p33_pool33_part_0094
    gPool1p33_pool33_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0097 : BasePool := (.leaf ⟨((-3619, -3220, 92), (-92,
    -35,
    -4844), (3220, -3620, -35)), 1, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0098 : BasePool := (.leaf ⟨((-2531, -1340, 3908), (-1108,
    -4195,
    -2156), (3980, -2020, 1885)), 2, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0099 : BasePool := (.node gPool1p33_pool33_part_0097
    gPool1p33_pool33_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0100 : BasePool := (.node gPool1p33_pool33_part_0096
    gPool1p33_pool33_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0101 : BasePool := (.leaf ⟨((255, -3330, 3510),
    (4590, -945, -1230), (1530, 3390, 3105)), 0, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0102 : BasePool := (.leaf ⟨((35, 3820, -2980), (-3220,
    2245, 2840), (3620, 1960, 2555)), 3, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0103 : BasePool := (.node gPool1p33_pool33_part_0101
    gPool1p33_pool33_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0104 : BasePool := (.leaf ⟨((-639, 3390, 3402), (4410,
    -945, 1770), (1902, 3330, -2961)), 0, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0105 : BasePool := (.leaf ⟨((-3619, 92, -3220), (3220,
    -35,
    -3620), (-92, -4844, -35)), 1, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0106 : BasePool := (.node gPool1p33_pool33_part_0104
    gPool1p33_pool33_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0107 : BasePool := (.node gPool1p33_pool33_part_0103
    gPool1p33_pool33_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0108 : BasePool := (.node gPool1p33_pool33_part_0100
    gPool1p33_pool33_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0109 : BasePool := (.leaf ⟨((4389, -2052, 0),
    (2052, 4389, 0), (0, 0, 4845)), 0, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0110 : BasePool := (.leaf ⟨((2945, -266, 3838), (1330,
    -4465,
    -1330), (3610, 1862, -2641)), 4, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0111 : BasePool := (.node gPool1p33_pool33_part_0109
    gPool1p33_pool33_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0112 : BasePool := (.leaf ⟨((-4095, -450, 2550), (-1770,
    3969, -2142), (-1890, -2742, -3519)), 0, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0113 : BasePool := (.leaf ⟨((2415, 4158, -594), (2970,
    -2175,
    -3150), (-2970, 1206, -3633)), 0, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0114 : BasePool := (.node gPool1p33_pool33_part_0112
    gPool1p33_pool33_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0115 : BasePool := (.node gPool1p33_pool33_part_0111
    gPool1p33_pool33_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0116 : BasePool := (.leaf ⟨((2555, 2980, 2840),
    (-3620, 35, 3220), (1960, -3820, 2245)), 3, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0117 : BasePool := (.leaf ⟨((4195, -460, -2380), (-140,
    -4795, 680), (-2420, -520, -4165)), 4, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0118 : BasePool := (.node gPool1p33_pool33_part_0116
    gPool1p33_pool33_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0119 : BasePool := (.leaf ⟨((-3685, -1580, -2720),
    (-3020, 605, 3740), (-880, 4540, -1445)), 4, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0120 : BasePool := (.leaf ⟨((2145, -4230, 990), (-4338,
    -2145, 234), (234, -990, -4737)), 0, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0121 : BasePool := (.node gPool1p33_pool33_part_0119
    gPool1p33_pool33_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0122 : BasePool := (.node gPool1p33_pool33_part_0118
    gPool1p33_pool33_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0123 : BasePool := (.node gPool1p33_pool33_part_0115
    gPool1p33_pool33_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0124 : BasePool := (.node gPool1p33_pool33_part_0108
    gPool1p33_pool33_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0125 : BasePool := (.node gPool1p33_pool33_part_0093
    gPool1p33_pool33_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0126 : BasePool := (.node gPool1p33_pool33_part_0062
    gPool1p33_pool33_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0127 : BasePool := (.leaf ⟨((-4305, 2070, -810), (1170,
    609,
    -4662), (-1890, -4338, -1041)), 0, 6, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0128 : BasePool := (.leaf ⟨((-2995, -1120, -3640), (3584,
    -2395, -2212), (-1288, -4060, 2309)), 1, 3, 7,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0129 : BasePool := (.node gPool1p33_pool33_part_0127
    gPool1p33_pool33_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0130 : BasePool := (.leaf ⟨((-4699, -868, 800), (-1180,
    3365, -3280), (32, -3376, -3475)), 1, 4, 7,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0131 : BasePool := (.leaf ⟨((1133, -4144, 2240), (1456,
    -1883, -4220), (4480, 1660, 805)), 1, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0132 : BasePool := (.node gPool1p33_pool33_part_0130
    gPool1p33_pool33_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0133 : BasePool := (.node gPool1p33_pool33_part_0129
    gPool1p33_pool33_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0134 : BasePool := (.leaf ⟨((-1307, 3376, 3220), (4624,
    493,
    1360), (620, 3440, -3355)), 1, 4, 7,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0135 : BasePool := (.leaf ⟨((-1075, 3896, 2672), (1720,
    2875, -3500), (-4400, 172, -2021)), 1, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0136 : BasePool := (.node gPool1p33_pool33_part_0134
    gPool1p33_pool33_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0137 : BasePool := (.leaf ⟨((-3451, 680, -3332), (2968,
    -1715, -3424), (-1660, -4480, 805)), 2, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0138 : BasePool := (.leaf ⟨((805, 4220, -2240), (-3836,
    1925, 2248), (2848, 1400, 3661)), 3, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0139 : BasePool := (.node gPool1p33_pool33_part_0137
    gPool1p33_pool33_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0140 : BasePool := (.node gPool1p33_pool33_part_0136
    gPool1p33_pool33_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0141 : BasePool := (.node gPool1p33_pool33_part_0133
    gPool1p33_pool33_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0142 : BasePool := (.leaf ⟨((1309, 3740, 2788), (3988,
    605,
    -2684), (-2420, 3020, -2915)), 3, 3,
    12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0143 : BasePool := (.leaf ⟨((1243, -4624, -740), (976,
    -493,
    4720), (-4580, -1360, 805)), 3, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0144 : BasePool := (.node gPool1p33_pool33_part_0142
    gPool1p33_pool33_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0145 : BasePool := (.leaf ⟨((-955, -4748, -136), (2060,
    -539, 4352), (-4280, 800, 2125)), 3, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0146 : BasePool := (.leaf ⟨((-3565, -3248, 464), (2320,
    -2011, 3748), (-2320, 2980, 3035)), 3, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0147 : BasePool := (.node gPool1p33_pool33_part_0145
    gPool1p33_pool33_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0148 : BasePool := (.node gPool1p33_pool33_part_0144
    gPool1p33_pool33_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0149 : BasePool := (.leaf ⟨((-3355, -3392, -844), (-2560,
    3181, -2608), (2380, -1360, -3995)), 3,
    6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0150 : BasePool := (.leaf ⟨((-901, 4168, -2300), (-3400,
    1075, 3280), (3332, 2224, 2725)), 4, 4, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0151 : BasePool := (.node gPool1p33_pool33_part_0149
    gPool1p33_pool33_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0152 : BasePool := (.leaf ⟨((255, -3978, 2754), (4590,
    1071,
    1122), (-1530, 2550, 3825)), 0, 6, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0153 : BasePool := (.leaf ⟨((-3553, -950, 3154), (3230,
    -95,
    3610), (-646, 4750, 703)), 4, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0154 : BasePool := (.node gPool1p33_pool33_part_0152
    gPool1p33_pool33_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0155 : BasePool := (.node gPool1p33_pool33_part_0151
    gPool1p33_pool33_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0156 : BasePool := (.node gPool1p33_pool33_part_0148
    gPool1p33_pool33_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0157 : BasePool := (.node gPool1p33_pool33_part_0141
    gPool1p33_pool33_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0158 : BasePool := (.leaf ⟨((1573, 4480, -964), (4000,
    -845,
    2600), (2236, -1640,
    -3973)), 2, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0159 : BasePool := (.leaf ⟨((-2395, -1120, 4060), (3584,
    -2995, 1288), (2212, 3640,
    2309)), 2, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0160 : BasePool := (.node gPool1p33_pool33_part_0158
    gPool1p33_pool33_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0161 : BasePool := (.leaf ⟨((-4845, 0, 0), (0, 4275,
    -2280),
    (0, -2280, -4275)), 0,
    0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0162 : BasePool := (.leaf ⟨((-3825, -2970, 150), (1122,
    -1215, 4554), (-2754, 3630, 1647)), 0, 3, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0163 : BasePool := (.node gPool1p33_pool33_part_0161
    gPool1p33_pool33_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0164 : BasePool := (.node gPool1p33_pool33_part_0160
    gPool1p33_pool33_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0165 : BasePool := (.leaf ⟨((5, -220, -4840), (4004,
    -2725,
    128), (-2728, -4000, 179)), 1, 3,
    15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0166 : BasePool := (.leaf ⟨((355, -2740, -3980), (4060,
    2333, -1244), (2620, -3244, 2467)), 3, 6, 9,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0167 : BasePool := (.node gPool1p33_pool33_part_0165
    gPool1p33_pool33_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0168 : BasePool := (.leaf ⟨((4333, 1856, 1120), (1856,
    -1883, -4060), (-1120, 4060, -2395)), 3, 4,
    15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0169 : BasePool := (.leaf ⟨((4335, 2070, 630), (-1530,
    1935,
    4170), (1530, -3930, 2385)), 0, 0, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0170 : BasePool := (.node gPool1p33_pool33_part_0168
    gPool1p33_pool33_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0171 : BasePool := (.node gPool1p33_pool33_part_0167
    gPool1p33_pool33_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0172 : BasePool := (.node gPool1p33_pool33_part_0164
    gPool1p33_pool33_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0173 : BasePool := (.leaf ⟨((-4435, 920, 1720), (-1880,
    -3155, -3160), (520, -3560,
    3245)), 2, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0174 : BasePool := (.leaf ⟨((4335, -306, 2142), (-630,
    -4767, 594), (2070, -810, -4305)),
    0, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0175 : BasePool := (.node gPool1p33_pool33_part_0173
    gPool1p33_pool33_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0176 : BasePool := (.leaf ⟨((-495, -3402, 3414), (-1470,
    3375, 3150), (-4590, -714,
    -1377)), 0, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0177 : BasePool := (.leaf ⟨((-1307, 3220, 3376), (620,
    -3355, 3440), (4624, 1360, 493)),
    1, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0178 : BasePool := (.node gPool1p33_pool33_part_0176
    gPool1p33_pool33_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0179 : BasePool := (.node gPool1p33_pool33_part_0175
    gPool1p33_pool33_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0180 : BasePool := (.leaf ⟨((-2995, -3640, -1120),
    (-1288,
    2309, -4060), (3584,
    -2212, -2395)), 1, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0181 : BasePool := (.leaf ⟨((-227, 436, -4820), (-1564,
    -4573, -340), (-4580, 1540,
    355)), 1, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0182 : BasePool := (.node gPool1p33_pool33_part_0180
    gPool1p33_pool33_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0183 : BasePool := (.leaf ⟨((-1243, 740, 4624), (4580,
    -805,
    1360), (976, 4720,
    -493)), 2, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0184 : BasePool := (.leaf ⟨((1571, 4580, 172), (628, -35,
    -4804), (-4540, 1580, -605)), 2,
    3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0185 : BasePool := (.node gPool1p33_pool33_part_0183
    gPool1p33_pool33_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0186 : BasePool := (.node gPool1p33_pool33_part_0182
    gPool1p33_pool33_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0187 : BasePool := (.node gPool1p33_pool33_part_0179
    gPool1p33_pool33_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0188 : BasePool := (.node gPool1p33_pool33_part_0172
    gPool1p33_pool33_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0189 : BasePool := (.node gPool1p33_pool33_part_0157
    gPool1p33_pool33_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0190 : BasePool := (.leaf ⟨((805, -2240, 4220), (2848,
    3661,
    1400), (-3836, 2248, 1925)), 2, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0191 : BasePool := (.leaf ⟨((1309, 2788, 3740), (-2420,
    -2915, 3020),
    (3988, -2684, 605)), 2, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0192 : BasePool := (.node gPool1p33_pool33_part_0190
    gPool1p33_pool33_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0193 : BasePool := (.leaf ⟨((-955, -136, -4748), (-4280,
    2125, 800),
    (2060, 4352, -539)), 2, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0194 : BasePool := (.leaf ⟨((-3565, 464, -3248), (-2320,
    3035, 2980), (2320,
    3748, -2011)), 2, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0195 : BasePool := (.node gPool1p33_pool33_part_0193
    gPool1p33_pool33_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0196 : BasePool := (.node gPool1p33_pool33_part_0192
    gPool1p33_pool33_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0197 : BasePool := (.leaf ⟨((-3355, -844, -3392), (2380,
    -3995,
    -1360), (-2560, -2608, 3181)), 2, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0198 : BasePool := (.leaf ⟨((-3451, -3332, 680), (1660,
    -805, 4480),
    (-2968, 3424, 1715)), 3, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0199 : BasePool := (.node gPool1p33_pool33_part_0197
    gPool1p33_pool33_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0200 : BasePool := (.leaf ⟨((4645, 1340, 320), (-1340,
    4133,
    2144),
    (320, -2144, 4333)), 4, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0201 : BasePool := (.leaf ⟨((-1955, 2924, 3332), (4420,
    1565, 1220), (-340,
    3532, -3299)), 4, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0202 : BasePool := (.node gPool1p33_pool33_part_0200
    gPool1p33_pool33_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0203 : BasePool := (.node gPool1p33_pool33_part_0199
    gPool1p33_pool33_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0204 : BasePool := (.node gPool1p33_pool33_part_0196
    gPool1p33_pool33_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0205 : BasePool := (.leaf ⟨((-255, -4770, -810), (-1530,
    849, -4518), (4590, 18, -1551)), 0, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0206 : BasePool := (.leaf ⟨((-1573, 964, -4480), (2236,
    -3973,
    -1640), (-4000, -2600, 845)), 3, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0207 : BasePool := (.node gPool1p33_pool33_part_0205
    gPool1p33_pool33_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0208 : BasePool := (.leaf ⟨((4333, 1120, 1856), (1120,
    2395,
    -4060), (-1856, 4060, 1883)), 2, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0209 : BasePool := (.leaf ⟨((35, 4220, 2380), (4012,
    1309,
    -2380),
    (-2716, 1988, -3485)), 2, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0210 : BasePool := (.node gPool1p33_pool33_part_0208
    gPool1p33_pool33_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0211 : BasePool := (.node gPool1p33_pool33_part_0207
    gPool1p33_pool33_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0212 : BasePool := (.leaf ⟨((2363, 2516, -3400), (-340,
    3995, 2720), (4216, -1088, 2125)), 1, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0213 : BasePool := (.leaf ⟨((3995, 2516, 1088), (340,
    -2363,
    4216), (2720, -3400, -2125)), 1, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0214 : BasePool := (.node gPool1p33_pool33_part_0212
    gPool1p33_pool33_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0215 : BasePool := (.leaf ⟨((-4771, -572, 620), (340,
    1955,
    4420), (-772, 4396, -1885)), 3, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0216 : BasePool := (.leaf ⟨((-3363, 684, -3420), (3420,
    -285, -3420),
    (-684, -4788, -285)), 0, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0217 : BasePool := (.node gPool1p33_pool33_part_0215
    gPool1p33_pool33_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0218 : BasePool := (.node gPool1p33_pool33_part_0214
    gPool1p33_pool33_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0219 : BasePool := (.node gPool1p33_pool33_part_0211
    gPool1p33_pool33_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0220 : BasePool := (.node gPool1p33_pool33_part_0204
    gPool1p33_pool33_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0221 : BasePool := (.leaf ⟨((-2033, 950,
    4294), (-4370, 95, -2090), (-494, -4750, 817)), 3, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0222 : BasePool := (.leaf ⟨((-4465, -266, -1862),
    (-1330, -2945, 3610), (-1330, 3838, 2641)), 4, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0223 : BasePool := (.node gPool1p33_pool33_part_0221
    gPool1p33_pool33_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0224 : BasePool := (.leaf ⟨((901, 68, -4760),
    (3332, 3451, 680), (3400, -3400, 595)), 3, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0225 : BasePool := (.leaf ⟨((4545, 810, 1470), (1530,
    -255,
    -4590), (-690, 4770, -495)), 0, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0226 : BasePool := (.node gPool1p33_pool33_part_0224
    gPool1p33_pool33_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0227 : BasePool := (.node gPool1p33_pool33_part_0223
    gPool1p33_pool33_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0228 : BasePool := (.leaf ⟨((595, -680, -4760),
    (-3400, -3451, 68), (-3400, 3332, -901)), 1, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0229 : BasePool := (.leaf ⟨((-2125, 2720, 3400), (1088,
    3995, -2516), (-4216, -340, -2363)), 2, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0230 : BasePool := (.node gPool1p33_pool33_part_0228
    gPool1p33_pool33_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0231 : BasePool := (.leaf ⟨((-4573, -340, -1564),
    (-1564, 1955, 4148), (340, 4420, -1955)), 1, 2, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0232 : BasePool := (.leaf ⟨((-1309, 2380, 4012), (3740,
    -1955, 2380), (2788, 3740, -1309)), 4, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0233 : BasePool := (.node gPool1p33_pool33_part_0231
    gPool1p33_pool33_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0234 : BasePool := (.node gPool1p33_pool33_part_0230
    gPool1p33_pool33_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0235 : BasePool := (.node gPool1p33_pool33_part_0227
    gPool1p33_pool33_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0236 : BasePool := (.leaf ⟨((-3995,
    -340, 2720), (-2740, 355, -3980), (80, -4820, -485)), 4, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0237 : BasePool := (.leaf ⟨((-3995, 2720,
    -340), (80, -485, -4820), (-2740, -3980, 355)), 4, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0238 : BasePool := (.node gPool1p33_pool33_part_0236
    gPool1p33_pool33_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0239 : BasePool := (.leaf ⟨((595, -680,
    -4760), (4520, 1715, 320), (1640, -4480, 845)), 1, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0240 : BasePool := (.leaf ⟨((-2405, 620, 4160),
    (-3980, -1885, -2020), (1360, -4420, 1445)), 4, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0241 : BasePool := (.node gPool1p33_pool33_part_0239
    gPool1p33_pool33_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0242 : BasePool := (.node gPool1p33_pool33_part_0238
    gPool1p33_pool33_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0243 : BasePool := (.leaf ⟨((3635,
    -880, 3080), (880, -4205, -2240), (3080, 2240, -2995)), 1, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0244 : BasePool := (.leaf ⟨((-2405, 4160,
    -620), (1360, 1445, 4420), (3980, 2020, -1885)), 3, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0245 : BasePool := (.node gPool1p33_pool33_part_0243
    gPool1p33_pool33_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0246 : BasePool := (.leaf ⟨((4435, 920,
    -1720), (1880, -3155, 3160), (-520, -3560, -3245)), 4, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0247 : BasePool := (.leaf ⟨((-1377, 4386,
    1530), (-2790, 495, -3930), (-3714, -1998, 2385)), 0, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0248 : BasePool := (.node gPool1p33_pool33_part_0246
    gPool1p33_pool33_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0249 : BasePool := (.node gPool1p33_pool33_part_0245
    gPool1p33_pool33_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0250 : BasePool := (.node gPool1p33_pool33_part_0242
    gPool1p33_pool33_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0251 : BasePool := (.node gPool1p33_pool33_part_0235
    gPool1p33_pool33_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0252 : BasePool := (.node gPool1p33_pool33_part_0220
    gPool1p33_pool33_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0253 : BasePool := (.node gPool1p33_pool33_part_0189
    gPool1p33_pool33_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0254 : BasePool := (.node gPool1p33_pool33_part_0126
    gPool1p33_pool33_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0255 : BasePool := (.leaf ⟨((3951, 282, 2790), (-2718,
    -801,
    3930), (690, -4770,
    -495)), 0, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0256 : BasePool := (.leaf ⟨((2415, -4158, 594), (-2970,
    -2175, -3150), (2970, 1206,
    -3633)), 0, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0257 : BasePool := (.node gPool1p33_pool33_part_0255
    gPool1p33_pool33_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0258 : BasePool := (.leaf ⟨((-3995, 340, 2720), (2740,
    355,
    3980), (80, 4820,
    -485)), 2, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0259 : BasePool := (.leaf ⟨((4195, 2180, 1060), (2020,
    -4315, 880), (1340, -320, -4645)),
    3, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0260 : BasePool := (.node gPool1p33_pool33_part_0258
    gPool1p33_pool33_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0261 : BasePool := (.node gPool1p33_pool33_part_0257
    gPool1p33_pool33_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0262 : BasePool := (.leaf ⟨((4195, 2420, -140), (-2380,
    4165, 680), (460, -520,
    4795)), 3, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0263 : BasePool := (.leaf ⟨((639, 1902, -4410), (-3402,
    -2961, -1770), (-3390, 3330,
    945)), 0, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0264 : BasePool := (.node gPool1p33_pool33_part_0262
    gPool1p33_pool33_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0265 : BasePool := (.leaf ⟨((-495, -3930, -2790), (1998,
    2385, -3714), (4386, -1530,
    1377)), 0, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0266 : BasePool := (.leaf ⟨((2145, -3978, 1746), (-3330,
    -255, 3510), (-2790, -2754,
    -2847)), 0, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0267 : BasePool := (.node gPool1p33_pool33_part_0265
    gPool1p33_pool33_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0268 : BasePool := (.node gPool1p33_pool33_part_0264
    gPool1p33_pool33_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0269 : BasePool := (.node gPool1p33_pool33_part_0261
    gPool1p33_pool33_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0270 : BasePool := (.leaf ⟨((-4305, -594, -2142), (810,
    -4767,
    -306), (-2070, -630, 4335)), 0, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0271 : BasePool := (.leaf ⟨((-4545, -234, -1662), (-690,
    -4113, 2466),
    (-1530, 2550, 3825)), 0, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0272 : BasePool := (.node gPool1p33_pool33_part_0270
    gPool1p33_pool33_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0273 : BasePool := (.leaf ⟨((-2145, 4230, 990), (-990,
    -1551, 4482),
    (4230, 1782, 1551)), 0, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0274 : BasePool := (.leaf ⟨((-2655, 2550, 3150), (3330,
    3519, -42), (-2310,
    2142, -3681)), 0, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0275 : BasePool := (.node gPool1p33_pool33_part_0273
    gPool1p33_pool33_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0276 : BasePool := (.node gPool1p33_pool33_part_0272
    gPool1p33_pool33_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0277 : BasePool := (.leaf ⟨((3105, -3390, -1530), (2070,
    3231,
    -2958), (3090, 1242, 3519)), 0, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0278 : BasePool := (.leaf ⟨((255, -2754, -3978), (-3510,
    -2847, 1746),
    (-3330, 2790, -2145)), 0, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0279 : BasePool := (.node gPool1p33_pool33_part_0277
    gPool1p33_pool33_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0280 : BasePool := (.leaf ⟨((-2145, 4338, -234), (4230,
    2145, 990),
    (990, 234, -4737)), 0, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0281 : BasePool := (.leaf ⟨((-2175, 4050, 1530), (4266,
    1713, 1530), (738,
    2034, -4335)), 0, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0282 : BasePool := (.node gPool1p33_pool33_part_0280
    gPool1p33_pool33_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0283 : BasePool := (.node gPool1p33_pool33_part_0279
    gPool1p33_pool33_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0284 : BasePool := (.node gPool1p33_pool33_part_0276
    gPool1p33_pool33_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0285 : BasePool := (.node gPool1p33_pool33_part_0269
    gPool1p33_pool33_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0286 : BasePool := (.leaf ⟨((4671, 150, 1278), (990,
    2655, -3930), (-822, 4050, 2529)), 0, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0287 : BasePool := (.leaf ⟨((3393, -2310, 2574), (-2574,
    -4095,
    -282), (2310, -1170, -4095)), 0, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0288 : BasePool := (.node gPool1p33_pool33_part_0286
    gPool1p33_pool33_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0289 : BasePool := (.leaf ⟨((-3231, 3390, -1242), (2070,
    3105, 3090), (2958, 1530, -3519)), 0, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0290 : BasePool := (.leaf ⟨((-3231, -1242, 3390), (2958,
    -3519,
    1530), (2070, 3090, 3105)), 0, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0291 : BasePool := (.node gPool1p33_pool33_part_0289
    gPool1p33_pool33_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0292 : BasePool := (.node gPool1p33_pool33_part_0288
    gPool1p33_pool33_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0293 : BasePool := (.leaf ⟨((3105, -2070, 3090),
    (-3390, -3231, 1242), (1530, -2958, -3519)), 0, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0294 : BasePool := (.leaf ⟨((3105, 1794, -3258),
    (-3510, 2817, -1794), (1230, 3510, 3105)), 0, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0295 : BasePool := (.node gPool1p33_pool33_part_0293
    gPool1p33_pool33_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0296 : BasePool := (.leaf ⟨((-2145, 4230, -990),
    (-990, -1551, -4482), (-4230, -1782, 1551)), 0, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0297 : BasePool := (.leaf ⟨((-2175, 4050, -1530),
    (4266, 1713, -1530), (-738, -2034, -4335)), 0, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0298 : BasePool := (.node gPool1p33_pool33_part_0296
    gPool1p33_pool33_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0299 : BasePool := (.node gPool1p33_pool33_part_0295
    gPool1p33_pool33_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0300 : BasePool := (.node gPool1p33_pool33_part_0292
    gPool1p33_pool33_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0301 : BasePool := (.leaf ⟨((1215, -3630, -2970), (4554,
    1647, -150), (1122, -2754, 3825)), 0, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0302 : BasePool := (.leaf ⟨((4645, -1340, -320), (-68,
    901,
    -4760), (1376, 4568, 845)), 1, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0303 : BasePool := (.node gPool1p33_pool33_part_0301
    gPool1p33_pool33_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0304 : BasePool := (.leaf ⟨((-2779, 3428, 2000), (-3740,
    -1445, -2720), (-1328, -3104, 3475)), 1, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0305 : BasePool := (.leaf ⟨((-4795, -460, -520), (-628,
    4421, 1880), (296, 1928, -4435)), 1, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0306 : BasePool := (.node gPool1p33_pool33_part_0304
    gPool1p33_pool33_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0307 : BasePool := (.node gPool1p33_pool33_part_0303
    gPool1p33_pool33_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0308 : BasePool := (.leaf ⟨((4133, 2144, 1340), (2144,
    -4333, 320), (1340, 320, -4645)), 1, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0309 : BasePool := (.leaf ⟨((-3451, 3332, 680), (-1660,
    -805, -4480), (-2968, -3424, 1715)), 1, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0310 : BasePool := (.node gPool1p33_pool33_part_0308
    gPool1p33_pool33_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0311 : BasePool := (.leaf ⟨((4421, 1928, -460), (1880,
    -4435, -520), (-628, 296, -4795)), 1, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0312 : BasePool := (.leaf ⟨((4645, -320, -1340), (-1376,
    -845, -4568), (68, 4760, -901)), 1, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0313 : BasePool := (.node gPool1p33_pool33_part_0311
    gPool1p33_pool33_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0314 : BasePool := (.node gPool1p33_pool33_part_0310
    gPool1p33_pool33_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0315 : BasePool := (.node gPool1p33_pool33_part_0307
    gPool1p33_pool33_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0316 : BasePool := (.node gPool1p33_pool33_part_0300
    gPool1p33_pool33_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0317 : BasePool := (.node gPool1p33_pool33_part_0285
    gPool1p33_pool33_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0318 : BasePool := (.leaf ⟨((2779, -2000, -3428), (-1328,
    3475, -3104), (3740, 2720,
    1445)), 1, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0319 : BasePool := (.leaf ⟨((4795, 520, 460), (-296,
    4435,
    -1928), (-628, 1880, 4421)), 1,
    2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0320 : BasePool := (.node gPool1p33_pool33_part_0318
    gPool1p33_pool33_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0321 : BasePool := (.leaf ⟨((3355, -3020, -1760), (3124,
    3685, -368), (1568, -880, 4499)), 1,
    2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0322 : BasePool := (.leaf ⟨((4403, 680, 1904), (1960,
    -2555,
    -3620), (496, 4060, -2597)), 1, 2, 14,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0323 : BasePool := (.node gPool1p33_pool33_part_0321
    gPool1p33_pool33_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0324 : BasePool := (.node gPool1p33_pool33_part_0320
    gPool1p33_pool33_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0325 : BasePool := (.leaf ⟨((4421, -460, 1928), (628,
    4795,
    -296), (-1880, 520, 4435)), 1,
    2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0326 : BasePool := (.leaf ⟨((4133, 1340, 2144), (-1340,
    4645, -320), (-2144, -320, 4333)), 1, 2, 15,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0327 : BasePool := (.node gPool1p33_pool33_part_0325
    gPool1p33_pool33_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0328 : BasePool := (.leaf ⟨((-3301, 1460, -3232), (3532,
    955, -3176), (-320, -4520, -1715)), 1, 3, 5,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0329 : BasePool := (.leaf ⟨((1613, -2560, -3784), (-1760,
    3355, -3020), (4216, 2380, 187)), 1, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0330 : BasePool := (.node gPool1p33_pool33_part_0328
    gPool1p33_pool33_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0331 : BasePool := (.node gPool1p33_pool33_part_0327
    gPool1p33_pool33_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0332 : BasePool := (.node gPool1p33_pool33_part_0324
    gPool1p33_pool33_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0333 : BasePool := (.leaf ⟨((1885, 2020, -3980), (2156,
    -4195, -1108), (-3908, -1340,
    -2531)), 1, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0334 : BasePool := (.leaf ⟨((3589, -3080, -1052), (2552,
    3635, -1936), (2020, 880, 4315)),
    1, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0335 : BasePool := (.node gPool1p33_pool33_part_0333
    gPool1p33_pool33_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0336 : BasePool := (.leaf ⟨((157, 3700, 3124), (-2180,
    2845,
    -3260), (-4324, -1300, 1757)),
    1, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0337 : BasePool := (.leaf ⟨((205, -3920, -2840), (4336,
    -1115, 1852), (-2152, -2620, 3461)), 1, 3,
    16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0338 : BasePool := (.node gPool1p33_pool33_part_0336
    gPool1p33_pool33_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0339 : BasePool := (.node gPool1p33_pool33_part_0335
    gPool1p33_pool33_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0340 : BasePool := (.leaf ⟨((-2387, 4216, 40), (4184,
    2363,
    620), (520, 340, -4805)), 1,
    4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0341 : BasePool := (.leaf ⟨((-4379, 1972, 640), (1460,
    3995,
    -2320), (-1472, -1904, -4205)), 1, 4, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0342 : BasePool := (.node gPool1p33_pool33_part_0340
    gPool1p33_pool33_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0343 : BasePool := (.leaf ⟨((3301, 3232, -1460), (320,
    1715,
    4520), (3532, -3176, 955)), 1, 4, 5,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0344 : BasePool := (.leaf ⟨((-2083, 3644, 2420), (-4244,
    -2333, -140), (1060, -2180, 4195)), 1, 4, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0345 : BasePool := (.node gPool1p33_pool33_part_0343
    gPool1p33_pool33_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0346 : BasePool := (.node gPool1p33_pool33_part_0342
    gPool1p33_pool33_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0347 : BasePool := (.node gPool1p33_pool33_part_0339
    gPool1p33_pool33_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0348 : BasePool := (.node gPool1p33_pool33_part_0332
    gPool1p33_pool33_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0349 : BasePool := (.leaf ⟨((-1885, 3980, -2020), (3908,
    2531, 1340), (2156,
    -1108, -4195)), 1, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0350 : BasePool := (.leaf ⟨((3589, -1052, -3080), (2020,
    4315, 880), (2552, -1936,
    3635)), 1, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0351 : BasePool := (.node gPool1p33_pool33_part_0349
    gPool1p33_pool33_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0352 : BasePool := (.leaf ⟨((157, 3124, 3700), (-4324,
    1757,
    -1300), (-2180, -3260,
    2845)), 1, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0353 : BasePool := (.leaf ⟨((-1883, 4144, 1660), (-1456,
    1133, -4480), (-4220, -2240,
    805)), 1, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0354 : BasePool := (.node gPool1p33_pool33_part_0352
    gPool1p33_pool33_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0355 : BasePool := (.node gPool1p33_pool33_part_0351
    gPool1p33_pool33_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0356 : BasePool := (.leaf ⟨((-2555, -680, 4060), (-1960,
    4403, -496),
    (-3620, -1904, -2597)), 1, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0357 : BasePool := (.leaf ⟨((4645, 220, 1360), (-220,
    -4603,
    1496), (1360,
    -1496, -4403)), 1, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0358 : BasePool := (.node gPool1p33_pool33_part_0356
    gPool1p33_pool33_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0359 : BasePool := (.leaf ⟨((-3635, 1936, -2552), (-880,
    -4315, -2020),
    (-3080, -1052, 3589)), 1, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0360 : BasePool := (.leaf ⟨((-2915, 3748, 964), (-620,
    739,
    -4748), (-3820,
    -2980, 35)), 1, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0361 : BasePool := (.node gPool1p33_pool33_part_0359
    gPool1p33_pool33_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0362 : BasePool := (.node gPool1p33_pool33_part_0358
    gPool1p33_pool33_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0363 : BasePool := (.node gPool1p33_pool33_part_0355
    gPool1p33_pool33_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0364 : BasePool := (.leaf ⟨((-3355, 3392, -844), (2560,
    3181,
    2608), (2380, 1360, -3995)), 1, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0365 : BasePool := (.leaf ⟨((4165, -884, -2312), (-1780,
    2075, -4000),
    (1720, 4288, 1459)), 1, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0366 : BasePool := (.node gPool1p33_pool33_part_0364
    gPool1p33_pool33_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0367 : BasePool := (.leaf ⟨((-2555, 4060, -680), (-3620,
    -2597,
    -1904), (-1960, -496, 4403)), 1, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0368 : BasePool := (.leaf ⟨((-3635, -2552, 1936), (3080,
    -3589,
    1052), (880, 2020, 4315)), 1, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0369 : BasePool := (.node gPool1p33_pool33_part_0367
    gPool1p33_pool33_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0370 : BasePool := (.node gPool1p33_pool33_part_0366
    gPool1p33_pool33_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0371 : BasePool := (.leaf ⟨((-3355, -844, 3392), (2380,
    -3995, 1360), (2560, 2608, 3181)), 1, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0372 : BasePool := (.leaf ⟨((-4165, 2312, 884), (1720,
    1459,
    4288), (1780, 4000, -2075)), 1, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0373 : BasePool := (.node gPool1p33_pool33_part_0371
    gPool1p33_pool33_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0374 : BasePool := (.leaf ⟨((485, -1552, -4564), (80,
    4589,
    -1552), (4820, 80, 485)), 1, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0375 : BasePool := (.leaf ⟨((2915, -964, -3748), (-3820,
    35,
    -2980),
    (620, 4748, -739)), 1, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0376 : BasePool := (.node gPool1p33_pool33_part_0374
    gPool1p33_pool33_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0377 : BasePool := (.node gPool1p33_pool33_part_0373
    gPool1p33_pool33_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0378 : BasePool := (.node gPool1p33_pool33_part_0370
    gPool1p33_pool33_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0379 : BasePool := (.node gPool1p33_pool33_part_0363
    gPool1p33_pool33_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0380 : BasePool := (.node gPool1p33_pool33_part_0348
    gPool1p33_pool33_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0381 : BasePool := (.node gPool1p33_pool33_part_0317
    gPool1p33_pool33_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0382 : BasePool := (.leaf ⟨((-3923, -2264, -1720), (136,
    -3077, 3740), (-2840, 2980, 2555)), 2, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0383 : BasePool := (.leaf ⟨((-3565, -2320, 2320), (3248,
    -2011, 2980), (-464, 3748, 3035)), 2, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0384 : BasePool := (.node gPool1p33_pool33_part_0382
    gPool1p33_pool33_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0385 : BasePool := (.leaf ⟨((-4771, 572, -620), (-340,
    1955,
    4420), (772, 4396, -1885)), 2, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0386 : BasePool := (.leaf ⟨((2077,
    1636, -4060), (4364, -1123, 1780), (-340, -4420, -1955)), 2, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0387 : BasePool := (.node gPool1p33_pool33_part_0385
    gPool1p33_pool33_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0388 : BasePool := (.node gPool1p33_pool33_part_0384
    gPool1p33_pool33_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0389 : BasePool := (.leaf ⟨((-1819, -2380, 3808), (3892,
    -2885, 56), (2240, 3080, 2995)), 2, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0390 : BasePool := (.leaf ⟨((3301,
    -1460, -3232), (-3532, -955, -3176), (320, 4520, -1715)), 2, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0391 : BasePool := (.node gPool1p33_pool33_part_0389
    gPool1p33_pool33_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0392 : BasePool := (.leaf ⟨((851,
    -2200, -4232), (-3832, -2875, 724), (-2840, 3220, -2245)), 2, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0393 : BasePool := (.leaf ⟨((-1619, 3880,
    2408), (1592, -1915, 4156), (4280, 2180, -635)), 2, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0394 : BasePool := (.node gPool1p33_pool33_part_0392
    gPool1p33_pool33_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0395 : BasePool := (.node gPool1p33_pool33_part_0391
    gPool1p33_pool33_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0396 : BasePool := (.node gPool1p33_pool33_part_0388
    gPool1p33_pool33_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0397 : BasePool := (.leaf ⟨((-1811, 640, 4448), (-4352,
    -1445, -1564), (1120, -4580, 1115)), 2, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0398 : BasePool := (.leaf ⟨((-773, 1060, 4664), (1060,
    4645,
    -880), (-4664, 880, -973)), 2, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0399 : BasePool := (.node gPool1p33_pool33_part_0397
    gPool1p33_pool33_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0400 : BasePool := (.leaf ⟨((-4403, -680, 1904), (1960,
    -2555, 3620), (496, 4060, 2597)), 2, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0401 : BasePool := (.leaf ⟨((-2971, -1972, 3280), (2740,
    -3995, 80), (2672, 1904, 3565)), 2, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0402 : BasePool := (.node gPool1p33_pool33_part_0400
    gPool1p33_pool33_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0403 : BasePool := (.node gPool1p33_pool33_part_0399
    gPool1p33_pool33_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0404 : BasePool := (.leaf ⟨((-4613, -1316, 680), (484,
    763,
    4760), (-1400, 4600, -595)), 2, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0405 : BasePool := (.leaf ⟨((4069, 2608, -340), (2000,
    -3475, -2720), (-1708, 2144, -3995)), 2, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0406 : BasePool := (.node gPool1p33_pool33_part_0404
    gPool1p33_pool33_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0407 : BasePool := (.leaf ⟨((-109, 4112, 2560), (-4720,
    485,
    -980), (-1088, -2516, 3995)), 2, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0408 : BasePool := (.leaf ⟨((1699, -4532, -220), (1540,
    355,
    4580), (-4268, -1676, 1565)), 2, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0409 : BasePool := (.node gPool1p33_pool33_part_0407
    gPool1p33_pool33_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0410 : BasePool := (.node gPool1p33_pool33_part_0406
    gPool1p33_pool33_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0411 : BasePool := (.node gPool1p33_pool33_part_0403
    gPool1p33_pool33_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0412 : BasePool := (.node gPool1p33_pool33_part_0396
    gPool1p33_pool33_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0413 : BasePool := (.leaf ⟨((-595, 4760, -680), (-2632,
    251,
    4060), (4024, 868, 2555)), 2,
    4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0414 : BasePool := (.leaf ⟨((-3155, -2600, 2600), (520,
    -3707, -3076), (3640, -1724, 2693)), 2, 5, 7,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0415 : BasePool := (.node gPool1p33_pool33_part_0413
    gPool1p33_pool33_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0416 : BasePool := (.leaf ⟨((3355, -620, 3440), (-3220,
    1307, 3376), (-1360, -4624, 493)), 2, 5, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0417 : BasePool := (.leaf ⟨((-1715, 3232, 3176), (-320,
    3301, -3532), (-4520, -1460, -955)), 2, 5, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0418 : BasePool := (.node gPool1p33_pool33_part_0416
    gPool1p33_pool33_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0419 : BasePool := (.node gPool1p33_pool33_part_0415
    gPool1p33_pool33_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0420 : BasePool := (.leaf ⟨((-2555, 4024, -868), (-680,
    595,
    4760), (4060, 2632, 251)), 2,
    5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0421 : BasePool := (.leaf ⟨((-3301, 3232, 1460), (-320,
    1715, -4520), (-3532, -3176, -955)), 3, 1, 7,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0422 : BasePool := (.node gPool1p33_pool33_part_0420
    gPool1p33_pool33_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0423 : BasePool := (.leaf ⟨((541, 2588, 4060), (1460,
    3805,
    -2620), (-4588, 1516, -355)), 3, 1, 9,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0424 : BasePool := (.leaf ⟨((-851, 4232, 2200), (-2840,
    -2245, 3220), (3832, -724, 2875)), 3, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0425 : BasePool := (.node gPool1p33_pool33_part_0423
    gPool1p33_pool33_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0426 : BasePool := (.node gPool1p33_pool33_part_0422
    gPool1p33_pool33_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0427 : BasePool := (.node gPool1p33_pool33_part_0419
    gPool1p33_pool33_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0428 : BasePool := (.leaf ⟨((35, -3620, -3220), (1268,
    -3101, 3500), (-4676, -868, 925)), 3,
    1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0429 : BasePool := (.leaf ⟨((925, -3220, -3500), (-4676,
    35,
    -1268), (868, 3620, -3101)), 3, 2, 13,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0430 : BasePool := (.node gPool1p33_pool33_part_0428
    gPool1p33_pool33_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0431 : BasePool := (.leaf ⟨((4613, -680, 1316), (1400,
    595,
    -4600), (484, 4760, 763)), 3, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0432 : BasePool := (.leaf ⟨((-4069, 340, -2608), (-1708,
    -3995, 2144), (-2000, 2720, 3475)), 3, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0433 : BasePool := (.node gPool1p33_pool33_part_0431
    gPool1p33_pool33_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0434 : BasePool := (.node gPool1p33_pool33_part_0430
    gPool1p33_pool33_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0435 : BasePool := (.leaf ⟨((-2971, 3280, -1972), (-2672,
    -3565, -1904), (-2740, -80, 3995)), 3, 3,
    4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0436 : BasePool := (.leaf ⟨((-2083, 1060, 4244), (2420,
    4195, 140), (-3644, 2180, -2333)), 3, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0437 : BasePool := (.node gPool1p33_pool33_part_0435
    gPool1p33_pool33_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0438 : BasePool := (.leaf ⟨((-1699, 220, 4532), (4268,
    -1565, 1676), (1540, 4580, 355)), 3, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0439 : BasePool := (.leaf ⟨((595, 680, -4760), (4024,
    2555,
    868), (2632, -4060, -251)), 3, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0440 : BasePool := (.node gPool1p33_pool33_part_0438
    gPool1p33_pool33_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0441 : BasePool := (.node gPool1p33_pool33_part_0437
    gPool1p33_pool33_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0442 : BasePool := (.node gPool1p33_pool33_part_0434
    gPool1p33_pool33_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0443 : BasePool := (.node gPool1p33_pool33_part_0427
    gPool1p33_pool33_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0444 : BasePool := (.node gPool1p33_pool33_part_0412
    gPool1p33_pool33_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0445 : BasePool := (.leaf ⟨((-1811, 4448, 640), (-1120,
    -1115, 4580), (4352,
    1564, 1445)), 3, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0446 : BasePool := (.leaf ⟨((773, -4664, -1060), (-4664,
    -973, 880), (-1060, 880,
    -4645)), 3, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0447 : BasePool := (.node gPool1p33_pool33_part_0445
    gPool1p33_pool33_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0448 : BasePool := (.leaf ⟨((2275, -700, -4220), (-2548,
    -4061, -700), (-3436,
    2548, -2275)), 3, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0449 : BasePool := (.leaf ⟨((-3875, -2908, -44), (-2900,
    3869, -308), (220, -220,
    -4835)), 3, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0450 : BasePool := (.node gPool1p33_pool33_part_0448
    gPool1p33_pool33_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0451 : BasePool := (.node gPool1p33_pool33_part_0447
    gPool1p33_pool33_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0452 : BasePool := (.leaf ⟨((-4475, 956, -1592), (-1220,
    -4645, 640),
    (-1400, 992, 4531)), 3, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0453 : BasePool := (.leaf ⟨((205, -880, -4760), (80,
    -4763,
    884), (-4840,
    -116, -187)), 3, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0454 : BasePool := (.node gPool1p33_pool33_part_0452
    gPool1p33_pool33_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0455 : BasePool := (.leaf ⟨((3155, -2600, 2600), (3640,
    2693, -1724), (-520,
    3076, 3707)), 3, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0456 : BasePool := (.leaf ⟨((4645, 992, -956), (-640,
    4531,
    1592), (1220, -1400,
    4475)), 3, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0457 : BasePool := (.node gPool1p33_pool33_part_0455
    gPool1p33_pool33_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0458 : BasePool := (.node gPool1p33_pool33_part_0454
    gPool1p33_pool33_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0459 : BasePool := (.node gPool1p33_pool33_part_0451
    gPool1p33_pool33_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0460 : BasePool := (.leaf ⟨((1565, -2804, -3628), (220,
    3875,
    -2900), (4580, 772, 1379)), 3, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0461 : BasePool := (.leaf ⟨((2555, 868, -4024), (4060,
    251,
    2632),
    (680, -4760, -595)), 3, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0462 : BasePool := (.node gPool1p33_pool33_part_0460
    gPool1p33_pool33_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0463 : BasePool := (.leaf ⟨((1715, -3176, -3232), (4520,
    955, 1460),
    (-320, -3532, 3301)), 3, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0464 : BasePool := (.leaf ⟨((-3643, 2776, -1580), (3176,
    2893, -2240),
    (-340, -2720, -3995)), 4, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0465 : BasePool := (.node gPool1p33_pool33_part_0463
    gPool1p33_pool33_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0466 : BasePool := (.node gPool1p33_pool33_part_0462
    gPool1p33_pool33_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0467 : BasePool := (.leaf ⟨((-4205, -640, -2320), (-1472,
    4379, 1460), (1904, 1972, -3995)), 4, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0468 : BasePool := (.leaf ⟨((3643, 1580, -2776), (340,
    3995,
    2720), (3176, -2240, 2893)), 4, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0469 : BasePool := (.node gPool1p33_pool33_part_0467
    gPool1p33_pool33_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0470 : BasePool := (.leaf ⟨((4205, 2320, 640), (1904,
    -3995,
    1972), (1472, -1460, -4379)), 4, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0471 : BasePool := (.leaf ⟨((-4603, 220, -1496), (-220,
    4645, 1360),
    (1496, 1360, -4403)), 4, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0472 : BasePool := (.node gPool1p33_pool33_part_0470
    gPool1p33_pool33_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0473 : BasePool := (.node gPool1p33_pool33_part_0469
    gPool1p33_pool33_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0474 : BasePool := (.node gPool1p33_pool33_part_0466
    gPool1p33_pool33_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0475 : BasePool := (.node gPool1p33_pool33_part_0459
    gPool1p33_pool33_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0476 : BasePool := (.leaf ⟨((-3875, -1780,
    2300), (1564, 1955, 4148), (-2452, 4060, -989)), 4, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0477 : BasePool := (.leaf ⟨((-3917, -2560, 1256),
    (2720, -3995, 340), (856, 980, 4667)), 4, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0478 : BasePool := (.node gPool1p33_pool33_part_0476
    gPool1p33_pool33_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0479 : BasePool := (.leaf ⟨((-187, -4760, -884),
    (4840, -205, 80), (-116, -880, 4763)), 4, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0480 : BasePool := (.leaf ⟨((-4603, -1496, 220), (-1496,
    4403, -1360), (220, -1360, -4645)), 4, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0481 : BasePool := (.node gPool1p33_pool33_part_0479
    gPool1p33_pool33_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0482 : BasePool := (.node gPool1p33_pool33_part_0478
    gPool1p33_pool33_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0483 : BasePool := (.leaf ⟨((-3875, 2300,
    -1780), (2452, 989, -4060), (-1564, -4148, -1955)), 4, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0484 : BasePool := (.leaf ⟨((-3917, 1256,
    -2560), (-856, -4667, -980), (-2720, -340, 3995)), 4, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0485 : BasePool := (.node gPool1p33_pool33_part_0483
    gPool1p33_pool33_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0486 : BasePool := (.leaf ⟨((187, 884,
    4760), (-116, 4763, -880), (-4840, -80, 205)), 4, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0487 : BasePool := (.leaf ⟨((-4067, -2044, -1660),
    (-2444, 4067, 980), (980, 1660, -4445)), 4, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0488 : BasePool := (.node gPool1p33_pool33_part_0486
    gPool1p33_pool33_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0489 : BasePool := (.node gPool1p33_pool33_part_0485
    gPool1p33_pool33_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0490 : BasePool := (.node gPool1p33_pool33_part_0482
    gPool1p33_pool33_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0491 : BasePool := (.leaf ⟨((3875, 772, -2804), (-2900,
    1379, -3628), (220, 4580, 1565)), 4, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0492 : BasePool := (.leaf ⟨((-4165, -1496, 1972), (-1720,
    4525, -200), (-1780, -872, -4421)), 4, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0493 : BasePool := (.node gPool1p33_pool33_part_0491
    gPool1p33_pool33_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0494 : BasePool := (.leaf ⟨((2845, -2284, 3188), (2180,
    4195, 1060), (-3260, 812, 3491)), 4, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0495 : BasePool := (.leaf ⟨((4645, 1220, -640), (-1220,
    2597, -3904), (-640, 3904, 2797)), 4, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0496 : BasePool := (.node gPool1p33_pool33_part_0494
    gPool1p33_pool33_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0497 : BasePool := (.node gPool1p33_pool33_part_0493
    gPool1p33_pool33_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0498 : BasePool := (.leaf ⟨((3805, -2620, 1460), (-2060,
    -3997, -1804), (2180, 796, -4253)), 4, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0499 : BasePool := (.leaf ⟨((-4645, 640, -1220), (-640,
    2797, 3904), (1220, 3904, -2597)), 4, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0500 : BasePool := (.node gPool1p33_pool33_part_0498
    gPool1p33_pool33_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0501 : BasePool := (.leaf ⟨((-3875, 2804, -772), (-220,
    -1565, -4580), (-2900, -3628, 1379)), 4, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0502 : BasePool := (.leaf ⟨((-4655, 190, -1330), (1178,
    -1729, -4370), (-646, -4522, 1615)), 2, 4, 11,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0503 : BasePool := (.node gPool1p33_pool33_part_0501
    gPool1p33_pool33_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0504 : BasePool := (.node gPool1p33_pool33_part_0500
    gPool1p33_pool33_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0505 : BasePool := (.node gPool1p33_pool33_part_0497
    gPool1p33_pool33_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0506 : BasePool := (.node gPool1p33_pool33_part_0490
    gPool1p33_pool33_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0507 : BasePool := (.node gPool1p33_pool33_part_0475
    gPool1p33_pool33_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0508 : BasePool := (.node gPool1p33_pool33_part_0444
    gPool1p33_pool33_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0509 : BasePool := (.node gPool1p33_pool33_part_0381
    gPool1p33_pool33_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p33_pool33_part_0510 : BasePool := (.node gPool1p33_pool33_part_0254
    gPool1p33_pool33_part_0509)

/-- Generated certificate root. -/
noncomputable def pool33 : BasePool := gPool1p33_pool33_part_0510

theorem pool33_ok : poolValid 17 19 dirs17 dirs19 pool33 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
