/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p51 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool51` for the quad geo pool8p51 case. -/
noncomputable abbrev gPool8p51_pool51_part_0000 : BasePool := (.leaf ⟨((-2995, 1420, 9440), (-4820,
    8315, -2780), (-8240, -5380, -1805)), 3, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0001 : BasePool := (.leaf ⟨((-2245, -5180, -8260),
    (-9380,
    -1165, 3280), (-2660, 8480, -4595)), 3, 0, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0002 : BasePool := (.node gPool8p51_pool51_part_0000
    gPool8p51_pool51_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0003 : BasePool := (.leaf ⟨((-955, -7580, -6460),
    (9820, 365, -1880), (1660, -6520, 7405)), 3, 0, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0004 : BasePool := (.leaf ⟨((6345, 6090, 4770), (-7710,
    5481, 3258), (-630, -5742, 8169)), 0, 5, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0005 : BasePool := (.node gPool8p51_pool51_part_0003
    gPool8p51_pool51_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0006 : BasePool := (.node gPool8p51_pool51_part_0002
    gPool8p51_pool51_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0007 : BasePool := (.leaf ⟨((-1065, -9846,
    -1422), (-7470, -153, 6654), (-6570, 1770, -7335)), 0, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0008 : BasePool := (.leaf ⟨((9975, 738, -234),
    (-630, 9495, 3090), (450, -3066, 9513)), 0, 6, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0009 : BasePool := (.node gPool8p51_pool51_part_0007
    gPool8p51_pool51_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0010 : BasePool := (.leaf ⟨((5645, -580, 8240),
    (-5020, 7685, 3980), (-6560, -6380, 4045)), 1, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0011 : BasePool := (.leaf ⟨((-7445, 4960, 4480), (4960,
    -395, 8680), (4480, 8680, -2165)), 1, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0012 : BasePool := (.node gPool8p51_pool51_part_0010
    gPool8p51_pool51_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0013 : BasePool := (.node gPool8p51_pool51_part_0009
    gPool8p51_pool51_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0014 : BasePool := (.node gPool8p51_pool51_part_0006
    gPool8p51_pool51_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0015 : BasePool := (.leaf ⟨((-3605,
    2320, 9040), (7280, -5365, 4280), (5840, 8120, 245)), 1, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0016 : BasePool := (.leaf ⟨((-4525, -2380,
    8600), (3700, -9275, -620), (8120, 2900, 5075)), 1, 0, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0017 : BasePool := (.node gPool8p51_pool51_part_0015
    gPool8p51_pool51_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0018 : BasePool := (.leaf ⟨((6085, -5180,
    6020), (6020, 7955, 760), (-5180, 3160, 7955)), 2, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0019 : BasePool := (.leaf ⟨((4165, 2380, 8780),
    (8180, 3245, -4760), (-3980, 9160, -595)), 2, 0, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0020 : BasePool := (.node gPool8p51_pool51_part_0018
    gPool8p51_pool51_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0021 : BasePool := (.node gPool8p51_pool51_part_0017
    gPool8p51_pool51_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0022 : BasePool := (.leaf ⟨((5755,
    1420, 8060), (-8180, 685, 5720), (260, -9880, 1555)), 2, 0, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0023 : BasePool := (.leaf ⟨((-1235, -8680,
    -4820), (9880, -595, -1460), (980, -4940, 8645)), 3, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0024 : BasePool := (.node gPool8p51_pool51_part_0022
    gPool8p51_pool51_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0025 : BasePool := (.leaf ⟨((3595, -8680,
    -3440), (9320, 3115, 1880), (-560, -3880, 9205)), 3, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0026 : BasePool := (.leaf ⟨((7795, -1180, 6160),
    (6020, 4165, -6820), (-1760, 9020, 3955)), 3, 0, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0027 : BasePool := (.node gPool8p51_pool51_part_0025
    gPool8p51_pool51_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0028 : BasePool := (.node gPool8p51_pool51_part_0024
    gPool8p51_pool51_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0029 : BasePool := (.node gPool8p51_pool51_part_0021
    gPool8p51_pool51_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0030 : BasePool := (.node gPool8p51_pool51_part_0014
    gPool8p51_pool51_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0031 : BasePool := (.leaf ⟨((-2005, -200, 9800), (-9800,
    245, -2000), (-200, -10000, -245)), 3, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0032 : BasePool := (.leaf ⟨((-6355, 7480, -1940), (7720,
    6035, -2020), (-340, -2780, -9605)), 4, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0033 : BasePool := (.node gPool8p51_pool51_part_0031
    gPool8p51_pool51_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0034 : BasePool := (.leaf ⟨((-1595, 6380, -7540), (6380,
    -5165, -5720), (-7540, -5720, -3245)), 4, 0, 16,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0035 : BasePool := (.leaf ⟨((2605, 4280, 8660), (6920,
    -7085, 1420), (6740, 5620, -4805)), 4, 0, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0036 : BasePool := (.node gPool8p51_pool51_part_0034
    gPool8p51_pool51_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0037 : BasePool := (.node gPool8p51_pool51_part_0033
    gPool8p51_pool51_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0038 : BasePool := (.leaf ⟨((-365, 3620, 9320), (7780,
    -5755, 2540), (6280, 7340, -2605)), 4, 0,
    24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0039 : BasePool := (.leaf ⟨((1065, -6570, -7470), (1422,
    -7335, 6654), (-9846, -1770, 153)), 0, 3, 15,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0040 : BasePool := (.node gPool8p51_pool51_part_0038
    gPool8p51_pool51_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0041 : BasePool := (.leaf ⟨((-9225, -1350, -3630),
    (-3006,
    -3417, 8910), (-2442, 9306, 2745)), 0, 4,
    1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0042 : BasePool := (.leaf ⟨((-585, 1530, -9870), (9954,
    903,
    -450), (822, -9846, -1575)), 0, 4, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0043 : BasePool := (.node gPool8p51_pool51_part_0041
    gPool8p51_pool51_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0044 : BasePool := (.node gPool8p51_pool51_part_0040
    gPool8p51_pool51_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0045 : BasePool := (.node gPool8p51_pool51_part_0037
    gPool8p51_pool51_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0046 : BasePool := (.leaf ⟨((4455, 2010, 8730), (8814,
    -2727, -3870), (1602, 9414, -2985)),
    0, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0047 : BasePool := (.leaf ⟨((-6201, -582, 7830), (-2418,
    -9351, -2610), (7470, -3510, 5655)), 0, 4,
    14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0048 : BasePool := (.node gPool8p51_pool51_part_0046
    gPool8p51_pool51_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0049 : BasePool := (.leaf ⟨((1065, -4770, 8730), (-774,
    -8793, -4710), (9918, -174, -1305)), 0,
    4, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0050 : BasePool := (.leaf ⟨((-3609, -3738, 8550), (9138,
    441, 4050), (-1890, 9270, 3255)), 0, 4, 21,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0051 : BasePool := (.node gPool8p51_pool51_part_0049
    gPool8p51_pool51_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0052 : BasePool := (.node gPool8p51_pool51_part_0048
    gPool8p51_pool51_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0053 : BasePool := (.leaf ⟨((855, 2790, 9570), (-8910,
    4521,
    -522), (-4470, -8478, 2871)),
    0, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0054 : BasePool := (.leaf ⟨((3255, -8550, -4050), (1890,
    -3609, 9138), (-9270, -3738, 441)), 0, 5,
    14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0055 : BasePool := (.node gPool8p51_pool51_part_0053
    gPool8p51_pool51_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0056 : BasePool := (.leaf ⟨((3255, 1494, 9342), (-1890,
    9783, -906), (-9270, -1470, 3465)), 0,
    5, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0057 : BasePool := (.leaf ⟨((-1575, 9222, -3546), (-9870,
    -1305, 990), (450, 3654, 9303)), 0, 6, 4,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0058 : BasePool := (.node gPool8p51_pool51_part_0056
    gPool8p51_pool51_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0059 : BasePool := (.node gPool8p51_pool51_part_0055
    gPool8p51_pool51_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0060 : BasePool := (.node gPool8p51_pool51_part_0052
    gPool8p51_pool51_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0061 : BasePool := (.node gPool8p51_pool51_part_0045
    gPool8p51_pool51_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0062 : BasePool := (.node gPool8p51_pool51_part_0030
    gPool8p51_pool51_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0063 : BasePool := (.leaf ⟨((2295, 5790, -7830), (4770,
    6345, 6090),
    (8490, -5130, -1305)), 0, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0064 : BasePool := (.leaf ⟨((-1165, 5180, 8480), (9380,
    -2245, 2660), (3280,
    8260, -4595)), 1, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0065 : BasePool := (.node gPool8p51_pool51_part_0063
    gPool8p51_pool51_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0066 : BasePool := (.leaf ⟨((3445, 4360, 8320), (7160,
    -6955, 680), (6080,
    5720, -5515)), 1, 0, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0067 : BasePool := (.leaf ⟨((5075, 3500, -7880), (6380,
    -7675, 700), (-5800, -5380,
    -6125)), 2, 0, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0068 : BasePool := (.node gPool8p51_pool51_part_0066
    gPool8p51_pool51_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0069 : BasePool := (.node gPool8p51_pool51_part_0065
    gPool8p51_pool51_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0070 : BasePool := (.leaf ⟨((-2245, 5180, 8260), (9380,
    -1165, 3280),
    (2660, 8480, -4595)), 2, 0, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0071 : BasePool := (.leaf ⟨((-5555, 140, 8320), (-7340,
    -4795, -4820),
    (3920, -8780, 2765)), 3, 0, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0072 : BasePool := (.node gPool8p51_pool51_part_0070
    gPool8p51_pool51_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0073 : BasePool := (.leaf ⟨((-365, 7580, 6520), (-9820,
    955,
    -1660),
    (-1880, -6460, 7405)), 3, 0, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0074 : BasePool := (.leaf ⟨((245, 7480, 6640), (-7880,
    4235,
    -4480),
    (-6160, -5120, 5995)), 4, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0075 : BasePool := (.node gPool8p51_pool51_part_0073
    gPool8p51_pool51_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0076 : BasePool := (.node gPool8p51_pool51_part_0072
    gPool8p51_pool51_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0077 : BasePool := (.node gPool8p51_pool51_part_0069
    gPool8p51_pool51_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0078 : BasePool := (.leaf ⟨((-6125, -700, 7880),
    (-5380, 7675, -3500), (-5800, -6380, -5075)), 4, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0079 : BasePool := (.leaf ⟨((1555, -7480, -6460),
    (-7480, -5165, 4180), (-6460, 4180, -6395)), 4, 0, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0080 : BasePool := (.node gPool8p51_pool51_part_0078
    gPool8p51_pool51_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0081 : BasePool := (.leaf ⟨((-2125, 6700,
    7120), (5620, -5125, 6500), (8000, 5380, -2675)), 4, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0082 : BasePool := (.leaf ⟨((-4795, -7340,
    -4820), (140, -5555, 8320), (-8780, 3920, 2765)), 4, 0, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0083 : BasePool := (.node gPool8p51_pool51_part_0081
    gPool8p51_pool51_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0084 : BasePool := (.node gPool8p51_pool51_part_0080
    gPool8p51_pool51_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0085 : BasePool := (.leaf ⟨((-4525, 2380, -8600), (-3700,
    -9275, -620), (-8120, 2900, 5075)), 4, 0, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0086 : BasePool := (.leaf ⟨((7785, -3630, -5130), (-2202,
    -9225, 3186), (-5886, -1350, -7977)), 0, 3, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0087 : BasePool := (.node gPool8p51_pool51_part_0085
    gPool8p51_pool51_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0088 : BasePool := (.leaf ⟨((-6345, 4770, -6090), (7578,
    5415, -3654), (1554, -6930, -7047)), 0, 3, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0089 : BasePool := (.leaf ⟨((5625, -4950, -6630), (4446,
    -4953, 7470), (-6978, -7146, -585)), 0, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0090 : BasePool := (.node gPool8p51_pool51_part_0088
    gPool8p51_pool51_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0091 : BasePool := (.node gPool8p51_pool51_part_0087
    gPool8p51_pool51_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0092 : BasePool := (.node gPool8p51_pool51_part_0084
    gPool8p51_pool51_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0093 : BasePool := (.node gPool8p51_pool51_part_0077
    gPool8p51_pool51_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0094 : BasePool := (.leaf ⟨((-3321, -1422, 9330), (4122,
    8679, 2790), (-8490, 4770,
    -2295)), 0, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0095 : BasePool := (.leaf ⟨((3255, -1494, -9342), (1890,
    9783, -906), (9270, -1470,
    3465)), 0, 5, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0096 : BasePool := (.node gPool8p51_pool51_part_0094
    gPool8p51_pool51_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0097 : BasePool := (.leaf ⟨((5415, 2682, -7974), (-7470,
    5895, -3090), (3870,
    7626, 5193)), 0, 5, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0098 : BasePool := (.leaf ⟨((-1575, -3546, -9222), (-450,
    -9303, 3654), (-9870, 990,
    1305)), 0, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0099 : BasePool := (.node gPool8p51_pool51_part_0097
    gPool8p51_pool51_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0100 : BasePool := (.node gPool8p51_pool51_part_0096
    gPool8p51_pool51_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0101 : BasePool := (.leaf ⟨((-1165, -580, 9920), (4676,
    -8845, 32), (8768,
    4640, 1301)), 1, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0102 : BasePool := (.leaf ⟨((1715, -4480, 8780), (-9056,
    -4235, -392), (3892, -7880,
    -4781)), 1, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0103 : BasePool := (.node gPool8p51_pool51_part_0101
    gPool8p51_pool51_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0104 : BasePool := (.leaf ⟨((43, 9880, 1576), (9160, 595,
    -3980), (-4024, 1460,
    -9043)), 1, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0105 : BasePool := (.leaf ⟨((7571, -4060, -5128), (1828,
    8845, -4304), (6280, 2320,
    7435)), 1, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0106 : BasePool := (.node gPool8p51_pool51_part_0104
    gPool8p51_pool51_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0107 : BasePool := (.node gPool8p51_pool51_part_0103
    gPool8p51_pool51_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0108 : BasePool := (.node gPool8p51_pool51_part_0100
    gPool8p51_pool51_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0109 : BasePool := (.leaf ⟨((-3205, -580, -9460), (-6196,
    7685,
    1628), (7172, 6380, -2821)), 1, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0110 : BasePool := (.leaf ⟨((781, -1280, 9892), (3392,
    9365,
    944),
    (-9380, 3280, 1165)), 1, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0111 : BasePool := (.node gPool8p51_pool51_part_0109
    gPool8p51_pool51_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0112 : BasePool := (.leaf ⟨((8309, 1760, 5288), (-4288,
    -4045,
    8084), (3560, -8980, -2605)), 1, 3, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0113 : BasePool := (.leaf ⟨((4147, 7540, 5104), (-9100,
    3245, 2600),
    (304, -5720, 8203)), 1, 3, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0114 : BasePool := (.node gPool8p51_pool51_part_0112
    gPool8p51_pool51_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0115 : BasePool := (.node gPool8p51_pool51_part_0111
    gPool8p51_pool51_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0116 : BasePool := (.leaf ⟨((1427, -6940, 7064), (5020,
    -5645,
    -6560), (8536, 4480, 2677)), 1, 3, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0117 : BasePool := (.leaf ⟨((-5387, 7216, 4360), (-4816,
    1613,
    -8620), (-6920, -6740, 2605)), 1, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0118 : BasePool := (.node gPool8p51_pool51_part_0116
    gPool8p51_pool51_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0119 : BasePool := (.leaf ⟨((-1715, 2320, 9580), (-9712,
    -2059, -1240), (1684, -9512, 2605)), 1, 4, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0120 : BasePool := (.leaf ⟨((-4235, 4480, -7880), (2912,
    8909,
    3500), (8584, -812, -5075)), 1, 4, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0121 : BasePool := (.node gPool8p51_pool51_part_0119
    gPool8p51_pool51_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0122 : BasePool := (.node gPool8p51_pool51_part_0118
    gPool8p51_pool51_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0123 : BasePool := (.node gPool8p51_pool51_part_0115
    gPool8p51_pool51_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0124 : BasePool := (.node gPool8p51_pool51_part_0108
    gPool8p51_pool51_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0125 : BasePool := (.node gPool8p51_pool51_part_0093
    gPool8p51_pool51_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0126 : BasePool := (.node gPool8p51_pool51_part_0062
    gPool8p51_pool51_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0127 : BasePool := (.leaf ⟨((-3725, -3392, 8644), (4000,
    7819, 4792), (-8380, 5240, -1555)), 1, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0128 : BasePool := (.leaf ⟨((-6085, -7756, -1708),
    (-5180,
    2245, 8260), (-6020, 5908, -5381)), 1, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0129 : BasePool := (.node gPool8p51_pool51_part_0127
    gPool8p51_pool51_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0130 : BasePool := (.leaf ⟨((5365, 5104, -6728), (-3920,
    -5555, -7340), (-7480, 6572, -979)), 1, 5, 18,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0131 : BasePool := (.leaf ⟨((-2285, 3268, -9176), (-4420,
    8051, 3968), (8680, 4960, -395)), 1, 5, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0132 : BasePool := (.node gPool8p51_pool51_part_0130
    gPool8p51_pool51_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0133 : BasePool := (.node gPool8p51_pool51_part_0129
    gPool8p51_pool51_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0134 : BasePool := (.leaf ⟨((-7955, 760, -6020), (-6040,
    -43, 7976), (580, 9976, 493)), 1, 5, 23,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0135 : BasePool := (.leaf ⟨((-5645, -5408, 6244), (6560,
    -7531, -592), (5020, 3760, 7795)), 1, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0136 : BasePool := (.node gPool8p51_pool51_part_0134
    gPool8p51_pool51_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0137 : BasePool := (.leaf ⟨((7315, 2296, -6428), (280,
    -9515, -3080), (-6820, 2072, -7021)), 1, 6, 10,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0138 : BasePool := (.leaf ⟨((2995, 3700, 8800), (-1420,
    9293, -3424), (-9440, -224, 3307)), 1, 6, 13,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0139 : BasePool := (.node gPool8p51_pool51_part_0137
    gPool8p51_pool51_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0140 : BasePool := (.node gPool8p51_pool51_part_0136
    gPool8p51_pool51_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0141 : BasePool := (.node gPool8p51_pool51_part_0133
    gPool8p51_pool51_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0142 : BasePool := (.leaf ⟨((9205, -2384, 3112), (2320,
    9715, 580), (-3160, 188,
    9491)), 1, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0143 : BasePool := (.leaf ⟨((4795, -548, 8764), (140,
    9989,
    548), (-8780, -140, 4795)), 1,
    6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0144 : BasePool := (.node gPool8p51_pool51_part_0142
    gPool8p51_pool51_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0145 : BasePool := (.leaf ⟨((-7381, -3592, -5720),
    (-4760,
    -3245, 8180), (-4792, 8756, 685)),
    2, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0146 : BasePool := (.leaf ⟨((-4819, -5608, -6740),
    (-8600,
    1525, 4880), (-1708, 8144, -5555)), 2,
    4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0147 : BasePool := (.node gPool8p51_pool51_part_0145
    gPool8p51_pool51_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0148 : BasePool := (.node gPool8p51_pool51_part_0144
    gPool8p51_pool51_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0149 : BasePool := (.leaf ⟨((-2923, -3136, 9040), (4864,
    -8627, -1420), (8240, 3980,
    4045)), 2, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0150 : BasePool := (.leaf ⟨((-7501, -3532, -5600),
    (-5300,
    8275, 1880), (3968, 4376,
    -8075)), 2, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0151 : BasePool := (.node gPool8p51_pool51_part_0149
    gPool8p51_pool51_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0152 : BasePool := (.leaf ⟨((-461, -8852, 4640), (9580,
    -1715, -2320), (2848,
    4336, 8555)), 2, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0153 : BasePool := (.leaf ⟨((6355, 4360, 6380), (-232,
    -8149, 5800), (7724, -3832,
    -5075)), 2, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0154 : BasePool := (.node gPool8p51_pool51_part_0152
    gPool8p51_pool51_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0155 : BasePool := (.node gPool8p51_pool51_part_0151
    gPool8p51_pool51_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0156 : BasePool := (.node gPool8p51_pool51_part_0148
    gPool8p51_pool51_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0157 : BasePool := (.node gPool8p51_pool51_part_0141
    gPool8p51_pool51_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0158 : BasePool := (.leaf ⟨((725, -5800, -8120), (-6712,
    5741, -4700), (7384, 5788, -3475)), 2, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0159 : BasePool := (.leaf ⟨((4205, -4984, 7588), (-8120,
    1675,
    5600), (-4060, -8512, -3341)), 2, 5, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0160 : BasePool := (.node gPool8p51_pool51_part_0158
    gPool8p51_pool51_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0161 : BasePool := (.leaf ⟨((-2555, 6820, 6860), (-8780,
    -4613, 1316), (4060, -5684, 7163)), 2, 5, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0162 : BasePool := (.leaf ⟨((7435, -5624, 3632), (6520,
    7315,
    -2020), (-1520, 3868, 9101)), 2, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0163 : BasePool := (.node gPool8p51_pool51_part_0161
    gPool8p51_pool51_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0164 : BasePool := (.node gPool8p51_pool51_part_0160
    gPool8p51_pool51_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0165 : BasePool := (.leaf ⟨((5075, -1624, -8468),
    (7880, -3115, 5320), (-3500, -9368, -301)), 2, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0166 : BasePool := (.leaf ⟨((-9715, 2320, -580),
    (-304, -3605, -9328), (-2372, -9040, 3571)), 3, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0167 : BasePool := (.node gPool8p51_pool51_part_0165
    gPool8p51_pool51_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0168 : BasePool := (.leaf ⟨((-5435, 7580,
    -3620), (-4564, 955, 8852), (7052, 6460, 2939)), 3, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0169 : BasePool := (.leaf ⟨((-6061, 5800, -5452),
    (7048, 725, -7064), (-3700, -8120, -4525)), 3, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0170 : BasePool := (.node gPool8p51_pool51_part_0168
    gPool8p51_pool51_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0171 : BasePool := (.node gPool8p51_pool51_part_0167
    gPool8p51_pool51_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0172 : BasePool := (.node gPool8p51_pool51_part_0164
    gPool8p51_pool51_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0173 : BasePool := (.leaf ⟨((6149, -7700, -1732), (2332,
    -325, 9724), (-7540, -6380, 1595)), 3, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0174 : BasePool := (.leaf ⟨((6899, -1280, -7132), (7168,
    -235, 6976), (-1060, -9920, 755)), 3, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0175 : BasePool := (.node gPool8p51_pool51_part_0173
    gPool8p51_pool51_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0176 : BasePool := (.leaf ⟨((-6035, 2780, 7480), (-4964,
    6035, -6248), (-6248, -7480, -2261)), 3, 3, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0177 : BasePool := (.leaf ⟨((2005, -6040, 7720), (-9352,
    -3539, -340), (2936, -7148, -6355)), 3, 4, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0178 : BasePool := (.node gPool8p51_pool51_part_0176
    gPool8p51_pool51_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0179 : BasePool := (.node gPool8p51_pool51_part_0175
    gPool8p51_pool51_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0180 : BasePool := (.leaf ⟨((1019, 508, -9940), (-1100,
    -9925, -620), (-9892, 1156, -955)), 3, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0181 : BasePool := (.leaf ⟨((-1525, 400, -9880), (-9808,
    -1331, 1460), (-1256, 9908, 595)), 3, 4, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0182 : BasePool := (.node gPool8p51_pool51_part_0180
    gPool8p51_pool51_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0183 : BasePool := (.leaf ⟨((1747, 1004, -9800), (5804,
    -8147, 200), (-7960, -5720, -2005)), 3, 4, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0184 : BasePool := (.leaf ⟨((-3725, -8644, -3392), (8380,
    -1555, -5240), (4000, -4792, 7819)), 3, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0185 : BasePool := (.node gPool8p51_pool51_part_0183
    gPool8p51_pool51_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0186 : BasePool := (.node gPool8p51_pool51_part_0182
    gPool8p51_pool51_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0187 : BasePool := (.node gPool8p51_pool51_part_0179
    gPool8p51_pool51_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0188 : BasePool := (.node gPool8p51_pool51_part_0172
    gPool8p51_pool51_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0189 : BasePool := (.node gPool8p51_pool51_part_0157
    gPool8p51_pool51_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0190 : BasePool := (.leaf ⟨((-6085, 1708, -7756), (6020,
    -5381, -5908),
    (-5180, -8260, 2245)), 3, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0191 : BasePool := (.leaf ⟨((-2555, -6820, -6860), (8780,
    -4613, 1316),
    (-4060, -5684, 7163)), 3, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0192 : BasePool := (.node gPool8p51_pool51_part_0190
    gPool8p51_pool51_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0193 : BasePool := (.leaf ⟨((6125, 4168, -6724), (5800,
    -8149,
    232), (-5380, -4040, -7405)), 3, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0194 : BasePool := (.leaf ⟨((-9595, 2380, -1540), (1540,
    -187,
    -9884), (-2380, -9716, -187)), 3, 6, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0195 : BasePool := (.node gPool8p51_pool51_part_0193
    gPool8p51_pool51_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0196 : BasePool := (.node gPool8p51_pool51_part_0192
    gPool8p51_pool51_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0197 : BasePool := (.leaf ⟨((-3853, -6140, -6896),
    (-1540, 7795, -6080), (9104, -1280, -3947)), 4, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0198 : BasePool := (.leaf ⟨((-3269, 6860, -6508),
    (7292, -2555, -6356), (-6020, -6820, -4165)), 4, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0199 : BasePool := (.node gPool8p51_pool51_part_0197
    gPool8p51_pool51_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0200 : BasePool := (.leaf ⟨((-7685, 3980,
    -5020), (3364, -4165, -8452), (-5452, -8180, 1861)), 4, 3, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0201 : BasePool := (.leaf ⟨((3443, -5120,
    7876), (8000, 5995, 400), (-4924, 6160, 6157)), 4, 3, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0202 : BasePool := (.node gPool8p51_pool51_part_0200
    gPool8p51_pool51_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0203 : BasePool := (.node gPool8p51_pool51_part_0199
    gPool8p51_pool51_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0204 : BasePool := (.node gPool8p51_pool51_part_0196
    gPool8p51_pool51_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0205 : BasePool := (.leaf ⟨((6355, 4904, 5972), (7480,
    -5845, -3160), (1940, 6472, -7379)), 4, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0206 : BasePool := (.leaf ⟨((-8555, -4336, -2848),
    (-2320,
    -1715, 9580), (-4640, 8852, 461)), 4, 5, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0207 : BasePool := (.node gPool8p51_pool51_part_0205
    gPool8p51_pool51_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0208 : BasePool := (.leaf ⟨((-2995, 6016, -7412), (1280,
    -7445, -6560), (-9460, -2912, 1459)), 4, 5, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0209 : BasePool := (.leaf ⟨((-5075, -7528, -4204), (5800,
    629, -8128), (6380, -6560, 4045)), 4, 5, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0210 : BasePool := (.node gPool8p51_pool51_part_0208
    gPool8p51_pool51_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0211 : BasePool := (.node gPool8p51_pool51_part_0207
    gPool8p51_pool51_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0212 : BasePool := (.leaf ⟨((-2285, -3268, 9176), (4420,
    8051, 3968), (-8680, 4960, -395)), 4, 5,
    20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0213 : BasePool := (.leaf ⟨((-1285, -4652, 8764), (-9820,
    1861, -452), (-1420, -8660, -4805)), 4, 5, 22,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0214 : BasePool := (.node gPool8p51_pool51_part_0212
    gPool8p51_pool51_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0215 : BasePool := (.leaf ⟨((-5645, 5408, -6244), (-6560,
    -7531, -592), (-5020, 3760, 7795)), 4, 6,
    5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0216 : BasePool := (.leaf ⟨((9205, -40, 3920), (-40,
    10003,
    196), (-3920, -196, 9203)), 4, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0217 : BasePool := (.node gPool8p51_pool51_part_0215
    gPool8p51_pool51_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0218 : BasePool := (.node gPool8p51_pool51_part_0214
    gPool8p51_pool51_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0219 : BasePool := (.node gPool8p51_pool51_part_0211
    gPool8p51_pool51_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0220 : BasePool := (.node gPool8p51_pool51_part_0204
    gPool8p51_pool51_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0221 : BasePool := (.leaf ⟨((2995, -3700, -8800), (1420,
    9293, -3424), (9440, -224,
    3307)), 4, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0222 : BasePool := (.leaf ⟨((-7955, 5636, -2248), (-6020,
    -7795, 1760), (-760, 2752,
    9589)), 4, 6, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0223 : BasePool := (.node gPool8p51_pool51_part_0221
    gPool8p51_pool51_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0224 : BasePool := (.leaf ⟨((7015, -5566, -4462), (-6670,
    -7337, -1334), (-2530,
    3910, -8855)), 4, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0225 : BasePool := (.leaf ⟨((1595, 6380, -7540), (7540,
    4147, 5104), (6380, -6496,
    -4147)), 1, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0226 : BasePool := (.node gPool8p51_pool51_part_0224
    gPool8p51_pool51_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0227 : BasePool := (.node gPool8p51_pool51_part_0223
    gPool8p51_pool51_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0228 : BasePool := (.leaf ⟨((-2185, 7682, 6026), (6670,
    -3335, 6670),
    (7130, 5474, -4393)), 1, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0229 : BasePool := (.leaf ⟨((1595, -6380, 7540), (-7540,
    4147, 5104), (-6380,
    -6496, -4147)), 4, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0230 : BasePool := (.node gPool8p51_pool51_part_0228
    gPool8p51_pool51_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0231 : BasePool := (.leaf ⟨((7575, 162, -6534), (5130,
    -6345, 5790),
    (-4050, -7734, -4887)), 0, 5, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0232 : BasePool := (.leaf ⟨((5895, 174, 8082), (-2010,
    -9657, 1674),
    (7830, -2610, -5655)), 0, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0233 : BasePool := (.node gPool8p51_pool51_part_0231
    gPool8p51_pool51_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0234 : BasePool := (.node gPool8p51_pool51_part_0230
    gPool8p51_pool51_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0235 : BasePool := (.node gPool8p51_pool51_part_0227
    gPool8p51_pool51_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0236 : BasePool := (.leaf ⟨((-5995, -6640, -4480),
    (400, -5837, 8116), (-8000, 4684, 3763)), 1, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0237 : BasePool := (.leaf ⟨((4205, 4984, -7588), (8120,
    1675, 5600), (4060, -8512, -3341)), 3, 5, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0238 : BasePool := (.node gPool8p51_pool51_part_0236
    gPool8p51_pool51_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0239 : BasePool := (.leaf ⟨((4915, 4148, 7664),
    (-7220, -2989, 6248), (4880, -8600, 1525)), 4, 5, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0240 : BasePool := (.leaf ⟨((-5365, -5104, 6728),
    (2320, -8555, -4640), (8120, -928, 5771)), 1, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0241 : BasePool := (.node gPool8p51_pool51_part_0239
    gPool8p51_pool51_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0242 : BasePool := (.node gPool8p51_pool51_part_0238
    gPool8p51_pool51_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0243 : BasePool := (.leaf ⟨((-5075, 812,
    -8584), (-2900, -9541, 812), (-8120, 2900, 5075)), 4, 5, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0244 : BasePool := (.leaf ⟨((7751, -6118,
    -1610), (6118, 6601, 4370), (-1610, -4370, 8855)), 2, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0245 : BasePool := (.node gPool8p51_pool51_part_0243
    gPool8p51_pool51_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0246 : BasePool := (.leaf ⟨((-3289,
    -598, 9430), (-7498, -5911, -2990), (5750, -8050, 1495)), 2, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0247 : BasePool := (.leaf ⟨((-5365, 5104,
    -6728), (-2320, -8555, -4640), (-8120, -928, 5771)), 4, 5, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0248 : BasePool := (.node gPool8p51_pool51_part_0246
    gPool8p51_pool51_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0249 : BasePool := (.node gPool8p51_pool51_part_0245
    gPool8p51_pool51_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0250 : BasePool := (.node gPool8p51_pool51_part_0242
    gPool8p51_pool51_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0251 : BasePool := (.node gPool8p51_pool51_part_0235
    gPool8p51_pool51_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0252 : BasePool := (.node gPool8p51_pool51_part_0220
    gPool8p51_pool51_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0253 : BasePool := (.node gPool8p51_pool51_part_0189
    gPool8p51_pool51_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0254 : BasePool := (.node gPool8p51_pool51_part_0126
    gPool8p51_pool51_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0255 : BasePool := (.leaf ⟨((7545, 2610, 6030), (-3870,
    -5655, 7290), (5310, -7830,
    -3255)), 0, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0256 : BasePool := (.leaf ⟨((-8725, 4880, -400), (-400,
    -1525, -9880), (-4880, -8600,
    1525)), 1, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0257 : BasePool := (.node gPool8p51_pool51_part_0255
    gPool8p51_pool51_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0258 : BasePool := (.leaf ⟨((4165, -2380, -8780), (-8180,
    3245, -4760), (3980,
    9160, -595)), 3, 0, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0259 : BasePool := (.leaf ⟨((5625, 6630, -4950), (6978,
    -585, 7146), (4446, -7470,
    -4953)), 0, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0260 : BasePool := (.node gPool8p51_pool51_part_0258
    gPool8p51_pool51_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0261 : BasePool := (.node gPool8p51_pool51_part_0257
    gPool8p51_pool51_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0262 : BasePool := (.leaf ⟨((5895, -6570, -4710), (-5058,
    -7545, 4194),
    (-6306, -90, -7767)), 0, 3, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0263 : BasePool := (.leaf ⟨((6345, -6090, -4770), (7710,
    5481, 3258), (630,
    -5742, 8169)), 0, 5, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0264 : BasePool := (.node gPool8p51_pool51_part_0262
    gPool8p51_pool51_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0265 : BasePool := (.leaf ⟨((-8775, 42, -4806), (3630,
    6615,
    -6570), (3150,
    -7506, -5817)), 0, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0266 : BasePool := (.leaf ⟨((-1555, 2180, -9640), (9220,
    3835, -620), (3560, -8980,
    -2605)), 1, 0, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0267 : BasePool := (.node gPool8p51_pool51_part_0265
    gPool8p51_pool51_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0268 : BasePool := (.node gPool8p51_pool51_part_0264
    gPool8p51_pool51_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0269 : BasePool := (.node gPool8p51_pool51_part_0261
    gPool8p51_pool51_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0270 : BasePool := (.leaf ⟨((7795, 1180, -6160), (-6020,
    4165,
    -6820), (1760, 9020, 3955)), 2, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0271 : BasePool := (.leaf ⟨((-9715, 2320, -580), (1280,
    2995, -9460),
    (-2020, -9260, -3205)), 3, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0272 : BasePool := (.node gPool8p51_pool51_part_0270
    gPool8p51_pool51_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0273 : BasePool := (.leaf ⟨((3303, -6390, -6954), (-5454,
    -7305,
    4122), (-7710, 2430, -5895)), 0, 3, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0274 : BasePool := (.leaf ⟨((7785, 1770, -6030), (174,
    -9657,
    -2610), (-6282, 1926, -7545)), 0, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0275 : BasePool := (.node gPool8p51_pool51_part_0273
    gPool8p51_pool51_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0276 : BasePool := (.node gPool8p51_pool51_part_0272
    gPool8p51_pool51_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0277 : BasePool := (.leaf ⟨((5895, 7470, -3090),
    (6570, -2199, 7218), (4710, -6282, -6201)), 0, 5, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0278 : BasePool := (.leaf ⟨((5895, -7470, 3090),
    (-6570, -2199, 7218), (-4710, -6282, -6201)), 0, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0279 : BasePool := (.node gPool8p51_pool51_part_0277
    gPool8p51_pool51_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0280 : BasePool := (.leaf ⟨((-855, -3510,
    -9330), (9810, -1959, -162), (-1770, -9162, 3609)), 0, 5, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0281 : BasePool := (.leaf ⟨((-3725, 8380,
    4000), (836, 4595, -8848), (-9248, -2960, -2411)), 1, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0282 : BasePool := (.node gPool8p51_pool51_part_0280
    gPool8p51_pool51_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0283 : BasePool := (.node gPool8p51_pool51_part_0279
    gPool8p51_pool51_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0284 : BasePool := (.node gPool8p51_pool51_part_0276
    gPool8p51_pool51_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0285 : BasePool := (.node gPool8p51_pool51_part_0269
    gPool8p51_pool51_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0286 : BasePool := (.leaf ⟨((7795, -4880, 3940), (-4144,
    -8725, -2608), (4708, 400, -8819)), 1, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0287 : BasePool := (.leaf ⟨((2477, 9164, -3160), (-9164,
    3277, 2320), (3160, 2320, 9205)), 1, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0288 : BasePool := (.node gPool8p51_pool51_part_0286
    gPool8p51_pool51_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0289 : BasePool := (.leaf ⟨((-8555, 4336, 2848), (2320,
    -1715, 9580), (4640, 8852, 461)), 1, 5, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0290 : BasePool := (.leaf ⟨((9355, -2552, 2464), (440,
    -6061, -7948), (3520, 7540, -5555)), 1, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0291 : BasePool := (.node gPool8p51_pool51_part_0289
    gPool8p51_pool51_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0292 : BasePool := (.node gPool8p51_pool51_part_0288
    gPool8p51_pool51_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0293 : BasePool := (.leaf ⟨((-725, -7064, 7048), (8120,
    -4525, -3700), (5800, 5452, 6061)), 1, 5, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0294 : BasePool := (.leaf ⟨((5365, 5104, 6728), (7280,
    -6835, -620), (4280, 5228, -7379)), 2, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0295 : BasePool := (.node gPool8p51_pool51_part_0293
    gPool8p51_pool51_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0296 : BasePool := (.leaf ⟨((8075, -5608, -1856), (5800,
    6931, 4292), (-1120, -4540, 8845)), 2, 6, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0297 : BasePool := (.leaf ⟨((-7435, -1520, -6520), (6416,
    1165, -7588), (1912, -9820, 109)), 3, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0298 : BasePool := (.node gPool8p51_pool51_part_0296
    gPool8p51_pool51_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0299 : BasePool := (.node gPool8p51_pool51_part_0295
    gPool8p51_pool51_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0300 : BasePool := (.node gPool8p51_pool51_part_0292
    gPool8p51_pool51_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0301 : BasePool := (.leaf ⟨((3731, -1508, -9160), (1180,
    -9715, 2080), (-9208, -1856, -3445)), 3,
    4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0302 : BasePool := (.leaf ⟨((-5675, 3752, 7336), (-1400,
    8339, -5348), (-8120, -4060, -4205)), 3, 5,
    14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0303 : BasePool := (.node gPool8p51_pool51_part_0301
    gPool8p51_pool51_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0304 : BasePool := (.leaf ⟨((7435, 5624, -3632), (-6520,
    7315, -2020), (1520, 3868, 9101)), 3,
    6, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0305 : BasePool := (.leaf ⟨((-725, 7064, -7048), (-8120,
    -4525, -3700), (-5800, 5452, 6061)), 4, 5,
    21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0306 : BasePool := (.node gPool8p51_pool51_part_0304
    gPool8p51_pool51_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0307 : BasePool := (.node gPool8p51_pool51_part_0303
    gPool8p51_pool51_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0308 : BasePool := (.leaf ⟨((-5365, -1352, -8336), (8120,
    -3539, -4652), (-2320, -9260,
    2995)), 4, 5, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0309 : BasePool := (.leaf ⟨((-3595, -5144, 7792), (8680,
    1235, 4820), (-3440, 8492,
    4019)), 4, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0310 : BasePool := (.node gPool8p51_pool51_part_0308
    gPool8p51_pool51_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0311 : BasePool := (.leaf ⟨((725, 5800, -8120), (-9512,
    -2059, -2320), (-3016,
    7888, 5365)), 4, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0312 : BasePool := (.leaf ⟨((5075, 2900, -8120), (8468,
    -3451, 4060), (-1624, -8932,
    -4205)), 2, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0313 : BasePool := (.node gPool8p51_pool51_part_0311
    gPool8p51_pool51_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0314 : BasePool := (.node gPool8p51_pool51_part_0310
    gPool8p51_pool51_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0315 : BasePool := (.node gPool8p51_pool51_part_0307
    gPool8p51_pool51_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0316 : BasePool := (.node gPool8p51_pool51_part_0300
    gPool8p51_pool51_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0317 : BasePool := (.node gPool8p51_pool51_part_0285
    gPool8p51_pool51_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0318 : BasePool := (.leaf ⟨((3451, -2900, -8932),
    (8468, 5075, 1624), (4060, -8120, 4205)), 2, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0319 : BasePool := (.leaf ⟨((-4025, -4370, 8050), (-8878,
    4025, -2254), (-2254, -8050, -5497)), 1, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0320 : BasePool := (.node gPool8p51_pool51_part_0318
    gPool8p51_pool51_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0321 : BasePool := (.leaf ⟨((1495, 3266, 9338),
    (-9890, 713, 1334), (-230, -9430, 3335)), 4, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0322 : BasePool := (.leaf ⟨((1495, -3266, -9338), (9890,
    713, 1334), (230, -9430, 3335)), 1, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0323 : BasePool := (.node gPool8p51_pool51_part_0321
    gPool8p51_pool51_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0324 : BasePool := (.node gPool8p51_pool51_part_0320
    gPool8p51_pool51_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0325 : BasePool := (.leaf ⟨((3335, 230, -9430),
    (-1334, 9913, -230), (9338, 1334, 3335)), 1, 1, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0326 : BasePool := (.leaf ⟨((-6395, 2660, -7220), (2660,
    -8045, -5320), (-7220, -5320, 4435)), 3, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0327 : BasePool := (.node gPool8p51_pool51_part_0325
    gPool8p51_pool51_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0328 : BasePool := (.leaf ⟨((-3605, -2320, -9040),
    (-7280, -5365, 4280), (-5840, 8120, 245)), 4, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0329 : BasePool := (.leaf ⟨((1525, -4880, -8600), (-400,
    -8725, 4880), (-9880, -400, -1525)), 1, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0330 : BasePool := (.node gPool8p51_pool51_part_0328
    gPool8p51_pool51_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0331 : BasePool := (.node gPool8p51_pool51_part_0327
    gPool8p51_pool51_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0332 : BasePool := (.node gPool8p51_pool51_part_0324
    gPool8p51_pool51_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0333 : BasePool := (.leaf ⟨((-6835,
    620, 7280), (7220, -955, 6860), (1120, 9940, 205)), 1, 0, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0334 : BasePool := (.leaf ⟨((725, -5800, 8120),
    (-9880, 725, 1400), (-1400, -8120, -5675)), 1, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0335 : BasePool := (.node gPool8p51_pool51_part_0333
    gPool8p51_pool51_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0336 : BasePool := (.leaf ⟨((-6355, 1940,
    -7480), (340, -9605, -2780), (-7720, -2020, 6035)), 1, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0337 : BasePool := (.leaf ⟨((-3115, -5320,
    7880), (-6920, 6955, 1960), (-6520, -4840, -5845)), 1, 0, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0338 : BasePool := (.node gPool8p51_pool51_part_0336
    gPool8p51_pool51_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0339 : BasePool := (.node gPool8p51_pool51_part_0335
    gPool8p51_pool51_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0340 : BasePool := (.leaf ⟨((3245, 5720, 7540), (5720,
    5165,
    -6380), (-7540, 6380, -1595)), 2, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0341 : BasePool := (.leaf ⟨((-2885, 9580, 20), (8620,
    2605,
    -4360), (-4180, -1240, -9005)), 2, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0342 : BasePool := (.node gPool8p51_pool51_part_0340
    gPool8p51_pool51_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0343 : BasePool := (.leaf ⟨((2605, 4280, -8660), (6920,
    -7085, -1420), (-6740, -5620, -4805)), 3, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0344 : BasePool := (.leaf ⟨((-5365, -4280, 7280), (-8120,
    245, -5840), (2320, -9040, -3605)), 3, 0, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0345 : BasePool := (.node gPool8p51_pool51_part_0343
    gPool8p51_pool51_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0346 : BasePool := (.node gPool8p51_pool51_part_0342
    gPool8p51_pool51_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0347 : BasePool := (.node gPool8p51_pool51_part_0339
    gPool8p51_pool51_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0348 : BasePool := (.node gPool8p51_pool51_part_0332
    gPool8p51_pool51_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0349 : BasePool := (.leaf ⟨((9845, -1280, 1240), (-1280,
    -235, 9920), (-1240, -9920, -395)),
    4, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0350 : BasePool := (.leaf ⟨((-8555, 4960, -1520), (4640,
    6005, -6520), (-2320, -6280, -7435)), 1, 0,
    18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0351 : BasePool := (.node gPool8p51_pool51_part_0349
    gPool8p51_pool51_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0352 : BasePool := (.leaf ⟨((-5645, -80, -8260), (-4480,
    8435, 2980), (6940, 5380, -4795)), 2,
    0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0353 : BasePool := (.leaf ⟨((1555, -680, 9860), (680,
    9965,
    580), (-9860, 580, 1595)), 2, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0354 : BasePool := (.node gPool8p51_pool51_part_0352
    gPool8p51_pool51_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0355 : BasePool := (.node gPool8p51_pool51_part_0351
    gPool8p51_pool51_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0356 : BasePool := (.leaf ⟨((-965, -4220, 9020), (5380,
    7405, 4040), (-8380, 5240, 1555)), 2, 0,
    12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0357 : BasePool := (.leaf ⟨((-1915, 3380, 9220), (-20,
    -9395, 3440), (9820, 640, 1805)), 2, 0, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0358 : BasePool := (.node gPool8p51_pool51_part_0356
    gPool8p51_pool51_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0359 : BasePool := (.leaf ⟨((6005, 200, -8000), (200,
    9995,
    400), (8000, -400, 5995)), 2, 0, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0360 : BasePool := (.leaf ⟨((-235, -9920, 1280), (9920,
    -395, -1240), (1280, 1240, 9845)), 3, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0361 : BasePool := (.node gPool8p51_pool51_part_0359
    gPool8p51_pool51_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0362 : BasePool := (.node gPool8p51_pool51_part_0358
    gPool8p51_pool51_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0363 : BasePool := (.node gPool8p51_pool51_part_0355
    gPool8p51_pool51_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0364 : BasePool := (.leaf ⟨((7955, 760, 6020), (3160,
    7955,
    -5180), (-5180, 6020, 6085)), 3,
    0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0365 : BasePool := (.leaf ⟨((9005, -2600, 3500), (-2600,
    3245, 9100), (-3500, -9100, 2245)), 3, 0, 22,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0366 : BasePool := (.node gPool8p51_pool51_part_0364
    gPool8p51_pool51_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0367 : BasePool := (.leaf ⟨((4805, 1420, -8660), (5620,
    7085, 4280), (6740, -6920, 2605)), 4, 0, 2,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0368 : BasePool := (.leaf ⟨((5075, -2900, -8120), (-8620,
    -1925, -4700), (-200, 9380, -3475)), 4, 0, 20,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0369 : BasePool := (.node gPool8p51_pool51_part_0367
    gPool8p51_pool51_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0370 : BasePool := (.node gPool8p51_pool51_part_0366
    gPool8p51_pool51_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0371 : BasePool := (.leaf ⟨((7955, -5180, 3160), (6020,
    6085, -5180), (760, 6020, 7955)), 4,
    0, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0372 : BasePool := (.leaf ⟨((393, -1926, 9810), (-6030,
    7785, 1770), (-7974, -5982, -855)), 0, 1, 2,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0373 : BasePool := (.node gPool8p51_pool51_part_0371
    gPool8p51_pool51_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0374 : BasePool := (.leaf ⟨((-4887, 6534, -5790), (4050,
    7575, 5130), (7734, 162, -6345)), 0, 1, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0375 : BasePool := (.leaf ⟨((4455, 3630, 8190), (4602,
    -8775, 1386), (7686, 3150, -5577)), 0, 2, 3,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0376 : BasePool := (.node gPool8p51_pool51_part_0374
    gPool8p51_pool51_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0377 : BasePool := (.node gPool8p51_pool51_part_0373
    gPool8p51_pool51_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0378 : BasePool := (.node gPool8p51_pool51_part_0370
    gPool8p51_pool51_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0379 : BasePool := (.node gPool8p51_pool51_part_0363
    gPool8p51_pool51_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0380 : BasePool := (.node gPool8p51_pool51_part_0348
    gPool8p51_pool51_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0381 : BasePool := (.node gPool8p51_pool51_part_0317
    gPool8p51_pool51_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0382 : BasePool := (.leaf ⟨((-3465, -1470, -9270),
    (-9222,
    -1305, 3654), (-1746, 9810, -903)), 0, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0383 : BasePool := (.leaf ⟨((9351, 2610, 2418), (-3510,
    5655,
    7470), (582, -7830, 6201)), 0, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0384 : BasePool := (.node gPool8p51_pool51_part_0382
    gPool8p51_pool51_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0385 : BasePool := (.leaf ⟨((-7545, 6030, -2610), (6282,
    7785,
    -174), (1926, -1770, -9657)), 0, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0386 : BasePool := (.leaf ⟨((-9783, 2010, -594), (2094,
    9495, -2358),
    (90, -2430, -9705)), 0, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0387 : BasePool := (.node gPool8p51_pool51_part_0385
    gPool8p51_pool51_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0388 : BasePool := (.node gPool8p51_pool51_part_0384
    gPool8p51_pool51_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0389 : BasePool := (.leaf ⟨((-8793, 4770, -174), (-774,
    -1065, 9918), (4710, 8730, 1305)), 0, 2, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0390 : BasePool := (.leaf ⟨((5481, -3630, -7542), (6090,
    -4455,
    6570), (-5742, -8190, -231)), 0, 2, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0391 : BasePool := (.node gPool8p51_pool51_part_0389
    gPool8p51_pool51_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0392 : BasePool := (.leaf ⟨((1593, -7710, 6174), (2874,
    6345, 7182), (-9450, 630, 3225)), 0, 2, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0393 : BasePool := (.leaf ⟨((-5655, -1674, -8082),
    (-2610,
    9657,
    -174), (7830, 2010, -5895)), 0, 5, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0394 : BasePool := (.node gPool8p51_pool51_part_0392
    gPool8p51_pool51_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0395 : BasePool := (.node gPool8p51_pool51_part_0391
    gPool8p51_pool51_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0396 : BasePool := (.node gPool8p51_pool51_part_0388
    gPool8p51_pool51_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0397 : BasePool := (.leaf ⟨((2295, -1278,
    -9654), (-7830, 5655, -2610), (5790, 8154, 297)), 0, 5, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0398 : BasePool := (.leaf ⟨((-7335, -2754,
    -6222), (1530, 8247, -5454), (6630, -4950, -5625)), 0, 5, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0399 : BasePool := (.node gPool8p51_pool51_part_0397
    gPool8p51_pool51_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0400 : BasePool := (.leaf ⟨((-2295,
    -2202, 9486), (9330, 2295, 2790), (-2790, 9486, 1527)), 0, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0401 : BasePool := (.leaf ⟨((-6805, -3280,
    6560), (-3280, 9365, 1280), (-6560, -1280, -7445)), 1, 0, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0402 : BasePool := (.node gPool8p51_pool51_part_0400
    gPool8p51_pool51_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0403 : BasePool := (.node gPool8p51_pool51_part_0399
    gPool8p51_pool51_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0404 : BasePool := (.leaf ⟨((245, -8120, 5840), (-4280,
    -5365, -7280), (9040, -2320, -3605)), 3, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0405 : BasePool := (.leaf ⟨((-1767, -8406, 5130), (-8910,
    -855, -4470), (4194, -5358, -7335)), 0, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0406 : BasePool := (.node gPool8p51_pool51_part_0404
    gPool8p51_pool51_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0407 : BasePool := (.leaf ⟨((9657, 1926, 1770), (-2610,
    7545, 6030), (-174, -6282, 7785)), 0, 1, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0408 : BasePool := (.leaf ⟨((-2295, -8910, 3930), (-3366,
    -3063, -8910), (9138, -3366, -2295)), 0, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0409 : BasePool := (.node gPool8p51_pool51_part_0407
    gPool8p51_pool51_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0410 : BasePool := (.node gPool8p51_pool51_part_0406
    gPool8p51_pool51_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0411 : BasePool := (.node gPool8p51_pool51_part_0403
    gPool8p51_pool51_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0412 : BasePool := (.node gPool8p51_pool51_part_0396
    gPool8p51_pool51_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0413 : BasePool := (.leaf ⟨((-1929, -5922, -7830), (-378,
    -7929, 6090), (-9810, 1470,
    1305)), 0, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0414 : BasePool := (.leaf ⟨((4281, 2358, 8730), (8658,
    1719,
    -4710), (-2610, 9570, -1305)),
    0, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0415 : BasePool := (.node gPool8p51_pool51_part_0413
    gPool8p51_pool51_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0416 : BasePool := (.leaf ⟨((-8679, -4122, -2790), (1422,
    3321, -9330), (4770, -8490,
    -2295)), 0, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0417 : BasePool := (.leaf ⟨((-7143, 1026, 6930), (-2790,
    -9495, -1470), (6426, -2982,
    7065)), 0, 1, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0418 : BasePool := (.node gPool8p51_pool51_part_0416
    gPool8p51_pool51_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0419 : BasePool := (.node gPool8p51_pool51_part_0415
    gPool8p51_pool51_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0420 : BasePool := (.leaf ⟨((2985, 6930, 6570), (-9306,
    567,
    3630), (2142,
    -7194, 6615)), 0, 1, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0421 : BasePool := (.leaf ⟨((5607, -774, -8250), (450,
    9975,
    -630), (8274, -18,
    5625)), 0, 1, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0422 : BasePool := (.node gPool8p51_pool51_part_0420
    gPool8p51_pool51_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0423 : BasePool := (.leaf ⟨((-8169, -630, -5742), (-4770,
    6345, 6090), (3258,
    7710, -5481)), 0, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0424 : BasePool := (.leaf ⟨((2295, -7830, 5790), (-1278,
    5655, 8154), (-9654, -2610,
    297)), 0, 3, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0425 : BasePool := (.node gPool8p51_pool51_part_0423
    gPool8p51_pool51_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0426 : BasePool := (.node gPool8p51_pool51_part_0422
    gPool8p51_pool51_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0427 : BasePool := (.node gPool8p51_pool51_part_0419
    gPool8p51_pool51_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0428 : BasePool := (.leaf ⟨((-6087, 2790, -7434), (5166,
    8505,
    -1038), (6030, -4470, -6615)), 0, 3, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0429 : BasePool := (.leaf ⟨((-5481, -5742, 6090), (7542,
    -231,
    6570), (-3630, 8190, 4455)), 0, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0430 : BasePool := (.node gPool8p51_pool51_part_0428
    gPool8p51_pool51_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0431 : BasePool := (.leaf ⟨((-1305, 8490, -5130), (174,
    5193,
    8550), (9918, 1026, -825)), 0, 4, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0432 : BasePool := (.leaf ⟨((-9495, 3150, 150), (-630,
    -2361, 9702),
    (3090, 9198, 2439)), 0, 5, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0433 : BasePool := (.node gPool8p51_pool51_part_0431
    gPool8p51_pool51_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0434 : BasePool := (.node gPool8p51_pool51_part_0430
    gPool8p51_pool51_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0435 : BasePool := (.leaf ⟨((-1305, -5130, -8490),
    (-2610,
    8439, -4698), (9570, 1602, -2439)), 0, 5, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0436 : BasePool := (.leaf ⟨((2295, 1278, 9654), (7830,
    5655,
    -2610), (-5790, 8154, 297)), 0, 5, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0437 : BasePool := (.node gPool8p51_pool51_part_0435
    gPool8p51_pool51_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0438 : BasePool := (.leaf ⟨((1575, -450, -9870), (9846,
    903,
    1530), (822, -9954, 585)), 0, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0439 : BasePool := (.leaf ⟨((-9225, 150, -3870), (3714,
    3177, -8730),
    (1098, -9486, -2985)), 0, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0440 : BasePool := (.node gPool8p51_pool51_part_0438
    gPool8p51_pool51_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0441 : BasePool := (.node gPool8p51_pool51_part_0437
    gPool8p51_pool51_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0442 : BasePool := (.node gPool8p51_pool51_part_0434
    gPool8p51_pool51_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0443 : BasePool := (.node gPool8p51_pool51_part_0427
    gPool8p51_pool51_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0444 : BasePool := (.node gPool8p51_pool51_part_0412
    gPool8p51_pool51_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0445 : BasePool := (.leaf ⟨((1719,
    -8658, 4710), (-2358, 4281, 8730), (-9570, -2610, -1305)), 0, 1, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0446 : BasePool := (.leaf ⟨((231,
    -5742, 8190), (-7542, -5481, -3630), (6570, -6090, -4455)), 0, 1, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0447 : BasePool := (.node gPool8p51_pool51_part_0445
    gPool8p51_pool51_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0448 : BasePool := (.leaf ⟨((-2871, 8250, -4878), (-9570,
    -2745, 990), (-522, 4950, 8679)), 0, 2, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0449 : BasePool := (.leaf ⟨((2169, 2850, 9342), (2010,
    -9495, 2430), (9558, 1350, -2631)), 0, 2, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0450 : BasePool := (.node gPool8p51_pool51_part_0448
    gPool8p51_pool51_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0451 : BasePool := (.node gPool8p51_pool51_part_0447
    gPool8p51_pool51_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0452 : BasePool := (.leaf ⟨((-279, -3870, 9222), (-7830,
    -5655, -2610), (6222, -7290, -2871)), 0, 3, 5,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0453 : BasePool := (.leaf ⟨((903, 9270, -3654), (1746,
    3465,
    9222), (9810, -1470, -1305)), 0, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0454 : BasePool := (.node gPool8p51_pool51_part_0452
    gPool8p51_pool51_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0455 : BasePool := (.leaf ⟨((-2439, 1602, 9570), (4698,
    -8439, 2610), (8490, 5130, 1305)), 0, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0456 : BasePool := (.leaf ⟨((1929, 378, 9810), (-5922,
    -7929, 1470), (7830, -6090, -1305)), 0, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0457 : BasePool := (.node gPool8p51_pool51_part_0455
    gPool8p51_pool51_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0458 : BasePool := (.node gPool8p51_pool51_part_0454
    gPool8p51_pool51_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0459 : BasePool := (.node gPool8p51_pool51_part_0451
    gPool8p51_pool51_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0460 : BasePool := (.leaf ⟨((3879, -9222, 90), (-6978,
    -2871, 6570), (-6030, -2610, -7545)),
    0, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0461 : BasePool := (.leaf ⟨((5415, -8406, 342), (-7470,
    -4617, 4794), (-3870, -2850, -8775)), 0, 5,
    8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0462 : BasePool := (.node gPool8p51_pool51_part_0460
    gPool8p51_pool51_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0463 : BasePool := (.leaf ⟨((7575, -1674, 6318), (-4050,
    -8793, 2526), (5130, -4470, -7335)), 0,
    5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0464 : BasePool := (.leaf ⟨((1305, -1470, -9810), (6090,
    7929, -378), (7830, -5922, 1929)), 0, 5, 8,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0465 : BasePool := (.node gPool8p51_pool51_part_0463
    gPool8p51_pool51_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0466 : BasePool := (.node gPool8p51_pool51_part_0462
    gPool8p51_pool51_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0467 : BasePool := (.leaf ⟨((-2295, 66, 9738), (8490,
    -4887,
    2034), (4770, 8730, 1065)), 0,
    5, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0468 : BasePool := (.leaf ⟨((585, -1998, 9786), (1530,
    9705,
    1890), (-9870, 1386, 873)), 0, 5, 22,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0469 : BasePool := (.node gPool8p51_pool51_part_0467
    gPool8p51_pool51_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0470 : BasePool := (.leaf ⟨((-1305, -2610, -9570), (8730,
    4281, -2358), (4710, -8658, 1719)), 0, 6,
    19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0471 : BasePool := (.leaf ⟨((-7065, 6930, -1470), (-4662,
    -2985, 8334), (5334, 6570, 5337)), 0, 2, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0472 : BasePool := (.node gPool8p51_pool51_part_0470
    gPool8p51_pool51_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0473 : BasePool := (.node gPool8p51_pool51_part_0469
    gPool8p51_pool51_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0474 : BasePool := (.node gPool8p51_pool51_part_0466
    gPool8p51_pool51_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0475 : BasePool := (.node gPool8p51_pool51_part_0459
    gPool8p51_pool51_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0476 : BasePool := (.leaf ⟨((2169, -2850, -9342), (-2010,
    -9495, 2430),
    (-9558, 1350, -2631)), 0, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0477 : BasePool := (.leaf ⟨((-1065, -8730, 4770), (-2034,
    4887, 8490),
    (-9738, -66, -2295)), 0, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0478 : BasePool := (.node gPool8p51_pool51_part_0476
    gPool8p51_pool51_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0479 : BasePool := (.leaf ⟨((-6615, -1038, -7434),
    (-4470,
    8505,
    2790), (6030, 5166, -6087)), 0, 5, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0480 : BasePool := (.leaf ⟨((-1453, -9304, 3380), (-3896,
    -2603,
    -8840), (9100, -2600, -3245)), 1, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0481 : BasePool := (.node gPool8p51_pool51_part_0479
    gPool8p51_pool51_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0482 : BasePool := (.node gPool8p51_pool51_part_0478
    gPool8p51_pool51_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0483 : BasePool := (.leaf ⟨((-4651, -568, 8840),
    (8680, -2285, 4420), (1768, 9724, 1555)), 1, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0484 : BasePool := (.leaf ⟨((6157, 2176, -7580), (7424,
    -4843, 4640), (-2660, -8480, -4595)), 1, 1, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0485 : BasePool := (.node gPool8p51_pool51_part_0483
    gPool8p51_pool51_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0486 : BasePool := (.leaf ⟨((6917, 356, 7220), (3244,
    -9083, -2660), (6460, 4180, -6395)), 1, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0487 : BasePool := (.leaf ⟨((2675, 6500, -7120), (9628,
    -1421,
    2320), (496, -7472, -6635)), 1, 1, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0488 : BasePool := (.node gPool8p51_pool51_part_0486
    gPool8p51_pool51_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0489 : BasePool := (.node gPool8p51_pool51_part_0485
    gPool8p51_pool51_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0490 : BasePool := (.node gPool8p51_pool51_part_0482
    gPool8p51_pool51_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0491 : BasePool := (.leaf ⟨((-595, 4940,
    -8680), (-7028, 5971, 3880), (7096, 6328, 3115)), 1, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0492 : BasePool := (.leaf ⟨((-1043, 6076, -7880),
    (-1724, 7693, 6160), (9800, 2000, 245)), 1, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0493 : BasePool := (.node gPool8p51_pool51_part_0491
    gPool8p51_pool51_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0494 : BasePool := (.leaf ⟨((4525, 3700, -8120),
    (-5452, -6061, -5800), (-7064, 7048, -725)), 1, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0495 : BasePool := (.leaf ⟨((755, -1060, 9920),
    (-7132, 6899, 1280), (-6976, -7168, -235)), 1, 1, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0496 : BasePool := (.node gPool8p51_pool51_part_0494
    gPool8p51_pool51_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0497 : BasePool := (.node gPool8p51_pool51_part_0493
    gPool8p51_pool51_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0498 : BasePool := (.leaf ⟨((5675,
    1400, 8120), (-5992, 7469, 2900), (-5656, -6508, 5075)), 1, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0499 : BasePool := (.leaf ⟨((5075, -5800,
    6380), (1928, 7979, 5720), (-8404, -1672, 5165)), 1, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0500 : BasePool := (.node gPool8p51_pool51_part_0498
    gPool8p51_pool51_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0501 : BasePool := (.leaf ⟨((1019, 4292,
    -8980), (4820, 7685, 4220), (8708, -4756, -1285)), 1, 1, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0502 : BasePool := (.leaf ⟨((7163, -4060, 5684),
    (-6860, -2555, 6820), (-1316, -8780, -4613)), 1, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0503 : BasePool := (.node gPool8p51_pool51_part_0501
    gPool8p51_pool51_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0504 : BasePool := (.node gPool8p51_pool51_part_0500
    gPool8p51_pool51_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0505 : BasePool := (.node gPool8p51_pool51_part_0497
    gPool8p51_pool51_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0506 : BasePool := (.node gPool8p51_pool51_part_0490
    gPool8p51_pool51_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0507 : BasePool := (.node gPool8p51_pool51_part_0475
    gPool8p51_pool51_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0508 : BasePool := (.node gPool8p51_pool51_part_0444
    gPool8p51_pool51_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0509 : BasePool := (.node gPool8p51_pool51_part_0381
    gPool8p51_pool51_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p51_pool51_part_0510 : BasePool := (.node gPool8p51_pool51_part_0254
    gPool8p51_pool51_part_0509)

/-- Generated certificate root. -/
noncomputable def pool51 : BasePool := gPool8p51_pool51_part_0510

theorem pool51_ok : poolValid 23 29 dirs23 dirs29 pool51 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
