/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p10 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool10` for the quad geo pool8p10 case. -/
noncomputable abbrev gPool8p10_pool10_part_0000 : BasePool := (.leaf ⟨((4521, -8910, -522), (2790,
    855, 9570), (-8478, -4470, 2871)), 0, 2, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0001 : BasePool := (.leaf ⟨((-297, 2610, 9654), (8154,
    5655,
    -1278), (-5790, 7830, -2295)), 0, 2, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0002 : BasePool := (.node gPool8p10_pool10_part_0000
    gPool8p10_pool10_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0003 : BasePool := (.leaf ⟨((-9303, -990, 3546), (3654,
    -1305, 9222), (-450, 9870, 1575)), 0, 2, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0004 : BasePool := (.leaf ⟨((2169, 2010, -9558), (-2850,
    9495,
    1350), (9342, 2430, 2631)), 0, 2, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0005 : BasePool := (.node gPool8p10_pool10_part_0003
    gPool8p10_pool10_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0006 : BasePool := (.node gPool8p10_pool10_part_0002
    gPool8p10_pool10_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0007 : BasePool := (.leaf ⟨((7929, -6090, 378), (1470,
    1305, -9810), (5922, 7830, 1929)), 0, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0008 : BasePool := (.leaf ⟨((2985, -6570, -6930), (-2142,
    6615,
    -7194), (9306, 3630, 567)), 0, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0009 : BasePool := (.node gPool8p10_pool10_part_0007
    gPool8p10_pool10_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0010 : BasePool := (.leaf ⟨((231, -8190, 5742), (-6570,
    -4455,
    -6090), (7542, -3630, -5481)), 0, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0011 : BasePool := (.leaf ⟨((-5415, 7470, 3870), (-2682,
    -5895,
    7626), (7974, 3090, 5193)), 0, 3, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0012 : BasePool := (.node gPool8p10_pool10_part_0010
    gPool8p10_pool10_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0013 : BasePool := (.node gPool8p10_pool10_part_0009
    gPool8p10_pool10_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0014 : BasePool := (.node gPool8p10_pool10_part_0006
    gPool8p10_pool10_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0015 : BasePool := (.leaf ⟨((9225, -3630,
    -1350), (-2202, -7785, 5886), (-3186, -5130, -7977)), 0, 3, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0016 : BasePool := (.leaf ⟨((-5655, 7470,
    -3510), (4698, -585, -8814), (-6786, -6630, -3177)), 0, 3, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0017 : BasePool := (.node gPool8p10_pool10_part_0015
    gPool8p10_pool10_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0018 : BasePool := (.leaf ⟨((9495,
    -1770, -2610), (498, -7335, 6786), (-3114, -6570, -6873)), 0, 3, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0019 : BasePool := (.leaf ⟨((-7911,
    5790, 1998), (-3930, -2295, -8910), (-4698, -7830, 4089)), 0, 3, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0020 : BasePool := (.node gPool8p10_pool10_part_0018
    gPool8p10_pool10_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0021 : BasePool := (.node gPool8p10_pool10_part_0017
    gPool8p10_pool10_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0022 : BasePool := (.leaf ⟨((-4521, 8478, -2790), (522,
    -2871, -9570), (-8910, -4470, 855)), 0, 4, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0023 : BasePool := (.leaf ⟨((2631, -9558, 1350), (-9342,
    -2169, 2850), (-2430, -2010, -9495)), 0, 4, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0024 : BasePool := (.node gPool8p10_pool10_part_0022
    gPool8p10_pool10_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0025 : BasePool := (.leaf ⟨((4599, -8682, -1890), (-5982,
    -4599, 6570), (-6570, -1890, -7305)), 0, 4, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0026 : BasePool := (.leaf ⟨((9975, 738, 234), (-630,
    9495,
    -3090), (-450, 3066, 9513)), 0, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0027 : BasePool := (.node gPool8p10_pool10_part_0025
    gPool8p10_pool10_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0028 : BasePool := (.node gPool8p10_pool10_part_0024
    gPool8p10_pool10_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0029 : BasePool := (.node gPool8p10_pool10_part_0021
    gPool8p10_pool10_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0030 : BasePool := (.node gPool8p10_pool10_part_0014
    gPool8p10_pool10_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0031 : BasePool := (.leaf ⟨((-1305, -9570, -2610), (4710,
    1719, -8658), (8730, -2358,
    4281)), 0, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0032 : BasePool := (.leaf ⟨((-3225, -5166, -7938), (9450,
    -2313, -2334), (-630, -8250,
    5625)), 0, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0033 : BasePool := (.node gPool8p10_pool10_part_0031
    gPool8p10_pool10_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0034 : BasePool := (.leaf ⟨((-1065, 2034, -9738), (8730,
    4887, 66), (4770, -8490,
    -2295)), 0, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0035 : BasePool := (.leaf ⟨((-1305, -174, -9918), (-4710,
    -8793, 774), (-8730, 4770,
    1065)), 0, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0036 : BasePool := (.node gPool8p10_pool10_part_0034
    gPool8p10_pool10_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0037 : BasePool := (.node gPool8p10_pool10_part_0033
    gPool8p10_pool10_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0038 : BasePool := (.leaf ⟨((7065, 2982, -6426), (-1470,
    9495, 2790), (6930,
    -1026, 7143)), 0, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0039 : BasePool := (.leaf ⟨((-8775, 4602, -1386), (3630,
    4455, -8190), (-3150,
    -7686, -5577)), 0, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0040 : BasePool := (.node gPool8p10_pool10_part_0038
    gPool8p10_pool10_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0041 : BasePool := (.leaf ⟨((205, -6860, -7280), (-5068,
    -6349, 5840),
    (-8624, 3568, -3605)), 1, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0042 : BasePool := (.leaf ⟨((1939, -548, -9800), (2980,
    -9485, 1120),
    (-9352, -3136, -1675)), 1, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0043 : BasePool := (.node gPool8p10_pool10_part_0041
    gPool8p10_pool10_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0044 : BasePool := (.node gPool8p10_pool10_part_0040
    gPool8p10_pool10_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0045 : BasePool := (.node gPool8p10_pool10_part_0037
    gPool8p10_pool10_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0046 : BasePool := (.leaf ⟨((-7987, -3616, 4820),
    (-6016, 5237, -6040), (-340, -7720, -6355)), 1, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0047 : BasePool := (.leaf ⟨((-2939, -8852, -3620),
    (-6460, -955, 7580), (-7052, 4564, -5435)), 1, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0048 : BasePool := (.node gPool8p10_pool10_part_0046
    gPool8p10_pool10_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0049 : BasePool := (.leaf ⟨((4973, 164,
    -8680), (-6236, 7027, -3440), (6040, 7120, 3595)), 1, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0050 : BasePool := (.leaf ⟨((1285, 8980,
    -4220), (-8708, -1019, -4820), (-4756, 4292, 7685)), 1, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0051 : BasePool := (.node gPool8p10_pool10_part_0049
    gPool8p10_pool10_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0052 : BasePool := (.node gPool8p10_pool10_part_0048
    gPool8p10_pool10_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0053 : BasePool := (.leaf ⟨((8429, 2372, -4840), (1660,
    7405, 6520), (5128, -6296, 5845)), 1, 1, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0054 : BasePool := (.leaf ⟨((-9605, 2020, -1940), (-1396,
    2555, 9572), (2428, 9460, -2171)), 1, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0055 : BasePool := (.node gPool8p10_pool10_part_0053
    gPool8p10_pool10_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0056 : BasePool := (.leaf ⟨((9541, -2900, -812), (-2588,
    -9275, 2716), (-1540, -2380, -9595)), 1, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0057 : BasePool := (.leaf ⟨((-3323, -9380, 1036), (-3500,
    2245, 9100), (-8764, 2660, -4027)), 1, 2, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0058 : BasePool := (.node gPool8p10_pool10_part_0056
    gPool8p10_pool10_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0059 : BasePool := (.node gPool8p10_pool10_part_0055
    gPool8p10_pool10_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0060 : BasePool := (.node gPool8p10_pool10_part_0052
    gPool8p10_pool10_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0061 : BasePool := (.node gPool8p10_pool10_part_0045
    gPool8p10_pool10_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0062 : BasePool := (.node gPool8p10_pool10_part_0030
    gPool8p10_pool10_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0063 : BasePool := (.leaf ⟨((4997, -6796, -5380), (7204,
    -197, 6940), (-4820,
    -7340, 4795)), 1, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0064 : BasePool := (.leaf ⟨((5675, 1400, 8120), (3752,
    8339,
    -4060), (-7336, 5348,
    4205)), 1, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0065 : BasePool := (.node gPool8p10_pool10_part_0063
    gPool8p10_pool10_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0066 : BasePool := (.leaf ⟨((1805, 9440, 2780), (640,
    -2933,
    9544), (9820, -1544,
    -1133)), 1, 6, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0067 : BasePool := (.leaf ⟨((-7405, 6296, 2372), (-6520,
    -5845, -4840), (-1660, -5128,
    8429)), 1, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0068 : BasePool := (.node gPool8p10_pool10_part_0066
    gPool8p10_pool10_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0069 : BasePool := (.node gPool8p10_pool10_part_0065
    gPool8p10_pool10_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0070 : BasePool := (.leaf ⟨((-3205, 7172, -6196), (9460,
    2821, -1628),
    (580, -6380, -7685)), 1, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0071 : BasePool := (.leaf ⟨((-2995, -8800, -3700),
    (-1280,
    4213, -8984),
    (9460, -2216, -2387)), 1, 6, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0072 : BasePool := (.node gPool8p10_pool10_part_0070
    gPool8p10_pool10_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0073 : BasePool := (.leaf ⟨((-7435, 6128, 2696), (-2320,
    1421,
    -9628), (-6280, -7780, 365)), 1, 6, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0074 : BasePool := (.leaf ⟨((8075, 1856, -5608), (1120,
    8845, 4540),
    (5800, -4292, 6931)), 1, 6, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0075 : BasePool := (.node gPool8p10_pool10_part_0073
    gPool8p10_pool10_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0076 : BasePool := (.node gPool8p10_pool10_part_0072
    gPool8p10_pool10_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0077 : BasePool := (.node gPool8p10_pool10_part_0069
    gPool8p10_pool10_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0078 : BasePool := (.leaf ⟨((4165, 6820, 6020),
    (-4468, 7301, -5180), (-7924, -532, 6085)), 2, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0079 : BasePool := (.leaf ⟨((-6955, -4840, 5320),
    (6712, -1709, 7220), (-2584, 8588, 4435)), 2, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0080 : BasePool := (.node gPool8p10_pool10_part_0078
    gPool8p10_pool10_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0081 : BasePool := (.leaf ⟨((-3947, 8704,
    2960), (8896, 2803, 3620), (2320, 4060, -8845)), 2, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0082 : BasePool := (.leaf ⟨((-3605, -5840, 7280),
    (-3568, -6349, -6860), (8624, -5068, 205)), 2, 1, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0083 : BasePool := (.node gPool8p10_pool10_part_0081
    gPool8p10_pool10_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0084 : BasePool := (.node gPool8p10_pool10_part_0080
    gPool8p10_pool10_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0085 : BasePool := (.leaf ⟨((-7181,
    6640, 2108), (2608, -245, 9656), (6460, 7480, -1555)), 2, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0086 : BasePool := (.leaf ⟨((9325, -3620,
    200), (3364, 8845, 3248), (-1352, -2960, 9461)), 2, 3, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0087 : BasePool := (.node gPool8p10_pool10_part_0085
    gPool8p10_pool10_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0088 : BasePool := (.leaf ⟨((8555, -2320,
    -4640), (-4336, 1715, -8852), (2848, 9580, 461)), 2, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0089 : BasePool := (.leaf ⟨((-7379, 472, 6740),
    (-6520, -3115, -6920), (1772, -9496, 2605)), 2, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0090 : BasePool := (.node gPool8p10_pool10_part_0088
    gPool8p10_pool10_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0091 : BasePool := (.node gPool8p10_pool10_part_0087
    gPool8p10_pool10_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0092 : BasePool := (.node gPool8p10_pool10_part_0084
    gPool8p10_pool10_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0093 : BasePool := (.node gPool8p10_pool10_part_0077
    gPool8p10_pool10_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0094 : BasePool := (.leaf ⟨((5779, 1828, -7960), (7900,
    -3725, 4880), (-2072, -9104, -3595)), 2, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0095 : BasePool := (.leaf ⟨((-1331, -8492, 5120), (4180,
    -5165, -7480), (8992, 1144, 4235)), 2, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0096 : BasePool := (.node gPool8p10_pool10_part_0094
    gPool8p10_pool10_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0097 : BasePool := (.leaf ⟨((8525, -1900, -4880), (-1172,
    -9779, 1760), (-5104, -928, -8555)), 2, 4, 10,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0098 : BasePool := (.leaf ⟨((9325, 3100, 1880), (-2332,
    9101, -3440), (-2776, 2768, 9205)), 2, 4, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0099 : BasePool := (.node gPool8p10_pool10_part_0097
    gPool8p10_pool10_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0100 : BasePool := (.node gPool8p10_pool10_part_0096
    gPool8p10_pool10_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0101 : BasePool := (.leaf ⟨((1525, 5608, 8144), (8600,
    -4819, 1708), (4880, 6740, -5555)), 2, 5, 6,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0102 : BasePool := (.leaf ⟨((7795, -6140, 1280), (-1540,
    -3853, -9104), (6080, 6896, -3947)), 2, 5, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0103 : BasePool := (.node gPool8p10_pool10_part_0101
    gPool8p10_pool10_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0104 : BasePool := (.leaf ⟨((2245, -812, 9716), (2660,
    -9541, -1412), (9380, 2900, -1925)), 2, 6,
    15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0105 : BasePool := (.leaf ⟨((-1805, -8240, -5380), (3440,
    -5653, 7504), (-9220, -496, 3853)), 2, 6, 15,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0106 : BasePool := (.node gPool8p10_pool10_part_0104
    gPool8p10_pool10_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0107 : BasePool := (.node gPool8p10_pool10_part_0103
    gPool8p10_pool10_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0108 : BasePool := (.node gPool8p10_pool10_part_0100
    gPool8p10_pool10_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0109 : BasePool := (.leaf ⟨((-629, -5272, -8480), (-3160,
    -7955, 5180), (-9472,
    3004, -1165)), 3, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0110 : BasePool := (.leaf ⟨((3629, -5228, -7720), (-1900,
    -8525, 4880), (-9128,
    -304, -4085)), 3, 1, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0111 : BasePool := (.node gPool8p10_pool10_part_0109
    gPool8p10_pool10_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0112 : BasePool := (.leaf ⟨((-3731, 8792, 2980), (-8680,
    -2165, -4480),
    (-3292, -4256, 8435)), 3, 1, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0113 : BasePool := (.leaf ⟨((-1595, -580, -9860), (5044,
    -8635, -308),
    (-8492, -5020, 1669)), 3, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0114 : BasePool := (.node gPool8p10_pool10_part_0112
    gPool8p10_pool10_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0115 : BasePool := (.node gPool8p10_pool10_part_0111
    gPool8p10_pool10_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0116 : BasePool := (.leaf ⟨((595, 8780, -4760), (-9716,
    -595, -2312), (-2312, 4760, 8491)), 3, 3, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0117 : BasePool := (.leaf ⟨((-3973, 4060, -8236), (-5900,
    -8005, -1100), (-7036, 4420, 5573)), 3, 3, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0118 : BasePool := (.node gPool8p10_pool10_part_0116
    gPool8p10_pool10_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0119 : BasePool := (.leaf ⟨((-3443, -4540, 8224),
    (-580, 8845, 4640), (-9376, 1120, -3307)), 3, 3, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0120 : BasePool := (.leaf ⟨((-5051, -6460, -5732),
    (-532, -6395, 7676), (-8620, 4180, 2885)), 3, 3, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0121 : BasePool := (.node gPool8p10_pool10_part_0119
    gPool8p10_pool10_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0122 : BasePool := (.node gPool8p10_pool10_part_0118
    gPool8p10_pool10_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0123 : BasePool := (.node gPool8p10_pool10_part_0115
    gPool8p10_pool10_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0124 : BasePool := (.node gPool8p10_pool10_part_0108
    gPool8p10_pool10_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0125 : BasePool := (.node gPool8p10_pool10_part_0093
    gPool8p10_pool10_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0126 : BasePool := (.node gPool8p10_pool10_part_0062
    gPool8p10_pool10_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0127 : BasePool := (.leaf ⟨((-205, 9940, -1120), (1708,
    -1069, -9800), (-9856, -392, -1675)), 3, 4,
    19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0128 : BasePool := (.leaf ⟨((8635, 3668, -3476), (2780,
    2299, 9332), (4220, -9020, 965)), 3, 5, 23,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0129 : BasePool := (.node gPool8p10_pool10_part_0127
    gPool8p10_pool10_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0130 : BasePool := (.leaf ⟨((-7955, 5180, 3160), (-4220,
    -8467, 3256), (4360, 1256, 8917)), 3, 6, 3,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0131 : BasePool := (.leaf ⟨((-3245, 5720, 7540), (2600,
    8203, -5104), (-9100, 304, -4147)), 3, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0132 : BasePool := (.node gPool8p10_pool10_part_0130
    gPool8p10_pool10_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0133 : BasePool := (.node gPool8p10_pool10_part_0129
    gPool8p10_pool10_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0134 : BasePool := (.leaf ⟨((8555, 928, -5104), (-4960,
    -1421, -8572), (-1520, 9860, -755)), 3, 6,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0135 : BasePool := (.leaf ⟨((-6035, 7388, 3016), (-2780,
    -5491, 7888), (7480, 3920, 5365)), 3, 6, 19,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0136 : BasePool := (.node gPool8p10_pool10_part_0134
    gPool8p10_pool10_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0137 : BasePool := (.leaf ⟨((9995, 400, 200), (80, 2803,
    -9604), (-440, 9596, 2797)), 3, 6, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0138 : BasePool := (.leaf ⟨((-9605, -340, 2780), (452,
    -9989, 340), (2764, 452, 9605)), 4, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0139 : BasePool := (.node gPool8p10_pool10_part_0137
    gPool8p10_pool10_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0140 : BasePool := (.node gPool8p10_pool10_part_0136
    gPool8p10_pool10_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0141 : BasePool := (.node gPool8p10_pool10_part_0133
    gPool8p10_pool10_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0142 : BasePool := (.leaf ⟨((-1285, 1420, 9820), (-2012,
    9659, -1660), (-9716, -2188, -955)), 4, 1,
    4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0143 : BasePool := (.leaf ⟨((-3205, -6140, -7220), (4532,
    5701, -6860), (8324, -5468, 955)), 4, 1, 7,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0144 : BasePool := (.node gPool8p10_pool10_part_0142
    gPool8p10_pool10_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0145 : BasePool := (.leaf ⟨((-2629, 7540, 6028), (-9628,
    -1595, -2204), (-700, -6380, 7675)), 4, 2,
    3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0146 : BasePool := (.leaf ⟨((-9395, 20, 3440), (-1516,
    -9005, -4088), (3088, -4360, 8459)), 4, 2, 3,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0147 : BasePool := (.node gPool8p10_pool10_part_0145
    gPool8p10_pool10_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0148 : BasePool := (.node gPool8p10_pool10_part_0144
    gPool8p10_pool10_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0149 : BasePool := (.leaf ⟨((-1525, -4880, -8600),
    (-7664,
    -4915, 4148), (-6248, 7220,
    -2989)), 4, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0150 : BasePool := (.leaf ⟨((-6587, 4940, 5684), (-2980,
    -8645, 4060), (6916, 980, 7163)),
    4, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0151 : BasePool := (.node gPool8p10_pool10_part_0149
    gPool8p10_pool10_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0152 : BasePool := (.leaf ⟨((-5485, -8120, 2020), (-4376,
    725, -8968), (7132, -5800,
    -3949)), 4, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0153 : BasePool := (.leaf ⟨((-629, 8480, -5272), (9472,
    -1165, -3004), (-3160, -5180,
    -7955)), 4, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0154 : BasePool := (.node gPool8p10_pool10_part_0152
    gPool8p10_pool10_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0155 : BasePool := (.node gPool8p10_pool10_part_0151
    gPool8p10_pool10_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0156 : BasePool := (.node gPool8p10_pool10_part_0148
    gPool8p10_pool10_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0157 : BasePool := (.node gPool8p10_pool10_part_0141
    gPool8p10_pool10_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0158 : BasePool := (.leaf ⟨((4211, -4880, -7652), (-8848,
    -4085, -2264), (-2020, 7720, -6035)), 4, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0159 : BasePool := (.leaf ⟨((9613, 560, -2716), (560,
    9205,
    3880), (2716, -3880, 8813)), 4, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0160 : BasePool := (.node gPool8p10_pool10_part_0158
    gPool8p10_pool10_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0161 : BasePool := (.leaf ⟨((2387, 3700, -8984), (9460,
    -2995,
    1280), (-2216, -8800, -4213)), 4, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0162 : BasePool := (.leaf ⟨((-469, -200, -9992), (-3608,
    -9325,
    356), (-9320, 3620, 365)), 4, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0163 : BasePool := (.node gPool8p10_pool10_part_0161
    gPool8p10_pool10_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0164 : BasePool := (.node gPool8p10_pool10_part_0160
    gPool8p10_pool10_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0165 : BasePool := (.leaf ⟨((9523, -2380, -1936),
    (-1100, 3245, -9400), (2864, 9160, 2827)), 4, 2, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0166 : BasePool := (.leaf ⟨((5971, -3880, 7028),
    (-6328, 3115, 7096), (-4940, -8680, -595)), 4, 2, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0167 : BasePool := (.node gPool8p10_pool10_part_0165
    gPool8p10_pool10_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0168 : BasePool := (.leaf ⟨((-9605, 2780,
    -340), (2764, 9605, 452), (452, 340, -9989)), 4, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0169 : BasePool := (.leaf ⟨((6125, -7880, 700),
    (-824, 245, 9968), (-7868, -6160, -499)), 4, 2, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0170 : BasePool := (.node gPool8p10_pool10_part_0168
    gPool8p10_pool10_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0171 : BasePool := (.node gPool8p10_pool10_part_0167
    gPool8p10_pool10_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0172 : BasePool := (.node gPool8p10_pool10_part_0164
    gPool8p10_pool10_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0173 : BasePool := (.leaf ⟨((7675, -5620, -3100), (-6076,
    -4805, -6332), (2068, 6740, -7099)), 4, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0174 : BasePool := (.leaf ⟨((-8645, 4820, 1460), (-3364,
    -7685, 5452), (3748, 4220, 8261)), 4, 3, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0175 : BasePool := (.node gPool8p10_pool10_part_0173
    gPool8p10_pool10_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0176 : BasePool := (.leaf ⟨((-3595, 8680, -3440), (-5144,
    1235, 8492), (7792, 4820, 4019)), 4, 3, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0177 : BasePool := (.leaf ⟨((7819, -4000, -4792), (3392,
    -3725, 8644), (-5240, -8380, -1555)), 4, 3, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0178 : BasePool := (.node gPool8p10_pool10_part_0176
    gPool8p10_pool10_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0179 : BasePool := (.node gPool8p10_pool10_part_0175
    gPool8p10_pool10_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0180 : BasePool := (.leaf ⟨((-6035, 7388, -3016), (-2780,
    -5491, -7888), (-7480, -3920, 5365)), 4, 5, 5,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0181 : BasePool := (.leaf ⟨((-9595, 2716, -812), (2380,
    9275, 2900), (1540, 2588, -9541)), 4, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0182 : BasePool := (.node gPool8p10_pool10_part_0180
    gPool8p10_pool10_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0183 : BasePool := (.leaf ⟨((-755, -1060, 9920), (4700,
    -8813, -584), (8800, 4616, 1163)), 4, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0184 : BasePool := (.leaf ⟨((-3595, -2456, -9008),
    (-9320,
    365, 3620), (-560, 9692, -2419)), 4, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0185 : BasePool := (.node gPool8p10_pool10_part_0183
    gPool8p10_pool10_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0186 : BasePool := (.node gPool8p10_pool10_part_0182
    gPool8p10_pool10_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0187 : BasePool := (.node gPool8p10_pool10_part_0179
    gPool8p10_pool10_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0188 : BasePool := (.node gPool8p10_pool10_part_0172
    gPool8p10_pool10_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0189 : BasePool := (.node gPool8p10_pool10_part_0157
    gPool8p10_pool10_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0190 : BasePool := (.leaf ⟨((-4595, -7396, 4928), (-7580,
    365, -6520), (4640,
    -6728, -5771)), 4, 6, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0191 : BasePool := (.leaf ⟨((-1173, 9936, 0), (-9936,
    -1173,
    0), (0, 0, 10005)),
    0, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0192 : BasePool := (.node gPool8p10_pool10_part_0190
    gPool8p10_pool10_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0193 : BasePool := (.leaf ⟨((1495, 5750, 8050), (8050,
    4025,
    -4370), (-5750, 7130, -4025)),
    3, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0194 : BasePool := (.leaf ⟨((-5481, 2958, 7830), (5742,
    -5481, 6090), (6090, 7830, 1305)), 0, 4, 4,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0195 : BasePool := (.node gPool8p10_pool10_part_0193
    gPool8p10_pool10_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0196 : BasePool := (.node gPool8p10_pool10_part_0192
    gPool8p10_pool10_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0197 : BasePool := (.leaf ⟨((-2185, 7130, 6670), (-2530,
    -7015, 6670), (9430, -230, 3335)),
    2, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0198 : BasePool := (.leaf ⟨((-7047, 6090, 3654), (-3654,
    1305, -9222), (-6090, -7830, 1305)), 0, 2,
    22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0199 : BasePool := (.node gPool8p10_pool10_part_0197
    gPool8p10_pool10_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0200 : BasePool := (.leaf ⟨((-2185, -7682, 6026), (-6670,
    -3335, -6670), (7130, -5474, -4393)),
    3, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0201 : BasePool := (.leaf ⟨((-725, -8120, 5800), (-5800,
    5075, 6380), (-8120, -2900, -5075)), 1, 0,
    19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0202 : BasePool := (.node gPool8p10_pool10_part_0200
    gPool8p10_pool10_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0203 : BasePool := (.node gPool8p10_pool10_part_0199
    gPool8p10_pool10_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0204 : BasePool := (.node gPool8p10_pool10_part_0196
    gPool8p10_pool10_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0205 : BasePool := (.leaf ⟨((-3795, 8280, -4140), (-1656,
    3795, 9108), (9108,
    4140, -69)), 0, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0206 : BasePool := (.leaf ⟨((2985, -3870, 8730), (6930,
    -5415, -4770), (6570, 7470,
    1065)), 0, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0207 : BasePool := (.node gPool8p10_pool10_part_0205
    gPool8p10_pool10_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0208 : BasePool := (.leaf ⟨((4025, 5750, -7130), (8326,
    -5543, 230), (-3818, -6026,
    -7015)), 2, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0209 : BasePool := (.leaf ⟨((3795, -1656, 9108), (8280,
    -3795, -4140), (4140, 9108, -69)),
    0, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0210 : BasePool := (.node gPool8p10_pool10_part_0208
    gPool8p10_pool10_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0211 : BasePool := (.node gPool8p10_pool10_part_0207
    gPool8p10_pool10_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0212 : BasePool := (.leaf ⟨((-5075, -6380, 5800), (-4756,
    7685, 4292), (-7192, -580,
    -6931)), 1, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0213 : BasePool := (.leaf ⟨((6061, -7540, -2552), (5452,
    1595, 8236), (-5800, -6380,
    5075)), 3, 2, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0214 : BasePool := (.node gPool8p10_pool10_part_0212
    gPool8p10_pool10_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0215 : BasePool := (.leaf ⟨((7335, 1530, -6630), (-6630,
    -585, -7470), (-1530,
    9870, 585)), 0, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0216 : BasePool := (.leaf ⟨((-9913, 1334, 230), (-230,
    -3335, 9430), (1334, 9338,
    3335)), 1, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0217 : BasePool := (.node gPool8p10_pool10_part_0215
    gPool8p10_pool10_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0218 : BasePool := (.node gPool8p10_pool10_part_0214
    gPool8p10_pool10_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0219 : BasePool := (.node gPool8p10_pool10_part_0211
    gPool8p10_pool10_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0220 : BasePool := (.node gPool8p10_pool10_part_0204
    gPool8p10_pool10_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0221 : BasePool := (.leaf ⟨((4347, 4140, 8004), (-6900,
    7245, 0), (-5796, -5520, 6003)), 0, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0222 : BasePool := (.leaf ⟨((-8845, -2320, 4060), (-4640,
    3277,
    -8236), (580, -9164, -3973)), 2, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0223 : BasePool := (.node gPool8p10_pool10_part_0221
    gPool8p10_pool10_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0224 : BasePool := (.leaf ⟨((1495, -2990, -9430), (7774,
    -5543, 2990), (-6118, -7774, 1495)), 2, 1, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0225 : BasePool := (.leaf ⟨((1817, 9706, -1610), (-9430,
    2185,
    2530), (2806, 1058, 9545)), 4, 1, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0226 : BasePool := (.node gPool8p10_pool10_part_0224
    gPool8p10_pool10_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0227 : BasePool := (.node gPool8p10_pool10_part_0223
    gPool8p10_pool10_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0228 : BasePool := (.leaf ⟨((6615, 4470, -6030),
    (-1038, 8505, 5166), (7434, -2790, 6087)), 0, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0229 : BasePool := (.leaf ⟨((1035, 8280, -5520), (-9384,
    -1035, -3312), (-3312, 5520, 7659)), 0, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0230 : BasePool := (.node gPool8p10_pool10_part_0228
    gPool8p10_pool10_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0231 : BasePool := (.leaf ⟨((-5365, 6728, -5104),
    (8120, 5771, -928), (2320, -4640, -8555)), 1, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0232 : BasePool := (.leaf ⟨((1305, 7830, -6090), (4710,
    -5895, -6570), (-8730, -2010, -4455)), 0, 0, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0233 : BasePool := (.node gPool8p10_pool10_part_0231
    gPool8p10_pool10_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0234 : BasePool := (.node gPool8p10_pool10_part_0230
    gPool8p10_pool10_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0235 : BasePool := (.node gPool8p10_pool10_part_0227
    gPool8p10_pool10_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0236 : BasePool := (.leaf ⟨((-5555,
    -4880, -6740), (3520, 5965, -7220), (7540, -6380, -1595)), 1, 0, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0237 : BasePool := (.leaf ⟨((-8005,
    5900, -1100), (1100, 3245, 9400), (5900, 7400, -3245)), 2, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0238 : BasePool := (.node gPool8p10_pool10_part_0236
    gPool8p10_pool10_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0239 : BasePool := (.leaf ⟨((-4551,
    -8910, -18), (-8730, 4455, 2010), (-1782, 930, -9801)), 0, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0240 : BasePool := (.leaf ⟨((-2871, -522,
    9570), (9222, -2871, 2610), (2610, 9570, 1305)), 0, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0241 : BasePool := (.node gPool8p10_pool10_part_0239
    gPool8p10_pool10_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0242 : BasePool := (.node gPool8p10_pool10_part_0238
    gPool8p10_pool10_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0243 : BasePool := (.leaf ⟨((-5075, -2900, -8120), (812,
    -9541, 2900), (-8584, 812, 5075)), 1, 4, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0244 : BasePool := (.leaf ⟨((3703, -1610, 9154), (-4646,
    -8855, 322), (8050, -4370, -4025)), 1, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0245 : BasePool := (.node gPool8p10_pool10_part_0243
    gPool8p10_pool10_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0246 : BasePool := (.leaf ⟨((7405, -1880, 6460), (6520,
    -365, -7580), (1660, 9820, 955)), 1, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0247 : BasePool := (.leaf ⟨((-5755, -6700, 4700), (3700,
    2995, 8800), (-7300, 6800, 755)), 1, 0, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0248 : BasePool := (.node gPool8p10_pool10_part_0246
    gPool8p10_pool10_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0249 : BasePool := (.node gPool8p10_pool10_part_0245
    gPool8p10_pool10_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0250 : BasePool := (.node gPool8p10_pool10_part_0242
    gPool8p10_pool10_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0251 : BasePool := (.node gPool8p10_pool10_part_0235
    gPool8p10_pool10_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0252 : BasePool := (.node gPool8p10_pool10_part_0220
    gPool8p10_pool10_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0253 : BasePool := (.node gPool8p10_pool10_part_0189
    gPool8p10_pool10_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0254 : BasePool := (.node gPool8p10_pool10_part_0126
    gPool8p10_pool10_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0255 : BasePool := (.leaf ⟨((3725, -4000, 8380), (-4880,
    -8525, -1900),
    (7900, -3380, -5125)), 2, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0256 : BasePool := (.leaf ⟨((-9395, -3440, 20), (-640,
    1805,
    9820), (-3380,
    9220, -1915)), 2, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0257 : BasePool := (.node gPool8p10_pool10_part_0255
    gPool8p10_pool10_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0258 : BasePool := (.leaf ⟨((-245, 10000, 200), (2000,
    245,
    -9800), (-9800,
    -200, -2005)), 2, 0, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0259 : BasePool := (.leaf ⟨((1165, -580, -9920), (9820,
    1595, 1060), (1520, -9860,
    755)), 3, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0260 : BasePool := (.node gPool8p10_pool10_part_0258
    gPool8p10_pool10_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0261 : BasePool := (.node gPool8p10_pool10_part_0257
    gPool8p10_pool10_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0262 : BasePool := (.leaf ⟨((-1165, 9820, -1520), (580,
    1595, 9860), (9920,
    1060, -755)), 4, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0263 : BasePool := (.leaf ⟨((7675, 5300, 3620), (5620,
    -8275, 200), (3100, 1880,
    -9325)), 4, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0264 : BasePool := (.node gPool8p10_pool10_part_0262
    gPool8p10_pool10_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0265 : BasePool := (.leaf ⟨((5755, -1420, 8060), (8180,
    685,
    -5720), (260, 9880,
    1555)), 4, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0266 : BasePool := (.leaf ⟨((2439, -8898, 3870), (-7302,
    -4311, -5310), (6390, -1530,
    -7545)), 0, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0267 : BasePool := (.node gPool8p10_pool10_part_0265
    gPool8p10_pool10_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0268 : BasePool := (.node gPool8p10_pool10_part_0264
    gPool8p10_pool10_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0269 : BasePool := (.node gPool8p10_pool10_part_0261
    gPool8p10_pool10_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0270 : BasePool := (.leaf ⟨((5625, -4950, -6630), (-5454,
    -8247,
    1530), (-6222, 2754, -7335)), 0, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0271 : BasePool := (.leaf ⟨((-6201, -3090, -7218),
    (-4710,
    -5895,
    6570), (-6282, 7470, 2199)), 0, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0272 : BasePool := (.node gPool8p10_pool10_part_0270
    gPool8p10_pool10_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0273 : BasePool := (.leaf ⟨((7977, -5130, 3186), (-5886,
    -7785, 2202), (1350, -3630, -9225)), 0, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0274 : BasePool := (.leaf ⟨((-5625, -630, 8250), (7938,
    -3225,
    5166), (2334, 9450, 2313)), 0, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0275 : BasePool := (.node gPool8p10_pool10_part_0273
    gPool8p10_pool10_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0276 : BasePool := (.node gPool8p10_pool10_part_0272
    gPool8p10_pool10_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0277 : BasePool := (.leaf ⟨((1575, -9870, 450), (822,
    585, 9954), (-9846, -1530, 903)), 0, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0278 : BasePool := (.leaf ⟨((3255, -6030, -7290), (3078,
    -6615,
    6846), (-8946, -4470, -297)), 0, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0279 : BasePool := (.node gPool8p10_pool10_part_0277
    gPool8p10_pool10_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0280 : BasePool := (.leaf ⟨((5463, -1890, 8166), (6534,
    -5145, -5562), (5250, 8370, -1575)), 0, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0281 : BasePool := (.leaf ⟨((-7785, 5130, 3630), (3762,
    -825,
    9234), (5034, 8550, -1287)), 0, 3, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0282 : BasePool := (.node gPool8p10_pool10_part_0280
    gPool8p10_pool10_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0283 : BasePool := (.node gPool8p10_pool10_part_0279
    gPool8p10_pool10_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0284 : BasePool := (.node gPool8p10_pool10_part_0276
    gPool8p10_pool10_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0285 : BasePool := (.node gPool8p10_pool10_part_0269
    gPool8p10_pool10_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0286 : BasePool := (.leaf ⟨((-6345,
    -5790, -5130), (7734, -4887, -4050), (-162, -6534, 7575)), 0, 4, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0287 : BasePool := (.leaf ⟨((1305,
    9810, 1470), (-3654, -903, 9270), (9222, -1746, 3465)), 0, 4, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0288 : BasePool := (.node gPool8p10_pool10_part_0286
    gPool8p10_pool10_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0289 : BasePool := (.leaf ⟨((2295,
    8910, -3930), (7830, -4089, -4698), (-5790, -1998, -7911)), 0, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0290 : BasePool := (.leaf ⟨((-1305,
    -3654, 9222), (-9810, -903, -1746), (1470, -9270, -3465)), 0, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0291 : BasePool := (.node gPool8p10_pool10_part_0289
    gPool8p10_pool10_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0292 : BasePool := (.node gPool8p10_pool10_part_0288
    gPool8p10_pool10_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0293 : BasePool := (.leaf ⟨((-2745, -9570, -990), (8250,
    -2871, 4878), (-4950, 522, 8679)), 0, 6, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0294 : BasePool := (.leaf ⟨((4309, -6488, 6280), (3080,
    -5485, -7780), (8488, 5284, -365)), 1, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0295 : BasePool := (.node gPool8p10_pool10_part_0293
    gPool8p10_pool10_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0296 : BasePool := (.leaf ⟨((7379, 872, -6700), (-6040,
    -3595, -7120), (-3028, 9296, -2125)), 1, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0297 : BasePool := (.leaf ⟨((-5573, 7036, -4420), (-8236,
    -3973, 4060), (1100, 5900, 8005)), 2, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0298 : BasePool := (.node gPool8p10_pool10_part_0296
    gPool8p10_pool10_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0299 : BasePool := (.node gPool8p10_pool10_part_0295
    gPool8p10_pool10_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0300 : BasePool := (.node gPool8p10_pool10_part_0292
    gPool8p10_pool10_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0301 : BasePool := (.leaf ⟨((5365, 2320, 8120), (-3632,
    -8051, 4700), (7624, -5468, -3475)), 2, 1,
    15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0302 : BasePool := (.leaf ⟨((-4909, 7700, -4088), (812,
    5075, 8584), (8680, 3880, -3115)), 2, 3, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0303 : BasePool := (.node gPool8p10_pool10_part_0301
    gPool8p10_pool10_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0304 : BasePool := (.leaf ⟨((1555, -5720, 8060), (6136,
    6955, 3752), (-7748, 4360, 4589)), 2, 3, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0305 : BasePool := (.leaf ⟨((595, -4760, 8780), (-8680,
    -4597, -1904), (4940, -7504, -4403)), 2, 6, 8,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0306 : BasePool := (.node gPool8p10_pool10_part_0304
    gPool8p10_pool10_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0307 : BasePool := (.node gPool8p10_pool10_part_0303
    gPool8p10_pool10_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0308 : BasePool := (.leaf ⟨((-1925, -7948, 5764), (4700,
    4411, 7652), (-8620, 4180, 2885)),
    3, 6, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0309 : BasePool := (.leaf ⟨((757, -4624, 8840), (4624,
    -7693, -4420), (8840, 4420, 1555)), 4, 1,
    14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0310 : BasePool := (.node gPool8p10_pool10_part_0308
    gPool8p10_pool10_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0311 : BasePool := (.leaf ⟨((-4019, 4820, -7792), (8492,
    -1235, -5144), (-3440, -8680, -3595)),
    4, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0312 : BasePool := (.leaf ⟨((-3205, 2020, -9260), (7220,
    6853, -1004), (6140, -7004, -3653)), 4, 6,
    14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0313 : BasePool := (.node gPool8p10_pool10_part_0311
    gPool8p10_pool10_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0314 : BasePool := (.node gPool8p10_pool10_part_0310
    gPool8p10_pool10_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0315 : BasePool := (.node gPool8p10_pool10_part_0307
    gPool8p10_pool10_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0316 : BasePool := (.node gPool8p10_pool10_part_0300
    gPool8p10_pool10_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0317 : BasePool := (.node gPool8p10_pool10_part_0285
    gPool8p10_pool10_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0318 : BasePool := (.leaf ⟨((-245, 200, -10000), (4280,
    9043,
    76), (9040, -4276, -307)), 4, 6, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0319 : BasePool := (.leaf ⟨((-7337, -6670, -1334), (1334,
    -3335, 9338),
    (-6670, 6670, 3335)), 3, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0320 : BasePool := (.node gPool8p10_pool10_part_0318
    gPool8p10_pool10_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0321 : BasePool := (.leaf ⟨((1035, -8280, -5520), (-8280,
    -3795,
    4140), (-5520, 4140, -7245)), 0, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0322 : BasePool := (.leaf ⟨((-7245, -4140, -5520),
    (-4140,
    -3795,
    8280), (-5520, 8280, 1035)), 0, 0, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0323 : BasePool := (.node gPool8p10_pool10_part_0321
    gPool8p10_pool10_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0324 : BasePool := (.node gPool8p10_pool10_part_0320
    gPool8p10_pool10_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0325 : BasePool := (.leaf ⟨((-8845, 4060, -2320),
    (-4060, -4205, 8120), (2320, 8120, 5365)), 3, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0326 : BasePool := (.leaf ⟨((-5075, -8120, -2900),
    (5800, -725, -8120), (6380, -5800, 5075)), 1, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0327 : BasePool := (.node gPool8p10_pool10_part_0325
    gPool8p10_pool10_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0328 : BasePool := (.leaf ⟨((1305, -9570, 2610),
    (2610, 2871, 9222), (-9570, -522, 2871)), 0, 6, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0329 : BasePool := (.leaf ⟨((-3277, -2320, -9164),
    (-4640, 8845, -580), (8236, 4060, -3973)), 2, 3, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0330 : BasePool := (.node gPool8p10_pool10_part_0328
    gPool8p10_pool10_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0331 : BasePool := (.node gPool8p10_pool10_part_0327
    gPool8p10_pool10_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0332 : BasePool := (.node gPool8p10_pool10_part_0324
    gPool8p10_pool10_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0333 : BasePool := (.leaf ⟨((4205, 8120, 4060), (1624,
    -5075, 8468), (8932, -2900, -3451)), 2, 3, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0334 : BasePool := (.leaf ⟨((3795, 4140, 8280), (4140,
    -8763, 2484), (8280, 2484, -5037)), 0, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0335 : BasePool := (.node gPool8p10_pool10_part_0333
    gPool8p10_pool10_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0336 : BasePool := (.leaf ⟨((-3255, 4050, 8550), (4050,
    -7575, 5130), (8550, 5130, 825)), 0, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0337 : BasePool := (.leaf ⟨((-5589, 8280, -552), (-552,
    -1035, -9936), (-8280, -5520, 1035)), 0, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0338 : BasePool := (.node gPool8p10_pool10_part_0336
    gPool8p10_pool10_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0339 : BasePool := (.node gPool8p10_pool10_part_0335
    gPool8p10_pool10_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0340 : BasePool := (.leaf ⟨((-7659, 5520, 3312), (3312,
    -1035, 9384), (5520, 8280, -1035)), 0, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0341 : BasePool := (.leaf ⟨((5771, 6728, 4640), (-8120,
    5365, 2320), (-928, -5104, 8555)), 1, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0342 : BasePool := (.node gPool8p10_pool10_part_0340
    gPool8p10_pool10_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0343 : BasePool := (.leaf ⟨((1305, 9870, -990), (-2610,
    1305, 9570), (9570, -990, 2745)), 0, 0, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0344 : BasePool := (.leaf ⟨((5911, 598, 8050), (7498,
    3289,
    -5750), (-2990, 9430, 1495)), 1, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0345 : BasePool := (.node gPool8p10_pool10_part_0343
    gPool8p10_pool10_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0346 : BasePool := (.node gPool8p10_pool10_part_0342
    gPool8p10_pool10_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0347 : BasePool := (.node gPool8p10_pool10_part_0339
    gPool8p10_pool10_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0348 : BasePool := (.node gPool8p10_pool10_part_0332
    gPool8p10_pool10_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0349 : BasePool := (.leaf ⟨((5655, -6786, -4698), (2610,
    6873, -6786), (7830, 2610, 5655)), 0, 5,
    23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0350 : BasePool := (.leaf ⟨((-7015, 7130, -230), (6854,
    6647, -2990), (-1978, -2254, -9545)), 2, 1, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0351 : BasePool := (.node gPool8p10_pool10_part_0349
    gPool8p10_pool10_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0352 : BasePool := (.leaf ⟨((3289, 8602, -3910), (-8602,
    4439, 2530), (3910, 2530, 8855)), 2, 1, 0,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0353 : BasePool := (.leaf ⟨((-5911, 7498, 2990), (598,
    -3289, 9430), (8050, 5750, 1495)), 3, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0354 : BasePool := (.node gPool8p10_pool10_part_0352
    gPool8p10_pool10_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0355 : BasePool := (.node gPool8p10_pool10_part_0351
    gPool8p10_pool10_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0356 : BasePool := (.leaf ⟨((-5075, -2900, -8120), (6380,
    5075, -5800), (5800, -8120, -725)), 1, 0,
    21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0357 : BasePool := (.leaf ⟨((1595, 9860, -580), (-9628,
    1421, -2320), (-2204, 928, 9715)), 1, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0358 : BasePool := (.node gPool8p10_pool10_part_0356
    gPool8p10_pool10_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0359 : BasePool := (.leaf ⟨((-4147, -6380, -6496), (7540,
    1595, -6380), (5104, -7540, 4147)), 3, 2, 22,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0360 : BasePool := (.leaf ⟨((1305, -6090, 7830), (8730,
    4455, 2010), (-4710, 6570, 5895)), 0, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0361 : BasePool := (.node gPool8p10_pool10_part_0359
    gPool8p10_pool10_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0362 : BasePool := (.node gPool8p10_pool10_part_0358
    gPool8p10_pool10_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0363 : BasePool := (.node gPool8p10_pool10_part_0355
    gPool8p10_pool10_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0364 : BasePool := (.leaf ⟨((1305, 2610, -9570), (-1470,
    -9495, -2790), (-9810, 1770,
    -855)), 0, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0365 : BasePool := (.leaf ⟨((-5625, 4950, 6630), (8250,
    2745, 4950), (630, 8250, -5625)),
    0, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0366 : BasePool := (.node gPool8p10_pool10_part_0364
    gPool8p10_pool10_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0367 : BasePool := (.leaf ⟨((3225, 630, 9450), (630,
    -9975,
    450), (9450, 450, -3255)), 0,
    0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0368 : BasePool := (.leaf ⟨((1495, -230, 9890), (-9338,
    -3335, 1334), (3266, -9430, -713)), 2, 3, 0,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0369 : BasePool := (.node gPool8p10_pool10_part_0367
    gPool8p10_pool10_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0370 : BasePool := (.node gPool8p10_pool10_part_0366
    gPool8p10_pool10_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0371 : BasePool := (.leaf ⟨((1555, -8840, -4420), (-8840,
    -3245, 3380), (-4420, 3380,
    -8315)), 2, 0, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0372 : BasePool := (.leaf ⟨((-595, 3980, 9160), (-8780,
    4165, -2380), (-4760, -8180,
    3245)), 2, 0, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0373 : BasePool := (.node gPool8p10_pool10_part_0371
    gPool8p10_pool10_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0374 : BasePool := (.leaf ⟨((4205, 8932, -1624), (-4060,
    3451, 8468), (8120, -2900,
    5075)), 3, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0375 : BasePool := (.leaf ⟨((-2745, 9570, -990), (-990,
    -1305, -9870), (-9570, -2610,
    1305)), 0, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0376 : BasePool := (.node gPool8p10_pool10_part_0374
    gPool8p10_pool10_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0377 : BasePool := (.node gPool8p10_pool10_part_0373
    gPool8p10_pool10_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0378 : BasePool := (.node gPool8p10_pool10_part_0370
    gPool8p10_pool10_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0379 : BasePool := (.node gPool8p10_pool10_part_0363
    gPool8p10_pool10_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0380 : BasePool := (.node gPool8p10_pool10_part_0348
    gPool8p10_pool10_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0381 : BasePool := (.node gPool8p10_pool10_part_0317
    gPool8p10_pool10_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0382 : BasePool := (.leaf ⟨((3465, 1470,
    9270), (6930, -7065, -1470), (6330, 6930, -3465)), 0, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0383 : BasePool := (.leaf ⟨((7335, 5130, 4470),
    (-1770, 7785, -6030), (-6570, 3630, 6615)), 0, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0384 : BasePool := (.node gPool8p10_pool10_part_0382
    gPool8p10_pool10_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0385 : BasePool := (.leaf ⟨((-5625, -4950,
    -6630), (-8250, 2745, 4950), (-630, 8250, -5625)), 0, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0386 : BasePool := (.leaf ⟨((8775, -3870,
    -2850), (3630, 9225, -1350), (3150, 150, 9495)), 0, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0387 : BasePool := (.node gPool8p10_pool10_part_0385
    gPool8p10_pool10_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0388 : BasePool := (.node gPool8p10_pool10_part_0384
    gPool8p10_pool10_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0389 : BasePool := (.leaf ⟨((825,
    -8550, -5130), (-8550, -3255, 4050), (-5130, 4050, -7575)), 0, 0, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0390 : BasePool := (.leaf ⟨((-1525,
    -400, -9880), (4880, -8725, -400), (-8600, -4880, 1525)), 1, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0391 : BasePool := (.node gPool8p10_pool10_part_0389
    gPool8p10_pool10_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0392 : BasePool := (.leaf ⟨((5075,
    7700, 3880), (6380, -325, -7700), (-5800, 6380, -5075)), 2, 0, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0393 : BasePool := (.leaf ⟨((-2885, -20,
    -9580), (4180, -9005, -1240), (-8620, -4360, 2605)), 2, 0, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0394 : BasePool := (.node gPool8p10_pool10_part_0392
    gPool8p10_pool10_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0395 : BasePool := (.node gPool8p10_pool10_part_0391
    gPool8p10_pool10_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0396 : BasePool := (.node gPool8p10_pool10_part_0388
    gPool8p10_pool10_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0397 : BasePool := (.leaf ⟨((6955, -1960, -6920), (4840,
    -5845, 6520), (-5320, -7880, -3115)), 3, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0398 : BasePool := (.leaf ⟨((-5845, 40, 8120), (3160,
    -9205,
    2320), (7480, 3920, 5365)), 3, 0, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0399 : BasePool := (.node gPool8p10_pool10_part_0397
    gPool8p10_pool10_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0400 : BasePool := (.leaf ⟨((6635, 5680, 4880), (7120,
    -6805, -1760), (2320, 4640, -8555)), 3, 0, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0401 : BasePool := (.leaf ⟨((-6125, -700, -7880), (-5380,
    7675, 3500), (5800, 6380, -5075)), 3, 0, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0402 : BasePool := (.node gPool8p10_pool10_part_0400
    gPool8p10_pool10_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0403 : BasePool := (.node gPool8p10_pool10_part_0399
    gPool8p10_pool10_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0404 : BasePool := (.leaf ⟨((-903, 9846, -1530), (-450,
    -1575, -9870), (-9954, -822, 585)), 0, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0405 : BasePool := (.leaf ⟨((-5193, 1026, 8490), (8550,
    825,
    5130), (-174, 9918, -1305)), 0, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0406 : BasePool := (.node gPool8p10_pool10_part_0404
    gPool8p10_pool10_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0407 : BasePool := (.leaf ⟨((-2295, -3930, -8910),
    (-9138,
    -2295, 3366), (-3366, 8910, -3063)), 0, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0408 : BasePool := (.leaf ⟨((5625, -6630, -4950), (-6222,
    -7335, 2754), (-5454, 1530, -8247)), 0, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0409 : BasePool := (.node gPool8p10_pool10_part_0407
    gPool8p10_pool10_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0410 : BasePool := (.node gPool8p10_pool10_part_0406
    gPool8p10_pool10_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0411 : BasePool := (.node gPool8p10_pool10_part_0403
    gPool8p10_pool10_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0412 : BasePool := (.node gPool8p10_pool10_part_0396
    gPool8p10_pool10_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0413 : BasePool := (.leaf ⟨((1065, 8730, 4770), (9918,
    -1305, 174), (774, 4710,
    -8793)), 0, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0414 : BasePool := (.leaf ⟨((-8775, 3630, 3150), (-4602,
    -4455, -7686), (-1386, -8190,
    5577)), 0, 2, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0415 : BasePool := (.node gPool8p10_pool10_part_0413
    gPool8p10_pool10_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0416 : BasePool := (.leaf ⟨((6009, 7938, -990), (1638,
    -9,
    9870), (7830, -6090,
    -1305)), 0, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0417 : BasePool := (.leaf ⟨((-4455, 1602, 8814), (8730,
    2985, 3870), (-2010, 9414,
    -2727)), 0, 6, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0418 : BasePool := (.node gPool8p10_pool10_part_0416
    gPool8p10_pool10_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0419 : BasePool := (.node gPool8p10_pool10_part_0415
    gPool8p10_pool10_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0420 : BasePool := (.leaf ⟨((3255, 6282, 7074), (8370,
    1575,
    -5250),
    (-4410, 7626, -4743)), 0, 6, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0421 : BasePool := (.leaf ⟨((-6035, 7720, 2020), (-6712,
    -3541, -6520),
    (-4316, -5288, 7315)), 1, 1, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0422 : BasePool := (.node gPool8p10_pool10_part_0420
    gPool8p10_pool10_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0423 : BasePool := (.leaf ⟨((8627, -3664, 3500), (2864,
    9227,
    2600), (-4180, -1240, 9005)), 1, 1, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0424 : BasePool := (.leaf ⟨((3605, -2320, -9040), (9040,
    3277,
    2764), (2320, -9164, 3277)), 1, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0425 : BasePool := (.node gPool8p10_pool10_part_0423
    gPool8p10_pool10_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0426 : BasePool := (.node gPool8p10_pool10_part_0422
    gPool8p10_pool10_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0427 : BasePool := (.node gPool8p10_pool10_part_0419
    gPool8p10_pool10_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0428 : BasePool := (.leaf ⟨((3541, 3688,
    8600), (-9160, 3245, 2380), (-1912, -8716, 4525)), 2, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0429 : BasePool := (.leaf ⟨((-1165, 1520, 9820),
    (5488, 8341, -640), (-8284, 5312, -1805)), 2, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0430 : BasePool := (.node gPool8p10_pool10_part_0428
    gPool8p10_pool10_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0431 : BasePool := (.leaf ⟨((2363, 9716, 340),
    (-9316, 2363, -2780), (-2780, 340, 9605)), 2, 4, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0432 : BasePool := (.leaf ⟨((-1229, -7328, -6700),
    (-1760, 6805, -7120), (9772, 304, -2125)), 2, 4, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0433 : BasePool := (.node gPool8p10_pool10_part_0431
    gPool8p10_pool10_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0434 : BasePool := (.node gPool8p10_pool10_part_0430
    gPool8p10_pool10_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0435 : BasePool := (.leaf ⟨((-6805,
    4640, 5680), (4640, -3277, 8236), (5680, 8236, 77)), 2, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0436 : BasePool := (.leaf ⟨((4165, -6820,
    -6020), (4468, 7301, -5180), (7924, -532, 6085)), 3, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0437 : BasePool := (.node gPool8p10_pool10_part_0435
    gPool8p10_pool10_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0438 : BasePool := (.leaf ⟨((3605, -7280,
    5840), (5840, 6643, 4676), (-7280, 1724, 6643)), 3, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0439 : BasePool := (.leaf ⟨((6355, -2488, -7316),
    (-6040, 4309, -6712), (4820, 8680, 1235)), 3, 6, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0440 : BasePool := (.node gPool8p10_pool10_part_0438
    gPool8p10_pool10_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0441 : BasePool := (.node gPool8p10_pool10_part_0437
    gPool8p10_pool10_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0442 : BasePool := (.node gPool8p10_pool10_part_0434
    gPool8p10_pool10_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0443 : BasePool := (.node gPool8p10_pool10_part_0427
    gPool8p10_pool10_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0444 : BasePool := (.node gPool8p10_pool10_part_0412
    gPool8p10_pool10_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0445 : BasePool := (.leaf ⟨((7245, -1932, -6624), (-4140,
    -8901, -1932), (-5520, 4140, -7245)), 0, 6, 0,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0446 : BasePool := (.leaf ⟨((1495, 230, 9890), (2990,
    -9545,
    -230), (9430, 2990, -1495)), 4, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0447 : BasePool := (.node gPool8p10_pool10_part_0445
    gPool8p10_pool10_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0448 : BasePool := (.leaf ⟨((69, -9108, -4140), (4140,
    3795,
    -8280), (9108, -1656, 3795)), 0, 1, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0449 : BasePool := (.leaf ⟨((-6615, -4470, 6030), (-6570,
    7335, -1770), (-3630, -5130, -7785)), 0, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0450 : BasePool := (.node gPool8p10_pool10_part_0448
    gPool8p10_pool10_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0451 : BasePool := (.node gPool8p10_pool10_part_0447
    gPool8p10_pool10_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0452 : BasePool := (.leaf ⟨((-5589, -552, 8280), (-8280,
    1035, -5520), (-552, -9936, -1035)), 0, 1,
    0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0453 : BasePool := (.leaf ⟨((-1035, 552, -9936), (-8280,
    -5589, 552), (-5520, 8280, 1035)), 0, 6, 0,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0454 : BasePool := (.node gPool8p10_pool10_part_0452
    gPool8p10_pool10_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0455 : BasePool := (.leaf ⟨((1495, -2990, 9430), (7774,
    -5543, -2990), (6118, 7774, 1495)), 1, 1, 0,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0456 : BasePool := (.leaf ⟨((1305, 6090, -7830), (-8730,
    4455, 2010), (4710, 6570, 5895)), 0, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0457 : BasePool := (.node gPool8p10_pool10_part_0455
    gPool8p10_pool10_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0458 : BasePool := (.node gPool8p10_pool10_part_0454
    gPool8p10_pool10_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0459 : BasePool := (.node gPool8p10_pool10_part_0451
    gPool8p10_pool10_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0460 : BasePool := (.leaf ⟨((6345, 630, -7710), (2010,
    9495,
    2430), (7470, -3090, 5895)), 0,
    0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0461 : BasePool := (.leaf ⟨((7337, -3634, -5750), (6670,
    2185, 7130), (-1334, -9062, 4025)), 2, 1, 0,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0462 : BasePool := (.node gPool8p10_pool10_part_0460
    gPool8p10_pool10_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0463 : BasePool := (.leaf ⟨((-873, 9786, 1890), (9870,
    585,
    1530), (1386, 1998, -9705)), 0, 1, 15,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0464 : BasePool := (.leaf ⟨((8555, -4640, -2320), (4640,
    8845, -580), (2320, -580, 9715)), 3, 0, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0465 : BasePool := (.node gPool8p10_pool10_part_0463
    gPool8p10_pool10_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0466 : BasePool := (.node gPool8p10_pool10_part_0462
    gPool8p10_pool10_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0467 : BasePool := (.leaf ⟨((-3255, -7830, -5310), (7290,
    -5655, 3870), (-6030, -2610, 7545)), 0,
    0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0468 : BasePool := (.leaf ⟨((-5145, 3510, -7830), (7830,
    5655, -2610), (3510, -7470, -5655)), 0, 0, 19,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0469 : BasePool := (.node gPool8p10_pool10_part_0467
    gPool8p10_pool10_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0470 : BasePool := (.leaf ⟨((-5895, -2010, -7830), (6570,
    4455, -6090), (4710, -8730, -1305)), 0, 0,
    22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0471 : BasePool := (.leaf ⟨((-6345, 5790, 5130), (-4770,
    2295, -8490), (-6090, -7830, 1305)), 0, 0, 22,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0472 : BasePool := (.node gPool8p10_pool10_part_0470
    gPool8p10_pool10_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0473 : BasePool := (.node gPool8p10_pool10_part_0469
    gPool8p10_pool10_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0474 : BasePool := (.node gPool8p10_pool10_part_0466
    gPool8p10_pool10_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0475 : BasePool := (.node gPool8p10_pool10_part_0459
    gPool8p10_pool10_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0476 : BasePool := (.leaf ⟨((7785, -1770, -6030), (5130,
    7335, 4470), (3630,
    -6570, 6615)), 0, 0, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0477 : BasePool := (.leaf ⟨((-1715, 4480, -8780), (2320,
    8845, 4060), (9580, -1340,
    -2555)), 1, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0478 : BasePool := (.node gPool8p10_pool10_part_0476
    gPool8p10_pool10_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0479 : BasePool := (.leaf ⟨((-8845, 580, 4640), (2780,
    8635,
    4220), (-3760, 5020,
    -7795)), 3, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0480 : BasePool := (.leaf ⟨((-965, -5380, -8380), (-4220,
    -7405, 5240), (-9020, 4040,
    -1555)), 4, 0, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0481 : BasePool := (.node gPool8p10_pool10_part_0479
    gPool8p10_pool10_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0482 : BasePool := (.node gPool8p10_pool10_part_0478
    gPool8p10_pool10_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0483 : BasePool := (.leaf ⟨((9705, 90, 2430), (-594,
    9783,
    2010), (-2358,
    -2094, 9495)), 0, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0484 : BasePool := (.leaf ⟨((-3063, -6534, -6930),
    (-6930,
    -3465, 6330), (-6534,
    6738, -3465)), 0, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0485 : BasePool := (.node gPool8p10_pool10_part_0483
    gPool8p10_pool10_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0486 : BasePool := (.leaf ⟨((825, -5130, 8550), (-9918,
    -1305, 174), (1026,
    -8490, -5193)), 0, 3, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0487 : BasePool := (.leaf ⟨((-7379, -1772, 6520), (-6740,
    2605, -6920), (-472,
    -9496, -3115)), 1, 1, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0488 : BasePool := (.node gPool8p10_pool10_part_0486
    gPool8p10_pool10_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0489 : BasePool := (.node gPool8p10_pool10_part_0485
    gPool8p10_pool10_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0490 : BasePool := (.node gPool8p10_pool10_part_0482
    gPool8p10_pool10_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0491 : BasePool := (.leaf ⟨((5965, 76, 8032), (-7220,
    4435, 5320), (-3520, -8968, 2699)), 1, 6, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0492 : BasePool := (.leaf ⟨((5125, 1900, -8380), (4292,
    -9019,
    580), (-7444, -3892, -5435)), 2, 1, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0493 : BasePool := (.node gPool8p10_pool10_part_0491
    gPool8p10_pool10_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0494 : BasePool := (.leaf ⟨((-5965, 7220, 3520), (-76,
    -4435, 8968), (8032, 5320, 2699)), 2, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0495 : BasePool := (.leaf ⟨((9019, -1708, -3980), (-580,
    8635,
    -5020), (4292, 4756, 7685)), 3, 1, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0496 : BasePool := (.node gPool8p10_pool10_part_0494
    gPool8p10_pool10_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0497 : BasePool := (.node gPool8p10_pool10_part_0493
    gPool8p10_pool10_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0498 : BasePool := (.leaf ⟨((2539, -8848, -3920),
    (3920, -2765, 8780), (-8848, -3764, 2765)), 3, 1, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0499 : BasePool := (.leaf ⟨((-6523, 580, -7564),
    (-7540, -1595, 6380), (-836, 9860, 1477)), 3, 2, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0500 : BasePool := (.node gPool8p10_pool10_part_0498
    gPool8p10_pool10_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0501 : BasePool := (.leaf ⟨((-6443, 680, 7624),
    (7480, -1555, 6460), (1624, 9860, 493)), 3, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0502 : BasePool := (.leaf ⟨((-4045, -6128, -6796),
    (-9040, 3829, 1928), (1420, 6920, -7085)), 3, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0503 : BasePool := (.node gPool8p10_pool10_part_0501
    gPool8p10_pool10_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0504 : BasePool := (.node gPool8p10_pool10_part_0500
    gPool8p10_pool10_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0505 : BasePool := (.node gPool8p10_pool10_part_0497
    gPool8p10_pool10_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0506 : BasePool := (.node gPool8p10_pool10_part_0490
    gPool8p10_pool10_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0507 : BasePool := (.node gPool8p10_pool10_part_0475
    gPool8p10_pool10_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0508 : BasePool := (.node gPool8p10_pool10_part_0444
    gPool8p10_pool10_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0509 : BasePool := (.node gPool8p10_pool10_part_0381
    gPool8p10_pool10_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p10_pool10_part_0510 : BasePool := (.node gPool8p10_pool10_part_0254
    gPool8p10_pool10_part_0509)

/-- Generated certificate root. -/
noncomputable def pool10 : BasePool := gPool8p10_pool10_part_0510

theorem pool10_ok : poolValid 23 29 dirs23 dirs29 pool10 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
