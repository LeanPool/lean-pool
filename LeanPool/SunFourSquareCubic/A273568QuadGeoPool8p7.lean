/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p7 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool7` for the quad geo pool8p7 case. -/
noncomputable abbrev gPool8p7_pool7_part_0000 : BasePool := (.leaf ⟨((5895, -7470, -3090), (7710,
    6345, -630), (2430, -2010, 9495)), 0, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0001 : BasePool := (.leaf ⟨((-6345, -5790, -5130), (4770,
    2295,
    -8490), (6090, -7830, 1305)), 0, 0, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0002 : BasePool := (.node gPool8p7_pool7_part_0000
    gPool8p7_pool7_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0003 : BasePool := (.leaf ⟨((7305, -2430, -6390), (1890,
    9705, -1530), (6570, -90, 7545)), 0, 0, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0004 : BasePool := (.leaf ⟨((6615, 3630, -6570), (-6030,
    7785,
    -1770), (4470, 5130, 7335)), 0, 0, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0005 : BasePool := (.node gPool8p7_pool7_part_0003
    gPool8p7_pool7_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0006 : BasePool := (.node gPool8p7_pool7_part_0002
    gPool8p7_pool7_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0007 : BasePool := (.leaf ⟨((-9605, 340, -2780),
    (1940, -6355, -7480), (-2020, -7720, 6035)), 1, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0008 : BasePool := (.leaf ⟨((7315, 280, 6820), (-6520,
    3245, 6860), (-2020, -9460, 2555)), 1, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0009 : BasePool := (.node gPool8p7_pool7_part_0007
    gPool8p7_pool7_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0010 : BasePool := (.leaf ⟨((3115, -1880, -9320),
    (3880, 9205, -560), (8680, -3440, 3595)), 1, 0, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0011 : BasePool := (.leaf ⟨((4595, -8380, -2960),
    (-7580, -5435, 3620), (-4640, 580, -8845)), 2, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0012 : BasePool := (.node gPool8p7_pool7_part_0010
    gPool8p7_pool7_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0013 : BasePool := (.node gPool8p7_pool7_part_0009
    gPool8p7_pool7_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0014 : BasePool := (.node gPool8p7_pool7_part_0006
    gPool8p7_pool7_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0015 : BasePool := (.leaf ⟨((-5555, -3920, 7340), (-8320,
    2765, -4820), (-140, -8780, -4795)), 2, 0, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0016 : BasePool := (.leaf ⟨((8845, 4480, 1340), (-2320,
    1715,
    9580), (4060, -8780, 2555)), 2, 0, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0017 : BasePool := (.node gPool8p7_pool7_part_0015
    gPool8p7_pool7_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0018 : BasePool := (.leaf ⟨((3835, -620, -9220), (-8980,
    -2605, -3560), (-2180, 9640, -1555)), 2, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0019 : BasePool := (.leaf ⟨((5075, 8120, -2900), (-200,
    3475,
    9380), (8620, -4700, 1925)), 2, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0020 : BasePool := (.node gPool8p7_pool7_part_0018
    gPool8p7_pool7_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0021 : BasePool := (.node gPool8p7_pool7_part_0017
    gPool8p7_pool7_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0022 : BasePool := (.leaf ⟨((9845, 1280, 1240), (1280,
    -235,
    -9920), (-1240, 9920, -395)), 2, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0023 : BasePool := (.leaf ⟨((6635, -5680, -4880), (-7120,
    -6805, -1760), (-2320, 4640, -8555)), 2, 0, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0024 : BasePool := (.node gPool8p7_pool7_part_0022
    gPool8p7_pool7_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0025 : BasePool := (.leaf ⟨((-8555, -1520, -4960), (-2320,
    -7435, 6280), (-4640, 6520, 6005)), 2, 0, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0026 : BasePool := (.leaf ⟨((-9205, -40, -3920), (3160,
    5845,
    -7480), (2320, -8120, -5365)), 2, 0, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0027 : BasePool := (.node gPool8p7_pool7_part_0025
    gPool8p7_pool7_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0028 : BasePool := (.node gPool8p7_pool7_part_0024
    gPool8p7_pool7_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0029 : BasePool := (.node gPool8p7_pool7_part_0021
    gPool8p7_pool7_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0030 : BasePool := (.node gPool8p7_pool7_part_0014
    gPool8p7_pool7_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0031 : BasePool := (.leaf ⟨((7885, 2380, -5680), (-980,
    9595,
    2660), (6080, -1540,
    7795)), 2, 0, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0032 : BasePool := (.leaf ⟨((7955, -5180, -3160), (6020,
    6085,
    5180), (-760, -6020,
    7955)), 3, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0033 : BasePool := (.node gPool8p7_pool7_part_0031
    gPool8p7_pool7_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0034 : BasePool := (.leaf ⟨((7085, 5620, 4280), (1420,
    4805,
    -8660), (-6920, 6740,
    2605)), 3, 0, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0035 : BasePool := (.leaf ⟨((-9715, 580, 2320), (1180,
    9605,
    2540), (-2080, 2740, -9395)),
    4, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0036 : BasePool := (.node gPool8p7_pool7_part_0034
    gPool8p7_pool7_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0037 : BasePool := (.node gPool8p7_pool7_part_0033
    gPool8p7_pool7_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0038 : BasePool := (.leaf ⟨((5845, -1960, 7880), (-4840,
    6955,
    5320), (-6520,
    -6920, 3115)), 4, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0039 : BasePool := (.leaf ⟨((-8645, 1460, 4820), (4940,
    595,
    8680), (980, 9880,
    -1235)), 4, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0040 : BasePool := (.node gPool8p7_pool7_part_0038
    gPool8p7_pool7_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0041 : BasePool := (.leaf ⟨((5607, -450, 8274), (774, 9975,
    18), (-8250, 630,
    5625)), 0, 3, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0042 : BasePool := (.leaf ⟨((-2439, -9198, 3090), (-9702,
    2361, -630), (-150, -3150,
    -9495)), 0, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0043 : BasePool := (.node gPool8p7_pool7_part_0041
    gPool8p7_pool7_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0044 : BasePool := (.node gPool8p7_pool7_part_0040
    gPool8p7_pool7_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0045 : BasePool := (.node gPool8p7_pool7_part_0037
    gPool8p7_pool7_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0046 : BasePool := (.leaf ⟨((8505, -2790, -4470), (-5166,
    -6087,
    -6030), (-1038, 7434, -6615)), 0, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0047 : BasePool := (.leaf ⟨((1575, 5250, -8370), (8166,
    -5463,
    -1890), (-5562, -6534, -5145)), 0, 4, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0048 : BasePool := (.node gPool8p7_pool7_part_0046
    gPool8p7_pool7_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0049 : BasePool := (.leaf ⟨((-2871, 8478, -4470), (522,
    -4521, -8910), (-9570, -2790, 855)), 0, 4, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0050 : BasePool := (.leaf ⟨((-6345, -7734, -162), (5790,
    -4887, 6534), (-5130, 4050, 7575)), 0, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0051 : BasePool := (.node gPool8p7_pool7_part_0049
    gPool8p7_pool7_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0052 : BasePool := (.node gPool8p7_pool7_part_0048
    gPool8p7_pool7_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0053 : BasePool := (.leaf ⟨((7545, -90, -6570),
    (-6030, 3879, -6978), (2610, 9222, 2871)), 0, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0054 : BasePool := (.leaf ⟨((-2985, -4662, 8334), (6930,
    -7065, -1470), (6570, 5334, 5337)), 0, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0055 : BasePool := (.node gPool8p7_pool7_part_0053
    gPool8p7_pool7_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0056 : BasePool := (.leaf ⟨((-7785, 5886, -2202),
    (5130, 7977, 3186), (3630, 1350, -9225)), 0, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0057 : BasePool := (.leaf ⟨((-1305, -3654, -9222), (990,
    -9303, 3546), (-9870, -450, 1575)), 0, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0058 : BasePool := (.node gPool8p7_pool7_part_0056
    gPool8p7_pool7_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0059 : BasePool := (.node gPool8p7_pool7_part_0055
    gPool8p7_pool7_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0060 : BasePool := (.node gPool8p7_pool7_part_0052
    gPool8p7_pool7_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0061 : BasePool := (.node gPool8p7_pool7_part_0045
    gPool8p7_pool7_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0062 : BasePool := (.node gPool8p7_pool7_part_0030
    gPool8p7_pool7_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0063 : BasePool := (.leaf ⟨((-2295, 9486, 2202), (2790,
    -1527,
    9486), (9330, 2790, -2295)), 0, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0064 : BasePool := (.leaf ⟨((-1065, 9738, -2034), (4770,
    2295,
    8490), (8730, -66, -4887)), 0, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0065 : BasePool := (.node gPool8p7_pool7_part_0063
    gPool8p7_pool7_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0066 : BasePool := (.leaf ⟨((7065, -2982, 6426), (1470,
    9495,
    2790), (-6930, -1026, 7143)), 0, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0067 : BasePool := (.leaf ⟨((-7545, 2610, -6030), (6570,
    2871,
    -6978), (-90, -9222, -3879)), 0, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0068 : BasePool := (.node gPool8p7_pool7_part_0066
    gPool8p7_pool7_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0069 : BasePool := (.node gPool8p7_pool7_part_0065
    gPool8p7_pool7_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0070 : BasePool := (.leaf ⟨((-6345, 2010, 7470), (630,
    -9495,
    3090), (7710, 2430, 5895)), 0, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0071 : BasePool := (.leaf ⟨((-5895, 4710, 6570), (7830,
    1305,
    6090), (2010, 8730, -4455)), 0, 0, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0072 : BasePool := (.node gPool8p7_pool7_part_0070
    gPool8p7_pool7_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0073 : BasePool := (.leaf ⟨((7335, 1770, -6570), (5130,
    -7785,
    3630), (-4470, -6030, -6615)), 0, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0074 : BasePool := (.leaf ⟨((-5655, -3870, -7290), (2610,
    7545, -6030), (7830, -5310, -3255)), 0, 0, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0075 : BasePool := (.node gPool8p7_pool7_part_0073
    gPool8p7_pool7_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0076 : BasePool := (.node gPool8p7_pool7_part_0072
    gPool8p7_pool7_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0077 : BasePool := (.node gPool8p7_pool7_part_0069
    gPool8p7_pool7_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0078 : BasePool := (.leaf ⟨((7685, 6380, -580), (-3980,
    4045,
    -8240), (-5020, 6560, 5645)),
    1, 0, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0079 : BasePool := (.leaf ⟨((-9715, -580, -2320), (-1180,
    9605, 2540), (2080, 2740, -9395)), 1, 0,
    4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0080 : BasePool := (.node gPool8p7_pool7_part_0078
    gPool8p7_pool7_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0081 : BasePool := (.leaf ⟨((1715, -9580, -2320), (8780,
    2555,
    -4060), (4480, -1340, 8845)), 1,
    0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0082 : BasePool := (.leaf ⟨((-8525, -4880, 1900), (-4000,
    3725, -8380), (3380, -7900, -5125)), 1, 0, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0083 : BasePool := (.node gPool8p7_pool7_part_0081
    gPool8p7_pool7_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0084 : BasePool := (.node gPool8p7_pool7_part_0080
    gPool8p7_pool7_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0085 : BasePool := (.leaf ⟨((-5075, -6380, 5800), (3500,
    -7675, -5380), (7880, -700, 6125)),
    1, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0086 : BasePool := (.leaf ⟨((7955, -4360, 4220), (6040,
    6355,
    -4820), (-580, 6380, 7685)), 1, 0,
    12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0087 : BasePool := (.node gPool8p7_pool7_part_0085
    gPool8p7_pool7_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0088 : BasePool := (.leaf ⟨((-5645, -6560, 5020), (8240,
    -4045, 3980), (-580, 6380, 7685)), 1, 0,
    12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0089 : BasePool := (.leaf ⟨((-4795, -6940, -5380), (8260,
    -5645, -80), (-2980, -4480, 8435)), 1, 0, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0090 : BasePool := (.node gPool8p7_pool7_part_0088
    gPool8p7_pool7_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0091 : BasePool := (.node gPool8p7_pool7_part_0087
    gPool8p7_pool7_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0092 : BasePool := (.node gPool8p7_pool7_part_0084
    gPool8p7_pool7_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0093 : BasePool := (.node gPool8p7_pool7_part_0077
    gPool8p7_pool7_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0094 : BasePool := (.leaf ⟨((-8315, 5380, 1420), (2780,
    1805,
    9440), (4820,
    8240, -2995)), 1, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0095 : BasePool := (.leaf ⟨((4805, -4060, -7780), (-8540,
    -4205, -3080), (-2020,
    8120, -5485)), 1, 0, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0096 : BasePool := (.node gPool8p7_pool7_part_0094
    gPool8p7_pool7_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0097 : BasePool := (.leaf ⟨((7685, -580, 6380), (4220,
    7955,
    -4360), (-4820,
    6040, 6355)), 1, 0, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0098 : BasePool := (.leaf ⟨((8645, 980, 4940), (-4820,
    -1235,
    8680), (1460, -9880,
    -595)), 1, 0, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0099 : BasePool := (.node gPool8p7_pool7_part_0097
    gPool8p7_pool7_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0100 : BasePool := (.node gPool8p7_pool7_part_0096
    gPool8p7_pool7_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0101 : BasePool := (.leaf ⟨((-8645, 4540, 2180), (4060,
    8845,
    -2320),
    (-2980, -1120, -9485)), 2, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0102 : BasePool := (.leaf ⟨((5075, 2900, -8120), (620,
    9275,
    3700), (8600,
    -2380, 4525)), 2, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0103 : BasePool := (.node gPool8p7_pool7_part_0101
    gPool8p7_pool7_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0104 : BasePool := (.leaf ⟨((-8555, 2320, 4640), (4880,
    6635,
    5680), (-1760,
    7120, -6805)), 2, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0105 : BasePool := (.leaf ⟨((6805, 7120, 1760), (5680,
    -6635,
    4880), (4640, -2320,
    -8555)), 2, 0, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0106 : BasePool := (.node gPool8p7_pool7_part_0104
    gPool8p7_pool7_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0107 : BasePool := (.node gPool8p7_pool7_part_0103
    gPool8p7_pool7_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0108 : BasePool := (.node gPool8p7_pool7_part_0100
    gPool8p7_pool7_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0109 : BasePool := (.leaf ⟨((-9845, -1760, -280), (1760,
    -9355,
    -3080), (280, -3080, 9515)), 2, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0110 : BasePool := (.leaf ⟨((755, 1520, -9860), (-9920,
    1165,
    -580),
    (1060, 9820, 1595)), 2, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0111 : BasePool := (.node gPool8p7_pool7_part_0109
    gPool8p7_pool7_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0112 : BasePool := (.leaf ⟨((-5365, -2320, -8120), (3920,
    -9205, 40),
    (-7480, -3160, 5845)), 2, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0113 : BasePool := (.leaf ⟨((-6835, 620, -7280), (7220,
    -955,
    -6860),
    (-1120, -9940, 205)), 2, 0, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0114 : BasePool := (.node gPool8p7_pool7_part_0112
    gPool8p7_pool7_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0115 : BasePool := (.node gPool8p7_pool7_part_0111
    gPool8p7_pool7_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0116 : BasePool := (.leaf ⟨((7085, -4280, -5620), (6920,
    2605, 6740), (-1420, -8660, 4805)), 3, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0117 : BasePool := (.leaf ⟨((5075, 3880, 7700), (-5800,
    -5075,
    6380), (6380, -7700, -325)), 3, 0, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0118 : BasePool := (.node gPool8p7_pool7_part_0116
    gPool8p7_pool7_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0119 : BasePool := (.leaf ⟨((-6355, -4820, -6040), (-6380,
    7685, 580), (4360, 4220, -7955)), 3, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0120 : BasePool := (.leaf ⟨((-6955, -7160, 680), (-4360,
    3445,
    -8320), (5720, -6080, -5515)), 3, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0121 : BasePool := (.node gPool8p7_pool7_part_0119
    gPool8p7_pool7_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0122 : BasePool := (.node gPool8p7_pool7_part_0118
    gPool8p7_pool7_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0123 : BasePool := (.node gPool8p7_pool7_part_0115
    gPool8p7_pool7_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0124 : BasePool := (.node gPool8p7_pool7_part_0108
    gPool8p7_pool7_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0125 : BasePool := (.node gPool8p7_pool7_part_0093
    gPool8p7_pool7_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0126 : BasePool := (.node gPool8p7_pool7_part_0062
    gPool8p7_pool7_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0127 : BasePool := (.leaf ⟨((9605, 2740, -580), (2540,
    -9395,
    -2320), (-1180, 2080, -9715)), 3, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0128 : BasePool := (.leaf ⟨((7675, 5300, -3620), (5620,
    -8275,
    -200), (-3100, -1880, -9325)), 3, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0129 : BasePool := (.node gPool8p7_pool7_part_0127
    gPool8p7_pool7_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0130 : BasePool := (.leaf ⟨((-5075, -8620, -200), (-2900,
    1925, -9380), (8120, -4700, -3475)), 3, 0, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0131 : BasePool := (.leaf ⟨((-4915, -4880, 7220), (-1280,
    -7795, -6140), (8620, -3940, 3205)), 3, 0, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0132 : BasePool := (.node gPool8p7_pool7_part_0130
    gPool8p7_pool7_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0133 : BasePool := (.node gPool8p7_pool7_part_0129
    gPool8p7_pool7_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0134 : BasePool := (.leaf ⟨((-7795, -1760, -6020), (-6160,
    3955, 6820), (1180, 9020, -4165)), 4, 0,
    3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0135 : BasePool := (.leaf ⟨((-1555, -3560, 9220), (-9640,
    2605, -620), (-2180, -8980, -3835)), 4, 0, 4,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0136 : BasePool := (.node gPool8p7_pool7_part_0134
    gPool8p7_pool7_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0137 : BasePool := (.leaf ⟨((8645, -4940, -980), (-1460,
    -595,
    -9880), (4820, 8680, -1235)), 4, 0,
    6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0138 : BasePool := (.leaf ⟨((-8315, -1420, -5380), (-4820,
    -2995, 8240), (-2780, 9440, 1805)), 4, 0, 9,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0139 : BasePool := (.node gPool8p7_pool7_part_0137
    gPool8p7_pool7_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0140 : BasePool := (.node gPool8p7_pool7_part_0136
    gPool8p7_pool7_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0141 : BasePool := (.node gPool8p7_pool7_part_0133
    gPool8p7_pool7_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0142 : BasePool := (.leaf ⟨((-8845, -4640, 580), (-3760,
    7795,
    5020), (-2780, 4220,
    -8635)), 4, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0143 : BasePool := (.leaf ⟨((3205, 9260, -2020), (9460,
    -2995,
    1280), (580, -2320,
    -9715)), 4, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0144 : BasePool := (.node gPool8p7_pool7_part_0142
    gPool8p7_pool7_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0145 : BasePool := (.leaf ⟨((3245, -5720, 7540), (-5720,
    5165,
    6380), (-7540,
    -6380, -1595)), 4, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0146 : BasePool := (.leaf ⟨((3445, -2080, -9160), (-8480,
    -4885, -2080), (-4040,
    8480, -3445)), 4, 0, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0147 : BasePool := (.node gPool8p7_pool7_part_0145
    gPool8p7_pool7_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0148 : BasePool := (.node gPool8p7_pool7_part_0144
    gPool8p7_pool7_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0149 : BasePool := (.leaf ⟨((2439, 2202, -9450), (-7602,
    6489,
    -450), (6030, 7290, 3255)), 0, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0150 : BasePool := (.leaf ⟨((7545, -90, -6570), (4194,
    7767,
    4710),
    (5058, -6306, 5895)), 0, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0151 : BasePool := (.node gPool8p7_pool7_part_0149
    gPool8p7_pool7_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0152 : BasePool := (.leaf ⟨((6009, -6138, -5130), (-2862,
    -7641,
    5790), (-7470, -2010, -6345)), 0, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0153 : BasePool := (.leaf ⟨((9369, 42, -3510), (2958,
    -5481,
    7830),
    (-1890, -8370, -5145)), 0, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0154 : BasePool := (.node gPool8p7_pool7_part_0152
    gPool8p7_pool7_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0155 : BasePool := (.node gPool8p7_pool7_part_0151
    gPool8p7_pool7_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0156 : BasePool := (.node gPool8p7_pool7_part_0148
    gPool8p7_pool7_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0157 : BasePool := (.node gPool8p7_pool7_part_0141
    gPool8p7_pool7_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0158 : BasePool := (.leaf ⟨((-7335, 6570,
    1770), (6786, 6873, 2610), (498, 3114, -9495)), 0, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0159 : BasePool := (.leaf ⟨((7047, -3654, 6090),
    (-6930, -5415, 4770), (1554, -7578, -6345)), 0, 1, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0160 : BasePool := (.node gPool8p7_pool7_part_0158
    gPool8p7_pool7_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0161 : BasePool := (.leaf ⟨((-5751, 3930,
    -7182), (5250, 8505, 450), (6282, -3510, -6951)), 0, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0162 : BasePool := (.leaf ⟨((-585, 9870, 1530),
    (-822, -1575, 9846), (9954, 450, 903)), 0, 3, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0163 : BasePool := (.node gPool8p7_pool7_part_0161
    gPool8p7_pool7_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0164 : BasePool := (.node gPool8p7_pool7_part_0160
    gPool8p7_pool7_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0165 : BasePool := (.leaf ⟨((-3879, -6030,
    -6978), (-90, -7545, 6570), (-9222, 2610, 2871)), 0, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0166 : BasePool := (.leaf ⟨((9801, 930, 1782),
    (-2010, 4455, 8730), (18, -8910, 4551)), 0, 3, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0167 : BasePool := (.node gPool8p7_pool7_part_0165
    gPool8p7_pool7_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0168 : BasePool := (.leaf ⟨((-4089, 8910, -1998),
    (-7830, -2295, 5790), (4698, 3930, 7911)), 0, 3, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0169 : BasePool := (.leaf ⟨((8361, -2850, -4698),
    (-1770, -9495, 2610), (-5202, -1350, -8439)), 0, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0170 : BasePool := (.node gPool8p7_pool7_part_0168
    gPool8p7_pool7_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0171 : BasePool := (.node gPool8p7_pool7_part_0167
    gPool8p7_pool7_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0172 : BasePool := (.node gPool8p7_pool7_part_0164
    gPool8p7_pool7_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0173 : BasePool := (.leaf ⟨((-2295, 3930, 8910), (9138,
    -2295,
    3366), (3366, 8910, -3063)), 0, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0174 : BasePool := (.leaf ⟨((4599, -1890, -8682), (-6570,
    -7305, -1890), (-5982, 6570, -4599)), 0, 3, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0175 : BasePool := (.node gPool8p7_pool7_part_0173
    gPool8p7_pool7_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0176 : BasePool := (.leaf ⟨((7623, -6090, -2214), (3714,
    1305,
    9198), (-5310, -7830, 3255)), 0, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0177 : BasePool := (.leaf ⟨((7623, 6090, -2214), (-3714,
    1305,
    -9198), (-5310, 7830, 3255)), 0, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0178 : BasePool := (.node gPool8p7_pool7_part_0176
    gPool8p7_pool7_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0179 : BasePool := (.node gPool8p7_pool7_part_0175
    gPool8p7_pool7_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0180 : BasePool := (.leaf ⟨((-4887, -2034, 8490), (-8730,
    1065, -4770), (66, -9738, -2295)), 0, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0181 : BasePool := (.leaf ⟨((4887, -66, -8730), (8490,
    -2295,
    4770), (-2034, -9738, -1065)), 0, 4, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0182 : BasePool := (.node gPool8p7_pool7_part_0180
    gPool8p7_pool7_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0183 : BasePool := (.leaf ⟨((-6489, 2202, 7290), (-7602,
    -2439, -6030), (450, -9450, 3255)), 0, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0184 : BasePool := (.leaf ⟨((7047, -6846, -1890), (-6090,
    -4455, -6570), (3654, 5778, -7305)), 0, 4, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0185 : BasePool := (.node gPool8p7_pool7_part_0183
    gPool8p7_pool7_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0186 : BasePool := (.node gPool8p7_pool7_part_0182
    gPool8p7_pool7_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0187 : BasePool := (.node gPool8p7_pool7_part_0179
    gPool8p7_pool7_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0188 : BasePool := (.node gPool8p7_pool7_part_0172
    gPool8p7_pool7_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0189 : BasePool := (.node gPool8p7_pool7_part_0157
    gPool8p7_pool7_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0190 : BasePool := (.leaf ⟨((-8793, 1674, -4470), (4050,
    7575,
    -5130), (2526,
    -6318, -7335)), 0, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0191 : BasePool := (.leaf ⟨((-729, -9678, -2430), (-9978,
    729,
    90), (90, 2430,
    -9705)), 0, 4, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0192 : BasePool := (.node gPool8p7_pool7_part_0190
    gPool8p7_pool7_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0193 : BasePool := (.leaf ⟨((5895, -7710, -2430), (-6954,
    -3303, -6390), (4122,
    5454, -7305)), 0, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0194 : BasePool := (.leaf ⟨((-7623, -1386, 6330), (4770,
    5415,
    6930), (-4386, 8298,
    -3465)), 0, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0195 : BasePool := (.node gPool8p7_pool7_part_0193
    gPool8p7_pool7_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0196 : BasePool := (.node gPool8p7_pool7_part_0192
    gPool8p7_pool7_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0197 : BasePool := (.leaf ⟨((8505, -2790, 4470), (-5166,
    -6087, 6030),
    (1038, -7434, -6615)), 0, 4, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0198 : BasePool := (.leaf ⟨((2871, -6978, 6570), (-9222,
    -3879, -90),
    (2610, -6030, -7545)), 0, 4, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0199 : BasePool := (.node gPool8p7_pool7_part_0197
    gPool8p7_pool7_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0200 : BasePool := (.leaf ⟨((-7545, 5310, -3870), (-1530,
    4311,
    8898), (6390, 7302, -2439)), 0, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0201 : BasePool := (.leaf ⟨((3255, -6282, 7074), (-8370,
    1575,
    5250),
    (-4410, -7626, -4743)), 0, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0202 : BasePool := (.node gPool8p7_pool7_part_0200
    gPool8p7_pool7_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0203 : BasePool := (.node gPool8p7_pool7_part_0199
    gPool8p7_pool7_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0204 : BasePool := (.node gPool8p7_pool7_part_0196
    gPool8p7_pool7_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0205 : BasePool := (.leaf ⟨((9495, -1350, -2850),
    (2430, -2631, 9342), (-2010, -9558, -2169)), 0, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0206 : BasePool := (.leaf ⟨((6345, -1554, 7578),
    (6090, 7047, -3654), (-4770, 6930, 5415)), 0, 5, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0207 : BasePool := (.node gPool8p7_pool7_part_0205
    gPool8p7_pool7_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0208 : BasePool := (.leaf ⟨((-1305, -174,
    9918), (-4710, -8793, -774), (8730, -4770, 1065)), 0, 5, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0209 : BasePool := (.leaf ⟨((-9225, 3186,
    -2202), (1350, 7977, 5886), (3630, 5130, -7785)), 0, 5, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0210 : BasePool := (.node gPool8p7_pool7_part_0208
    gPool8p7_pool7_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0211 : BasePool := (.node gPool8p7_pool7_part_0207
    gPool8p7_pool7_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0212 : BasePool := (.leaf ⟨((-9495, -3090, 630), (-150,
    2439,
    9702), (-3150, 9198, -2361)), 0, 5, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0213 : BasePool := (.leaf ⟨((-7335, 2526, 6318), (-4470,
    -8793, -1674), (5130, -4050, 7575)), 0, 5, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0214 : BasePool := (.node gPool8p7_pool7_part_0212
    gPool8p7_pool7_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0215 : BasePool := (.leaf ⟨((-7335, 6318, -2526), (-5130,
    -7575, -4050), (-4470, -1674, 8793)), 0, 5, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0216 : BasePool := (.leaf ⟨((-7335, -1422, -6654), (6570,
    1065, -7470), (1770, -9846, 153)), 0, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0217 : BasePool := (.node gPool8p7_pool7_part_0215
    gPool8p7_pool7_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0218 : BasePool := (.node gPool8p7_pool7_part_0214
    gPool8p7_pool7_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0219 : BasePool := (.node gPool8p7_pool7_part_0211
    gPool8p7_pool7_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0220 : BasePool := (.node gPool8p7_pool7_part_0204
    gPool8p7_pool7_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0221 : BasePool := (.leaf ⟨((-5655, 4698, 6786), (-7470,
    585,
    -6630), (-3510, -8814,
    3177)), 0, 6, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0222 : BasePool := (.leaf ⟨((3255, -5310, 7830), (9450,
    1431,
    -2958), (450, 8358, 5481)),
    0, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0223 : BasePool := (.node gPool8p7_pool7_part_0221
    gPool8p7_pool7_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0224 : BasePool := (.leaf ⟨((-5655, 1674, -8082), (2610,
    9657,
    174), (7830, -2010, -5895)),
    0, 6, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0225 : BasePool := (.leaf ⟨((-7335, 6654, -1422), (1770,
    -153,
    -9846), (-6570, -7470, -1065)), 0,
    6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0226 : BasePool := (.node gPool8p7_pool7_part_0224
    gPool8p7_pool7_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0227 : BasePool := (.node gPool8p7_pool7_part_0223
    gPool8p7_pool7_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0228 : BasePool := (.leaf ⟨((-1575, -9846, -822), (450,
    -903,
    9954), (-9870, 1530,
    585)), 0, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0229 : BasePool := (.leaf ⟨((7785, -5982, 1926), (1770,
    -855,
    -9810), (6030, 7974, 393)),
    0, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0230 : BasePool := (.node gPool8p7_pool7_part_0228
    gPool8p7_pool7_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0231 : BasePool := (.leaf ⟨((5895, -3090, 7470), (-4710,
    6201,
    6282), (-6570, -7218,
    2199)), 0, 6, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0232 : BasePool := (.leaf ⟨((7785, 5982, -1926), (-1770,
    -855,
    -9810), (-6030, 7974,
    393)), 0, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0233 : BasePool := (.node gPool8p7_pool7_part_0231
    gPool8p7_pool7_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0234 : BasePool := (.node gPool8p7_pool7_part_0230
    gPool8p7_pool7_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0235 : BasePool := (.node gPool8p7_pool7_part_0227
    gPool8p7_pool7_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0236 : BasePool := (.leaf ⟨((3255, -7074, 6282), (-4410,
    4743,
    7626), (-8370, -5250, -1575)), 0, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0237 : BasePool := (.leaf ⟨((-9225, -1098, 3714), (-3870,
    2985,
    -8730), (-150, -9486, -3177)), 0, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0238 : BasePool := (.node gPool8p7_pool7_part_0236
    gPool8p7_pool7_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0239 : BasePool := (.leaf ⟨((-5145, -7830, -3510), (8370,
    -5481, -42), (-1890, -2958, 9369)), 0, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0240 : BasePool := (.leaf ⟨((-9225, 3006, 2442), (-1350,
    3417,
    -9306), (-3630, -8910, -2745)), 0, 6, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0241 : BasePool := (.node gPool8p7_pool7_part_0239
    gPool8p7_pool7_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0242 : BasePool := (.node gPool8p7_pool7_part_0238
    gPool8p7_pool7_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0243 : BasePool := (.leaf ⟨((2745, 4950, -8250),
    (990, -8679, -4878), (-9570, 522, -2871)), 0, 6, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0244 : BasePool := (.leaf ⟨((5145, 1890, -8370), (3510,
    -9369, 42), (-7830, -2958, -5481)), 0, 6, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0245 : BasePool := (.node gPool8p7_pool7_part_0243
    gPool8p7_pool7_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0246 : BasePool := (.leaf ⟨((3465, -9270, 1470),
    (-6330, -3465, -6930), (6930, 1470, -7065)), 0, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0247 : BasePool := (.leaf ⟨((5655, -7470, -3510),
    (2610, 5655, -7830), (7830, 3510, 5145)), 0, 0, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0248 : BasePool := (.node gPool8p7_pool7_part_0246
    gPool8p7_pool7_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0249 : BasePool := (.node gPool8p7_pool7_part_0245
    gPool8p7_pool7_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0250 : BasePool := (.node gPool8p7_pool7_part_0242
    gPool8p7_pool7_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0251 : BasePool := (.node gPool8p7_pool7_part_0235
    gPool8p7_pool7_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0252 : BasePool := (.node gPool8p7_pool7_part_0220
    gPool8p7_pool7_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0253 : BasePool := (.node gPool8p7_pool7_part_0189
    gPool8p7_pool7_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0254 : BasePool := (.node gPool8p7_pool7_part_0126
    gPool8p7_pool7_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0255 : BasePool := (.leaf ⟨((-5415, 7470, 3870), (-4770,
    1065,
    -8730), (-6930, -6570,
    2985)), 0, 0, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0256 : BasePool := (.leaf ⟨((7885, 2380, 5680), (-980,
    9595,
    -2660), (-6080, 1540, 7795)),
    1, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0257 : BasePool := (.node gPool8p7_pool7_part_0255
    gPool8p7_pool7_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0258 : BasePool := (.leaf ⟨((-4165, 9020, -1180), (6820,
    3955,
    6160), (6020, 1760, -7795)),
    1, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0259 : BasePool := (.leaf ⟨((-5555, -140, 8320), (7340,
    -4795,
    4820), (3920, 8780, 2765)), 1, 0, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0260 : BasePool := (.node gPool8p7_pool7_part_0258
    gPool8p7_pool7_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0261 : BasePool := (.node gPool8p7_pool7_part_0257
    gPool8p7_pool7_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0262 : BasePool := (.leaf ⟨((-6955, 7160, 680), (4360,
    3445,
    8320), (5720, 6080, -5515)), 1,
    0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0263 : BasePool := (.leaf ⟨((-6395, -2660, -7220), (-2660,
    -8045, 5320), (-7220, 5320, 4435)), 1, 0,
    18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0264 : BasePool := (.node gPool8p7_pool7_part_0262
    gPool8p7_pool7_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0265 : BasePool := (.leaf ⟨((-5515, 5720, -6080), (680,
    -6955,
    -7160), (-8320, -4360, 3445)), 2,
    0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0266 : BasePool := (.leaf ⟨((6955, 1960, 6920), (-4840,
    -5845,
    6520), (5320, -7880, -3115)), 2, 0, 4,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0267 : BasePool := (.node gPool8p7_pool7_part_0265
    gPool8p7_pool7_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0268 : BasePool := (.node gPool8p7_pool7_part_0264
    gPool8p7_pool7_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0269 : BasePool := (.node gPool8p7_pool7_part_0261
    gPool8p7_pool7_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0270 : BasePool := (.leaf ⟨((-5075, -200, -8620), (8120,
    -3475, -4700), (-2900,
    -9380, 1925)), 2, 0, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0271 : BasePool := (.leaf ⟨((8525, -4000, -3380), (4880,
    3725,
    7900), (-1900, -8380,
    5125)), 2, 0, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0272 : BasePool := (.node gPool8p7_pool7_part_0270
    gPool8p7_pool7_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0273 : BasePool := (.leaf ⟨((-6355, -6380, -4360), (4820,
    -7685, 4220), (-6040,
    580, 7955)), 3, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0274 : BasePool := (.leaf ⟨((-6355, -1940, -7480), (-340,
    -9605, 2780), (-7720, 2020,
    6035)), 3, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0275 : BasePool := (.node gPool8p7_pool7_part_0273
    gPool8p7_pool7_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0276 : BasePool := (.node gPool8p7_pool7_part_0272
    gPool8p7_pool7_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0277 : BasePool := (.leaf ⟨((6635, 2320, -7120), (-4880,
    8555,
    -1760),
    (5680, 4640, 6805)), 3, 0, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0278 : BasePool := (.leaf ⟨((6005, 6520, 4640), (6280,
    -7435,
    2320), (4960,
    1520, -8555)), 3, 0, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0279 : BasePool := (.node gPool8p7_pool7_part_0277
    gPool8p7_pool7_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0280 : BasePool := (.leaf ⟨((-8275, -5300, 1880), (5620,
    -7675, 3100),
    (-200, 3620, 9325)), 3, 0, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0281 : BasePool := (.leaf ⟨((-8555, 4640, -2320), (1760,
    6805,
    7120), (4880,
    5680, -6635)), 4, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0282 : BasePool := (.node gPool8p7_pool7_part_0280
    gPool8p7_pool7_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0283 : BasePool := (.node gPool8p7_pool7_part_0279
    gPool8p7_pool7_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0284 : BasePool := (.node gPool8p7_pool7_part_0276
    gPool8p7_pool7_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0285 : BasePool := (.node gPool8p7_pool7_part_0269
    gPool8p7_pool7_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0286 : BasePool := (.leaf ⟨((5675, -8120, -1400),
    (1400, -725, 9880), (-8120, -5800, 725)), 4, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0287 : BasePool := (.leaf ⟨((-7445, -4480, -4960),
    (-4480, -2165, 8680), (-4960, 8680, -395)), 4, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0288 : BasePool := (.node gPool8p7_pool7_part_0286
    gPool8p7_pool7_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0289 : BasePool := (.leaf ⟨((6085, 6020,
    5180), (-5180, 7955, -3160), (-6020, -760, 7955)), 4, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0290 : BasePool := (.leaf ⟨((8315, -4820,
    -2780), (1420, -2995, 9440), (-5380, -8240, -1805)), 4, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0291 : BasePool := (.node gPool8p7_pool7_part_0289
    gPool8p7_pool7_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0292 : BasePool := (.node gPool8p7_pool7_part_0288
    gPool8p7_pool7_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0293 : BasePool := (.leaf ⟨((-3445, -4040, -8480), (-9160,
    3445, 2080), (2080, 8480, -4885)), 4, 0, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0294 : BasePool := (.leaf ⟨((-8275, -1880, -5300), (200,
    9325,
    -3620), (5620, -3100, -7675)), 4, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0295 : BasePool := (.node gPool8p7_pool7_part_0293
    gPool8p7_pool7_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0296 : BasePool := (.leaf ⟨((8845, -2320, -4060), (-4480,
    -1715, -8780), (1340, 9580, -2555)), 4, 0, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0297 : BasePool := (.leaf ⟨((-6835, -7280, -620), (-1120,
    205,
    9940), (-7220, 6860, -955)), 4, 0, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0298 : BasePool := (.node gPool8p7_pool7_part_0296
    gPool8p7_pool7_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0299 : BasePool := (.node gPool8p7_pool7_part_0295
    gPool8p7_pool7_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0300 : BasePool := (.node gPool8p7_pool7_part_0292
    gPool8p7_pool7_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0301 : BasePool := (.leaf ⟨((8247, -5454, -1530), (-4950,
    -5625, -6630), (2754, 6222,
    -7335)), 0, 1, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0302 : BasePool := (.leaf ⟨((-8649, 2418, -4410), (2982,
    -4599, -8370), (-4050, -8550,
    3255)), 0, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0303 : BasePool := (.node gPool8p7_pool7_part_0301
    gPool8p7_pool7_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0304 : BasePool := (.leaf ⟨((-4887, 2034, -8490), (8730,
    1065,
    -4770), (-66, -9738,
    -2295)), 0, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0305 : BasePool := (.leaf ⟨((-4089, 4698, 7830), (-1998,
    7911,
    -5790), (-8910, -3930,
    -2295)), 0, 1, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0306 : BasePool := (.node gPool8p7_pool7_part_0304
    gPool8p7_pool7_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0307 : BasePool := (.node gPool8p7_pool7_part_0303
    gPool8p7_pool7_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0308 : BasePool := (.leaf ⟨((-5577, -1386, -8190), (3150,
    8775, -3630),
    (7686, -4602, -4455)), 0, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0309 : BasePool := (.leaf ⟨((-3177, 3714, -8730), (150,
    9225,
    3870), (9486,
    1098, -2985)), 0, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0310 : BasePool := (.node gPool8p7_pool7_part_0308
    gPool8p7_pool7_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0311 : BasePool := (.leaf ⟨((8841, -3762, 2790), (4662,
    7641,
    -4470),
    (-450, 5250, 8505)), 0, 1, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0312 : BasePool := (.leaf ⟨((3063, -3366, 8910), (-8910,
    2295,
    3930), (-3366,
    -9138, -2295)), 0, 1, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0313 : BasePool := (.node gPool8p7_pool7_part_0311
    gPool8p7_pool7_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0314 : BasePool := (.node gPool8p7_pool7_part_0310
    gPool8p7_pool7_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0315 : BasePool := (.node gPool8p7_pool7_part_0307
    gPool8p7_pool7_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0316 : BasePool := (.node gPool8p7_pool7_part_0300
    gPool8p7_pool7_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0317 : BasePool := (.node gPool8p7_pool7_part_0285
    gPool8p7_pool7_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0318 : BasePool := (.leaf ⟨((-8775, -3150,
    3630), (4806, -5817, 6570), (42, 7506, 6615)), 0, 1, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0319 : BasePool := (.leaf ⟨((4599, 2982, 8370),
    (2418, 8649, -4410), (-8550, 4050, 3255)), 0, 1, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0320 : BasePool := (.node gPool8p7_pool7_part_0318
    gPool8p7_pool7_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0321 : BasePool := (.leaf ⟨((-7575, 5130,
    4050), (-6318, -7335, -2526), (1674, -4470, 8793)), 0, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0322 : BasePool := (.leaf ⟨((-7641, -4470,
    -4662), (-5250, 8505, 450), (3762, 2790, -8841)), 0, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0323 : BasePool := (.node gPool8p7_pool7_part_0321
    gPool8p7_pool7_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0324 : BasePool := (.node gPool8p7_pool7_part_0320
    gPool8p7_pool7_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0325 : BasePool := (.leaf ⟨((7767, 90, -6306), (4194,
    -7545,
    5058), (-4710, -6570, -5895)), 0, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0326 : BasePool := (.leaf ⟨((8247, 4950, 2754), (-5454,
    5625,
    6222), (1530, -6630, 7335)), 0, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0327 : BasePool := (.node gPool8p7_pool7_part_0325
    gPool8p7_pool7_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0328 : BasePool := (.leaf ⟨((-5193, -8490, -1026), (174,
    -1305, 9918), (-8550, 5130, 825)), 0, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0329 : BasePool := (.leaf ⟨((-8793, 4470, 1674), (-2526,
    -7335, 6318), (4050, 5130, 7575)), 0, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0330 : BasePool := (.node gPool8p7_pool7_part_0328
    gPool8p7_pool7_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0331 : BasePool := (.node gPool8p7_pool7_part_0327
    gPool8p7_pool7_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0332 : BasePool := (.node gPool8p7_pool7_part_0324
    gPool8p7_pool7_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0333 : BasePool := (.leaf ⟨((8679, 4770, -1422), (2790,
    -2295,
    9330), (4122, -8490, -3321)), 0, 3,
    13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0334 : BasePool := (.leaf ⟨((-5577, 8190, 1386), (-7686,
    -4455, -4602), (-3150, -3630, 8775)), 0, 3, 13,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0335 : BasePool := (.node gPool8p7_pool7_part_0333
    gPool8p7_pool7_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0336 : BasePool := (.leaf ⟨((8775, 3870, 2850), (342, 5415,
    -8406), (-4794, 7470, 4617)), 0, 3, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0337 : BasePool := (.leaf ⟨((7641, -2010, -6138), (-5790,
    -6345, -5130), (-2862, 7470, -6009)), 0, 3, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0338 : BasePool := (.node gPool8p7_pool7_part_0336
    gPool8p7_pool7_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0339 : BasePool := (.node gPool8p7_pool7_part_0335
    gPool8p7_pool7_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0340 : BasePool := (.leaf ⟨((8169, 2790, 5058), (-3150,
    9495,
    -150), (-4842, -1470, 8631)),
    0, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0341 : BasePool := (.leaf ⟨((-8247, 3510, 4446), (-4446,
    855,
    -8922), (-3510, -9330, 855)), 0, 3,
    20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0342 : BasePool := (.node gPool8p7_pool7_part_0340
    gPool8p7_pool7_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0343 : BasePool := (.leaf ⟨((5415, -4770, 6930), (-7578,
    -6345, 1554), (3654, -6090, -7047)), 0,
    3, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0344 : BasePool := (.leaf ⟨((-3465, -1470, 9270), (-9222,
    -1305, -3654), (1746, -9810, -903)), 0, 3,
    20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0345 : BasePool := (.node gPool8p7_pool7_part_0343
    gPool8p7_pool7_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0346 : BasePool := (.node gPool8p7_pool7_part_0342
    gPool8p7_pool7_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0347 : BasePool := (.node gPool8p7_pool7_part_0339
    gPool8p7_pool7_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0348 : BasePool := (.node gPool8p7_pool7_part_0332
    gPool8p7_pool7_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0349 : BasePool := (.leaf ⟨((9513, -3090, -234), (-3066,
    -9495, 738),
    (-450, -630, -9975)), 0, 3, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0350 : BasePool := (.leaf ⟨((-6345, 7710, 630), (2874,
    1593,
    9450), (7182,
    6174, -3225)), 0, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0351 : BasePool := (.node gPool8p7_pool7_part_0349
    gPool8p7_pool7_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0352 : BasePool := (.leaf ⟨((-7143, -1026, 6930), (2790,
    -9495, 1470),
    (6426, 2982, 7065)), 0, 4, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0353 : BasePool := (.leaf ⟨((-3753, -6546, 6570), (2010,
    6345,
    7470), (-9054,
    4122, -1065)), 0, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0354 : BasePool := (.node gPool8p7_pool7_part_0352
    gPool8p7_pool7_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0355 : BasePool := (.node gPool8p7_pool7_part_0351
    gPool8p7_pool7_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0356 : BasePool := (.leaf ⟨((-9783, 594, 2010), (-90,
    -9705,
    2430),
    (2094, 2358, 9495)), 0, 4, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0357 : BasePool := (.leaf ⟨((7785, -5130, -3630), (-5886,
    -7977, -1350),
    (-2202, 3186, -9225)), 0, 4, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0358 : BasePool := (.node gPool8p7_pool7_part_0356
    gPool8p7_pool7_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0359 : BasePool := (.leaf ⟨((-2313, -5166, 8250), (9450,
    -3225,
    630), (2334, 7938, 5625)), 0, 4, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0360 : BasePool := (.leaf ⟨((-1767, -4194, 8910), (5130,
    7335,
    4470),
    (-8406, 5358, 855)), 0, 4, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0361 : BasePool := (.node gPool8p7_pool7_part_0359
    gPool8p7_pool7_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0362 : BasePool := (.node gPool8p7_pool7_part_0358
    gPool8p7_pool7_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0363 : BasePool := (.node gPool8p7_pool7_part_0355
    gPool8p7_pool7_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0364 : BasePool := (.leaf ⟨((7545, 90, -6570),
    (-4194, 7767, -4710), (5058, 6306, 5895)), 0, 4, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0365 : BasePool := (.leaf ⟨((-9225, -1350, 3630),
    (-3006, -3417, -8910), (2442, -9306, 2745)), 0, 4, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0366 : BasePool := (.node gPool8p7_pool7_part_0364
    gPool8p7_pool7_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0367 : BasePool := (.leaf ⟨((5415, -342,
    -8406), (-3870, 8775, -2850), (7470, 4794, 4617)), 0, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0368 : BasePool := (.leaf ⟨((7545, 90, 6570),
    (6030, 3879, -6978), (-2610, 9222, 2871)), 0, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0369 : BasePool := (.node gPool8p7_pool7_part_0367
    gPool8p7_pool7_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0370 : BasePool := (.node gPool8p7_pool7_part_0366
    gPool8p7_pool7_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0371 : BasePool := (.leaf ⟨((8505,
    -2790, -4470), (-450, -8841, 4662), (-5250, -3762, -7641)), 0, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0372 : BasePool := (.leaf ⟨((6615,
    2142, -7194), (6570, 2985, 6930), (3630, -9306, 567)), 0, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0373 : BasePool := (.node gPool8p7_pool7_part_0371
    gPool8p7_pool7_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0374 : BasePool := (.leaf ⟨((9495,
    2850, -1350), (-2010, 2169, -9558), (-2430, 9342, 2631)), 0, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0375 : BasePool := (.leaf ⟨((-2295,
    -4770, 8490), (2790, -8679, -4122), (9330, 1422, 3321)), 0, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0376 : BasePool := (.node gPool8p7_pool7_part_0374
    gPool8p7_pool7_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0377 : BasePool := (.node gPool8p7_pool7_part_0373
    gPool8p7_pool7_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0378 : BasePool := (.node gPool8p7_pool7_part_0370
    gPool8p7_pool7_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0379 : BasePool := (.node gPool8p7_pool7_part_0363
    gPool8p7_pool7_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0380 : BasePool := (.node gPool8p7_pool7_part_0348
    gPool8p7_pool7_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0381 : BasePool := (.node gPool8p7_pool7_part_0317
    gPool8p7_pool7_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0382 : BasePool := (.leaf ⟨((9495, -2850, -1350), (-1770,
    -8361, 5202), (-2610,
    -4698, -8439)), 0, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0383 : BasePool := (.leaf ⟨((2745, 9306, -2442), (-8910,
    3417,
    3006), (3630, 1350,
    9225)), 0, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0384 : BasePool := (.node gPool8p7_pool7_part_0382
    gPool8p7_pool7_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0385 : BasePool := (.leaf ⟨((7065, 2982, 6426), (-1470,
    9495,
    -2790), (-6930,
    1026, 7143)), 0, 5, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0386 : BasePool := (.leaf ⟨((-8775, -4806, 42), (-3150,
    5817,
    7506), (-3630, 6570,
    -6615)), 0, 5, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0387 : BasePool := (.node gPool8p7_pool7_part_0385
    gPool8p7_pool7_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0388 : BasePool := (.node gPool8p7_pool7_part_0384
    gPool8p7_pool7_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0389 : BasePool := (.leaf ⟨((-5895, 7626, -2682), (-3090,
    -5193, -7974),
    (-7470, -3870, 5415)), 0, 5, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0390 : BasePool := (.leaf ⟨((4455, -7818, -4374), (930,
    -4455,
    8910),
    (-8910, -4374, -1257)), 0, 5, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0391 : BasePool := (.node gPool8p7_pool7_part_0389
    gPool8p7_pool7_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0392 : BasePool := (.leaf ⟨((-5145, -6534, 5562), (1890,
    5463,
    8166), (-8370, 5250, -1575)), 0, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0393 : BasePool := (.leaf ⟨((5625, -4446, 6978), (4950,
    -4953,
    -7146),
    (6630, 7470, -585)), 0, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0394 : BasePool := (.node gPool8p7_pool7_part_0392
    gPool8p7_pool7_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0395 : BasePool := (.node gPool8p7_pool7_part_0391
    gPool8p7_pool7_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0396 : BasePool := (.node gPool8p7_pool7_part_0388
    gPool8p7_pool7_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0397 : BasePool := (.leaf ⟨((-6345, 7470, -2010),
    (5130, 6009, 6138), (5790, 2862, -7641)), 0, 6, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0398 : BasePool := (.leaf ⟨((8505, 4914, -1902), (3510,
    -7977, -4914), (-3930, 3510, -8505)), 0, 6, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0399 : BasePool := (.node gPool8p7_pool7_part_0397
    gPool8p7_pool7_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0400 : BasePool := (.leaf ⟨((8505, -3930, -3510),
    (-5250, -5751, -6282), (450, 7182, -6951)), 0, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0401 : BasePool := (.leaf ⟨((5145, 8370, 1890),
    (-7830, 5481, -2958), (-3510, 42, 9369)), 0, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0402 : BasePool := (.node gPool8p7_pool7_part_0400
    gPool8p7_pool7_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0403 : BasePool := (.node gPool8p7_pool7_part_0399
    gPool8p7_pool7_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0404 : BasePool := (.leaf ⟨((-7305,
    -5454, 4122), (-6390, 3303, -6954), (2430, -7710, -5895)), 0, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0405 : BasePool := (.leaf ⟨((-7305,
    -4122, -5454), (2430, 5895, -7710), (6390, -6954, -3303)), 0, 6, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0406 : BasePool := (.node gPool8p7_pool7_part_0404
    gPool8p7_pool7_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0407 : BasePool := (.leaf ⟨((-4455, 7686, 4602), (-8190,
    -5577, 1386), (3630, -3150, 8775)), 0, 6, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0408 : BasePool := (.leaf ⟨((5515, -680, 8320), (-1432,
    -9901,
    140), (8224, -1268, -5555)), 1, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0409 : BasePool := (.node gPool8p7_pool7_part_0407
    gPool8p7_pool7_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0410 : BasePool := (.node gPool8p7_pool7_part_0406
    gPool8p7_pool7_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0411 : BasePool := (.node gPool8p7_pool7_part_0403
    gPool8p7_pool7_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0412 : BasePool := (.node gPool8p7_pool7_part_0396
    gPool8p7_pool7_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0413 : BasePool := (.leaf ⟨((-7571, -728, -6500), (5720,
    4085,
    -7120), (3172, -9104,
    -2675)), 1, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0414 : BasePool := (.leaf ⟨((-6413, -2384, 7300), (6416,
    3563,
    6800), (-4220, 9040,
    -755)), 1, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0415 : BasePool := (.node gPool8p7_pool7_part_0413
    gPool8p7_pool7_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0416 : BasePool := (.leaf ⟨((-7661, -2948, -5720), (1540,
    7795, -6080), (6248,
    -5536, -5515)), 1, 1, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0417 : BasePool := (.leaf ⟨((5075, 3500, 7880), (-8468,
    301,
    5320), (1624, -9368,
    3115)), 1, 1, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0418 : BasePool := (.node gPool8p7_pool7_part_0416
    gPool8p7_pool7_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0419 : BasePool := (.node gPool8p7_pool7_part_0415
    gPool8p7_pool7_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0420 : BasePool := (.leaf ⟨((7315, 2020, 6520), (3868,
    -9101,
    -1520),
    (5624, 3632, -7435)), 1, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0421 : BasePool := (.leaf ⟨((-251, -9068, -4220), (-1180,
    -4165, 9020),
    (-9932, 724, -965)), 1, 1, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0422 : BasePool := (.node gPool8p7_pool7_part_0420
    gPool8p7_pool7_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0423 : BasePool := (.leaf ⟨((-3853, 6896, 6140), (9104,
    3947,
    1280),
    (-1540, 6080, -7795)), 1, 1, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0424 : BasePool := (.leaf ⟨((6931, 7108, 1240), (-580,
    -1165,
    9920), (7192,
    -6944, -395)), 1, 1, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0425 : BasePool := (.node gPool8p7_pool7_part_0423
    gPool8p7_pool7_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0426 : BasePool := (.node gPool8p7_pool7_part_0422
    gPool8p7_pool7_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0427 : BasePool := (.node gPool8p7_pool7_part_0419
    gPool8p7_pool7_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0428 : BasePool := (.leaf ⟨((-4045, 6560, 6380), (-8128,
    629, -5800), (-4204, -7528, 5075)), 1, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0429 : BasePool := (.leaf ⟨((5995, 6640, 4480), (-7792,
    6131,
    1340), (-1856, -4292, 8845)), 1, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0430 : BasePool := (.node gPool8p7_pool7_part_0428
    gPool8p7_pool7_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0431 : BasePool := (.leaf ⟨((-6061, -5452, -5800), (7220,
    -6835, -1120), (-3352, -4864, 8075)), 1, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0432 : BasePool := (.leaf ⟨((-7021, 6428, 3080), (-6820,
    -7315, -280), (2072, -2296, 9515)), 1, 4, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0433 : BasePool := (.node gPool8p7_pool7_part_0431
    gPool8p7_pool7_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0434 : BasePool := (.node gPool8p7_pool7_part_0430
    gPool8p7_pool7_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0435 : BasePool := (.leaf ⟨((5509, 6388, 5380),
    (-8060, 5755, 1420), (-2188, -5116, 8315)), 1, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0436 : BasePool := (.leaf ⟨((7445, -4960, -4480),
    (-608, -7181, 6940), (-6656, -4892, -5645)), 1, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0437 : BasePool := (.node gPool8p7_pool7_part_0435
    gPool8p7_pool7_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0438 : BasePool := (.leaf ⟨((-7181, -4892,
    4960), (-6940, 5645, -4480), (-608, -6656, -7445)), 1, 4, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0439 : BasePool := (.leaf ⟨((6779, 7028, 2180),
    (-4220, 1285, 8980), (6028, -7004, 3835)), 1, 4, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0440 : BasePool := (.node gPool8p7_pool7_part_0438
    gPool8p7_pool7_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0441 : BasePool := (.node gPool8p7_pool7_part_0437
    gPool8p7_pool7_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0442 : BasePool := (.node gPool8p7_pool7_part_0434
    gPool8p7_pool7_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0443 : BasePool := (.node gPool8p7_pool7_part_0427
    gPool8p7_pool7_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0444 : BasePool := (.node gPool8p7_pool7_part_0412
    gPool8p7_pool7_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0445 : BasePool := (.leaf ⟨((9331, 2992, 2020), (3280,
    -9365,
    -1280), (1508, 1856, -9715)), 1, 4, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0446 : BasePool := (.leaf ⟨((7885, 5452, -2864), (-2380,
    6989,
    6752), (5680, -4640, 6805)), 1, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0447 : BasePool := (.node gPool8p7_pool7_part_0445
    gPool8p7_pool7_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0448 : BasePool := (.leaf ⟨((3245, -9100, 2600), (3380,
    -1453,
    -9304), (8840, 3896, 2603)), 1, 5, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0449 : BasePool := (.leaf ⟨((-5675, 7336, -3752), (-8120,
    -4205, 4060), (1400, 5348, 8339)), 1, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0450 : BasePool := (.node gPool8p7_pool7_part_0448
    gPool8p7_pool7_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0451 : BasePool := (.node gPool8p7_pool7_part_0447
    gPool8p7_pool7_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0452 : BasePool := (.leaf ⟨((-5075, 8236, -2552), (-620,
    2605,
    9640), (8600, 5048, -811)), 1, 5, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0453 : BasePool := (.leaf ⟨((-9595, 2828, -196), (-2660,
    -9221, -2828), (-980, -2660, 9595)), 1, 5, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0454 : BasePool := (.node gPool8p7_pool7_part_0452
    gPool8p7_pool7_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0455 : BasePool := (.leaf ⟨((9965, 56, -892), (-680, 6955,
    -7160), (580, 7192, 6931)), 1, 5, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0456 : BasePool := (.leaf ⟨((5845, -7880, 1960), (-40,
    2387,
    9716), (-8120, -5684, 1363)), 1, 5, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0457 : BasePool := (.node gPool8p7_pool7_part_0455
    gPool8p7_pool7_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0458 : BasePool := (.node gPool8p7_pool7_part_0454
    gPool8p7_pool7_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0459 : BasePool := (.node gPool8p7_pool7_part_0451
    gPool8p7_pool7_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0460 : BasePool := (.leaf ⟨((-1595, 9820, 1060), (-7540,
    -517,
    -6556), (-6380, -1844,
    7483)), 1, 5, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0461 : BasePool := (.leaf ⟨((7675, 6028, -2204), (700,
    2629,
    9628), (6380, -7540, 1595)),
    1, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0462 : BasePool := (.node gPool8p7_pool7_part_0460
    gPool8p7_pool7_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0463 : BasePool := (.leaf ⟨((-9205, -2776, 2768), (1880,
    -9325, -3100), (3440, -2332,
    9101)), 1, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0464 : BasePool := (.leaf ⟨((-5845, -7480, -3160), (-4840,
    83,
    8756), (-6520, 6644,
    -3667)), 1, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0465 : BasePool := (.node gPool8p7_pool7_part_0463
    gPool8p7_pool7_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0466 : BasePool := (.node gPool8p7_pool7_part_0462
    gPool8p7_pool7_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0467 : BasePool := (.leaf ⟨((5755, -8180, -260), (7300,
    4987,
    4684),
    (-3700, -2884, 8837)), 1, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0468 : BasePool := (.leaf ⟨((-8555, 2848, 4336), (4640,
    461,
    8852), (2320,
    9580, -1715)), 1, 6, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0469 : BasePool := (.node gPool8p7_pool7_part_0467
    gPool8p7_pool7_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0470 : BasePool := (.leaf ⟨((-8845, -580, 4640), (-4540,
    3443,
    -8224),
    (-1120, -9376, -3307)), 1, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0471 : BasePool := (.leaf ⟨((-6005, 6280, 4960), (-200,
    -6317,
    7756),
    (8000, 4556, 3917)), 1, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0472 : BasePool := (.node gPool8p7_pool7_part_0470
    gPool8p7_pool7_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0473 : BasePool := (.node gPool8p7_pool7_part_0469
    gPool8p7_pool7_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0474 : BasePool := (.node gPool8p7_pool7_part_0466
    gPool8p7_pool7_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0475 : BasePool := (.node gPool8p7_pool7_part_0459
    gPool8p7_pool7_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0476 : BasePool := (.leaf ⟨((-3205, -2020,
    9260), (-7220, 6853, -1004), (-6140, -7004, -3653)), 1, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0477 : BasePool := (.leaf ⟨((755, -9040,
    4220), (-6800, -3563, -6416), (7300, -2384, -6413)), 1, 6, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0478 : BasePool := (.node gPool8p7_pool7_part_0476
    gPool8p7_pool7_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0479 : BasePool := (.leaf ⟨((5515,
    1432, 8224), (-680, 9901, -1268), (-8320, 140, 5555)), 1, 6, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0480 : BasePool := (.leaf ⟨((-2555, 9460,
    2020), (1340, -1723, 9764), (9580, 2764, -827)), 1, 6, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0481 : BasePool := (.node gPool8p7_pool7_part_0479
    gPool8p7_pool7_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0482 : BasePool := (.node gPool8p7_pool7_part_0478
    gPool8p7_pool7_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0483 : BasePool := (.leaf ⟨((-5075, -2900, 8120), (5012,
    -8659, 40), (7016, 4088, 5845)), 2, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0484 : BasePool := (.leaf ⟨((6523,
    -836, -7540), (-7564, -1477, -6380), (-580, 9860, -1595)), 2, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0485 : BasePool := (.node gPool8p7_pool7_part_0483
    gPool8p7_pool7_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0486 : BasePool := (.leaf ⟨((6203, 6404, 4540), (-6196,
    7547,
    -2180), (-4820, -1460, 8645)), 2, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0487 : BasePool := (.leaf ⟨((5435, 7580, -3620), (5492,
    -6469,
    -5300), (-6356, 892, -7675)), 2, 1, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0488 : BasePool := (.node gPool8p7_pool7_part_0486
    gPool8p7_pool7_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0489 : BasePool := (.node gPool8p7_pool7_part_0485
    gPool8p7_pool7_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0490 : BasePool := (.node gPool8p7_pool7_part_0482
    gPool8p7_pool7_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0491 : BasePool := (.leaf ⟨((-9979, -172, 700), (580,
    -7685,
    6380), (428, 6404, 7675)), 2, 1, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0492 : BasePool := (.leaf ⟨((4651, 1768, -8680), (-8840,
    1555,
    -4420), (568, 9724, 2285)), 2, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0493 : BasePool := (.node gPool8p7_pool7_part_0491
    gPool8p7_pool7_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0494 : BasePool := (.leaf ⟨((-3725, 7900, 4880), (1828,
    5779,
    -7960), (-9104, -2072, -3595)), 2, 1, 15,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0495 : BasePool := (.leaf ⟨((-9005, 4360, 20), (-4088,
    -8459,
    3440), (1516, 3088, 9395)), 2, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0496 : BasePool := (.node gPool8p7_pool7_part_0494
    gPool8p7_pool7_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0497 : BasePool := (.node gPool8p7_pool7_part_0493
    gPool8p7_pool7_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0498 : BasePool := (.leaf ⟨((4589, 8060, -3752), (7748,
    -1555,
    6136), (4360, -5720, -6955)), 2, 3,
    7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0499 : BasePool := (.leaf ⟨((8075, -1120, 5800), (4864,
    6835,
    -5452), (-3352, 7220, 6061)), 2, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0500 : BasePool := (.node gPool8p7_pool7_part_0498
    gPool8p7_pool7_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0501 : BasePool := (.leaf ⟨((2827, 9400, -1936), (-9160,
    3245,
    2380), (2864, 1100, 9523)), 2, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0502 : BasePool := (.leaf ⟨((-8467, 4220, 3256), (-5180,
    -7955, -3160), (1256, -4360, 8917)), 2, 3, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0503 : BasePool := (.node gPool8p7_pool7_part_0501
    gPool8p7_pool7_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0504 : BasePool := (.node gPool8p7_pool7_part_0500
    gPool8p7_pool7_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0505 : BasePool := (.node gPool8p7_pool7_part_0497
    gPool8p7_pool7_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0506 : BasePool := (.node gPool8p7_pool7_part_0490
    gPool8p7_pool7_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0507 : BasePool := (.node gPool8p7_pool7_part_0475
    gPool8p7_pool7_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0508 : BasePool := (.node gPool8p7_pool7_part_0444
    gPool8p7_pool7_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0509 : BasePool := (.node gPool8p7_pool7_part_0381
    gPool8p7_pool7_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p7_pool7_part_0510 : BasePool := (.node gPool8p7_pool7_part_0254
    gPool8p7_pool7_part_0509)

/-- Generated certificate root. -/
noncomputable def pool7 : BasePool := gPool8p7_pool7_part_0510

theorem pool7_ok : poolValid 23 29 dirs23 dirs29 pool7 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
