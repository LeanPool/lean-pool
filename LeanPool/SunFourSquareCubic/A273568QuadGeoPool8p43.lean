/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p43 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool43` for the quad geo pool8p43 case. -/
noncomputable abbrev gPool8p43_pool43_part_0000 : BasePool := (.leaf ⟨((-7113, 2610, -6534), (6966,
    1305, -7062), (-990, -9570, -2745)), 0, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0001 : BasePool := (.leaf ⟨((5481, -7710, 3258), (6090,
    6345,
    4770), (-5742, -630, 8169)), 0, 2, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0002 : BasePool := (.node gPool8p43_pool43_part_0000
    gPool8p43_pool43_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0003 : BasePool := (.leaf ⟨((1929, -4950, -8478), (8910,
    -2745, 3630), (-4122, -8250, 3879)), 0, 2, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0004 : BasePool := (.leaf ⟨((5817, -4806, -6570), (3150,
    8775, -3630), (7506, 42, 6615)), 0, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0005 : BasePool := (.node gPool8p43_pool43_part_0003
    gPool8p43_pool43_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0006 : BasePool := (.node gPool8p43_pool43_part_0002
    gPool8p43_pool43_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0007 : BasePool := (.leaf ⟨((5611, 6448, -5200),
    (7280, -6835, -620), (-3952, -3436, -8525)), 2, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0008 : BasePool := (.leaf ⟨((-7445, -6560, 1280),
    (2912, -1459, 9460), (-6016, 7412, 2995)), 2, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0009 : BasePool := (.node gPool8p43_pool43_part_0007
    gPool8p43_pool43_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0010 : BasePool := (.leaf ⟨((7315, 2020,
    -6520), (3868, -9101, 1520), (-5624, -3632, -7435)), 2, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0011 : BasePool := (.leaf ⟨((4717, -8744,
    -1180), (-7256, -3083, -6160), (5020, 3760, -7795)), 2, 1, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0012 : BasePool := (.node gPool8p43_pool43_part_0010
    gPool8p43_pool43_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0013 : BasePool := (.node gPool8p43_pool43_part_0009
    gPool8p43_pool43_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0014 : BasePool := (.node gPool8p43_pool43_part_0006
    gPool8p43_pool43_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0015 : BasePool := (.leaf ⟨((205, -6860, 7280), (-5068,
    -6349, -5840), (8624, -3568, -3605)), 2, 1, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0016 : BasePool := (.leaf ⟨((-7381, 4760, 4792), (3592,
    -3245, 8756), (5720, 8180, 685)), 2, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0017 : BasePool := (.node gPool8p43_pool43_part_0015
    gPool8p43_pool43_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0018 : BasePool := (.leaf ⟨((6637, -4220, -6184), (6460,
    7405, 1880), (3784, -5240, 7637)), 2, 2, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0019 : BasePool := (.leaf ⟨((-773, 1660, 9836), (-9940,
    -955, -620), (836, -9820, 1723)), 2, 2, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0020 : BasePool := (.node gPool8p43_pool43_part_0018
    gPool8p43_pool43_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0021 : BasePool := (.node gPool8p43_pool43_part_0017
    gPool8p43_pool43_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0022 : BasePool := (.leaf ⟨((9589, 760, -2752), (2248,
    -7955, 5636), (-1760, -6020, -7795)), 2, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0023 : BasePool := (.leaf ⟨((325, -6380, 7700), (9724,
    -1595, -1732), (2332, 7540, 6149)), 2, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0024 : BasePool := (.node gPool8p43_pool43_part_0022
    gPool8p43_pool43_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0025 : BasePool := (.leaf ⟨((-59, -3788, 9260), (-8540,
    -4805, -2020), (5212, -7916, -3205)), 2, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0026 : BasePool := (.leaf ⟨((-955, -6460, -7580), (-8852,
    -2939, 3620), (-4564, 7052, -5435)), 2, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0027 : BasePool := (.node gPool8p43_pool43_part_0025
    gPool8p43_pool43_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0028 : BasePool := (.node gPool8p43_pool43_part_0024
    gPool8p43_pool43_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0029 : BasePool := (.node gPool8p43_pool43_part_0021
    gPool8p43_pool43_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0030 : BasePool := (.node gPool8p43_pool43_part_0014
    gPool8p43_pool43_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0031 : BasePool := (.leaf ⟨((571, 7372, 6740), (2660,
    6395,
    -7220), (-9628, 2204, -1595)),
    2, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0032 : BasePool := (.leaf ⟨((-8173, -2236, 5320), (-764,
    -8723, -4840), (5720, -4360, 6955)), 2, 4,
    8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0033 : BasePool := (.node gPool8p43_pool43_part_0031
    gPool8p43_pool43_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0034 : BasePool := (.leaf ⟨((7405, 232, -6724), (-4040,
    8149, -4168), (5380, 5800, 6125)), 2, 5,
    22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0035 : BasePool := (.leaf ⟨((7795, -224, -6268), (-1280,
    -9845, -1240), (-6140, 1768, -7699)), 2, 6, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0036 : BasePool := (.node gPool8p43_pool43_part_0034
    gPool8p43_pool43_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0037 : BasePool := (.node gPool8p43_pool43_part_0033
    gPool8p43_pool43_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0038 : BasePool := (.leaf ⟨((8557, -4060, -3224), (-2780,
    -8845, 3760), (-4376, -2320,
    -8693)), 3, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0039 : BasePool := (.leaf ⟨((-9989, -340, -452), (452,
    -9605, -2764), (-340, -2780, 9605)),
    3, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0040 : BasePool := (.node gPool8p43_pool43_part_0038
    gPool8p43_pool43_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0041 : BasePool := (.leaf ⟨((-8309, 3560, 4288), (-5288,
    -2605, -8084), (-1760, -8980,
    4045)), 3, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0042 : BasePool := (.leaf ⟨((-3595, 7960, 4880), (-2072,
    -5779, 7900), (9104, 1828, 3725)),
    3, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0043 : BasePool := (.node gPool8p43_pool43_part_0041
    gPool8p43_pool43_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0044 : BasePool := (.node gPool8p43_pool43_part_0040
    gPool8p43_pool43_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0045 : BasePool := (.node gPool8p43_pool43_part_0037
    gPool8p43_pool43_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0046 : BasePool := (.leaf ⟨((-245, -9040, -4280), (2992,
    4019, -8660),
    (9544, -1492, 2605)), 3, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0047 : BasePool := (.leaf ⟨((-3115, 5320, 7880), (9368,
    301,
    3500), (1624,
    8468, -5075)), 3, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0048 : BasePool := (.node gPool8p43_pool43_part_0046
    gPool8p43_pool43_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0049 : BasePool := (.leaf ⟨((2995, 9440, 1420), (8800,
    -3307, 3424), (3700,
    224, -9293)), 3, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0050 : BasePool := (.leaf ⟨((955, -9940, -620), (1660,
    773,
    -9836), (9820, 836,
    1723)), 3, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0051 : BasePool := (.node gPool8p43_pool43_part_0049
    gPool8p43_pool43_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0052 : BasePool := (.node gPool8p43_pool43_part_0048
    gPool8p43_pool43_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0053 : BasePool := (.leaf ⟨((6955, -6136, -3752), (5720,
    1555, 8060),
    (-4360, -7748, 4589)), 3, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0054 : BasePool := (.leaf ⟨((9589, -2848, 200), (1280,
    4915,
    8620), (-2552,
    -8236, 5075)), 4, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0055 : BasePool := (.node gPool8p43_pool43_part_0053
    gPool8p43_pool43_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0056 : BasePool := (.leaf ⟨((-2605, 6280, -7340), (7624,
    6005, 2432), (5932,
    -4960, -6349)), 4, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0057 : BasePool := (.leaf ⟨((7405, -6520, -1660), (6296,
    5845, 5128), (-2372,
    -4840, 8429)), 4, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0058 : BasePool := (.node gPool8p43_pool43_part_0056
    gPool8p43_pool43_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0059 : BasePool := (.node gPool8p43_pool43_part_0055
    gPool8p43_pool43_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0060 : BasePool := (.node gPool8p43_pool43_part_0052
    gPool8p43_pool43_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0061 : BasePool := (.node gPool8p43_pool43_part_0045
    gPool8p43_pool43_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0062 : BasePool := (.node gPool8p43_pool43_part_0030
    gPool8p43_pool43_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0063 : BasePool := (.leaf ⟨((-3341, 5600,
    -7588), (8512, -1675, -4984), (-4060, -8120, -4205)), 4, 2, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0064 : BasePool := (.leaf ⟨((493, -8260,
    5624), (580, 5645, 8240), (-9976, -80, 757)), 4, 2, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0065 : BasePool := (.node gPool8p43_pool43_part_0063
    gPool8p43_pool43_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0066 : BasePool := (.leaf ⟨((-8429, 5372,
    440), (5380, 8435, 80), (-328, 304, -9995)), 4, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0067 : BasePool := (.leaf ⟨((499, 9968, -700), (6160,
    245, 7880), (7868, -824, -6125)), 4, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0068 : BasePool := (.node gPool8p43_pool43_part_0066
    gPool8p43_pool43_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0069 : BasePool := (.node gPool8p43_pool43_part_0065
    gPool8p43_pool43_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0070 : BasePool := (.leaf ⟨((4027, -1036, -9100),
    (8764, 3323, 3500), (2660, -9380, 2245)), 4, 4, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0071 : BasePool := (.leaf ⟨((757, -9976, 80), (5624,
    493, 8260), (-8240, -580, 5645)), 4, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0072 : BasePool := (.node gPool8p43_pool43_part_0070
    gPool8p43_pool43_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0073 : BasePool := (.leaf ⟨((-4085, 3248, -8536), (-7120,
    -6989, 748), (-5720, 6380, 5165)), 4, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0074 : BasePool := (.leaf ⟨((8555, -3056, 4192), (-2320,
    -9485,
    -2180), (4640, 892, -8819)), 4, 5, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0075 : BasePool := (.node gPool8p43_pool43_part_0073
    gPool8p43_pool43_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0076 : BasePool := (.node gPool8p43_pool43_part_0072
    gPool8p43_pool43_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0077 : BasePool := (.node gPool8p43_pool43_part_0069
    gPool8p43_pool43_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0078 : BasePool := (.leaf ⟨((-7795, -5636,
    2752), (-6020, 7955, -760), (-1760, -2248, -9589)), 4, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0079 : BasePool := (.leaf ⟨((4805, 5620, -6740),
    (-7780, -827, -6236), (-4060, 8236, 3973)), 4, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0080 : BasePool := (.node gPool8p43_pool43_part_0078
    gPool8p43_pool43_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0081 : BasePool := (.leaf ⟨((4235, -9056,
    -392), (-4480, -1715, -8780), (7880, 3892, -4781)), 4, 6, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0082 : BasePool := (.leaf ⟨((5365, 2320,
    8120), (-5104, 8555, 928), (-6728, -4640, 5771)), 2, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0083 : BasePool := (.node gPool8p43_pool43_part_0081
    gPool8p43_pool43_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0084 : BasePool := (.node gPool8p43_pool43_part_0080
    gPool8p43_pool43_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0085 : BasePool := (.leaf ⟨((6601, 4370, 6118), (4370,
    -8855, 1610), (6118, 1610, -7751)), 3, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0086 : BasePool := (.leaf ⟨((-7675,
    3500, 5380), (-6380, -5075, -5800), (700, -7880, 6125)), 2, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0087 : BasePool := (.node gPool8p43_pool43_part_0085
    gPool8p43_pool43_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0088 : BasePool := (.leaf ⟨((-1715, 4480, 8780), (2320,
    8845, -4060), (-9580, 1340, -2555)), 2, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0089 : BasePool := (.leaf ⟨((-6989, -6380, 3248), (7148,
    -5965, 3664), (-400, 4880, 8725)), 2, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0090 : BasePool := (.node gPool8p43_pool43_part_0088
    gPool8p43_pool43_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0091 : BasePool := (.node gPool8p43_pool43_part_0087
    gPool8p43_pool43_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0092 : BasePool := (.node gPool8p43_pool43_part_0084
    gPool8p43_pool43_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0093 : BasePool := (.node gPool8p43_pool43_part_0077
    gPool8p43_pool43_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0094 : BasePool := (.leaf ⟨((-1595, 5452, -8236), (1060,
    8389, 5348), (9820, -20, -1915)),
    2, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0095 : BasePool := (.leaf ⟨((-7885, -3116, -5312), (-980,
    -7885, 6080), (-6080, 5312, 5909)), 4, 6,
    2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0096 : BasePool := (.node gPool8p43_pool43_part_0094
    gPool8p43_pool43_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0097 : BasePool := (.leaf ⟨((2185, 9614, 1702), (-2530,
    -1127, 9614), (9430, -2530, 2185)), 3, 5,
    0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0098 : BasePool := (.leaf ⟨((755, 1060, 9920), (-9860,
    1595,
    580), (-1520, -9820, 1165)), 3, 0, 15,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0099 : BasePool := (.node gPool8p43_pool43_part_0097
    gPool8p43_pool43_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0100 : BasePool := (.node gPool8p43_pool43_part_0096
    gPool8p43_pool43_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0101 : BasePool := (.leaf ⟨((7065, 5334, 4662), (-1470,
    -5337, 8334), (6930, -6570, -2985)),
    0, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0102 : BasePool := (.leaf ⟨((-5165, -4180, 7480), (8492,
    -1331, 5120), (-1144, 8992, 4235)), 3, 4,
    10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0103 : BasePool := (.node gPool8p43_pool43_part_0101
    gPool8p43_pool43_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0104 : BasePool := (.leaf ⟨((5965, -3664, -7148), (4880,
    8725, -400), (6380, -3248, 6989)), 3,
    6, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0105 : BasePool := (.leaf ⟨((4205, -4060, -8120), (2660,
    -8005, 5380), (-8680, -4420, -2285)), 2, 0,
    2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0106 : BasePool := (.node gPool8p43_pool43_part_0104
    gPool8p43_pool43_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0107 : BasePool := (.node gPool8p43_pool43_part_0103
    gPool8p43_pool43_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0108 : BasePool := (.node gPool8p43_pool43_part_0100
    gPool8p43_pool43_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0109 : BasePool := (.leaf ⟨((-5755, 4700, 6700), (-7300,
    755, -6800), (-3700,
    -8800, 2995)), 2, 0, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0110 : BasePool := (.leaf ⟨((-245, 200, 10000), (-9800,
    -2005, -200), (2000, -9800,
    245)), 3, 0, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0111 : BasePool := (.node gPool8p43_pool43_part_0109
    gPool8p43_pool43_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0112 : BasePool := (.leaf ⟨((-7785, -6030, -1770),
    (-1926,
    -393, 9810), (-5982,
    7974, -855)), 0, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0113 : BasePool := (.leaf ⟨((6009, -6138, 5130), (-2862,
    -7641, -5790), (7470, 2010,
    -6345)), 0, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0114 : BasePool := (.node gPool8p43_pool43_part_0112
    gPool8p43_pool43_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0115 : BasePool := (.node gPool8p43_pool43_part_0111
    gPool8p43_pool43_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0116 : BasePool := (.leaf ⟨((5515, 8320, 680), (-8224,
    5555,
    -1268),
    (-1432, 140, 9901)), 2, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0117 : BasePool := (.leaf ⟨((883, -9920, 956), (-4960,
    395,
    8680), (-8644,
    -1240, -4883)), 2, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0118 : BasePool := (.node gPool8p43_pool43_part_0116
    gPool8p43_pool43_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0119 : BasePool := (.leaf ⟨((-7405, -6460, -1880),
    (-6212,
    5491, 5600),
    (-2584, 5312, -8075)), 2, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0120 : BasePool := (.leaf ⟨((-6005, -4640, -6520), (8000,
    -3277, -5036),
    (200, -8236, 5677)), 2, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0121 : BasePool := (.node gPool8p43_pool43_part_0119
    gPool8p43_pool43_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0122 : BasePool := (.node gPool8p43_pool43_part_0118
    gPool8p43_pool43_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0123 : BasePool := (.node gPool8p43_pool43_part_0115
    gPool8p43_pool43_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0124 : BasePool := (.node gPool8p43_pool43_part_0108
    gPool8p43_pool43_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0125 : BasePool := (.node gPool8p43_pool43_part_0093
    gPool8p43_pool43_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0126 : BasePool := (.node gPool8p43_pool43_part_0062
    gPool8p43_pool43_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0127 : BasePool := (.leaf ⟨((-4805, -7916, 3788), (2020,
    3205, 9260), (-8540, 5212, 59)), 2, 6, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0128 : BasePool := (.leaf ⟨((-2933, 8120, 5056), (3080,
    -4205, 8540), (9056, 4060, -1267)), 3, 2, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0129 : BasePool := (.node gPool8p43_pool43_part_0127
    gPool8p43_pool43_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0130 : BasePool := (.leaf ⟨((-9715, 2020, 1280), (-1508,
    -9331, 3280), (1856, 2992, 9365)), 3, 4, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0131 : BasePool := (.leaf ⟨((-8645, -4540, -2180), (52,
    -4411, 8980), (-5036, 7748, 3835)), 3, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0132 : BasePool := (.node gPool8p43_pool43_part_0130
    gPool8p43_pool43_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0133 : BasePool := (.node gPool8p43_pool43_part_0129
    gPool8p43_pool43_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0134 : BasePool := (.leaf ⟨((-9845, 1760, 280), (1280,
    8077,
    -5764), (-1240, -5636, -8173)), 3, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0135 : BasePool := (.leaf ⟨((5555, 8224, 1268), (-8320,
    5515, 680), (-140, -1432, 9901)), 3, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0136 : BasePool := (.node gPool8p43_pool43_part_0134
    gPool8p43_pool43_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0137 : BasePool := (.leaf ⟨((595, -4940, -8680), (-1460,
    -8645, 4820), (-9880, 980, -1235)), 2, 0, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0138 : BasePool := (.leaf ⟨((-6805, 6560, 3280), (-6560,
    -7445, 1280), (3280, -1280, 9365)), 2, 0, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0139 : BasePool := (.node gPool8p43_pool43_part_0137
    gPool8p43_pool43_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0140 : BasePool := (.node gPool8p43_pool43_part_0136
    gPool8p43_pool43_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0141 : BasePool := (.node gPool8p43_pool43_part_0133
    gPool8p43_pool43_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0142 : BasePool := (.leaf ⟨((-4089, -7830, -4698),
    (-8910,
    2295, 3930), (-1998, 5790, -7911)), 0,
    3, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0143 : BasePool := (.leaf ⟨((-4393, 5474, 7130), (6670,
    -3335, 6670), (6026, 7682, -2185)), 1, 4, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0144 : BasePool := (.node gPool8p43_pool43_part_0142
    gPool8p43_pool43_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0145 : BasePool := (.leaf ⟨((-7445, 4960, -4480), (4960,
    -395, -8680), (-4480, -8680, -2165)), 2, 0,
    12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0146 : BasePool := (.leaf ⟨((-235, 1280, -9920), (1280,
    9845, 1240), (9920, -1240, -395)), 2, 0, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0147 : BasePool := (.node gPool8p43_pool43_part_0145
    gPool8p43_pool43_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0148 : BasePool := (.node gPool8p43_pool43_part_0144
    gPool8p43_pool43_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0149 : BasePool := (.leaf ⟨((9275, -2900, -2380), (-620,
    5075, -8600), (3700, 8120, 4525)),
    3, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0150 : BasePool := (.leaf ⟨((955, -9940, -620), (-6860,
    -205, -7280), (7220, 1120, -6835)), 3, 0, 8,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0151 : BasePool := (.node gPool8p43_pool43_part_0149
    gPool8p43_pool43_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0152 : BasePool := (.leaf ⟨((-3475, 8120, 4700), (-200,
    -5075, 8620), (9380, 2900, 1925)), 1, 0, 9,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0153 : BasePool := (.leaf ⟨((7685, -6380, -580), (-4820,
    -6355, 6040), (-4220, -4360, -7955)), 3, 0, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0154 : BasePool := (.node gPool8p43_pool43_part_0152
    gPool8p43_pool43_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0155 : BasePool := (.node gPool8p43_pool43_part_0151
    gPool8p43_pool43_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0156 : BasePool := (.node gPool8p43_pool43_part_0148
    gPool8p43_pool43_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0157 : BasePool := (.node gPool8p43_pool43_part_0141
    gPool8p43_pool43_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0158 : BasePool := (.leaf ⟨((9351, -2610, 2418), (3510,
    5655, -7470), (582,
    7830, 6201)), 0, 2, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0159 : BasePool := (.leaf ⟨((2985, 3870, 8730), (9414,
    -2727, -2010), (1602, 8814,
    -4455)), 0, 4, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0160 : BasePool := (.node gPool8p43_pool43_part_0158
    gPool8p43_pool43_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0161 : BasePool := (.leaf ⟨((7545, 6570, -90), (2610,
    -2871,
    9222), (6030, -6978,
    -3879)), 0, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0162 : BasePool := (.leaf ⟨((2745, 4950, 8250), (990,
    -8679,
    4878), (9570, -522, -2871)),
    0, 5, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0163 : BasePool := (.node gPool8p43_pool43_part_0161
    gPool8p43_pool43_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0164 : BasePool := (.node gPool8p43_pool43_part_0160
    gPool8p43_pool43_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0165 : BasePool := (.leaf ⟨((-1305, 9918, 174), (5130,
    825,
    -8550), (-8490, -1026,
    -5193)), 0, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0166 : BasePool := (.leaf ⟨((-2387, -2216, 9460), (8984,
    -4213, 1280), (3700, 8800,
    2995)), 1, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0167 : BasePool := (.node gPool8p43_pool43_part_0165
    gPool8p43_pool43_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0168 : BasePool := (.leaf ⟨((4309, 6712, 6040), (8680,
    -1235, -4820), (-2488, 7316,
    -6355)), 1, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0169 : BasePool := (.leaf ⟨((1525, -8600, -4880), (-5608,
    -4819, 6740), (-8144, 1708,
    -5555)), 1, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0170 : BasePool := (.node gPool8p43_pool43_part_0168
    gPool8p43_pool43_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0171 : BasePool := (.node gPool8p43_pool43_part_0167
    gPool8p43_pool43_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0172 : BasePool := (.node gPool8p43_pool43_part_0164
    gPool8p43_pool43_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0173 : BasePool := (.leaf ⟨((5051, -8620, -532), (5732,
    2885,
    7676), (-6460, -4180, 6395)), 1, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0174 : BasePool := (.leaf ⟨((811, 9880, -1352), (1352,
    1235,
    9836),
    (9880, -980, -1235)), 1, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0175 : BasePool := (.node gPool8p43_pool43_part_0173
    gPool8p43_pool43_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0176 : BasePool := (.leaf ⟨((365, 9320, 3620), (2456,
    -3595,
    9008),
    (9692, 560, -2419)), 1, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0177 : BasePool := (.leaf ⟨((3445, -7160, -6080), (9272,
    3629, 980), (1504,
    -5972, 7885)), 1, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0178 : BasePool := (.node gPool8p43_pool43_part_0176
    gPool8p43_pool43_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0179 : BasePool := (.node gPool8p43_pool43_part_0175
    gPool8p43_pool43_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0180 : BasePool := (.leaf ⟨((-5621, 7528, -3440), (-3560,
    1555,
    9220), (7472, 6404, 1805)), 1, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0181 : BasePool := (.leaf ⟨((-1915, 20, -9820), (5348,
    -8389, -1060),
    (-8236, -5452, 1595)), 1, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0182 : BasePool := (.node gPool8p43_pool43_part_0180
    gPool8p43_pool43_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0183 : BasePool := (.leaf ⟨((-3539, 9352, 340), (6040,
    2005,
    7720),
    (7148, 2936, -6355)), 1, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0184 : BasePool := (.leaf ⟨((-8005, -5380, -2660), (-596,
    5125, -8572),
    (5972, -6700, -4421)), 2, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0185 : BasePool := (.node gPool8p43_pool43_part_0183
    gPool8p43_pool43_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0186 : BasePool := (.node gPool8p43_pool43_part_0182
    gPool8p43_pool43_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0187 : BasePool := (.node gPool8p43_pool43_part_0179
    gPool8p43_pool43_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0188 : BasePool := (.node gPool8p43_pool43_part_0172
    gPool8p43_pool43_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0189 : BasePool := (.node gPool8p43_pool43_part_0157
    gPool8p43_pool43_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0190 : BasePool := (.leaf ⟨((1301,
    32, -9920), (-4640, 8845, -580), (8768, 4676, 1165)), 2, 4, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0191 : BasePool := (.leaf ⟨((-3475, 5468,
    7624), (-4700, -8051, 3632), (8120, -2320, 5365)), 2, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0192 : BasePool := (.node gPool8p43_pool43_part_0190
    gPool8p43_pool43_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0193 : BasePool := (.leaf ⟨((-5125,
    -3508, -7844), (7900, 1669, -5908), (3380, -9220, 1915)), 2, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0194 : BasePool := (.leaf ⟨((-3955, 9152,
    -836), (-1760, 139, 9848), (9020, 4040, 1555)), 2, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0195 : BasePool := (.node gPool8p43_pool43_part_0193
    gPool8p43_pool43_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0196 : BasePool := (.node gPool8p43_pool43_part_0192
    gPool8p43_pool43_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0197 : BasePool := (.leaf ⟨((2005,
    -9800, 200), (7960, 1747, 5804), (-5720, -1004, 8147)), 2, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0198 : BasePool := (.leaf ⟨((-3661, -6080,
    7052), (4448, 5515, 7064), (-8180, 5720, 685)), 3, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0199 : BasePool := (.node gPool8p43_pool43_part_0197
    gPool8p43_pool43_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0200 : BasePool := (.leaf ⟨((3851, 3280,
    -8632), (-9232, 1165, -3676), (-200, 9380, 3475)), 3, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0201 : BasePool := (.leaf ⟨((-3955, -1760, 9020),
    (9152, 139, 4040), (-836, 9848, 1555)), 3, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0202 : BasePool := (.node gPool8p43_pool43_part_0200
    gPool8p43_pool43_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0203 : BasePool := (.node gPool8p43_pool43_part_0199
    gPool8p43_pool43_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0204 : BasePool := (.node gPool8p43_pool43_part_0196
    gPool8p43_pool43_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0205 : BasePool := (.leaf ⟨((-4213,
    -2216, -8800), (-8984, 2387, 3700), (1280, 9460, -2995)), 3, 4, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0206 : BasePool := (.leaf ⟨((7301, 532,
    -6820), (-5180, -6085, -6020), (-4468, 7924, -4165)), 3, 4, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0207 : BasePool := (.node gPool8p43_pool43_part_0205
    gPool8p43_pool43_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0208 : BasePool := (.leaf ⟨((1925,
    -1412, 9716), (2900, 9541, 812), (-9380, 2660, 2245)), 3, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0209 : BasePool := (.leaf ⟨((-3245, 1100,
    9400), (-9460, -83, -3256), (-280, -9944, 1067)), 3, 6, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0210 : BasePool := (.node gPool8p43_pool43_part_0208
    gPool8p43_pool43_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0211 : BasePool := (.node gPool8p43_pool43_part_0207
    gPool8p43_pool43_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0212 : BasePool := (.leaf ⟨((4025, -2254, -8878), (-8050,
    -5497, -2254), (-4370, 8050, -4025)), 1, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0213 : BasePool := (.leaf ⟨((499, -9968, 700), (-6160,
    245,
    7880), (-7868, -824, -6125)), 1, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0214 : BasePool := (.node gPool8p43_pool43_part_0212
    gPool8p43_pool43_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0215 : BasePool := (.leaf ⟨((7795, 1180, 6160), (-2204,
    9715, 928), (-5872, -2080, 7829)), 1, 2, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0216 : BasePool := (.leaf ⟨((5755, 6700, -4700), (3620,
    -7237, -5884), (-7340, 1684, -6587)), 1, 6, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0217 : BasePool := (.node gPool8p43_pool43_part_0215
    gPool8p43_pool43_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0218 : BasePool := (.node gPool8p43_pool43_part_0214
    gPool8p43_pool43_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0219 : BasePool := (.node gPool8p43_pool43_part_0211
    gPool8p43_pool43_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0220 : BasePool := (.node gPool8p43_pool43_part_0204
    gPool8p43_pool43_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0221 : BasePool := (.leaf ⟨((-5911, -2990, -7498), (8050,
    -1495, -5750), (598, -9430,
    3289)), 3, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0222 : BasePool := (.leaf ⟨((-6873, -6786, -2610),
    (-6570,
    7335, -1770), (3114, 498,
    -9495)), 0, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0223 : BasePool := (.node gPool8p43_pool43_part_0221
    gPool8p43_pool43_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0224 : BasePool := (.leaf ⟨((4595, 2960, 8380), (4640,
    -8845, 580), (7580, 3620,
    -5435)), 2, 0, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0225 : BasePool := (.leaf ⟨((1431, -2958, -9450), (8358,
    5481, -450), (5310, -7830,
    3255)), 0, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0226 : BasePool := (.node gPool8p43_pool43_part_0224
    gPool8p43_pool43_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0227 : BasePool := (.node gPool8p43_pool43_part_0223
    gPool8p43_pool43_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0228 : BasePool := (.leaf ⟨((-6283, 4256, 6520), (-6656,
    -7283, -1660),
    (4040, -5380, 7405)), 2, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0229 : BasePool := (.leaf ⟨((7405, 4040, 5380), (5240,
    1555,
    -8380), (-4220,
    9020, -965)), 3, 0, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0230 : BasePool := (.node gPool8p43_pool43_part_0228
    gPool8p43_pool43_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0231 : BasePool := (.leaf ⟨((3851, -8632, 3280), (200,
    -3475, -9380), (9232,
    3676, -1165)), 2, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0232 : BasePool := (.leaf ⟨((3973, 8236, -4060), (9164,
    -3277, 2320), (580, -4640,
    -8845)), 2, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0233 : BasePool := (.node gPool8p43_pool43_part_0231
    gPool8p43_pool43_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0234 : BasePool := (.node gPool8p43_pool43_part_0230
    gPool8p43_pool43_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0235 : BasePool := (.node gPool8p43_pool43_part_0227
    gPool8p43_pool43_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0236 : BasePool := (.leaf ⟨((-2605, -7340, -6280),
    (-2540,
    -5755,
    7780), (-9320, 3620, -365)), 3, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0237 : BasePool := (.leaf ⟨((1925, 2900, -9380), (8620,
    -5075, 200),
    (-4700, -8120, -3475)), 2, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0238 : BasePool := (.node gPool8p43_pool43_part_0236
    gPool8p43_pool43_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0239 : BasePool := (.leaf ⟨((-245, -200, -10000), (9800,
    -2005,
    -200), (-2000, -9800, 245)), 2, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0240 : BasePool := (.leaf ⟨((-5965, -3520, -7220), (4880,
    5555,
    -6740), (6380, -7540, -1595)), 2, 0, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0241 : BasePool := (.node gPool8p43_pool43_part_0239
    gPool8p43_pool43_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0242 : BasePool := (.node gPool8p43_pool43_part_0238
    gPool8p43_pool43_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0243 : BasePool := (.leaf ⟨((-6835, -7280, 620),
    (-1120, 205, -9940), (7220, -6860, -955)), 3, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0244 : BasePool := (.leaf ⟨((1431, 2958, 9450), (-8358,
    5481, -450), (-5310, -7830, 3255)), 0, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0245 : BasePool := (.node gPool8p43_pool43_part_0243
    gPool8p43_pool43_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0246 : BasePool := (.leaf ⟨((-5655, -3510, -7470),
    (-6786, -3177, 6630), (-4698, 8814, -585)), 0, 4, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0247 : BasePool := (.leaf ⟨((-5655, -7290, -3870),
    (-2610, -2871, 9222), (-7830, 6222, -279)), 0, 5, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0248 : BasePool := (.node gPool8p43_pool43_part_0246
    gPool8p43_pool43_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0249 : BasePool := (.node gPool8p43_pool43_part_0245
    gPool8p43_pool43_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0250 : BasePool := (.node gPool8p43_pool43_part_0242
    gPool8p43_pool43_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0251 : BasePool := (.node gPool8p43_pool43_part_0235
    gPool8p43_pool43_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0252 : BasePool := (.node gPool8p43_pool43_part_0220
    gPool8p43_pool43_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0253 : BasePool := (.node gPool8p43_pool43_part_0189
    gPool8p43_pool43_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0254 : BasePool := (.node gPool8p43_pool43_part_0126
    gPool8p43_pool43_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0255 : BasePool := (.leaf ⟨((-4455, -7686, 4602), (8190,
    -5577, -1386), (3630, 3150, 8775)),
    0, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0256 : BasePool := (.leaf ⟨((6345, 7710, 630), (6090,
    -5481,
    5742), (4770, -3258, -8169)), 0, 5, 6,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0257 : BasePool := (.node gPool8p43_pool43_part_0255
    gPool8p43_pool43_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0258 : BasePool := (.leaf ⟨((5895, 3090, 7470), (4710,
    6201,
    -6282), (-6570, 7218, 2199)), 0, 5, 9,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0259 : BasePool := (.leaf ⟨((1305, -9810, -1470), (-7830,
    -1929, 5922), (-6090, 378, -7929)), 0, 6, 19,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0260 : BasePool := (.node gPool8p43_pool43_part_0258
    gPool8p43_pool43_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0261 : BasePool := (.node gPool8p43_pool43_part_0257
    gPool8p43_pool43_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0262 : BasePool := (.leaf ⟨((9275, 2900, 2380), (620,
    5075,
    -8600), (-3700, 8120, 4525)), 2,
    0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0263 : BasePool := (.leaf ⟨((-7545, -2610, -6030), (1926,
    -9657, 1770), (-6282, 174, 7785)), 0, 1, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0264 : BasePool := (.node gPool8p43_pool43_part_0262
    gPool8p43_pool43_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0265 : BasePool := (.leaf ⟨((-3465, -1470, 9270), (-906,
    -9783, -1890), (9342, -1494, 3255)), 0, 1,
    20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0266 : BasePool := (.leaf ⟨((-7305, -6570, -1890),
    (-5778,
    4455, 6846), (-3654, 6090, -7047)), 0, 2, 6,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0267 : BasePool := (.node gPool8p43_pool43_part_0265
    gPool8p43_pool43_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0268 : BasePool := (.node gPool8p43_pool43_part_0264
    gPool8p43_pool43_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0269 : BasePool := (.node gPool8p43_pool43_part_0261
    gPool8p43_pool43_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0270 : BasePool := (.leaf ⟨((5577, -7686, -3150), (-8190,
    -4455, -3630), (1386, 4602,
    -8775)), 0, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0271 : BasePool := (.leaf ⟨((3177, 8814, -3510), (6630,
    585,
    7470), (6786, -4698, -5655)),
    0, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0272 : BasePool := (.node gPool8p43_pool43_part_0270
    gPool8p43_pool43_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0273 : BasePool := (.leaf ⟨((6777, 1014, 7290), (-2850,
    -8775, 3870), (6786, -4698,
    -5655)), 0, 4, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0274 : BasePool := (.leaf ⟨((7545, -6570, 90), (-2610,
    -2871, 9222), (-6030, -6978,
    -3879)), 0, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0275 : BasePool := (.node gPool8p43_pool43_part_0273
    gPool8p43_pool43_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0276 : BasePool := (.node gPool8p43_pool43_part_0272
    gPool8p43_pool43_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0277 : BasePool := (.leaf ⟨((7785, -174, -6282), (1770,
    9657, 1926),
    (6030, -2610, 7545)), 0, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0278 : BasePool := (.leaf ⟨((-5895, -6954, -4122),
    (-7710,
    3303, 5454),
    (-2430, 6390, -7305)), 0, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0279 : BasePool := (.node gPool8p43_pool43_part_0277
    gPool8p43_pool43_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0280 : BasePool := (.leaf ⟨((-4455, 8190, 3630), (-6570,
    -231,
    -7542), (-6090, -5742, 5481)), 0, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0281 : BasePool := (.leaf ⟨((-9495, 150, 3150), (-3090,
    -2439,
    -9198), (630, -9702, 2361)), 0, 6, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0282 : BasePool := (.node gPool8p43_pool43_part_0280
    gPool8p43_pool43_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0283 : BasePool := (.node gPool8p43_pool43_part_0279
    gPool8p43_pool43_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0284 : BasePool := (.node gPool8p43_pool43_part_0276
    gPool8p43_pool43_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0285 : BasePool := (.node gPool8p43_pool43_part_0269
    gPool8p43_pool43_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0286 : BasePool := (.leaf ⟨((6541,
    5788, 4880), (-2660, 7795, -5680), (-7088, 2416, 6635)), 2, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0287 : BasePool := (.leaf ⟨((-6139, -4420,
    -6548), (-52, 8315, -5564), (7900, -3380, -5125)), 2, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0288 : BasePool := (.node gPool8p43_pool43_part_0286
    gPool8p43_pool43_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0289 : BasePool := (.leaf ⟨((-595,
    -8680, -4940), (-7096, -3115, 6328), (-7028, 3880, -5971)), 2, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0290 : BasePool := (.leaf ⟨((-2995,
    -1420, -9440), (-9484, -685, 3112), (-1088, 9880, -1141)), 2, 3, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0291 : BasePool := (.node gPool8p43_pool43_part_0289
    gPool8p43_pool43_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0292 : BasePool := (.node gPool8p43_pool43_part_0288
    gPool8p43_pool43_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0293 : BasePool := (.leaf ⟨((2059, -9512, -2320), (1240,
    2605, -9580), (9712, 1684, 1715)), 2, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0294 : BasePool := (.leaf ⟨((1285, -7028, 7004), (-4220,
    -6779, -6028), (8980, -2180, -3835)), 2, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0295 : BasePool := (.node gPool8p43_pool43_part_0293
    gPool8p43_pool43_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0296 : BasePool := (.leaf ⟨((3245, -9460, 280), (-1100,
    -83,
    9944), (-9400, -3256, -1067)), 2, 6, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0297 : BasePool := (.leaf ⟨((-4717, -7256, -5020), (8744,
    -3083, -3760), (1180, -6160, 7795)), 3, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0298 : BasePool := (.node gPool8p43_pool43_part_0296
    gPool8p43_pool43_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0299 : BasePool := (.node gPool8p43_pool43_part_0295
    gPool8p43_pool43_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0300 : BasePool := (.node gPool8p43_pool43_part_0292
    gPool8p43_pool43_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0301 : BasePool := (.leaf ⟨((3947, -9104, 1280), (-6896,
    -3853, -6140), (6080, 1540, -7795)), 3, 1,
    17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0302 : BasePool := (.leaf ⟨((1397, 8896, -4360), (-6496,
    4147, 6380), (7480, 1940, 6355)), 3, 1, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0303 : BasePool := (.node gPool8p43_pool43_part_0301
    gPool8p43_pool43_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0304 : BasePool := (.leaf ⟨((-4205, 2660, 8680), (8932,
    -499, 4480), (1624, 9632, -2165)), 3, 1, 22,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0305 : BasePool := (.leaf ⟨((2059, 9512, 2320), (9640,
    -1555, -2180), (-1712, 2684, -9485)), 3, 1, 24,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0306 : BasePool := (.node gPool8p43_pool43_part_0304
    gPool8p43_pool43_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0307 : BasePool := (.node gPool8p43_pool43_part_0303
    gPool8p43_pool43_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0308 : BasePool := (.leaf ⟨((-6139, 4420, 6548), (52,
    8315,
    -5564), (-7900, -3380, -5125)),
    3, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0309 : BasePool := (.leaf ⟨((9019, 1508, 4060), (-3380,
    8315, 4420), (-2708, -5356, 8005)), 3, 4,
    12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0310 : BasePool := (.node gPool8p43_pool43_part_0308
    gPool8p43_pool43_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0311 : BasePool := (.leaf ⟨((-5125, 3508, 7844), (-7900,
    1669, -5908), (-3380, -9220, 1915)), 3,
    5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0312 : BasePool := (.leaf ⟨((-7795, 4, 6272), (4220,
    7405,
    5240), (-4640, 6728, -5771)), 3, 5, 5,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0313 : BasePool := (.node gPool8p43_pool43_part_0311
    gPool8p43_pool43_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0314 : BasePool := (.node gPool8p43_pool43_part_0310
    gPool8p43_pool43_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0315 : BasePool := (.node gPool8p43_pool43_part_0307
    gPool8p43_pool43_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0316 : BasePool := (.node gPool8p43_pool43_part_0300
    gPool8p43_pool43_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0317 : BasePool := (.node gPool8p43_pool43_part_0285
    gPool8p43_pool43_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0318 : BasePool := (.leaf ⟨((6355, 7316, 2488), (-4820,
    1235, 8680),
    (6040, -6712, 4309)), 3, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0319 : BasePool := (.leaf ⟨((5555, 1708, 8144), (6740,
    4819,
    -5608), (-4880,
    8600, 1525)), 3, 5, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0320 : BasePool := (.node gPool8p43_pool43_part_0318
    gPool8p43_pool43_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0321 : BasePool := (.leaf ⟨((5365, 6728, 5104), (-4280,
    7379, -5228),
    (-7280, 620, 6835)), 3, 5, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0322 : BasePool := (.leaf ⟨((365, -9992, 356), (9320,
    469,
    3608), (-3620,
    200, 9325)), 3, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0323 : BasePool := (.node gPool8p43_pool43_part_0321
    gPool8p43_pool43_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0324 : BasePool := (.node gPool8p43_pool43_part_0320
    gPool8p43_pool43_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0325 : BasePool := (.leaf ⟨((1595, 8236, -5452), (-6380,
    5075, 5800),
    (7540, 2552, 6061)), 3, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0326 : BasePool := (.leaf ⟨((-3115, -5320, -7880),
    (-6920,
    6955, -1960), (6520,
    4840, -5845)), 2, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0327 : BasePool := (.node gPool8p43_pool43_part_0325
    gPool8p43_pool43_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0328 : BasePool := (.leaf ⟨((-5755, -4700, -6700), (7300,
    755, -6800),
    (3700, -8800, 2995)), 3, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0329 : BasePool := (.leaf ⟨((-7305, -2430, 6390), (-6390,
    5751, -5118),
    (-2430, -7818, -5751)), 0, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0330 : BasePool := (.node gPool8p43_pool43_part_0328
    gPool8p43_pool43_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0331 : BasePool := (.node gPool8p43_pool43_part_0327
    gPool8p43_pool43_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0332 : BasePool := (.node gPool8p43_pool43_part_0324
    gPool8p43_pool43_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0333 : BasePool := (.leaf ⟨((-5965, 6380, -4880),
    (7220, 1595, -6740), (-3520, -7540, -5555)), 2, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0334 : BasePool := (.leaf ⟨((2285, -8120, -5380),
    (8680, 4205, -2660), (4420, -4060, 8005)), 3, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0335 : BasePool := (.node gPool8p43_pool43_part_0333
    gPool8p43_pool43_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0336 : BasePool := (.leaf ⟨((3205, -7220, 6140),
    (2020, 6853, 7004), (-9260, -1004, 3653)), 2, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0337 : BasePool := (.leaf ⟨((-6805, 7328, 304), (-1760,
    -1229, -9772), (-7120, -6700, 2125)), 2, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0338 : BasePool := (.node gPool8p43_pool43_part_0336
    gPool8p43_pool43_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0339 : BasePool := (.node gPool8p43_pool43_part_0335
    gPool8p43_pool43_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0340 : BasePool := (.leaf ⟨((7955, 760,
    6020), (-2248, 9589, 1760), (-5636, -2752, 7795)), 3, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0341 : BasePool := (.leaf ⟨((2605, 9320, -2540),
    (-9640, 2677, -64), (620, 2464, 9677)), 3, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0342 : BasePool := (.node gPool8p43_pool43_part_0340
    gPool8p43_pool43_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0343 : BasePool := (.leaf ⟨((-7047, -3654, -6090),
    (6090, 1305, -7830), (3654, -9222, 1305)), 0, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0344 : BasePool := (.leaf ⟨((-5755, 2540, 7780), (7340,
    -2605, 6280), (3620, 9320, -365)), 2, 0, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0345 : BasePool := (.node gPool8p43_pool43_part_0343
    gPool8p43_pool43_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0346 : BasePool := (.node gPool8p43_pool43_part_0342
    gPool8p43_pool43_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0347 : BasePool := (.node gPool8p43_pool43_part_0339
    gPool8p43_pool43_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0348 : BasePool := (.node gPool8p43_pool43_part_0332
    gPool8p43_pool43_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0349 : BasePool := (.leaf ⟨((1925, -2900, 9380), (-8620,
    -5075, 200), (4700, -8120, -3475)), 3, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0350 : BasePool := (.leaf ⟨((903,
    3654, -9270), (-9810, -1305, -1470), (-1746, 9222, 3465)), 0, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0351 : BasePool := (.node gPool8p43_pool43_part_0349
    gPool8p43_pool43_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0352 : BasePool := (.leaf ⟨((-1065, 8730, 4770), (2034,
    4887, -8490), (-9738, 66, -2295)), 0, 1, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0353 : BasePool := (.leaf ⟨((-6035, 3016, 7388), (7480,
    5365, 3920), (-2780, 7888, -5491)), 2, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0354 : BasePool := (.node gPool8p43_pool43_part_0352
    gPool8p43_pool43_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0355 : BasePool := (.node gPool8p43_pool43_part_0351
    gPool8p43_pool43_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0356 : BasePool := (.leaf ⟨((8435, 5380, 80), (5372,
    -8429,
    440), (304, -328, -9995)), 3, 1, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0357 : BasePool := (.leaf ⟨((-8459, 4088, -3440), (-4360,
    -9005, 20), (-3088, 1516, 9395)), 3, 1, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0358 : BasePool := (.node gPool8p43_pool43_part_0356
    gPool8p43_pool43_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0359 : BasePool := (.leaf ⟨((2605, -8980, -3560), (7340,
    -557, 6776), (-6280, -4376, 6443)), 3, 6, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0360 : BasePool := (.leaf ⟨((7337, 1334, 6670), (-5750,
    -4025, 7130), (3634, -9062, -2185)), 2, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0361 : BasePool := (.node gPool8p43_pool43_part_0359
    gPool8p43_pool43_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0362 : BasePool := (.node gPool8p43_pool43_part_0358
    gPool8p43_pool43_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0363 : BasePool := (.node gPool8p43_pool43_part_0355
    gPool8p43_pool43_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0364 : BasePool := (.leaf ⟨((6777, -1014, -7290), (2850,
    -8775, 3870), (-6786, -4698, -5655)), 0,
    1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0365 : BasePool := (.leaf ⟨((4953, -4446, -7470), (4950,
    -5625, 6630), (-7146, -6978, -585)), 0, 1,
    19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0366 : BasePool := (.node gPool8p43_pool43_part_0364
    gPool8p43_pool43_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0367 : BasePool := (.leaf ⟨((5415, 7974, 2682), (3870,
    -5193, 7626), (7470, -3090, -5895)), 0,
    5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0368 : BasePool := (.leaf ⟨((-9495, -150, -3150), (3090,
    -2439, -9198), (-630, -9702, 2361)), 0, 6,
    17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0369 : BasePool := (.node gPool8p43_pool43_part_0367
    gPool8p43_pool43_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0370 : BasePool := (.node gPool8p43_pool43_part_0366
    gPool8p43_pool43_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0371 : BasePool := (.leaf ⟨((-3629, -5972, 7160), (980,
    -7885, -6080), (9272, -1504,
    3445)), 2, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0372 : BasePool := (.leaf ⟨((8557, 4060, 3224), (2780,
    -8845, 3760), (4376, -2320, -8693)),
    2, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0373 : BasePool := (.node gPool8p43_pool43_part_0371
    gPool8p43_pool43_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0374 : BasePool := (.leaf ⟨((-7685, 6196, 1628), (580,
    3205,
    -9460), (-6380, -7172,
    -2821)), 2, 5, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0375 : BasePool := (.leaf ⟨((571, -7372, -6740), (-2660,
    6395, -7220), (9628, 2204,
    -1595)), 3, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0376 : BasePool := (.node gPool8p43_pool43_part_0374
    gPool8p43_pool43_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0377 : BasePool := (.node gPool8p43_pool43_part_0373
    gPool8p43_pool43_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0378 : BasePool := (.node gPool8p43_pool43_part_0370
    gPool8p43_pool43_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0379 : BasePool := (.node gPool8p43_pool43_part_0363
    gPool8p43_pool43_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0380 : BasePool := (.node gPool8p43_pool43_part_0348
    gPool8p43_pool43_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0381 : BasePool := (.node gPool8p43_pool43_part_0317
    gPool8p43_pool43_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0382 : BasePool := (.leaf ⟨((499, -700,
    -9968), (-7868, 6125, -824), (6160, 7880, -245)), 3, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0383 : BasePool := (.leaf ⟨((-8555, -2320,
    -4640), (2320, 6293, -7424), (4640, -7424, -4843)), 3, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0384 : BasePool := (.node gPool8p43_pool43_part_0382
    gPool8p43_pool43_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0385 : BasePool := (.leaf ⟨((1495,
    -9890, 230), (3266, 713, 9430), (-9338, -1334, 3335)), 2, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0386 : BasePool := (.leaf ⟨((3443, 5120,
    7876), (-8000, 5995, -400), (-4924, -6160, 6157)), 2, 3, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0387 : BasePool := (.node gPool8p43_pool43_part_0385
    gPool8p43_pool43_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0388 : BasePool := (.node gPool8p43_pool43_part_0384
    gPool8p43_pool43_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0389 : BasePool := (.leaf ⟨((-7955, -4484, 4088), (4220,
    755, 9040), (-4360, 8912, 1291)), 2, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0390 : BasePool := (.leaf ⟨((595,
    -8680, -4940), (4760, 4597, -7504), (8780, -1904, 4403)), 3, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0391 : BasePool := (.node gPool8p43_pool43_part_0389
    gPool8p43_pool43_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0392 : BasePool := (.leaf ⟨((-5755, -7780, -2540),
    (-3620,
    -365, 9320), (-7340, 6280, -2605)), 2, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0393 : BasePool := (.leaf ⟨((6635, 4880, 5680), (2320,
    -8555, 4640), (7120, -1760, -6805)), 2, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0394 : BasePool := (.node gPool8p43_pool43_part_0392
    gPool8p43_pool43_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0395 : BasePool := (.node gPool8p43_pool43_part_0391
    gPool8p43_pool43_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0396 : BasePool := (.node gPool8p43_pool43_part_0388
    gPool8p43_pool43_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0397 : BasePool := (.leaf ⟨((2605, 9640, 620), (3560,
    -1555,
    9220), (8980, -2180, -3835)), 2, 0,
    14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0398 : BasePool := (.leaf ⟨((-4235, -5120, -7480),
    (-4480,
    -5995, 6640), (-7880, 6160, 245)), 2, 0, 7,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0399 : BasePool := (.node gPool8p43_pool43_part_0397
    gPool8p43_pool43_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0400 : BasePool := (.leaf ⟨((-5845, 8120, 40), (7480,
    5365,
    3920), (3160, 2320, -9205)), 2, 0, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0401 : BasePool := (.leaf ⟨((3245, -9400, -1100), (-7400,
    -3245, 5900), (-5900, -1100, -8005)), 2, 0, 8,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0402 : BasePool := (.node gPool8p43_pool43_part_0400
    gPool8p43_pool43_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0403 : BasePool := (.node gPool8p43_pool43_part_0399
    gPool8p43_pool43_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0404 : BasePool := (.leaf ⟨((-1305, 6090, -7830), (-1470,
    -7929, -5922), (-9810, 378,
    1929)), 0, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0405 : BasePool := (.leaf ⟨((-5655, 7290, 3870), (2610,
    -2871, 9222), (7830, 6222, -279)),
    0, 5, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0406 : BasePool := (.node gPool8p43_pool43_part_0404
    gPool8p43_pool43_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0407 : BasePool := (.leaf ⟨((-4235, 7480, 5120), (7880,
    245,
    6160), (4480, 6640, -5995)),
    2, 0, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0408 : BasePool := (.leaf ⟨((-2995, -6800, -6700),
    (-8800,
    -755, 4700), (-3700, 7300, -5755)), 3,
    0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0409 : BasePool := (.node gPool8p43_pool43_part_0407
    gPool8p43_pool43_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0410 : BasePool := (.node gPool8p43_pool43_part_0406
    gPool8p43_pool43_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0411 : BasePool := (.node gPool8p43_pool43_part_0403
    gPool8p43_pool43_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0412 : BasePool := (.node gPool8p43_pool43_part_0396
    gPool8p43_pool43_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0413 : BasePool := (.leaf ⟨((-8793, -174, 4770), (4710,
    1305, 8730),
    (-774, 9918, -1065)), 0, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0414 : BasePool := (.leaf ⟨((8361, 4698, 2850), (5202,
    -8439, -1350), (1770,
    2610, -9495)), 0, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0415 : BasePool := (.node gPool8p43_pool43_part_0413
    gPool8p43_pool43_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0416 : BasePool := (.leaf ⟨((-3609, -1770, -9162), (9330,
    -855, -3510),
    (-162, -9810, 1959)), 0, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0417 : BasePool := (.leaf ⟨((-1929, 7830, -5922), (9810,
    1305, -1470),
    (-378, -6090, -7929)), 0, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0418 : BasePool := (.node gPool8p43_pool43_part_0416
    gPool8p43_pool43_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0419 : BasePool := (.node gPool8p43_pool43_part_0415
    gPool8p43_pool43_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0420 : BasePool := (.leaf ⟨((4599, -6570, -5982), (-1890,
    -7305, 6570), (-8682, -1890, -4599)), 0, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0421 : BasePool := (.leaf ⟨((825, 5130, 8550), (9918,
    -1305,
    -174), (1026, 8490, -5193)), 0, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0422 : BasePool := (.node gPool8p43_pool43_part_0420
    gPool8p43_pool43_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0423 : BasePool := (.leaf ⟨((6201, 6282, -4710), (-7218,
    2199,
    -6570), (-3090, 7470, 5895)), 0, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0424 : BasePool := (.leaf ⟨((8361, -4698, -2850), (-5202,
    -8439,
    -1350), (-1770, 2610, -9495)), 0, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0425 : BasePool := (.node gPool8p43_pool43_part_0423
    gPool8p43_pool43_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0426 : BasePool := (.node gPool8p43_pool43_part_0422
    gPool8p43_pool43_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0427 : BasePool := (.node gPool8p43_pool43_part_0419
    gPool8p43_pool43_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0428 : BasePool := (.leaf ⟨((6615, 6030,
    -4470), (-7434, 6087, -2790), (1038, 5166, 8505)), 0, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0429 : BasePool := (.leaf ⟨((7305, -6390,
    2430), (-5454, -3303, 7710), (-4122, -6954, -5895)), 0, 4, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0430 : BasePool := (.node gPool8p43_pool43_part_0428
    gPool8p43_pool43_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0431 : BasePool := (.leaf ⟨((-6615,
    3078, -6846), (-6030, 3255, 7290), (4470, 8946, -297)), 0, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0432 : BasePool := (.leaf ⟨((-5165, 4180,
    -7480), (-8492, -1331, 5120), (1144, 8992, 4235)), 2, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0433 : BasePool := (.node gPool8p43_pool43_part_0431
    gPool8p43_pool43_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0434 : BasePool := (.node gPool8p43_pool43_part_0430
    gPool8p43_pool43_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0435 : BasePool := (.leaf ⟨((4819, 8392, 2540), (8120,
    -5365, 2320), (3308, 944, -9395)), 2, 1, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0436 : BasePool := (.leaf ⟨((7315,
    6820, -280), (-4004, 3955, -8272), (-5528, 6160, 5621)), 2, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0437 : BasePool := (.node gPool8p43_pool43_part_0435
    gPool8p43_pool43_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0438 : BasePool := (.leaf ⟨((-3853, 4004, 8320), (-8996,
    403, -4360), (-2080, -9160, 3445)), 2, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0439 : BasePool := (.leaf ⟨((-9043, -4276, -200), (-76,
    -307, 10000), (-4280, 9040, 245)), 2, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0440 : BasePool := (.node gPool8p43_pool43_part_0438
    gPool8p43_pool43_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0441 : BasePool := (.node gPool8p43_pool43_part_0437
    gPool8p43_pool43_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0442 : BasePool := (.node gPool8p43_pool43_part_0434
    gPool8p43_pool43_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0443 : BasePool := (.node gPool8p43_pool43_part_0427
    gPool8p43_pool43_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0444 : BasePool := (.node gPool8p43_pool43_part_0412
    gPool8p43_pool43_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0445 : BasePool := (.leaf ⟨((8821, 4672, 680), (-4640,
    8845,
    -580), (-872, 196,
    9965)), 2, 4, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0446 : BasePool := (.leaf ⟨((-3205, 6140, -7220), (-4532,
    5701, 6860), (8324, 5468, 955)),
    2, 4, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0447 : BasePool := (.node gPool8p43_pool43_part_0445
    gPool8p43_pool43_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0448 : BasePool := (.leaf ⟨((-6005, -8000, 200), (4640,
    -3277, 8236), (-6520, 5036,
    5677)), 2, 6, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0449 : BasePool := (.leaf ⟨((1805, 9220, 3440), (6404,
    1555,
    -7528), (-7472, 3560, -5621)),
    3, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0450 : BasePool := (.node gPool8p43_pool43_part_0448
    gPool8p43_pool43_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0451 : BasePool := (.node gPool8p43_pool43_part_0447
    gPool8p43_pool43_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0452 : BasePool := (.leaf ⟨((4819, -8392, -2540), (-8120,
    -5365, 2320), (-3308, 944,
    -9395)), 3, 4, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0453 : BasePool := (.leaf ⟨((8075, -1856, -5608), (-1120,
    8845, -4540), (5800, 4292,
    6931)), 3, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0454 : BasePool := (.node gPool8p43_pool43_part_0452
    gPool8p43_pool43_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0455 : BasePool := (.leaf ⟨((-6805, -6752, 2864), (-4640,
    6989, 5452), (-5680, 2380,
    -7885)), 3, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0456 : BasePool := (.leaf ⟨((-4235, 8312, 3616), (-7480,
    -5459, 3788), (5120, -1100,
    8525)), 3, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0457 : BasePool := (.node gPool8p43_pool43_part_0455
    gPool8p43_pool43_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0458 : BasePool := (.node gPool8p43_pool43_part_0454
    gPool8p43_pool43_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0459 : BasePool := (.node gPool8p43_pool43_part_0451
    gPool8p43_pool43_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0460 : BasePool := (.leaf ⟨((-6035, 6248, -4964), (-7480,
    -2261,
    6248), (2780, 7480, 6035)), 3, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0461 : BasePool := (.leaf ⟨((-2555, 6860, 6820), (4060,
    7163, -5684),
    (-8780, 1316, -4613)), 3, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0462 : BasePool := (.node gPool8p43_pool43_part_0460
    gPool8p43_pool43_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0463 : BasePool := (.leaf ⟨((-2605, 9544, -1492), (4280,
    -245,
    -9040), (-8660, -2992, -4019)), 3, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0464 : BasePool := (.leaf ⟨((5435, -5492, 6356), (7580,
    6469,
    -892), (-3620, 5300, 7675)), 3, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0465 : BasePool := (.node gPool8p43_pool43_part_0463
    gPool8p43_pool43_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0466 : BasePool := (.node gPool8p43_pool43_part_0462
    gPool8p43_pool43_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0467 : BasePool := (.leaf ⟨((-2605, -8660, 4280),
    (9580, -1747, 2296), (-1240, 4696, 8747)), 3, 6, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0468 : BasePool := (.leaf ⟨((-9715, -2320, 580), (928,
    -1421, 9860), (-2204, 9628, 1595)), 2, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0469 : BasePool := (.node gPool8p43_pool43_part_0467
    gPool8p43_pool43_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0470 : BasePool := (.leaf ⟨((5895, -3090, -7470),
    (-4710, 6201, -6282), (6570, 7218, 2199)), 0, 5, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0471 : BasePool := (.leaf ⟨((8505, 3510, -3930), (450,
    6951, 7182), (5250, -6282, 5751)), 0, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0472 : BasePool := (.node gPool8p43_pool43_part_0470
    gPool8p43_pool43_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0473 : BasePool := (.node gPool8p43_pool43_part_0469
    gPool8p43_pool43_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0474 : BasePool := (.node gPool8p43_pool43_part_0466
    gPool8p43_pool43_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0475 : BasePool := (.node gPool8p43_pool43_part_0459
    gPool8p43_pool43_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0476 : BasePool := (.leaf ⟨((8341, -5312, 1520), (-640,
    1805, 9820), (-5488, -8284, 1165)), 2, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0477 : BasePool := (.leaf ⟨((8341, 5312, -1520), (640,
    1805,
    9820), (5488, -8284, 1165)), 3, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0478 : BasePool := (.node gPool8p43_pool43_part_0476
    gPool8p43_pool43_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0479 : BasePool := (.leaf ⟨((7785, 174, 6282), (-1770,
    9657,
    1926), (-6030, -2610, 7545)), 0, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0480 : BasePool := (.leaf ⟨((-7445,
    -4480, 4960), (-4480, -2165, -8680), (4960, -8680, -395)), 3, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0481 : BasePool := (.node gPool8p43_pool43_part_0479
    gPool8p43_pool43_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0482 : BasePool := (.node gPool8p43_pool43_part_0478
    gPool8p43_pool43_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0483 : BasePool := (.leaf ⟨((7065, -5334, -4662), (1470,
    -5337, 8334), (-6930, -6570, -2985)), 0, 5, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0484 : BasePool := (.leaf ⟨((1915, 9220, 3380), (-5876,
    3835, -7132), (-7868, -620, 6149)), 2, 3, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0485 : BasePool := (.node gPool8p43_pool43_part_0483
    gPool8p43_pool43_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0486 : BasePool := (.leaf ⟨((-3443, 6724, 6560), (6724,
    6643, -3280), (-6560, 3280, -6805)), 2, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0487 : BasePool := (.leaf ⟨((-1267, 5156, -8480), (-7844,
    4717, 4040), (6080, 7160, 3445)), 2, 4, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0488 : BasePool := (.node gPool8p43_pool43_part_0486
    gPool8p43_pool43_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0489 : BasePool := (.node gPool8p43_pool43_part_0485
    gPool8p43_pool43_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0490 : BasePool := (.node gPool8p43_pool43_part_0482
    gPool8p43_pool43_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0491 : BasePool := (.leaf ⟨((5381, 8092, -2380), (2380,
    -4165, -8780), (-8092, 4156, -4165)), 3, 4,
    11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0492 : BasePool := (.leaf ⟨((-245, -9040, -4280), (10000,
    -307, 76), (-200, -4276, 9043)), 3, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0493 : BasePool := (.node gPool8p43_pool43_part_0491
    gPool8p43_pool43_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0494 : BasePool := (.leaf ⟨((-8635, 4756, -1708), (-5020,
    -7685, 3980), (580, 4292, 9019)), 3, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0495 : BasePool := (.leaf ⟨((4795, -8764, -548), (8780,
    4795, 140), (140, -548, 9989)), 3, 6, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0496 : BasePool := (.node gPool8p43_pool43_part_0494
    gPool8p43_pool43_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0497 : BasePool := (.node gPool8p43_pool43_part_0493
    gPool8p43_pool43_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0498 : BasePool := (.leaf ⟨((5075, 6380, -5800), (-2900,
    -5075, -8120), (-8120, 5800, -725)), 1, 0, 10,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0499 : BasePool := (.leaf ⟨((8855, 2530, 3910), (-1610,
    9545, -2530), (-4370, 1610, 8855)), 4, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0500 : BasePool := (.node gPool8p43_pool43_part_0498
    gPool8p43_pool43_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0501 : BasePool := (.leaf ⟨((3973, 4060, 8236), (-580,
    -8845, 4640), (9164, -2320, -3277)), 1, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0502 : BasePool := (.leaf ⟨((-8845, -580, -4640), (-3364,
    7685, 5452), (3248, 6380, -6989)), 2, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0503 : BasePool := (.node gPool8p43_pool43_part_0501
    gPool8p43_pool43_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0504 : BasePool := (.node gPool8p43_pool43_part_0500
    gPool8p43_pool43_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0505 : BasePool := (.node gPool8p43_pool43_part_0497
    gPool8p43_pool43_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0506 : BasePool := (.node gPool8p43_pool43_part_0490
    gPool8p43_pool43_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0507 : BasePool := (.node gPool8p43_pool43_part_0475
    gPool8p43_pool43_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0508 : BasePool := (.node gPool8p43_pool43_part_0444
    gPool8p43_pool43_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0509 : BasePool := (.node gPool8p43_pool43_part_0381
    gPool8p43_pool43_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p43_pool43_part_0510 : BasePool := (.node gPool8p43_pool43_part_0254
    gPool8p43_pool43_part_0509)

/-- Generated certificate root. -/
noncomputable def pool43 : BasePool := gPool8p43_pool43_part_0510

theorem pool43_ok : poolValid 23 29 dirs23 dirs29 pool43 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
