/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p38 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool38` for the quad geo pool8p38 case. -/
noncomputable abbrev gPool8p38_pool38_part_0000 : BasePool := (.leaf ⟨((-1459, 9460, 2912), (7412,
    2995, -6016), (-6560, 1280, -7445)), 3, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0001 : BasePool := (.leaf ⟨((403, -9160, -4004), (4360,
    -3445,
    8320), (-8996, -2080, 3853)), 3, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0002 : BasePool := (.node gPool8p38_pool38_part_0000
    gPool8p38_pool38_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0003 : BasePool := (.leaf ⟨((389, 8380, -5452), (1652,
    -5435,
    -8236), (-9860, -580, -1595)), 3, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0004 : BasePool := (.leaf ⟨((5845, -6520, 4840), (6296,
    7405, 2372),
    (-5128, 1660, 8429)), 3, 3, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0005 : BasePool := (.node gPool8p38_pool38_part_0003
    gPool8p38_pool38_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0006 : BasePool := (.node gPool8p38_pool38_part_0002
    gPool8p38_pool38_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0007 : BasePool := (.leaf ⟨((-979, 7480, 6572), (-6728,
    -5365, 5104), (7340, -3920, 5555)), 3, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0008 : BasePool := (.leaf ⟨((5675, -8120, 1400), (7336,
    4205,
    -5348), (3752, 4060, 8339)), 3, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0009 : BasePool := (.node gPool8p38_pool38_part_0007
    gPool8p38_pool38_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0010 : BasePool := (.leaf ⟨((6131, 7780, -1408), (7708,
    -5485,
    3256), (1760, -3080, -9355)), 3, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0011 : BasePool := (.leaf ⟨((-9355, 3520, 440), (2464,
    5555,
    7948),
    (2552, 7540, -6061)), 3, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0012 : BasePool := (.node gPool8p38_pool38_part_0010
    gPool8p38_pool38_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0013 : BasePool := (.node gPool8p38_pool38_part_0009
    gPool8p38_pool38_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0014 : BasePool := (.node gPool8p38_pool38_part_0006
    gPool8p38_pool38_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0015 : BasePool := (.leaf ⟨((-595, 9880, 1460),
    (1256, 1525, -9808), (-9908, -400, -1331)), 3, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0016 : BasePool := (.leaf ⟨((-493, 580, -9976),
    (-6020, 7955, 760), (7976, 6040, -43)), 3, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0017 : BasePool := (.node gPool8p38_pool38_part_0015
    gPool8p38_pool38_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0018 : BasePool := (.leaf ⟨((7301, -5180, -4468),
    (-532, 6085, -7924), (6820, 6020, 4165)), 3, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0019 : BasePool := (.leaf ⟨((9205, -2320, 3160), (-2384,
    -9715, -188), (3112, -580, -9491)), 3, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0020 : BasePool := (.node gPool8p38_pool38_part_0018
    gPool8p38_pool38_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0021 : BasePool := (.node gPool8p38_pool38_part_0017
    gPool8p38_pool38_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0022 : BasePool := (.leaf ⟨((-4843, -4640,
    7424), (1760, 7795, 6020), (-8576, 4220, -2957)), 3, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0023 : BasePool := (.leaf ⟨((6971, 6940, -1828),
    (-2572, 4795, 8396), (6700, -5380, 5125)), 3, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0024 : BasePool := (.node gPool8p38_pool38_part_0022
    gPool8p38_pool38_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0025 : BasePool := (.leaf ⟨((-4717, 5020,
    7256), (-1180, 7795, -6160), (-8744, -3760, -3083)), 3, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0026 : BasePool := (.leaf ⟨((-4165, -9020,
    -1180), (-724, -965, 9932), (-9068, 4220, -251)), 3, 3, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0027 : BasePool := (.node gPool8p38_pool38_part_0025
    gPool8p38_pool38_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0028 : BasePool := (.node gPool8p38_pool38_part_0024
    gPool8p38_pool38_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0029 : BasePool := (.node gPool8p38_pool38_part_0021
    gPool8p38_pool38_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0030 : BasePool := (.node gPool8p38_pool38_part_0014
    gPool8p38_pool38_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0031 : BasePool := (.leaf ⟨((-8173, 5320, -2236), (5720,
    6955, -4360), (-764, -4840, -8723)), 3, 3, 19,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0032 : BasePool := (.leaf ⟨((-6157, 6160, -4924), (400,
    -5995, -8000), (-7876, -5120, 3443)), 3, 3, 20,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0033 : BasePool := (.node gPool8p38_pool38_part_0031
    gPool8p38_pool38_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0034 : BasePool := (.leaf ⟨((-1675, -8120, 5600), (-4984,
    -4205, -7588), (8512, -4060, -3341)), 3,
    3, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0035 : BasePool := (.leaf ⟨((5611, 8240, -848), (-7952,
    5645, 2236), (2320, -580, 9715)), 3, 3, 21,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0036 : BasePool := (.node gPool8p38_pool38_part_0034
    gPool8p38_pool38_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0037 : BasePool := (.node gPool8p38_pool38_part_0033
    gPool8p38_pool38_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0038 : BasePool := (.leaf ⟨((-1525, -4880, 8600), (-7664,
    -4915, -4148), (6248, -7220,
    -2989)), 3, 3, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0039 : BasePool := (.leaf ⟨((3245, 2380, -9160), (-8716,
    4525, -1912), (3688, 8600,
    3541)), 3, 3, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0040 : BasePool := (.node gPool8p38_pool38_part_0038
    gPool8p38_pool38_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0041 : BasePool := (.leaf ⟨((-3115, 3880, -8680), (-8584,
    -5075, 812), (-4088,
    7700, 4909)), 3, 3, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0042 : BasePool := (.leaf ⟨((7675, -5380, -3500), (-4684,
    -965, -8788), (4388, 8380,
    -3259)), 3, 3, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0043 : BasePool := (.node gPool8p38_pool38_part_0041
    gPool8p38_pool38_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0044 : BasePool := (.node gPool8p38_pool38_part_0040
    gPool8p38_pool38_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0045 : BasePool := (.node gPool8p38_pool38_part_0037
    gPool8p38_pool38_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0046 : BasePool := (.leaf ⟨((8339, -3752, -4060), (-1400,
    5675,
    -8120), (5348, 7336, 4205)), 3, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0047 : BasePool := (.leaf ⟨((-685, 9880, -1420), (3112,
    -1141, -9440),
    (-9484, -1088, -2995)), 3, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0048 : BasePool := (.node gPool8p38_pool38_part_0046
    gPool8p38_pool38_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0049 : BasePool := (.leaf ⟨((9845, -1760, -280), (832,
    3149,
    9460),
    (-1576, -9332, 3245)), 3, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0050 : BasePool := (.leaf ⟨((6085, 6020, -5180), (-1708,
    -5381, -8260),
    (-7756, 5908, -2245)), 3, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0051 : BasePool := (.node gPool8p38_pool38_part_0049
    gPool8p38_pool38_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0052 : BasePool := (.node gPool8p38_pool38_part_0048
    gPool8p38_pool38_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0053 : BasePool := (.leaf ⟨((-827, -2764, 9580), (9764,
    1723, 1340), (-2020, 9460, 2555)), 3, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0054 : BasePool := (.leaf ⟨((1723, 9836, -620), (836,
    -773,
    -9940), (-9820, 1660, -955)), 3, 4, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0055 : BasePool := (.node gPool8p38_pool38_part_0053
    gPool8p38_pool38_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0056 : BasePool := (.leaf ⟨((4147, -8896, -1940), (-6496,
    -1397, -7480), (6380, 4360, -6355)), 3, 4, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0057 : BasePool := (.leaf ⟨((2989, 9548, 40), (8780,
    -2765,
    3920), (3752, -1136, -9205)), 3, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0058 : BasePool := (.node gPool8p38_pool38_part_0056
    gPool8p38_pool38_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0059 : BasePool := (.node gPool8p38_pool38_part_0055
    gPool8p38_pool38_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0060 : BasePool := (.node gPool8p38_pool38_part_0052
    gPool8p38_pool38_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0061 : BasePool := (.node gPool8p38_pool38_part_0045
    gPool8p38_pool38_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0062 : BasePool := (.node gPool8p38_pool38_part_0030
    gPool8p38_pool38_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0063 : BasePool := (.leaf ⟨((499, 9968, 700), (6160, 245,
    -7880), (-7868, 824, -6125)), 3, 4, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0064 : BasePool := (.leaf ⟨((-5621,
    -8272, 280), (-6160, 3955, -6820), (5528, -4004, -7315)), 3, 4, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0065 : BasePool := (.node gPool8p38_pool38_part_0063
    gPool8p38_pool38_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0066 : BasePool := (.leaf ⟨((1165, 5180, -8480), (8252,
    -5261, -2080), (-5536, -6752, -4885)), 3, 4, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0067 : BasePool := (.leaf ⟨((-2677, -7064, 6560), (8536,
    1427, 5020), (-4480, 6940, 5645)), 3, 4, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0068 : BasePool := (.node gPool8p38_pool38_part_0066
    gPool8p38_pool38_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0069 : BasePool := (.node gPool8p38_pool38_part_0065
    gPool8p38_pool38_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0070 : BasePool := (.leaf ⟨((9611, -2048, 1880), (1760,
    -755, -9820), (2152, 9764, -365)), 3, 4, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0071 : BasePool := (.leaf ⟨((3445, -4360, 8320), (9160,
    -403, -4004), (2080, 8996, 3853)), 3, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0072 : BasePool := (.node gPool8p38_pool38_part_0070
    gPool8p38_pool38_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0073 : BasePool := (.leaf ⟨((-4045, 1420, -9040), (3980,
    -8627, -3136), (-8240, -4864, 2923)), 3, 5, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0074 : BasePool := (.leaf ⟨((-3445, 2080, -9160), (-8320,
    3853, 4004), (4360, 8996, 403)), 3, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0075 : BasePool := (.node gPool8p38_pool38_part_0073
    gPool8p38_pool38_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0076 : BasePool := (.node gPool8p38_pool38_part_0072
    gPool8p38_pool38_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0077 : BasePool := (.node gPool8p38_pool38_part_0069
    gPool8p38_pool38_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0078 : BasePool := (.leaf ⟨((-955, -8324, 5468), (7220,
    3205, 6140), (-6860, 4532, 5701)),
    3, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0079 : BasePool := (.leaf ⟨((5075, -8468, -1624), (3500,
    301, 9368), (-7880, -5320, 3115)), 3, 5,
    14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0080 : BasePool := (.node gPool8p38_pool38_part_0078
    gPool8p38_pool38_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0081 : BasePool := (.leaf ⟨((7795, -4144, 4708), (4880,
    8725, -400), (-3940, 2608, 8819)), 3, 5,
    19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0082 : BasePool := (.leaf ⟨((1715, -8852, -4336), (9580,
    461, 2848), (-2320, -4640, 8555)), 3, 5, 19,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0083 : BasePool := (.node gPool8p38_pool38_part_0081
    gPool8p38_pool38_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0084 : BasePool := (.node gPool8p38_pool38_part_0080
    gPool8p38_pool38_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0085 : BasePool := (.leaf ⟨((-4205, 8120, 4060), (-3080,
    2933, -9056), (-8540, -5056,
    1267)), 3, 5, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0086 : BasePool := (.leaf ⟨((8645, -4940, 980), (2980,
    6587,
    6916), (-4060, -5684, 7163)),
    3, 5, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0087 : BasePool := (.node gPool8p38_pool38_part_0085
    gPool8p38_pool38_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0088 : BasePool := (.leaf ⟨((1555, -4792, 8644), (5240,
    7819, 3392), (-8380, 4000, 3725)),
    3, 5, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0089 : BasePool := (.leaf ⟨((-1595, 7220, -6740), (9860,
    763, -1516), (-580, -6884, -7237)), 3, 5,
    20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0090 : BasePool := (.node gPool8p38_pool38_part_0088
    gPool8p38_pool38_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0091 : BasePool := (.node gPool8p38_pool38_part_0087
    gPool8p38_pool38_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0092 : BasePool := (.node gPool8p38_pool38_part_0084
    gPool8p38_pool38_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0093 : BasePool := (.node gPool8p38_pool38_part_0077
    gPool8p38_pool38_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0094 : BasePool := (.leaf ⟨((4235, 8584, 2912), (7880,
    -5075, 3500),
    (4480, 812, -8909)), 3, 5, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0095 : BasePool := (.leaf ⟨((4915, -6196, -6128), (-7220,
    -6835, 1120),
    (-4880, 3872, -7829)), 3, 5, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0096 : BasePool := (.node gPool8p38_pool38_part_0094
    gPool8p38_pool38_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0097 : BasePool := (.leaf ⟨((7795, -5536, -2948), (6080,
    5515,
    5720), (-1540, -6248, 7661)), 3, 5, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0098 : BasePool := (.leaf ⟨((1915, 7868, -5876), (3380,
    -6149,
    -7132), (-9220, -620, -3835)), 3, 5, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0099 : BasePool := (.node gPool8p38_pool38_part_0097
    gPool8p38_pool38_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0100 : BasePool := (.node gPool8p38_pool38_part_0096
    gPool8p38_pool38_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0101 : BasePool := (.leaf ⟨((395, 4960, -8680),
    (9920, 883, 956), (1240, -8644, -4883)), 3, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0102 : BasePool := (.leaf ⟨((1915, 5876, -7868), (9220,
    -3835, -620), (-3380, -7132, -6149)), 3, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0103 : BasePool := (.node gPool8p38_pool38_part_0101
    gPool8p38_pool38_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0104 : BasePool := (.leaf ⟨((-3955, -9152, 836),
    (1760, 139, 9848), (-9020, 4040, 1555)), 3, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0105 : BasePool := (.leaf ⟨((6955, 56, 7192), (680,
    -9965,
    -580), (7160, 892, -6931)), 3, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0106 : BasePool := (.node gPool8p38_pool38_part_0104
    gPool8p38_pool38_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0107 : BasePool := (.node gPool8p38_pool38_part_0103
    gPool8p38_pool38_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0108 : BasePool := (.node gPool8p38_pool38_part_0100
    gPool8p38_pool38_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0109 : BasePool := (.leaf ⟨((1915, 2828,
    -9404), (-9820, 571, -1828), (20, 9580, 2885)), 3, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0110 : BasePool := (.leaf ⟨((-6005, 7736, -2048),
    (-6520, -3245, 6860), (4640, 5452, 6989)), 3, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0111 : BasePool := (.node gPool8p38_pool38_part_0109
    gPool8p38_pool38_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0112 : BasePool := (.leaf ⟨((395, 7192, 6944),
    (-1240, 6931, -7108), (-9920, -580, 1165)), 3, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0113 : BasePool := (.leaf ⟨((-1805, -7888, 5884),
    (8240, 2059, 5288), (-5380, 5800, 6125)), 3, 6, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0114 : BasePool := (.node gPool8p38_pool38_part_0112
    gPool8p38_pool38_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0115 : BasePool := (.node gPool8p38_pool38_part_0111
    gPool8p38_pool38_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0116 : BasePool := (.leaf ⟨((5515, -8224,
    1432), (8320, 5555, -140), (-680, 1268, 9901)), 3, 6, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0117 : BasePool := (.leaf ⟨((-2555, -2020, 9460),
    (-9580, -827, -2764), (1340, -9764, -1723)), 3, 6, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0118 : BasePool := (.node gPool8p38_pool38_part_0116
    gPool8p38_pool38_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0119 : BasePool := (.leaf ⟨((-325, 9988,
    -484), (-7700, 59, 6388), (6380, 580, 7685)), 3, 6, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0120 : BasePool := (.leaf ⟨((-685, 9976, 332),
    (9880, 725, -1400), (-1420, 232, -9901)), 3, 6, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0121 : BasePool := (.node gPool8p38_pool38_part_0119
    gPool8p38_pool38_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0122 : BasePool := (.node gPool8p38_pool38_part_0118
    gPool8p38_pool38_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0123 : BasePool := (.node gPool8p38_pool38_part_0115
    gPool8p38_pool38_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0124 : BasePool := (.node gPool8p38_pool38_part_0108
    gPool8p38_pool38_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0125 : BasePool := (.node gPool8p38_pool38_part_0093
    gPool8p38_pool38_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0126 : BasePool := (.node gPool8p38_pool38_part_0062
    gPool8p38_pool38_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0127 : BasePool := (.leaf ⟨((-59, -5212, 8540), (9260,
    3205,
    2020), (-3788, 7916, 4805)), 4, 1, 3,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0128 : BasePool := (.leaf ⟨((-1163, 4616, -8800), (584,
    -8813, -4700), (-9920, -1060, 755)), 4, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0129 : BasePool := (.node gPool8p38_pool38_part_0127
    gPool8p38_pool38_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0130 : BasePool := (.leaf ⟨((-2125, -8000, 5620), (-9632,
    2699, 200), (-1676, -5368, -8275)), 4, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0131 : BasePool := (.leaf ⟨((1397, 8896, 4360), (-6496,
    4147, -6380), (-7480, -1940, 6355)), 4, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0132 : BasePool := (.node gPool8p38_pool38_part_0130
    gPool8p38_pool38_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0133 : BasePool := (.node gPool8p38_pool38_part_0129
    gPool8p38_pool38_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0134 : BasePool := (.leaf ⟨((3725, 7900, -4880), (-8228,
    371, -5680), (-4304, 6128, 6635)), 4, 1,
    12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0135 : BasePool := (.leaf ⟨((-4885, -8480, 2080), (-8032,
    5299, 2740), (-3424, -332, -9395)), 4, 1, 12,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0136 : BasePool := (.node gPool8p38_pool38_part_0134
    gPool8p38_pool38_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0137 : BasePool := (.leaf ⟨((-5365, -8120, 2320), (-1352,
    3539, 9260), (-8336, 4652, -2995)), 4, 1,
    13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0138 : BasePool := (.leaf ⟨((2827, 7736, -5680), (-8264,
    4973, 2660), (4880, 3940, 7795)), 4, 1, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0139 : BasePool := (.node gPool8p38_pool38_part_0137
    gPool8p38_pool38_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0140 : BasePool := (.node gPool8p38_pool38_part_0136
    gPool8p38_pool38_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0141 : BasePool := (.node gPool8p38_pool38_part_0133
    gPool8p38_pool38_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0142 : BasePool := (.leaf ⟨((8693, -4376, 2320), (3224,
    8557, 4060), (-3760, -2780,
    8845)), 4, 1, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0143 : BasePool := (.leaf ⟨((8075, -5600, -1880), (5312,
    5491, 6460), (-2584, -6212,
    7405)), 4, 1, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0144 : BasePool := (.node gPool8p38_pool38_part_0142
    gPool8p38_pool38_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0145 : BasePool := (.leaf ⟨((2285, 5380, -8120), (4292,
    6931, 5800), (8744, -4808,
    -725)), 4, 1, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0146 : BasePool := (.leaf ⟨((-5965, -7220, 3520), (7732,
    -6349, 80), (2176, 2768, 9365)),
    4, 1, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0147 : BasePool := (.node gPool8p38_pool38_part_0145
    gPool8p38_pool38_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0148 : BasePool := (.node gPool8p38_pool38_part_0144
    gPool8p38_pool38_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0149 : BasePool := (.leaf ⟨((-3973, 8236, 4060), (-6236,
    827, -7780), (-6740,
    -5620, 4805)), 4, 1, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0150 : BasePool := (.leaf ⟨((5947, 4796, -6460), (4204,
    4997, 7580), (6860, -7220,
    955)), 4, 1, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0151 : BasePool := (.node gPool8p38_pool38_part_0149
    gPool8p38_pool38_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0152 : BasePool := (.leaf ⟨((9467, -1844, -2660), (3044,
    7867, 5380), (1100, -5900,
    8005)), 4, 1, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0153 : BasePool := (.leaf ⟨((-5075, 8120, 2900), (-4664,
    245, -8848), (-7252, -5840,
    3661)), 4, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0154 : BasePool := (.node gPool8p38_pool38_part_0152
    gPool8p38_pool38_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0155 : BasePool := (.node gPool8p38_pool38_part_0151
    gPool8p38_pool38_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0156 : BasePool := (.node gPool8p38_pool38_part_0148
    gPool8p38_pool38_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0157 : BasePool := (.node gPool8p38_pool38_part_0141
    gPool8p38_pool38_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0158 : BasePool := (.leaf ⟨((-2165, -8680, -4480),
    (-1624,
    -4205, 8932), (-9632, 2660, -499)), 4, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0159 : BasePool := (.leaf ⟨((2197, -3520, 9104), (-8320,
    -5555,
    -140), (5104, -7540, -4147)), 4, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0160 : BasePool := (.node gPool8p38_pool38_part_0158
    gPool8p38_pool38_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0161 : BasePool := (.leaf ⟨((4147, 6380, -6496), (8980,
    -4045, 1760), (-1504, -6560, -7403)), 4, 3, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0162 : BasePool := (.leaf ⟨((-6395, 7220, 2660), (-2204,
    1595, -9628), (-7372, -6740, 571)), 4, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0163 : BasePool := (.node gPool8p38_pool38_part_0161
    gPool8p38_pool38_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0164 : BasePool := (.node gPool8p38_pool38_part_0160
    gPool8p38_pool38_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0165 : BasePool := (.leaf ⟨((1925, -9380,
    -2900), (4076, -1925, 8932), (-8932, -2900, 3451)), 4, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0166 : BasePool := (.leaf ⟨((-8309, 3560,
    -4288), (-5288, -2605, 8084), (1760, 8980, 4045)), 4, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0167 : BasePool := (.node gPool8p38_pool38_part_0165
    gPool8p38_pool38_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0168 : BasePool := (.leaf ⟨((5075,
    -6380, 5800), (-1516, 5965, 7888), (-8488, -4880, 2059)), 4, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0169 : BasePool := (.leaf ⟨((1675, -1120,
    9800), (-9856, 205, 1708), (-392, -9940, -1069)), 4, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0170 : BasePool := (.node gPool8p38_pool38_part_0168
    gPool8p38_pool38_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0171 : BasePool := (.node gPool8p38_pool38_part_0167
    gPool8p38_pool38_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0172 : BasePool := (.node gPool8p38_pool38_part_0164
    gPool8p38_pool38_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0173 : BasePool := (.leaf ⟨((8845, -580, 4640), (4676,
    1165,
    -8768), (-32, 9920, 1301)), 4, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0174 : BasePool := (.leaf ⟨((-83,
    -9460, -3256), (1100, -3245, 9400), (-9944, -280, 1067)), 4, 3, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0175 : BasePool := (.node gPool8p38_pool38_part_0173
    gPool8p38_pool38_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0176 : BasePool := (.leaf ⟨((-2989, -8600, -4148), (6248,
    1525, -7664), (7220, -4880, 4915)), 4, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0177 : BasePool := (.leaf ⟨((-3443, 9020, 2624), (-9020,
    -3955, 1760), (2624, -1760, 9493)), 4, 3, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0178 : BasePool := (.node gPool8p38_pool38_part_0176
    gPool8p38_pool38_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0179 : BasePool := (.node gPool8p38_pool38_part_0175
    gPool8p38_pool38_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0180 : BasePool := (.leaf ⟨((-1595, 9860, -580), (5452,
    389,
    -8380), (-8236, -1652, -5435)), 4, 4, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0181 : BasePool := (.leaf ⟨((-2765, 4820, -8320), (-2132,
    -8749, -4360), (-9376, 568, 3445)), 4, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0182 : BasePool := (.node gPool8p38_pool38_part_0180
    gPool8p38_pool38_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0183 : BasePool := (.leaf ⟨((-1421, 6128, -7780), (2320,
    -7435, -6280), (-9628, -2696, -365)), 4, 4, 5,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0184 : BasePool := (.leaf ⟨((-3115, -7880, 5320), (-9448,
    1939, -2660), (1064, -5852, -8045)), 4, 4, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0185 : BasePool := (.node gPool8p38_pool38_part_0183
    gPool8p38_pool38_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0186 : BasePool := (.node gPool8p38_pool38_part_0182
    gPool8p38_pool38_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0187 : BasePool := (.node gPool8p38_pool38_part_0179
    gPool8p38_pool38_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0188 : BasePool := (.node gPool8p38_pool38_part_0172
    gPool8p38_pool38_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0189 : BasePool := (.node gPool8p38_pool38_part_0157
    gPool8p38_pool38_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0190 : BasePool := (.leaf ⟨((3245, -6860, 6520), (-5452,
    -6989,
    -4640), (7736, -2048, -6005)), 4, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0191 : BasePool := (.leaf ⟨((1747, -4696, 8660), (2296,
    8747, 4280),
    (-9580, 1240, 2605)), 4, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0192 : BasePool := (.node gPool8p38_pool38_part_0190
    gPool8p38_pool38_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0193 : BasePool := (.leaf ⟨((5365, -2320, 8120), (7792,
    5069,
    -3700), (-3256, 8308, 4525)), 4, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0194 : BasePool := (.leaf ⟨((-5995, 6160, -5120), (-7568,
    -6451,
    1100), (-2624, 4532, 8525)), 4, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0195 : BasePool := (.node gPool8p38_pool38_part_0193
    gPool8p38_pool38_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0196 : BasePool := (.node gPool8p38_pool38_part_0192
    gPool8p38_pool38_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0197 : BasePool := (.leaf ⟨((8341, -5488, -640),
    (-1520, -1165, -9820), (5312, 8284, -1805)), 4, 4, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0198 : BasePool := (.leaf ⟨((-6989, -748, -7120),
    (6380, -5165, -5720), (-3248, -8536, 4085)), 4, 4, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0199 : BasePool := (.node gPool8p38_pool38_part_0197
    gPool8p38_pool38_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0200 : BasePool := (.leaf ⟨((8917, -3256,
    -3160), (1256, 8467, -5180), (4360, 4220, 7955)), 4, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0201 : BasePool := (.leaf ⟨((2699, -9632, -200),
    (-8000, -2125, -5620), (5368, 1676, -8275)), 4, 4, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0202 : BasePool := (.node gPool8p38_pool38_part_0200
    gPool8p38_pool38_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0203 : BasePool := (.node gPool8p38_pool38_part_0199
    gPool8p38_pool38_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0204 : BasePool := (.node gPool8p38_pool38_part_0196
    gPool8p38_pool38_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0205 : BasePool := (.leaf ⟨((6203, 6196, -4820), (-6404,
    7547, 1460), (4540, 2180, 8645)), 4, 4, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0206 : BasePool := (.leaf ⟨((-5491, 5188, -6560), (8260,
    4595, -3280), (1312, -7216, -6805)), 4, 4, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0207 : BasePool := (.node gPool8p38_pool38_part_0205
    gPool8p38_pool38_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0208 : BasePool := (.leaf ⟨((2923, -4864, 8240), (3136,
    8627, 3980), (-9040, 1420, 4045)), 4, 4, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0209 : BasePool := (.leaf ⟨((-4421, -8572, 2660), (6700,
    -5125, -5380), (5972, -596, 8005)), 4, 4, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0210 : BasePool := (.node gPool8p38_pool38_part_0208
    gPool8p38_pool38_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0211 : BasePool := (.node gPool8p38_pool38_part_0207
    gPool8p38_pool38_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0212 : BasePool := (.leaf ⟨((9715, -2320, -580), (-2192,
    -7669, -6040), (956, 5992, -7955)), 4, 4, 23,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0213 : BasePool := (.leaf ⟨((5893, 7676, 2540), (3476,
    -5243, 7780), (7300, -3700, -5755)), 4, 4, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0214 : BasePool := (.node gPool8p38_pool38_part_0212
    gPool8p38_pool38_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0215 : BasePool := (.leaf ⟨((827, -6236, 7780), (8236,
    -3973, -4060), (5620, 6740, 4805)), 4, 4, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0216 : BasePool := (.leaf ⟨((-9715, 2020, -1280), (-1508,
    -9331, -3280), (-1856, -2992, 9365)), 4, 4, 24,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0217 : BasePool := (.node gPool8p38_pool38_part_0215
    gPool8p38_pool38_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0218 : BasePool := (.node gPool8p38_pool38_part_0214
    gPool8p38_pool38_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0219 : BasePool := (.node gPool8p38_pool38_part_0211
    gPool8p38_pool38_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0220 : BasePool := (.node gPool8p38_pool38_part_0204
    gPool8p38_pool38_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0221 : BasePool := (.leaf ⟨((-6035, 4964, 6248), (-2780,
    6035, -7480),
    (-7480, -6248, -2261)), 4, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0222 : BasePool := (.leaf ⟨((6355, -6040, 4820), (-7720,
    -5237, 3616), (340,
    -6016, -7987)), 4, 6, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0223 : BasePool := (.node gPool8p38_pool38_part_0221
    gPool8p38_pool38_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0224 : BasePool := (.leaf ⟨((5125, 8348, 2036), (1900,
    1211,
    -9748),
    (-8380, 5380, -965)), 4, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0225 : BasePool := (.leaf ⟨((1595, 9628, -2204), (-6740,
    -571, -7372), (-7220,
    2660, 6395)), 4, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0226 : BasePool := (.node gPool8p38_pool38_part_0224
    gPool8p38_pool38_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0227 : BasePool := (.node gPool8p38_pool38_part_0223
    gPool8p38_pool38_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0228 : BasePool := (.leaf ⟨((5755, 7748, 2636), (7340,
    -3461,
    -5852), (-3620, 5300, -7675)), 4, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0229 : BasePool := (.leaf ⟨((5075, 5332, -6776), (2900,
    6349,
    7168), (8120, -5600, 1675)), 4, 6, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0230 : BasePool := (.node gPool8p38_pool38_part_0228
    gPool8p38_pool38_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0231 : BasePool := (.leaf ⟨((395, 1240, -9920), (8680,
    4883,
    956), (4960, -8644, -883)), 4, 6, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0232 : BasePool := (.leaf ⟨((-4085, -8536, 3248), (-5720,
    5165, 6380),
    (-7120, 748, -6989)), 4, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0233 : BasePool := (.node gPool8p38_pool38_part_0231
    gPool8p38_pool38_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0234 : BasePool := (.node gPool8p38_pool38_part_0230
    gPool8p38_pool38_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0235 : BasePool := (.node gPool8p38_pool38_part_0227
    gPool8p38_pool38_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0236 : BasePool := (.leaf ⟨((955, -9940, 620), (1660,
    773, 9836), (-9820, -836, 1723)), 4, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0237 : BasePool := (.leaf ⟨((1235, 6712, -7316), (8680,
    -4309,
    -2488), (-4820, -6040, -6355)), 4, 6, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0238 : BasePool := (.node gPool8p38_pool38_part_0236
    gPool8p38_pool38_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0239 : BasePool := (.leaf ⟨((5755, -6700, 4700), (-3620,
    -7237, -5884), (7340, 1684, -6587)), 4, 6, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0240 : BasePool := (.leaf ⟨((5515, -5536, 6248), (-6080,
    -7795, -1540), (5720, -2948, -7661)), 4, 6, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0241 : BasePool := (.node gPool8p38_pool38_part_0239
    gPool8p38_pool38_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0242 : BasePool := (.node gPool8p38_pool38_part_0238
    gPool8p38_pool38_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0243 : BasePool := (.leaf ⟨((-6005, 4640,
    -6520), (-8000, -3277, 5036), (200, 8236, 5677)), 4, 6, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0244 : BasePool := (.leaf ⟨((3605, 304, 9328),
    (-2320, 9715, 580), (-9040, -2372, 3571)), 4, 6, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0245 : BasePool := (.node gPool8p38_pool38_part_0243
    gPool8p38_pool38_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0246 : BasePool := (.leaf ⟨((-9365, 3392, 944),
    (-1280, -781, -9892), (-3280, -9380, 1165)), 4, 6, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0247 : BasePool := (.leaf ⟨((2995, 6800, -6700),
    (-8240, 5387, 1784), (4820, 4984, 7213)), 4, 6, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0248 : BasePool := (.node gPool8p38_pool38_part_0246
    gPool8p38_pool38_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0249 : BasePool := (.node gPool8p38_pool38_part_0245
    gPool8p38_pool38_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0250 : BasePool := (.node gPool8p38_pool38_part_0242
    gPool8p38_pool38_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0251 : BasePool := (.node gPool8p38_pool38_part_0235
    gPool8p38_pool38_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0252 : BasePool := (.node gPool8p38_pool38_part_0220
    gPool8p38_pool38_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0253 : BasePool := (.node gPool8p38_pool38_part_0189
    gPool8p38_pool38_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0254 : BasePool := (.node gPool8p38_pool38_part_0126
    gPool8p38_pool38_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0255 : BasePool := (.leaf ⟨((4805, 8044, 3508), (-7780,
    5755, -2540), (-4060, -1508, 9019)),
    4, 6, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0256 : BasePool := (.leaf ⟨((5075, -7016, -5012), (8120,
    5845, 40), (2900, -4088, 8659)), 4, 6,
    24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0257 : BasePool := (.node gPool8p38_pool38_part_0255
    gPool8p38_pool38_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0258 : BasePool := (.leaf ⟨((-1305, -6090, 7830), (-9570,
    -1305, -2610), (2610, -7830, -5655)),
    0, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0259 : BasePool := (.leaf ⟨((-3795, -4140, 8280), (-4140,
    -7245, -5520), (8280, -5520, 1035)), 0, 0,
    0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0260 : BasePool := (.node gPool8p38_pool38_part_0258
    gPool8p38_pool38_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0261 : BasePool := (.node gPool8p38_pool38_part_0257
    gPool8p38_pool38_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0262 : BasePool := (.leaf ⟨((-3795, 4140, -8280), (4140,
    -7245, -5520), (-8280, -5520,
    1035)), 0, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0263 : BasePool := (.leaf ⟨((3335, 6670, -6670), (-9430,
    2185, -2530), (-230, 7130, 7015)),
    3, 0, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0264 : BasePool := (.node gPool8p38_pool38_part_0262
    gPool8p38_pool38_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0265 : BasePool := (.leaf ⟨((1495, -8050, 5750), (5750,
    -4025, -7130), (8050, 4370, 4025)),
    4, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0266 : BasePool := (.leaf ⟨((2185, -2530, 9430), (7130,
    7015, 230), (-6670, 6670, 3335)), 3, 0, 0,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0267 : BasePool := (.node gPool8p38_pool38_part_0265
    gPool8p38_pool38_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0268 : BasePool := (.node gPool8p38_pool38_part_0264
    gPool8p38_pool38_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0269 : BasePool := (.node gPool8p38_pool38_part_0261
    gPool8p38_pool38_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0270 : BasePool := (.leaf ⟨((-6003, -5796, 5520), (8004,
    -4347, 4140), (0, 6900,
    7245)), 0, 4, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0271 : BasePool := (.leaf ⟨((1495, -230, 9890), (-2990,
    -9545, 230), (9430, -2990, -1495)),
    2, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0272 : BasePool := (.node gPool8p38_pool38_part_0270
    gPool8p38_pool38_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0273 : BasePool := (.leaf ⟨((-1173, 0, -9936), (0, 10005,
    0), (9936, 0, -1173)), 0, 3, 0,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0274 : BasePool := (.leaf ⟨((-1035, -5520, 8280), (9936,
    -1035, 552), (552, 8280, 5589)), 0, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0275 : BasePool := (.node gPool8p38_pool38_part_0273
    gPool8p38_pool38_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0276 : BasePool := (.node gPool8p38_pool38_part_0272
    gPool8p38_pool38_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0277 : BasePool := (.leaf ⟨((-9019, 4060, 1508), (4292,
    8845, 1856), (-580, 2320, -9715)), 3, 2,
    16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0278 : BasePool := (.leaf ⟨((8149, -5800, -232), (232,
    725,
    -9976), (5800, 8120, 725)), 4, 3, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0279 : BasePool := (.node gPool8p38_pool38_part_0277
    gPool8p38_pool38_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0280 : BasePool := (.leaf ⟨((6647, -2990, 6854), (-2254,
    -9545, -1978), (7130, -230, -7015)), 3, 3, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0281 : BasePool := (.leaf ⟨((1305, -2610, -9570), (174,
    9657, -2610), (9918, 174, 1305)), 0, 1, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0282 : BasePool := (.node gPool8p38_pool38_part_0280
    gPool8p38_pool38_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0283 : BasePool := (.node gPool8p38_pool38_part_0279
    gPool8p38_pool38_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0284 : BasePool := (.node gPool8p38_pool38_part_0276
    gPool8p38_pool38_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0285 : BasePool := (.node gPool8p38_pool38_part_0269
    gPool8p38_pool38_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0286 : BasePool := (.leaf ⟨((6061, -2552, -7540), (5800,
    -5075, 6380), (-5452, -8236,
    -1595)), 2, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0287 : BasePool := (.leaf ⟨((5497, -8050, 2254), (-2254,
    -4025, -8878), (8050, 4370,
    -4025)), 3, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0288 : BasePool := (.node gPool8p38_pool38_part_0286
    gPool8p38_pool38_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0289 : BasePool := (.leaf ⟨((725, 5800, 8120), (-9512,
    -2059, 2320), (3016, -7888,
    5365)), 3, 4, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0290 : BasePool := (.leaf ⟨((-5145, 3510, 7830), (7830,
    5655, 2610), (-3510, 7470, -5655)),
    0, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0291 : BasePool := (.node gPool8p38_pool38_part_0289
    gPool8p38_pool38_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0292 : BasePool := (.node gPool8p38_pool38_part_0288
    gPool8p38_pool38_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0293 : BasePool := (.leaf ⟨((-8441, 4462, 2990), (4738,
    8809, 230), (-2530, 1610,
    -9545)), 2, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0294 : BasePool := (.leaf ⟨((2295, 3930, 8910), (-2790,
    -8505, 4470), (9330, -3510,
    -855)), 0, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0295 : BasePool := (.node gPool8p38_pool38_part_0293
    gPool8p38_pool38_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0296 : BasePool := (.leaf ⟨((2185, -9430, 2530), (-1702,
    2185, 9614), (-9614,
    -2530, -1127)), 3, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0297 : BasePool := (.leaf ⟨((-713, 3266, -9430), (-9890,
    -1495, 230), (-1334, 9338,
    3335)), 4, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0298 : BasePool := (.node gPool8p38_pool38_part_0296
    gPool8p38_pool38_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0299 : BasePool := (.node gPool8p38_pool38_part_0295
    gPool8p38_pool38_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0300 : BasePool := (.node gPool8p38_pool38_part_0292
    gPool8p38_pool38_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0301 : BasePool := (.leaf ⟨((855, -2790, -9570), (-1770,
    -9495,
    2610), (-9810, 1470, -1305)), 0, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0302 : BasePool := (.leaf ⟨((7545, 1530, 6390), (90,
    9705,
    -2430),
    (-6570, 1890, 7305)), 0, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0303 : BasePool := (.node gPool8p38_pool38_part_0301
    gPool8p38_pool38_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0304 : BasePool := (.leaf ⟨((-5895, 4710, -6570), (7830,
    1305,
    -6090), (-2010, -8730, -4455)), 0, 0, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0305 : BasePool := (.leaf ⟨((2985, 8730, -3870), (6570,
    1065,
    7470), (6930, -4770, -5415)), 0, 0, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0306 : BasePool := (.node gPool8p38_pool38_part_0304
    gPool8p38_pool38_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0307 : BasePool := (.node gPool8p38_pool38_part_0303
    gPool8p38_pool38_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0308 : BasePool := (.leaf ⟨((-6615, 6030, -4470),
    (-3630, -7785, -5130), (-6570, -1770, 7335)), 0, 0, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0309 : BasePool := (.leaf ⟨((5497, 2254, -8050),
    (8050, -4025, 4370), (-2254, -8878, -4025)), 2, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0310 : BasePool := (.node gPool8p38_pool38_part_0308
    gPool8p38_pool38_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0311 : BasePool := (.leaf ⟨((9205, -3880, 560),
    (1880, 3115, -9320), (3440, 8680, 3595)), 4, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0312 : BasePool := (.leaf ⟨((4455, -2010, -8730), (-6570,
    5895, -4710), (6090, 7830, 1305)), 0, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0313 : BasePool := (.node gPool8p38_pool38_part_0311
    gPool8p38_pool38_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0314 : BasePool := (.node gPool8p38_pool38_part_0310
    gPool8p38_pool38_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0315 : BasePool := (.node gPool8p38_pool38_part_0307
    gPool8p38_pool38_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0316 : BasePool := (.node gPool8p38_pool38_part_0300
    gPool8p38_pool38_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0317 : BasePool := (.node gPool8p38_pool38_part_0285
    gPool8p38_pool38_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0318 : BasePool := (.leaf ⟨((-5655, 3870, -7290), (-2610,
    7545, 6030), (7830, 5310, -3255)), 0, 0, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0319 : BasePool := (.leaf ⟨((-3255, -4410, -8370), (9270,
    -3255, -1890), (-1890, -8370, 5145)), 0, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0320 : BasePool := (.node gPool8p38_pool38_part_0318
    gPool8p38_pool38_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0321 : BasePool := (.leaf ⟨((5655, 2610, 7830), (-7470,
    5655, 3510), (-3510, -7830, 5145)), 0, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0322 : BasePool := (.leaf ⟨((7305, 1890, 6570), (-2430,
    9705, -90), (-6390, -1530, 7545)), 0, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0323 : BasePool := (.node gPool8p38_pool38_part_0321
    gPool8p38_pool38_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0324 : BasePool := (.node gPool8p38_pool38_part_0320
    gPool8p38_pool38_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0325 : BasePool := (.leaf ⟨((-1575, -450, 9870), (5250,
    -8505, 450), (8370, 5250, 1575)), 0, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0326 : BasePool := (.leaf ⟨((1305, 2610, 9570), (-1470,
    -9495, 2790), (9810, -1770, -855)), 0, 0, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0327 : BasePool := (.node gPool8p38_pool38_part_0325
    gPool8p38_pool38_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0328 : BasePool := (.leaf ⟨((-2165, 4480, -8680), (4480,
    -7445, -4960), (-8680, -4960, -395)), 2, 0, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0329 : BasePool := (.leaf ⟨((3205, -6140, 7220), (-3940,
    -7795, -4880), (8620, -1280, -4915)), 2, 0, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0330 : BasePool := (.node gPool8p38_pool38_part_0328
    gPool8p38_pool38_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0331 : BasePool := (.node gPool8p38_pool38_part_0327
    gPool8p38_pool38_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0332 : BasePool := (.node gPool8p38_pool38_part_0324
    gPool8p38_pool38_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0333 : BasePool := (.leaf ⟨((2995, 1280, -9460), (2320,
    -9715, -580), (-9260, -2020,
    -3205)), 4, 0, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0334 : BasePool := (.leaf ⟨((-9495, 2790, -1470), (3150,
    8169, -4842), (-150, -5058,
    -8631)), 0, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0335 : BasePool := (.node gPool8p38_pool38_part_0333
    gPool8p38_pool38_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0336 : BasePool := (.leaf ⟨((4455, 2010, 8730), (6570,
    5895,
    -4710), (-6090,
    7830, 1305)), 0, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0337 : BasePool := (.leaf ⟨((9495, 3150, 150), (-2850,
    8775,
    -3870), (-1350, 3630,
    9225)), 0, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0338 : BasePool := (.node gPool8p38_pool38_part_0336
    gPool8p38_pool38_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0339 : BasePool := (.node gPool8p38_pool38_part_0335
    gPool8p38_pool38_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0340 : BasePool := (.leaf ⟨((-3255, 450, 9450), (450,
    -9975,
    630), (9450,
    630, 3225)), 0, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0341 : BasePool := (.leaf ⟨((2985, -8730, 3870), (-6570,
    1065, 7470), (-6930, -4770,
    -5415)), 0, 0, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0342 : BasePool := (.node gPool8p38_pool38_part_0340
    gPool8p38_pool38_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0343 : BasePool := (.leaf ⟨((-9395, -2540, -2320),
    (-2740,
    9605, 580), (2080,
    1180, -9715)), 2, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0344 : BasePool := (.leaf ⟨((-5845, -6520, 4840), (7880,
    -3115, 5320), (-1960, 6920,
    6955)), 2, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0345 : BasePool := (.node gPool8p38_pool38_part_0343
    gPool8p38_pool38_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0346 : BasePool := (.node gPool8p38_pool38_part_0342
    gPool8p38_pool38_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0347 : BasePool := (.node gPool8p38_pool38_part_0339
    gPool8p38_pool38_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0348 : BasePool := (.node gPool8p38_pool38_part_0332
    gPool8p38_pool38_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0349 : BasePool := (.leaf ⟨((-6835, -1120, -7220), (7280,
    -205, -6860), (620, -9940, 955)), 2, 0, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0350 : BasePool := (.leaf ⟨((-4595, 8260, -3280), (2660,
    -2245,
    -9380), (-8480, -5180, -1165)), 2, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0351 : BasePool := (.node gPool8p38_pool38_part_0349
    gPool8p38_pool38_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0352 : BasePool := (.leaf ⟨((-1555, 8060, -5720), (260,
    -5755, -8180), (-9880, -1420, 685)), 2, 0, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0353 : BasePool := (.leaf ⟨((-3445, 8480, -4040), (-2080,
    -4885, -8480), (-9160, -2080, 3445)), 2, 0, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0354 : BasePool := (.node gPool8p38_pool38_part_0352
    gPool8p38_pool38_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0355 : BasePool := (.node gPool8p38_pool38_part_0351
    gPool8p38_pool38_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0356 : BasePool := (.leaf ⟨((3115, 6920,
    6520), (-5320, 6955, -4840), (-7880, -1960, 5845)), 3, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0357 : BasePool := (.leaf ⟨((7315, -280, 6820),
    (6520, 3245, -6860), (-2020, 9460, 2555)), 3, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0358 : BasePool := (.node gPool8p38_pool38_part_0356
    gPool8p38_pool38_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0359 : BasePool := (.leaf ⟨((2765, -3920,
    8780), (-8320, -5555, 140), (4820, -7340, -4795)), 3, 0, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0360 : BasePool := (.leaf ⟨((755, -6800, 7300),
    (-8800, 2995, 3700), (-4700, -6700, -5755)), 4, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0361 : BasePool := (.node gPool8p38_pool38_part_0359
    gPool8p38_pool38_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0362 : BasePool := (.node gPool8p38_pool38_part_0358
    gPool8p38_pool38_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0363 : BasePool := (.node gPool8p38_pool38_part_0355
    gPool8p38_pool38_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0364 : BasePool := (.leaf ⟨((-365, -7780, -6280), (-3620,
    -5755, 7340), (-9320, 2540, -2605)), 4, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0365 : BasePool := (.leaf ⟨((-2245, -5180, 8260), (-9380,
    -1165, -3280), (2660, -8480, -4595)), 4, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0366 : BasePool := (.node gPool8p38_pool38_part_0364
    gPool8p38_pool38_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0367 : BasePool := (.leaf ⟨((-2555, -6820, 6860), (2020,
    -7315, -6520), (9460, -280, 3245)), 4, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0368 : BasePool := (.leaf ⟨((-8845, 580, -4640), (-3620,
    5435, 7580), (2960, 8380, -4595)), 4, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0369 : BasePool := (.node gPool8p38_pool38_part_0367
    gPool8p38_pool38_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0370 : BasePool := (.node gPool8p38_pool38_part_0366
    gPool8p38_pool38_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0371 : BasePool := (.leaf ⟨((-4915, 8620, -1280), (7220,
    3205, -6140), (-4880, -3940, -7795)), 4, 0, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0372 : BasePool := (.leaf ⟨((-245, 200, -10000), (-9800,
    -2005, 200), (-2000, 9800, 245)), 4, 0, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0373 : BasePool := (.node gPool8p38_pool38_part_0371
    gPool8p38_pool38_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0374 : BasePool := (.leaf ⟨((-7675, 700, -6380), (-5380,
    -6125, 5800), (-3500, 7880, 5075)), 4, 0, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0375 : BasePool := (.leaf ⟨((2985, 6930, -6570), (-9306,
    567, -3630), (-2142, 7194, 6615)), 0, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0376 : BasePool := (.node gPool8p38_pool38_part_0374
    gPool8p38_pool38_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0377 : BasePool := (.node gPool8p38_pool38_part_0373
    gPool8p38_pool38_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0378 : BasePool := (.node gPool8p38_pool38_part_0370
    gPool8p38_pool38_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0379 : BasePool := (.node gPool8p38_pool38_part_0363
    gPool8p38_pool38_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0380 : BasePool := (.node gPool8p38_pool38_part_0348
    gPool8p38_pool38_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0381 : BasePool := (.node gPool8p38_pool38_part_0317
    gPool8p38_pool38_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0382 : BasePool := (.leaf ⟨((-2313, 5166, 8250), (-9450,
    -3225, -630),
    (2334, -7938, 5625)), 0, 1, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0383 : BasePool := (.leaf ⟨((-3609, 1890, -9138), (-8550,
    3255, 4050), (3738,
    9270, 441)), 0, 3, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0384 : BasePool := (.node gPool8p38_pool38_part_0382
    gPool8p38_pool38_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0385 : BasePool := (.leaf ⟨((4455, -6570, -6090), (-5778,
    -7305, 3654),
    (-6846, 1890, -7047)), 0, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0386 : BasePool := (.leaf ⟨((-6873, 2790, 6714), (-6786,
    855, -7302),
    (-2610, -9570, 1305)), 0, 3, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0387 : BasePool := (.node gPool8p38_pool38_part_0385
    gPool8p38_pool38_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0388 : BasePool := (.node gPool8p38_pool38_part_0384
    gPool8p38_pool38_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0389 : BasePool := (.leaf ⟨((-4455, 930, -8910), (-7818,
    4455, 4374), (4374, 8910, -1257)), 0, 3, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0390 : BasePool := (.leaf ⟨((4281, -2358, 8730), (-8658,
    1719,
    4710), (-2610, -9570, -1305)), 0, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0391 : BasePool := (.node gPool8p38_pool38_part_0389
    gPool8p38_pool38_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0392 : BasePool := (.leaf ⟨((6951, 6282, -3510), (-7182,
    5751, -3930), (-450, 5250, 8505)), 0, 4, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0393 : BasePool := (.leaf ⟨((-1305, -9918, 174), (-8730,
    1065,
    -4770), (4710, -774, -8793)), 0, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0394 : BasePool := (.node gPool8p38_pool38_part_0392
    gPool8p38_pool38_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0395 : BasePool := (.node gPool8p38_pool38_part_0391
    gPool8p38_pool38_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0396 : BasePool := (.node gPool8p38_pool38_part_0388
    gPool8p38_pool38_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0397 : BasePool := (.leaf ⟨((-5895, -2010,
    7830), (-7710, 4311, -4698), (-2430, -8802, -4089)), 0, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0398 : BasePool := (.leaf ⟨((-4455, 8814,
    -1602), (2010, 2727, 9414), (8730, 3870, -2985)), 0, 6, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0399 : BasePool := (.node gPool8p38_pool38_part_0397
    gPool8p38_pool38_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0400 : BasePool := (.leaf ⟨((-7305,
    5778, -3654), (6570, 4455, -6090), (-1890, -6846, -7047)), 0, 6, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0401 : BasePool := (.leaf ⟨((-1305,
    5130, -8490), (-6090, 6345, 4770), (7830, 5790, 2295)), 0, 0, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0402 : BasePool := (.node gPool8p38_pool38_part_0400
    gPool8p38_pool38_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0403 : BasePool := (.node gPool8p38_pool38_part_0399
    gPool8p38_pool38_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0404 : BasePool := (.leaf ⟨((5145, 1890, -8370), (8370,
    -3255, 4410), (-1890, -9270, -3255)), 0, 0, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0405 : BasePool := (.leaf ⟨((9225, -150, -3870), (1350,
    9495, 2850), (3630, -3150, 8775)), 0, 0, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0406 : BasePool := (.node gPool8p38_pool38_part_0404
    gPool8p38_pool38_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0407 : BasePool := (.leaf ⟨((-3255, -450, -9450), (-450,
    -9975, 630), (-9450, 630, 3225)), 0, 0, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0408 : BasePool := (.leaf ⟨((-3445, 4040, -8480), (9160,
    3445, -2080), (2080, -8480, -4885)), 2, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0409 : BasePool := (.node gPool8p38_pool38_part_0407
    gPool8p38_pool38_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0410 : BasePool := (.node gPool8p38_pool38_part_0406
    gPool8p38_pool38_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0411 : BasePool := (.node gPool8p38_pool38_part_0403
    gPool8p38_pool38_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0412 : BasePool := (.node gPool8p38_pool38_part_0396
    gPool8p38_pool38_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0413 : BasePool := (.leaf ⟨((9605, 1940, 2020), (-340,
    -6355, 7720), (2780, -7480, -6035)),
    2, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0414 : BasePool := (.leaf ⟨((-955, 6860, -7220), (9940,
    205,
    -1120), (-620, -7280, -6835)), 2, 0, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0415 : BasePool := (.node gPool8p38_pool38_part_0413
    gPool8p38_pool38_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0416 : BasePool := (.leaf ⟨((5645, -6940, 4480), (8260,
    4795, -2980), (-80, 5380, 8435)), 2, 0, 16,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0417 : BasePool := (.leaf ⟨((-1285, -1420, 9820), (8980,
    4045, 1760), (-4220, 9040, 755)), 2, 0, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0418 : BasePool := (.node gPool8p38_pool38_part_0416
    gPool8p38_pool38_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0419 : BasePool := (.node gPool8p38_pool38_part_0415
    gPool8p38_pool38_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0420 : BasePool := (.leaf ⟨((1595, -1060, 9820), (9860,
    755,
    -1520), (-580, 9920, 1165)), 2, 0, 21,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0421 : BasePool := (.leaf ⟨((-755, -4700, -8800), (-7300,
    -5755, 3700), (-6800, 6700, -2995)), 2, 0, 22,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0422 : BasePool := (.node gPool8p38_pool38_part_0420
    gPool8p38_pool38_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0423 : BasePool := (.leaf ⟨((955, 1660, -9820), (6460,
    7405,
    1880), (7580, -6520, -365)), 2, 0, 23,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0424 : BasePool := (.leaf ⟨((7405, -5380, -4040), (4220,
    -965, 9020), (-5240, -8380, 1555)), 3, 0, 4,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0425 : BasePool := (.node gPool8p38_pool38_part_0423
    gPool8p38_pool38_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0426 : BasePool := (.node gPool8p38_pool38_part_0422
    gPool8p38_pool38_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0427 : BasePool := (.node gPool8p38_pool38_part_0419
    gPool8p38_pool38_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0428 : BasePool := (.leaf ⟨((-4915, 8620, 1280), (7220,
    3205, 6140), (4880, 3940,
    -7795)), 3, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0429 : BasePool := (.leaf ⟨((-4795, -140, 8780), (7340,
    -5555, 3920), (4820, 8320, 2765)),
    3, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0430 : BasePool := (.node gPool8p38_pool38_part_0428
    gPool8p38_pool38_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0431 : BasePool := (.leaf ⟨((-9205, 2320, 3160), (3920,
    5365, 7480), (40, 8120, -5845)),
    4, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0432 : BasePool := (.leaf ⟨((9605, -1940, 2020), (340,
    -6355, -7720), (2780, 7480, -6035)), 4, 0,
    20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0433 : BasePool := (.node gPool8p38_pool38_part_0431
    gPool8p38_pool38_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0434 : BasePool := (.node gPool8p38_pool38_part_0430
    gPool8p38_pool38_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0435 : BasePool := (.leaf ⟨((-7575, -4050, 5130), (-1674,
    8793, 4470), (-6318, 2526,
    -7335)), 0, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0436 : BasePool := (.leaf ⟨((-873, 1386, -9870), (1890,
    -9705, -1530), (-9786, -1998,
    585)), 0, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0437 : BasePool := (.node gPool8p38_pool38_part_0435
    gPool8p38_pool38_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0438 : BasePool := (.leaf ⟨((-7113, 6966, -990), (2610,
    1305, -9570), (-6534, -7062,
    -2745)), 0, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0439 : BasePool := (.leaf ⟨((5481, 3258, 7710), (-5742,
    8169, 630), (-6090, -4770,
    6345)), 0, 1, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0440 : BasePool := (.node gPool8p38_pool38_part_0438
    gPool8p38_pool38_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0441 : BasePool := (.node gPool8p38_pool38_part_0437
    gPool8p38_pool38_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0442 : BasePool := (.node gPool8p38_pool38_part_0434
    gPool8p38_pool38_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0443 : BasePool := (.node gPool8p38_pool38_part_0427
    gPool8p38_pool38_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0444 : BasePool := (.node gPool8p38_pool38_part_0412
    gPool8p38_pool38_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0445 : BasePool := (.leaf ⟨((6615, -3630, 6570),
    (-7194, -567, 6930), (-2142, -9306, -2985)), 0, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0446 : BasePool := (.leaf ⟨((1575, -450, 9870), (9846,
    903, -1530), (-822, 9954, 585)), 0, 1, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0447 : BasePool := (.node gPool8p38_pool38_part_0445
    gPool8p38_pool38_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0448 : BasePool := (.leaf ⟨((9513, -3090, 234), (-3066,
    -9495, -738), (450, 630, -9975)), 0, 2, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0449 : BasePool := (.leaf ⟨((3879, 90, 9222), (-6030,
    -7545,
    2610), (6978, -6570, -2871)), 0, 2, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0450 : BasePool := (.node gPool8p38_pool38_part_0448
    gPool8p38_pool38_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0451 : BasePool := (.node gPool8p38_pool38_part_0447
    gPool8p38_pool38_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0452 : BasePool := (.leaf ⟨((393, 9810, -1926),
    (-7974, -855, -5982), (-6030, 1770, 7785)), 0, 2, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0453 : BasePool := (.leaf ⟨((-903, -450, -9954), (9846,
    -1575, -822), (-1530, -9870, 585)), 0, 2, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0454 : BasePool := (.node gPool8p38_pool38_part_0452
    gPool8p38_pool38_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0455 : BasePool := (.leaf ⟨((2985, -6570, 6930),
    (-2142, 6615, 7194), (-9306, -3630, 567)), 0, 2, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0456 : BasePool := (.leaf ⟨((-3321, 9330, -1422),
    (-8490, -2295, 4770), (4122, 2790, 8679)), 0, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0457 : BasePool := (.node gPool8p38_pool38_part_0455
    gPool8p38_pool38_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0458 : BasePool := (.node gPool8p38_pool38_part_0454
    gPool8p38_pool38_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0459 : BasePool := (.node gPool8p38_pool38_part_0451
    gPool8p38_pool38_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0460 : BasePool := (.leaf ⟨((-9513, 450, -3066), (234,
    9975,
    738), (3090, 630, -9495)), 0, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0461 : BasePool := (.leaf ⟨((-7113,
    990, -6966), (6534, -2745, -7062), (-2610, -9570, 1305)), 0, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0462 : BasePool := (.node gPool8p38_pool38_part_0460
    gPool8p38_pool38_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0463 : BasePool := (.leaf ⟨((3177, 6630, -6786), (-8814,
    -585, -4698), (-3510, 7470, 5655)), 0, 3, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0464 : BasePool := (.leaf ⟨((1305, 7830, -6090), (9198,
    -3255, -2214), (-3714, -5310, -7623)), 0, 3, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0465 : BasePool := (.node gPool8p38_pool38_part_0463
    gPool8p38_pool38_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0466 : BasePool := (.node gPool8p38_pool38_part_0462
    gPool8p38_pool38_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0467 : BasePool := (.leaf ⟨((-3609, -1890, -9138), (8550,
    3255, -4050), (3738, -9270, 441)), 0, 3, 22,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0468 : BasePool := (.leaf ⟨((-1305, 9570, -2610), (7302,
    -855, -6786), (-6714, -2790, -6873)), 0, 3, 23,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0469 : BasePool := (.node gPool8p38_pool38_part_0467
    gPool8p38_pool38_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0470 : BasePool := (.leaf ⟨((3177, -3510, 8814), (6786,
    -5655, -4698), (6630, 7470, 585)), 0, 3, 24,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0471 : BasePool := (.leaf ⟨((-873, -9786, 1890), (-9870,
    585, -1530), (1386, -1998, -9705)), 0, 4, 12,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0472 : BasePool := (.node gPool8p38_pool38_part_0470
    gPool8p38_pool38_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0473 : BasePool := (.node gPool8p38_pool38_part_0469
    gPool8p38_pool38_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0474 : BasePool := (.node gPool8p38_pool38_part_0466
    gPool8p38_pool38_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0475 : BasePool := (.node gPool8p38_pool38_part_0459
    gPool8p38_pool38_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0476 : BasePool := (.leaf ⟨((7335, 1770, 6570), (6654,
    153,
    -7470), (-1422,
    9846, -1065)), 0, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0477 : BasePool := (.leaf ⟨((4599, 2418, 8550), (2982,
    8649,
    -4050), (-8370, 4410,
    3255)), 0, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0478 : BasePool := (.node gPool8p38_pool38_part_0476
    gPool8p38_pool38_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0479 : BasePool := (.leaf ⟨((-3465, 1470, -9270), (906,
    -9783, -1890), (-9342,
    -1494, 3255)), 0, 4, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0480 : BasePool := (.leaf ⟨((5895, -7710, 2430), (2010,
    4311, 8802), (-7830, -4698,
    4089)), 0, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0481 : BasePool := (.node gPool8p38_pool38_part_0479
    gPool8p38_pool38_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0482 : BasePool := (.node gPool8p38_pool38_part_0478
    gPool8p38_pool38_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0483 : BasePool := (.leaf ⟨((7065, 4662, 5334), (-6930,
    2985, 6570), (1470,
    -8334, 5337)), 0, 6, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0484 : BasePool := (.leaf ⟨((-1305, -2610, -9570), (5130,
    -8439, 1602), (-8490,
    -4698, 2439)), 0, 6, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0485 : BasePool := (.node gPool8p38_pool38_part_0483
    gPool8p38_pool38_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0486 : BasePool := (.leaf ⟨((4455, 2010, -8730), (-930,
    9801, 1782), (8910,
    18, 4551)), 0, 6, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0487 : BasePool := (.leaf ⟨((2923, 4864, 8240), (-3136,
    8627, -3980), (-9040, -1420,
    4045)), 2, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0488 : BasePool := (.node gPool8p38_pool38_part_0486
    gPool8p38_pool38_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0489 : BasePool := (.node gPool8p38_pool38_part_0485
    gPool8p38_pool38_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0490 : BasePool := (.node gPool8p38_pool38_part_0482
    gPool8p38_pool38_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0491 : BasePool := (.leaf ⟨((6101, -2632, 7480), (1240,
    -9005,
    -4180), (7832, 3476, -5165)), 2, 1, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0492 : BasePool := (.leaf ⟨((8659, -4088, 2900), (-40,
    -5845, -8120),
    (5012, 7016, -5075)), 2, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0493 : BasePool := (.node gPool8p38_pool38_part_0491
    gPool8p38_pool38_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0494 : BasePool := (.leaf ⟨((9227, -3664, 1240), (-2864,
    -8627,
    -4180), (2600, 3500, -9005)), 2, 1, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0495 : BasePool := (.leaf ⟨((-557, -6776, 7340), (-4376,
    -6443,
    -6280), (8980, -3560, -2605)), 2, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0496 : BasePool := (.node gPool8p38_pool38_part_0494
    gPool8p38_pool38_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0497 : BasePool := (.node gPool8p38_pool38_part_0493
    gPool8p38_pool38_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0498 : BasePool := (.leaf ⟨((2885, -8620, 4180),
    (-5732, -5051, -6460), (7676, -532, -6395)), 2, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0499 : BasePool := (.leaf ⟨((1861, -452, -9820),
    (8660, 4805, 1420), (4652, -8764, 1285)), 2, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0500 : BasePool := (.node gPool8p38_pool38_part_0498
    gPool8p38_pool38_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0501 : BasePool := (.leaf ⟨((-83, -9944, 1100),
    (-3256, 1067, 9400), (-9460, -280, -3245)), 2, 1, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0502 : BasePool := (.leaf ⟨((4211, -2020, 8848),
    (-7652, -6035, 2264), (4880, -7720, -4085)), 2, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0503 : BasePool := (.node gPool8p38_pool38_part_0501
    gPool8p38_pool38_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0504 : BasePool := (.node gPool8p38_pool38_part_0500
    gPool8p38_pool38_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0505 : BasePool := (.node gPool8p38_pool38_part_0497
    gPool8p38_pool38_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0506 : BasePool := (.node gPool8p38_pool38_part_0490
    gPool8p38_pool38_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0507 : BasePool := (.node gPool8p38_pool38_part_0475
    gPool8p38_pool38_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0508 : BasePool := (.node gPool8p38_pool38_part_0444
    gPool8p38_pool38_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0509 : BasePool := (.node gPool8p38_pool38_part_0381
    gPool8p38_pool38_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p38_pool38_part_0510 : BasePool := (.node gPool8p38_pool38_part_0254
    gPool8p38_pool38_part_0509)

/-- Generated certificate root. -/
noncomputable def pool38 : BasePool := gPool8p38_pool38_part_0510

theorem pool38_ok : poolValid 23 29 dirs23 dirs29 pool38 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
