/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p48 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool48` for the quad geo pool8p48 case. -/
noncomputable abbrev gPool8p48_pool48_part_0000 : BasePool := (.leaf ⟨((2361, 9198, 3150), (9702,
    -2439, -150), (630, 3090, -9495)), 0, 1, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0001 : BasePool := (.leaf ⟨((2985, -6930, 6570), (9306,
    567,
    -3630), (2142, 7194, 6615)), 0, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0002 : BasePool := (.node gPool8p48_pool48_part_0000
    gPool8p48_pool48_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0003 : BasePool := (.leaf ⟨((-5895, 4710, -6570), (3090,
    -6201, -7218), (-7470, -6282, 2199)), 0, 5, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0004 : BasePool := (.leaf ⟨((5625, 2334, -7938), (8250,
    -2313, 5166), (-630, -9450, -3225)), 0, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0005 : BasePool := (.node gPool8p48_pool48_part_0003
    gPool8p48_pool48_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0006 : BasePool := (.node gPool8p48_pool48_part_0002
    gPool8p48_pool48_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0007 : BasePool := (.leaf ⟨((2989, -9548, 40),
    (-8780, -2765, -3920), (3752, 1136, -9205)), 1, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0008 : BasePool := (.leaf ⟨((-7955, 3160, -5180),
    (5272, -629, -8480), (-3004, -9472, -1165)), 1, 1, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0009 : BasePool := (.node gPool8p48_pool48_part_0007
    gPool8p48_pool48_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0010 : BasePool := (.leaf ⟨((4915, 8620,
    -1280), (-428, -1229, -9920), (-8704, 4928, -235)), 1, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0011 : BasePool := (.leaf ⟨((-5165, 4180,
    7480), (-8492, -1331, -5120), (-1144, -8992, 4235)), 1, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0012 : BasePool := (.node gPool8p48_pool48_part_0010
    gPool8p48_pool48_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0013 : BasePool := (.node gPool8p48_pool48_part_0009
    gPool8p48_pool48_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0014 : BasePool := (.node gPool8p48_pool48_part_0006
    gPool8p48_pool48_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0015 : BasePool := (.leaf ⟨((5381, -8092, -2380), (-2380,
    -4165, 8780), (-8092, -4156, -4165)), 1, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0016 : BasePool := (.leaf ⟨((-8555, 4960, -1520), (-928,
    1421, 9860), (5104, 8572, -755)), 1, 1, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0017 : BasePool := (.node gPool8p48_pool48_part_0015
    gPool8p48_pool48_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0018 : BasePool := (.leaf ⟨((4795, 8260, 2980), (-8468,
    3451, 4060), (2324, -4468, 8645)), 1, 1, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0019 : BasePool := (.leaf ⟨((-8203, 5720, -304), (2600,
    3245, -9100), (-5104, -7540, -4147)), 1, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0020 : BasePool := (.node gPool8p48_pool48_part_0018
    gPool8p48_pool48_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0021 : BasePool := (.node gPool8p48_pool48_part_0017
    gPool8p48_pool48_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0022 : BasePool := (.leaf ⟨((1595, 6380, -7540), (-9724,
    -325, -2332), (-1732, 7700, 6149)), 1, 2, 13,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0023 : BasePool := (.leaf ⟨((3643, -8060, -4676), (6700,
    5755, -4700), (6476, -1420, 7493)), 1, 2, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0024 : BasePool := (.node gPool8p48_pool48_part_0022
    gPool8p48_pool48_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0025 : BasePool := (.leaf ⟨((-4085, -5720, 7120), (8536,
    -5165, 748), (3248, 6380, 6989)), 1, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0026 : BasePool := (.leaf ⟨((-6469, -7108, 2780), (-7340,
    4795, -4820), (2092, -5156, -8315)), 1, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0027 : BasePool := (.node gPool8p48_pool48_part_0025
    gPool8p48_pool48_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0028 : BasePool := (.node gPool8p48_pool48_part_0024
    gPool8p48_pool48_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0029 : BasePool := (.node gPool8p48_pool48_part_0021
    gPool8p48_pool48_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0030 : BasePool := (.node gPool8p48_pool48_part_0014
    gPool8p48_pool48_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0031 : BasePool := (.leaf ⟨((-2245, 9380, 2660), (-3500,
    -3323, 8764), (9100, 1036,
    4027)), 1, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0032 : BasePool := (.leaf ⟨((-1595, -9860, -580), (-5452,
    389, 8380), (-8236, 1652,
    -5435)), 2, 1, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0033 : BasePool := (.node gPool8p48_pool48_part_0031
    gPool8p48_pool48_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0034 : BasePool := (.leaf ⟨((-7571, -728, 6500), (5720,
    4085, 7120), (-3172,
    9104, -2675)), 2, 1, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0035 : BasePool := (.leaf ⟨((-7493, -4700, 4676), (-1420,
    -5755, -8060), (6476,
    -6700, 3643)), 2, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0036 : BasePool := (.node gPool8p48_pool48_part_0034
    gPool8p48_pool48_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0037 : BasePool := (.node gPool8p48_pool48_part_0033
    gPool8p48_pool48_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0038 : BasePool := (.leaf ⟨((43, 6040, 7976), (-760,
    7955,
    -6020),
    (-9976, -580, 493)), 2, 3, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0039 : BasePool := (.leaf ⟨((-3451, -8260, 4468), (-8468,
    4795, 2324),
    (-4060, -2980, -8645)), 2, 3, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0040 : BasePool := (.node gPool8p48_pool48_part_0038
    gPool8p48_pool48_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0041 : BasePool := (.leaf ⟨((-9275, -3332, 1724), (-2900,
    3451,
    -8932), (2380, -8780, -4165)), 2, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0042 : BasePool := (.leaf ⟨((-4525, 7832, 4276), (-8600,
    -2549,
    -4432), (-2380, -5680, 7885)), 2, 5, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0043 : BasePool := (.node gPool8p48_pool48_part_0041
    gPool8p48_pool48_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0044 : BasePool := (.node gPool8p48_pool48_part_0040
    gPool8p48_pool48_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0045 : BasePool := (.node gPool8p48_pool48_part_0037
    gPool8p48_pool48_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0046 : BasePool := (.leaf ⟨((2995, 9460,
    1280), (3700, -2387, 8984), (8800, -2216, -4213)), 2, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0047 : BasePool := (.leaf ⟨((1165, 3004, -9472),
    (-5180, -7955, -3160), (-8480, 5272, 629)), 2, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0048 : BasePool := (.node gPool8p48_pool48_part_0046
    gPool8p48_pool48_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0049 : BasePool := (.leaf ⟨((-4045, -9040,
    1420), (-8240, 2923, -4864), (3980, -3136, -8627)), 2, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0050 : BasePool := (.leaf ⟨((4165, 4468,
    -7924), (-6820, 7301, 532), (6020, 5180, 6085)), 2, 6, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0051 : BasePool := (.node gPool8p48_pool48_part_0049
    gPool8p48_pool48_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0052 : BasePool := (.node gPool8p48_pool48_part_0048
    gPool8p48_pool48_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0053 : BasePool := (.leaf ⟨((8747, 2296, 4280), (-4696,
    1747, 8660), (1240, -9580, 2605)), 3, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0054 : BasePool := (.leaf ⟨((-5933, -8044, -440), (-7444,
    5683, -3520), (3080, -1760, -9355)), 3, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0055 : BasePool := (.node gPool8p48_pool48_part_0053
    gPool8p48_pool48_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0056 : BasePool := (.leaf ⟨((-7283, 6656, 1660), (-4256,
    -6283, 6520), (5380, 4040, 7405)), 3, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0057 : BasePool := (.leaf ⟨((7637, -5240, -3784), (-1880,
    -7405, 6460), (-6184, -4220, -6637)), 3, 2, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0058 : BasePool := (.node gPool8p48_pool48_part_0056
    gPool8p48_pool48_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0059 : BasePool := (.node gPool8p48_pool48_part_0055
    gPool8p48_pool48_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0060 : BasePool := (.node gPool8p48_pool48_part_0052
    gPool8p48_pool48_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0061 : BasePool := (.node gPool8p48_pool48_part_0045
    gPool8p48_pool48_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0062 : BasePool := (.node gPool8p48_pool48_part_0030
    gPool8p48_pool48_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0063 : BasePool := (.leaf ⟨((9275, -620, -3700), (-164,
    -9925, 1252), (-3748,
    -1100, -9211)), 3, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0064 : BasePool := (.leaf ⟨((1861, 452, 9820), (-8660,
    4805,
    1420), (-4652, -8764,
    1285)), 3, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0065 : BasePool := (.node gPool8p48_pool48_part_0063
    gPool8p48_pool48_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0066 : BasePool := (.leaf ⟨((-83, 9944, -1100), (3256,
    1067,
    9400), (9460, -280,
    -3245)), 3, 4, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0067 : BasePool := (.leaf ⟨((5365, -7888, 3016), (-7280,
    -2509, 6388), (-4280, -5620,
    -7085)), 3, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0068 : BasePool := (.node gPool8p48_pool48_part_0066
    gPool8p48_pool48_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0069 : BasePool := (.node gPool8p48_pool48_part_0065
    gPool8p48_pool48_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0070 : BasePool := (.leaf ⟨((6955, 6920, 1960), (680,
    -3347,
    9404), (7160,
    -6404, -2797)), 3, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0071 : BasePool := (.leaf ⟨((-2995, -7412, -6016),
    (-9460,
    1459, 2912), (-1280,
    6560, -7445)), 3, 5, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0072 : BasePool := (.node gPool8p48_pool48_part_0070
    gPool8p48_pool48_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0073 : BasePool := (.leaf ⟨((5845, -1960, -7880), (8120,
    1363, 5684), (-40,
    -9716, 2387)), 3, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0074 : BasePool := (.leaf ⟨((-2995, -4820, 8240), (-6700,
    7213, 1784), (-6800,
    -4984, -5387)), 3, 5, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0075 : BasePool := (.node gPool8p48_pool48_part_0073
    gPool8p48_pool48_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0076 : BasePool := (.node gPool8p48_pool48_part_0072
    gPool8p48_pool48_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0077 : BasePool := (.node gPool8p48_pool48_part_0069
    gPool8p48_pool48_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0078 : BasePool := (.leaf ⟨((-4045, -8240, 3980), (-9040,
    2923, -3136), (1420, -4864, -8627)), 3, 5, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0079 : BasePool := (.leaf ⟨((-4795, 4820, -7340), (8780,
    2765, -3920), (140, -8320, -5555)), 2, 0, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0080 : BasePool := (.node gPool8p48_pool48_part_0078
    gPool8p48_pool48_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0081 : BasePool := (.leaf ⟨((-4909, 4088, -7700),
    (8680, 3115, -3880), (812, -8584, -5075)), 2, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0082 : BasePool := (.leaf ⟨((-1235, -980, -9880),
    (4052, -9139, 400), (-9064, -3952, 1525)), 2, 1, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0083 : BasePool := (.node gPool8p48_pool48_part_0081
    gPool8p48_pool48_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0084 : BasePool := (.node gPool8p48_pool48_part_0080
    gPool8p48_pool48_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0085 : BasePool := (.leaf ⟨((5675, 8120,
    -1400), (5656, -5075, -6508), (-5992, 2900, -7469)), 2, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0086 : BasePool := (.leaf ⟨((3725, -4880,
    -7900), (-4304, 6635, -6128), (8228, 5680, 371)), 3, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0087 : BasePool := (.node gPool8p48_pool48_part_0085
    gPool8p48_pool48_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0088 : BasePool := (.leaf ⟨((-3245, 5452,
    7736), (6860, 6989, -2048), (-6520, 4640, -6005)), 2, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0089 : BasePool := (.leaf ⟨((2821, -9460, -1628),
    (-7172, -3205, 6196), (-6380, -580, -7685)), 3, 3, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0090 : BasePool := (.node gPool8p48_pool48_part_0088
    gPool8p48_pool48_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0091 : BasePool := (.node gPool8p48_pool48_part_0087
    gPool8p48_pool48_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0092 : BasePool := (.node gPool8p48_pool48_part_0084
    gPool8p48_pool48_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0093 : BasePool := (.node gPool8p48_pool48_part_0077
    gPool8p48_pool48_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0094 : BasePool := (.leaf ⟨((5771, -4928, -6520), (-4640,
    4595, -7580), (6728, 7396, 365)), 3, 4, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0095 : BasePool := (.leaf ⟨((7685, 580, 6380), (-5020,
    -5645, 6560), (3980, -8240, -4045)), 3, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0096 : BasePool := (.node gPool8p48_pool48_part_0094
    gPool8p48_pool48_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0097 : BasePool := (.leaf ⟨((8555, -2320, -4640), (-3056,
    -9485, -892), (-4192, 2180, -8819)), 2, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0098 : BasePool := (.leaf ⟨((3245, 8008, -5044), (-8840,
    4469, 1408), (3380, 4000, 8525)), 3, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0099 : BasePool := (.node gPool8p48_pool48_part_0097
    gPool8p48_pool48_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0100 : BasePool := (.node gPool8p48_pool48_part_0096
    gPool8p48_pool48_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0101 : BasePool := (.leaf ⟨((3245, 9100, 2600), (-3380,
    -1453, 9304), (8840, -3896, 2603)), 3, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0102 : BasePool := (.leaf ⟨((-8845, -580, 4640), (3620,
    5435, 7580), (-2960, 8380, -4595)), 1, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0103 : BasePool := (.node gPool8p48_pool48_part_0101
    gPool8p48_pool48_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0104 : BasePool := (.leaf ⟨((5075, -2900, 8120), (-8620,
    -1925, 4700), (200, -9380, -3475)), 3, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0105 : BasePool := (.leaf ⟨((-729, -2430, -9678), (90,
    -9705, 2430), (-9978, 90, 729)), 0, 3, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0106 : BasePool := (.node gPool8p48_pool48_part_0104
    gPool8p48_pool48_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0107 : BasePool := (.node gPool8p48_pool48_part_0103
    gPool8p48_pool48_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0108 : BasePool := (.node gPool8p48_pool48_part_0100
    gPool8p48_pool48_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0109 : BasePool := (.leaf ⟨((1575, 450, -9870), (-9846,
    903,
    -1530), (822, 9954, 585)), 0, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0110 : BasePool := (.leaf ⟨((2363, 9316, 2780), (-9716,
    2363, 340), (-340, -2780, 9605)), 3, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0111 : BasePool := (.node gPool8p48_pool48_part_0109
    gPool8p48_pool48_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0112 : BasePool := (.leaf ⟨((-3289, -9430, 598), (-5750,
    1495, -8050), (7498, -2990, -5911)), 2, 2, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0113 : BasePool := (.leaf ⟨((-3595, -7960, 4880), (-6040,
    -2005, -7720), (7120, -5720, -4085)), 1, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0114 : BasePool := (.node gPool8p48_pool48_part_0112
    gPool8p48_pool48_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0115 : BasePool := (.node gPool8p48_pool48_part_0111
    gPool8p48_pool48_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0116 : BasePool := (.leaf ⟨((-2605, -8980, 3560), (-620,
    3835, 9220), (-9640, 2180, -1555)), 1, 0,
    21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0117 : BasePool := (.leaf ⟨((-8525, 1900, 4880), (3380,
    -5125, 7900), (4000, 8380, 3725)), 2, 0, 10,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0118 : BasePool := (.node gPool8p48_pool48_part_0116
    gPool8p48_pool48_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0119 : BasePool := (.leaf ⟨((5075, 620, -8600), (2900,
    9275,
    2380), (8120, -3700, 4525)), 2, 0, 24,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0120 : BasePool := (.leaf ⟨((-4915, 1280, 8620), (4880,
    -7795, 3940), (7220, 6140, 3205)), 2, 0, 14,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0121 : BasePool := (.node gPool8p48_pool48_part_0119
    gPool8p48_pool48_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0122 : BasePool := (.node gPool8p48_pool48_part_0118
    gPool8p48_pool48_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0123 : BasePool := (.node gPool8p48_pool48_part_0115
    gPool8p48_pool48_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0124 : BasePool := (.node gPool8p48_pool48_part_0108
    gPool8p48_pool48_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0125 : BasePool := (.node gPool8p48_pool48_part_0093
    gPool8p48_pool48_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0126 : BasePool := (.node gPool8p48_pool48_part_0062
    gPool8p48_pool48_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0127 : BasePool := (.leaf ⟨((8169, 3150, 4842), (2790,
    -9495,
    1470), (5058, 150, -8631)), 0, 2, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0128 : BasePool := (.leaf ⟨((1065, 6570, -7470), (-1422,
    -7335, -6654),
    (-9846, 1770, 153)), 0, 3, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0129 : BasePool := (.node gPool8p48_pool48_part_0127
    gPool8p48_pool48_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0130 : BasePool := (.leaf ⟨((6951, 3510, 6282), (450,
    8505,
    -5250),
    (-7182, 3930, 5751)), 0, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0131 : BasePool := (.leaf ⟨((-567, -3630, 9306), (-7194,
    6615, 2142),
    (-6930, -6570, -2985)), 0, 3, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0132 : BasePool := (.node gPool8p48_pool48_part_0130
    gPool8p48_pool48_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0133 : BasePool := (.node gPool8p48_pool48_part_0129
    gPool8p48_pool48_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0134 : BasePool := (.leaf ⟨((7977, -5130, -3186), (-5886,
    -7785, -2202), (-1350, 3630, -9225)), 0, 3, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0135 : BasePool := (.leaf ⟨((5607, 8274, -450), (-8250,
    5625, 630), (774, 18, 9975)), 0, 4, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0136 : BasePool := (.node gPool8p48_pool48_part_0134
    gPool8p48_pool48_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0137 : BasePool := (.leaf ⟨((9589, 2752, 760), (-1760,
    7795,
    -6020), (-2248, 5636, 7955)), 1, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0138 : BasePool := (.leaf ⟨((7483, 5644, -3500), (-4156,
    -133,
    -9100), (-5180, 8260, 2245)), 1, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0139 : BasePool := (.node gPool8p48_pool48_part_0137
    gPool8p48_pool48_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0140 : BasePool := (.node gPool8p48_pool48_part_0136
    gPool8p48_pool48_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0141 : BasePool := (.node gPool8p48_pool48_part_0133
    gPool8p48_pool48_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0142 : BasePool := (.leaf ⟨((5611, 6448,
    5200), (7280, -6835, 620), (3952, 3436, -8525)), 1, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0143 : BasePool := (.leaf ⟨((5125, 5620, -6500),
    (8324, -5125, 2132), (-2132, -6500, -7301)), 1, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0144 : BasePool := (.node gPool8p48_pool48_part_0142
    gPool8p48_pool48_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0145 : BasePool := (.leaf ⟨((9715, 580, 2320),
    (-2236, 5645, 7952), (-848, -8240, 5611)), 1, 2, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0146 : BasePool := (.leaf ⟨((-493, -6460, -7624), (9860,
    -1555, 680), (-1624, -7480, 6443)), 1, 2, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0147 : BasePool := (.node gPool8p48_pool48_part_0145
    gPool8p48_pool48_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0148 : BasePool := (.node gPool8p48_pool48_part_0144
    gPool8p48_pool48_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0149 : BasePool := (.leaf ⟨((1165, 3280,
    -9380), (-944, -9365, -3392), (-9892, 1280, -781)), 1, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0150 : BasePool := (.leaf ⟨((2605, -620,
    9640), (8236, -5075, -2552), (5048, 8600, -811)), 1, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0151 : BasePool := (.node gPool8p48_pool48_part_0149
    gPool8p48_pool48_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0152 : BasePool := (.leaf ⟨((-9613, 2660,
    -784), (2660, 8045, -5320), (-784, -5320, -8437)), 1, 2, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0153 : BasePool := (.leaf ⟨((1709, 8588,
    -4840), (-7220, 4435, 5320), (6712, 2584, 6955)), 1, 4, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0154 : BasePool := (.node gPool8p48_pool48_part_0152
    gPool8p48_pool48_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0155 : BasePool := (.node gPool8p48_pool48_part_0151
    gPool8p48_pool48_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0156 : BasePool := (.node gPool8p48_pool48_part_0148
    gPool8p48_pool48_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0157 : BasePool := (.node gPool8p48_pool48_part_0141
    gPool8p48_pool48_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0158 : BasePool := (.leaf ⟨((-4525, 7832, -4276), (-8600,
    -2549, 4432), (2380, 5680, 7885)), 1, 6, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0159 : BasePool := (.leaf ⟨((4235, -8584, 2912), (-7880,
    -5075, -3500), (4480, -812, -8909)), 1, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0160 : BasePool := (.node gPool8p48_pool48_part_0158
    gPool8p48_pool48_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0161 : BasePool := (.leaf ⟨((3245, 5900, 7400), (-8180,
    5683, -944), (-4760, -5744, 6667)), 1, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0162 : BasePool := (.leaf ⟨((-5755, -7300, -3700), (8180,
    -4987, -2884), (260, -4684, 8837)), 1, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0163 : BasePool := (.node gPool8p48_pool48_part_0161
    gPool8p48_pool48_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0164 : BasePool := (.node gPool8p48_pool48_part_0160
    gPool8p48_pool48_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0165 : BasePool := (.leaf ⟨((-7379, -5972, -3160),
    (-1940,
    6355, -7480), (6472, -4904, -5845)), 2,
    1, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0166 : BasePool := (.leaf ⟨((2125, -8000, -5620), (-1088,
    -5909, 8000), (-9716, -1088, -2125)), 2, 1,
    24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0167 : BasePool := (.node gPool8p48_pool48_part_0165
    gPool8p48_pool48_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0168 : BasePool := (.leaf ⟨((-9901, 680, -1268), (-1432,
    -5515, 8224), (-140, 8320, 5555)), 2, 2,
    24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0169 : BasePool := (.leaf ⟨((-6005, -2432, -7624),
    (-4960,
    -6349, 5932), (-6280, 7340, 2605)), 2, 6, 7,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0170 : BasePool := (.node gPool8p48_pool48_part_0168
    gPool8p48_pool48_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0171 : BasePool := (.node gPool8p48_pool48_part_0167
    gPool8p48_pool48_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0172 : BasePool := (.node gPool8p48_pool48_part_0164
    gPool8p48_pool48_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0173 : BasePool := (.leaf ⟨((307, 3776, -9260), (7424,
    -6293, -2320), (-6700, -6800,
    -2995)), 3, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0174 : BasePool := (.leaf ⟨((4595, 8260, -3280), (5188,
    -5491, -6560), (-7216, 1312,
    -6805)), 3, 1, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0175 : BasePool := (.node gPool8p48_pool48_part_0173
    gPool8p48_pool48_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0176 : BasePool := (.leaf ⟨((-245, 8120, -5840), (-4664,
    5075, 7252), (8848,
    2900, 3661)), 3, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0177 : BasePool := (.leaf ⟨((629, 3160, -9472), (5272,
    7955,
    3004), (8480, -5180,
    -1165)), 3, 3, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0178 : BasePool := (.node gPool8p48_pool48_part_0176
    gPool8p48_pool48_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0179 : BasePool := (.node gPool8p48_pool48_part_0175
    gPool8p48_pool48_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0180 : BasePool := (.leaf ⟨((-2299, -2780, 9332), (-3668,
    -8635, -3476),
    (9020, -4220, 965)), 3, 3, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0181 : BasePool := (.leaf ⟨((827, -6236, -7780), (8236,
    -3973, 4060), (-5620,
    -6740, 4805)), 3, 4, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0182 : BasePool := (.node gPool8p48_pool48_part_0180
    gPool8p48_pool48_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0183 : BasePool := (.leaf ⟨((2885, 8620, -4180), (5732,
    -5051, -6460),
    (-7676, -532, -6395)), 3, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0184 : BasePool := (.leaf ⟨((4435, 7220, 5320), (-8588,
    1709, 4840), (2584,
    -6712, 6955)), 3, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0185 : BasePool := (.node gPool8p48_pool48_part_0183
    gPool8p48_pool48_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0186 : BasePool := (.node gPool8p48_pool48_part_0182
    gPool8p48_pool48_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0187 : BasePool := (.node gPool8p48_pool48_part_0179
    gPool8p48_pool48_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0188 : BasePool := (.node gPool8p48_pool48_part_0172
    gPool8p48_pool48_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0189 : BasePool := (.node gPool8p48_pool48_part_0157
    gPool8p48_pool48_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0190 : BasePool := (.leaf ⟨((7545, -1530,
    -6390), (-90, 9705, -2430), (6570, 1890, 7305)), 0, 0, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0191 : BasePool := (.leaf ⟨((9783, 906, 1890),
    (1470, 3465, -9270), (-1494, 9342, 3255)), 0, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0192 : BasePool := (.node gPool8p48_pool48_part_0190
    gPool8p48_pool48_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0193 : BasePool := (.leaf ⟨((-1165, 8480,
    -5180), (3280, -4595, -8260), (-9380, -2660, -2245)), 2, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0194 : BasePool := (.leaf ⟨((1555, 7480,
    -6460), (7480, -5165, -4180), (-6460, -4180, -6395)), 2, 0, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0195 : BasePool := (.node gPool8p48_pool48_part_0193
    gPool8p48_pool48_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0196 : BasePool := (.node gPool8p48_pool48_part_0192
    gPool8p48_pool48_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0197 : BasePool := (.leaf ⟨((3245, 1100, 9400), (5900,
    -8005, -1100), (7400, 5900, -3245)), 2, 0, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0198 : BasePool := (.leaf ⟨((9605, -1940, -2020), (340,
    -6355, 7720), (-2780, -7480, -6035)), 3, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0199 : BasePool := (.node gPool8p48_pool48_part_0197
    gPool8p48_pool48_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0200 : BasePool := (.leaf ⟨((-153, -1770, -9846), (-6654,
    -7335, 1422), (-7470, 6570, -1065)), 0, 3, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0201 : BasePool := (.leaf ⟨((4805, -4060, 7780), (-3508,
    -9019, -2540), (8044, -1508, -5755)), 2, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0202 : BasePool := (.node gPool8p48_pool48_part_0200
    gPool8p48_pool48_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0203 : BasePool := (.node gPool8p48_pool48_part_0199
    gPool8p48_pool48_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0204 : BasePool := (.node gPool8p48_pool48_part_0196
    gPool8p48_pool48_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0205 : BasePool := (.leaf ⟨((-1397, -6496, 7480), (-8896,
    4147, 1940), (-4360, -6380,
    -6355)), 3, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0206 : BasePool := (.leaf ⟨((-1915, 20, -9820), (3380,
    9395,
    -640), (9220, -3440, -1805)),
    1, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0207 : BasePool := (.node gPool8p48_pool48_part_0205
    gPool8p48_pool48_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0208 : BasePool := (.leaf ⟨((-365, 7780, -6280), (9628,
    -1421, -2320), (-2696, -6128,
    -7435)), 2, 1, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0209 : BasePool := (.leaf ⟨((9545, -1978, 2254), (230,
    -7015, -7130), (2990, 6854,
    -6647)), 2, 6, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0210 : BasePool := (.node gPool8p48_pool48_part_0208
    gPool8p48_pool48_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0211 : BasePool := (.node gPool8p48_pool48_part_0207
    gPool8p48_pool48_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0212 : BasePool := (.leaf ⟨((9595, 2380, 1540), (980,
    -7885,
    6080), (2660,
    -5680, -7795)), 1, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0213 : BasePool := (.leaf ⟨((5485, -3080, -7780), (8120,
    4205, 4060), (2020, -8540,
    4805)), 2, 0, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0214 : BasePool := (.node gPool8p48_pool48_part_0212
    gPool8p48_pool48_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0215 : BasePool := (.leaf ⟨((7305, -2430, -6390), (4122,
    -5895, 6954), (-5454,
    -7710, -3303)), 0, 3, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0216 : BasePool := (.leaf ⟨((4165, 6820, -6020), (-4468,
    7301, 5180), (7924, 532,
    6085)), 1, 1, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0217 : BasePool := (.node gPool8p48_pool48_part_0215
    gPool8p48_pool48_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0218 : BasePool := (.node gPool8p48_pool48_part_0214
    gPool8p48_pool48_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0219 : BasePool := (.node gPool8p48_pool48_part_0211
    gPool8p48_pool48_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0220 : BasePool := (.node gPool8p48_pool48_part_0204
    gPool8p48_pool48_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0221 : BasePool := (.leaf ⟨((-13, -6640, -7484), (-10000,
    245, -200), (316, 7480, -6637)), 2, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0222 : BasePool := (.leaf ⟨((2185, 2530, -9430), (-7130,
    7015,
    230), (6670, 6670, 3335)), 2, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0223 : BasePool := (.node gPool8p48_pool48_part_0221
    gPool8p48_pool48_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0224 : BasePool := (.leaf ⟨((6647, 2990, -6854), (2254,
    -9545,
    -1978), (-7130, -230, -7015)), 2, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0225 : BasePool := (.leaf ⟨((6061, 2552, 7540), (-5800,
    -5075, 6380),
    (5452, -8236, -1595)), 3, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0226 : BasePool := (.node gPool8p48_pool48_part_0224
    gPool8p48_pool48_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0227 : BasePool := (.node gPool8p48_pool48_part_0223
    gPool8p48_pool48_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0228 : BasePool := (.leaf ⟨((5497, 8050, -2254), (2254,
    -4025, -8878), (-8050, 4370, -4025)), 2, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0229 : BasePool := (.leaf ⟨((725, -5800, -8120), (9512,
    -2059, 2320), (-3016, -7888, 5365)), 2, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0230 : BasePool := (.node gPool8p48_pool48_part_0228
    gPool8p48_pool48_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0231 : BasePool := (.leaf ⟨((2995, -1280, 9460),
    (-2320, -9715, -580), (9260, -2020, -3205)), 1, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0232 : BasePool := (.leaf ⟨((-2165, -4480, 8680),
    (-4480, -7445, -4960), (8680, -4960, -395)), 3, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0233 : BasePool := (.node gPool8p48_pool48_part_0231
    gPool8p48_pool48_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0234 : BasePool := (.node gPool8p48_pool48_part_0230
    gPool8p48_pool48_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0235 : BasePool := (.node gPool8p48_pool48_part_0227
    gPool8p48_pool48_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0236 : BasePool := (.leaf ⟨((3205, 6140, -7220), (3940,
    -7795, -4880), (-8620, -1280, -4915)), 3, 0, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0237 : BasePool := (.leaf ⟨((-9395, 2540, 2320), (2740,
    9605, 580), (-2080, 1180, -9715)), 3, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0238 : BasePool := (.node gPool8p48_pool48_part_0236
    gPool8p48_pool48_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0239 : BasePool := (.leaf ⟨((-1555, -8060, 5720), (-260,
    -5755, -8180), (9880, -1420, 685)), 3, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0240 : BasePool := (.leaf ⟨((-3445, -8480, 4040), (2080,
    -4885, -8480), (9160, -2080, 3445)), 3, 0, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0241 : BasePool := (.node gPool8p48_pool48_part_0239
    gPool8p48_pool48_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0242 : BasePool := (.node gPool8p48_pool48_part_0238
    gPool8p48_pool48_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0243 : BasePool := (.leaf ⟨((-3609, -1890, 9138), (8550,
    3255, 4050), (-3738, 9270, 441)), 0, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0244 : BasePool := (.leaf ⟨((4455, 6570, 6090), (5778,
    -7305, 3654), (6846, 1890, -7047)), 0, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0245 : BasePool := (.node gPool8p48_pool48_part_0243
    gPool8p48_pool48_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0246 : BasePool := (.leaf ⟨((9225, 150, 3870), (-1350,
    9495,
    2850), (-3630, -3150, 8775)), 0, 0, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0247 : BasePool := (.leaf ⟨((-9205, -2320, -3160),
    (-3920,
    5365, 7480), (-40, 8120, -5845)), 1, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0248 : BasePool := (.node gPool8p48_pool48_part_0246
    gPool8p48_pool48_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0249 : BasePool := (.node gPool8p48_pool48_part_0245
    gPool8p48_pool48_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0250 : BasePool := (.node gPool8p48_pool48_part_0242
    gPool8p48_pool48_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0251 : BasePool := (.node gPool8p48_pool48_part_0235
    gPool8p48_pool48_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0252 : BasePool := (.node gPool8p48_pool48_part_0220
    gPool8p48_pool48_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0253 : BasePool := (.node gPool8p48_pool48_part_0189
    gPool8p48_pool48_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0254 : BasePool := (.node gPool8p48_pool48_part_0126
    gPool8p48_pool48_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0255 : BasePool := (.leaf ⟨((9605, 1940, -2020), (-340,
    -6355, -7720),
    (-2780, 7480, -6035)), 1, 0, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0256 : BasePool := (.leaf ⟨((-3445, -4040, 8480), (-9160,
    3445, -2080),
    (-2080, -8480, -4885)), 3, 0, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0257 : BasePool := (.node gPool8p48_pool48_part_0255
    gPool8p48_pool48_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0258 : BasePool := (.leaf ⟨((-7113, -990, 6966), (-6534,
    -2745,
    -7062), (2610, -9570, 1305)), 0, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0259 : BasePool := (.leaf ⟨((-9513, -450, 3066), (-234,
    9975, 738),
    (-3090, 630, -9495)), 0, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0260 : BasePool := (.node gPool8p48_pool48_part_0258
    gPool8p48_pool48_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0261 : BasePool := (.node gPool8p48_pool48_part_0257
    gPool8p48_pool48_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0262 : BasePool := (.leaf ⟨((-1305, -9570, 2610), (-7302,
    -855, -6786), (6714, -2790, -6873)), 0, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0263 : BasePool := (.leaf ⟨((-7575, 4050, -5130), (1674,
    8793,
    4470), (6318, 2526, -7335)), 0, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0264 : BasePool := (.node gPool8p48_pool48_part_0262
    gPool8p48_pool48_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0265 : BasePool := (.leaf ⟨((6615, 3630, -6570), (7194,
    -567,
    6930), (2142, -9306, -2985)), 0, 4, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0266 : BasePool := (.leaf ⟨((6005, -4960, -6280), (2432,
    -6349,
    7340), (-7624, -5932, -2605)), 1, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0267 : BasePool := (.node gPool8p48_pool48_part_0265
    gPool8p48_pool48_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0268 : BasePool := (.node gPool8p48_pool48_part_0264
    gPool8p48_pool48_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0269 : BasePool := (.node gPool8p48_pool48_part_0261
    gPool8p48_pool48_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0270 : BasePool := (.leaf ⟨((1915, -3380,
    9220), (-7868, -6149, -620), (5876, -7132, -3835)), 1, 1, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0271 : BasePool := (.leaf ⟨((-3595, -7960,
    4880), (2072, -5779, -7900), (9104, -1828, 3725)), 1, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0272 : BasePool := (.node gPool8p48_pool48_part_0270
    gPool8p48_pool48_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0273 : BasePool := (.leaf ⟨((1331,
    -4180, -8992), (8492, 5165, -1144), (5120, -7480, 4235)), 1, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0274 : BasePool := (.leaf ⟨((8837, 260,
    -4684), (-3700, -5755, -7300), (-2884, 8180, -4987)), 1, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0275 : BasePool := (.node gPool8p48_pool48_part_0273
    gPool8p48_pool48_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0276 : BasePool := (.node gPool8p48_pool48_part_0272
    gPool8p48_pool48_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0277 : BasePool := (.leaf ⟨((9275, 620, -3700), (-3644,
    3835, -8492), (892, 9220, 3781)), 1, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0278 : BasePool := (.leaf ⟨((-395,
    -9920, 1240), (6944, -1165, -7108), (7192, 580, 6931)), 1, 2, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0279 : BasePool := (.node gPool8p48_pool48_part_0277
    gPool8p48_pool48_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0280 : BasePool := (.leaf ⟨((1555,
    -680, -9860), (8296, 5515, 928), (5372, -8320, 1421)), 1, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0281 : BasePool := (.leaf ⟨((6989, -2380,
    6752), (5452, 7885, -2864), (-4640, 5680, 6805)), 1, 2, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0282 : BasePool := (.node gPool8p48_pool48_part_0280
    gPool8p48_pool48_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0283 : BasePool := (.node gPool8p48_pool48_part_0279
    gPool8p48_pool48_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0284 : BasePool := (.node gPool8p48_pool48_part_0276
    gPool8p48_pool48_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0285 : BasePool := (.node gPool8p48_pool48_part_0269
    gPool8p48_pool48_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0286 : BasePool := (.leaf ⟨((-9005, 1240, 4180), (-2632,
    6101, -7480), (-3476, -7832, -5165)), 1, 4, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0287 : BasePool := (.leaf ⟨((-8627, -2864, 4180), (-3664,
    9227, -1240), (-3500, -2600, -9005)), 1, 4, 20,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0288 : BasePool := (.node gPool8p48_pool48_part_0286
    gPool8p48_pool48_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0289 : BasePool := (.leaf ⟨((205, 1708, 9856), (-9940,
    -1069, 392), (1120, -9800, 1675)), 1, 6, 7,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0290 : BasePool := (.leaf ⟨((2245, 9100, -3500), (2660,
    -4027, -8764), (-9380, 1036, -3323)), 1, 6, 20,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0291 : BasePool := (.node gPool8p48_pool48_part_0289
    gPool8p48_pool48_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0292 : BasePool := (.node gPool8p48_pool48_part_0288
    gPool8p48_pool48_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0293 : BasePool := (.leaf ⟨((-9485, -2180, -2320), (-892,
    8819, -4640), (3056, -4192,
    -8555)), 2, 1, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0294 : BasePool := (.leaf ⟨((9349, -668, 3500), (1420,
    -8315, -5380), (3268, 5524,
    -7675)), 2, 1, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0295 : BasePool := (.node gPool8p48_pool48_part_0293
    gPool8p48_pool48_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0296 : BasePool := (.leaf ⟨((3973, -5900, -7036), (-4060,
    -8005, 4420), (-8236,
    1100, -5573)), 2, 2, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0297 : BasePool := (.leaf ⟨((-5965, 4880, -6380), (3664,
    8725, 3248), (7148, -400,
    -6989)), 2, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0298 : BasePool := (.node gPool8p48_pool48_part_0296
    gPool8p48_pool48_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0299 : BasePool := (.node gPool8p48_pool48_part_0295
    gPool8p48_pool48_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0300 : BasePool := (.node gPool8p48_pool48_part_0292
    gPool8p48_pool48_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0301 : BasePool := (.leaf ⟨((6955, 4840, -5320), (-4360,
    8723,
    2236), (5720, 764, 8173)), 2, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0302 : BasePool := (.leaf ⟨((365, -1880, -9820), (2152,
    9611, -1760),
    (9764, -2048, 755)), 3, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0303 : BasePool := (.node gPool8p48_pool48_part_0301
    gPool8p48_pool48_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0304 : BasePool := (.leaf ⟨((-325, -7700, 6380), (-9988,
    -59, -580),
    (484, -6388, -7685)), 3, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0305 : BasePool := (.leaf ⟨((4211, 2020, -8848), (7652,
    -6035, 2264), (-4880,
    -7720, -4085)), 3, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0306 : BasePool := (.node gPool8p48_pool48_part_0304
    gPool8p48_pool48_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0307 : BasePool := (.node gPool8p48_pool48_part_0303
    gPool8p48_pool48_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0308 : BasePool := (.leaf ⟨((-9395, -2320, -2540), (-944,
    -5365,
    8392), (-3308, 8120, 4819)), 3, 3, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0309 : BasePool := (.leaf ⟨((2923, -4864, -8240), (3136,
    8627, -3980),
    (9040, -1420, 4045)), 3, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0310 : BasePool := (.node gPool8p48_pool48_part_0308
    gPool8p48_pool48_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0311 : BasePool := (.leaf ⟨((8659, 4088, -2900), (40,
    -5845,
    -8120),
    (-5012, 7016, -5075)), 3, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0312 : BasePool := (.leaf ⟨((-3835, -7004, -6028),
    (-8980,
    1285, 4220),
    (-2180, 7028, -6779)), 3, 6, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0313 : BasePool := (.node gPool8p48_pool48_part_0311
    gPool8p48_pool48_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0314 : BasePool := (.node gPool8p48_pool48_part_0310
    gPool8p48_pool48_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0315 : BasePool := (.node gPool8p48_pool48_part_0307
    gPool8p48_pool48_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0316 : BasePool := (.node gPool8p48_pool48_part_0300
    gPool8p48_pool48_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0317 : BasePool := (.node gPool8p48_pool48_part_0285
    gPool8p48_pool48_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0318 : BasePool := (.leaf ⟨((-245,
    9800, -2000), (7880, -1043, -6076), (-6160, -1724, -7693)), 3, 6, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0319 : BasePool := (.leaf ⟨((2871,
    -2610, -9222), (9570, 1305, 2610), (522, -9570, 2871)), 0, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0320 : BasePool := (.node gPool8p48_pool48_part_0318
    gPool8p48_pool48_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0321 : BasePool := (.leaf ⟨((4393,
    -6026, 6670), (7130, -2185, -6670), (5474, 7682, 3335)), 1, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0322 : BasePool := (.leaf ⟨((-1421, 928,
    -9860), (-2320, -9715, -580), (-9628, 2204, 1595)), 1, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0323 : BasePool := (.node gPool8p48_pool48_part_0321
    gPool8p48_pool48_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0324 : BasePool := (.node gPool8p48_pool48_part_0320
    gPool8p48_pool48_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0325 : BasePool := (.leaf ⟨((6615, -3630, -6570), (6030,
    7785, 1770), (4470, -5130, 7335)), 0, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0326 : BasePool := (.leaf ⟨((-205,
    -6860, 7280), (-9940, 955, 620), (-1120, -7220, -6835)), 3, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0327 : BasePool := (.node gPool8p48_pool48_part_0325
    gPool8p48_pool48_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0328 : BasePool := (.leaf ⟨((3539,
    1352, 9260), (8120, -5365, -2320), (4652, 8336, -2995)), 1, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0329 : BasePool := (.leaf ⟨((-3781, -8908,
    2540), (9020, -4165, -1180), (2108, 1844, 9605)), 1, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0330 : BasePool := (.node gPool8p48_pool48_part_0328
    gPool8p48_pool48_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0331 : BasePool := (.node gPool8p48_pool48_part_0327
    gPool8p48_pool48_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0332 : BasePool := (.node gPool8p48_pool48_part_0324
    gPool8p48_pool48_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0333 : BasePool := (.leaf ⟨((1555, -260, -9880), (9412,
    3091, 1400), (3016, -9512, 725)), 2, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0334 : BasePool := (.leaf ⟨((3245, -6520, -6860), (7736,
    6005, -2048), (5452, -4640, 6989)), 2, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0335 : BasePool := (.node gPool8p48_pool48_part_0333
    gPool8p48_pool48_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0336 : BasePool := (.leaf ⟨((7085, 1420, 6920), (-6796,
    4045, 6128), (-1928, -9040, 3829)), 3, 3, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0337 : BasePool := (.leaf ⟨((1495, -230, -9890), (-9338,
    -3335, -1334), (-3266, 9430, -713)), 1, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0338 : BasePool := (.node gPool8p48_pool48_part_0336
    gPool8p48_pool48_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0339 : BasePool := (.node gPool8p48_pool48_part_0335
    gPool8p48_pool48_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0340 : BasePool := (.leaf ⟨((1305, -2610, 9570), (-9570,
    -2871, 522), (2610, -9222, -2871)), 0, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0341 : BasePool := (.leaf ⟨((1305, 2610, -9570), (9570,
    -2871, 522), (-2610, -9222, -2871)), 0, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0342 : BasePool := (.node gPool8p48_pool48_part_0340
    gPool8p48_pool48_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0343 : BasePool := (.leaf ⟨((5075, -5800, -6380), (-8120,
    -725, -5800), (2900, 8120, -5075)), 2, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0344 : BasePool := (.leaf ⟨((7245, 0, 6900), (5520,
    -6003,
    -5796), (4140, 8004, -4347)), 0, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0345 : BasePool := (.node gPool8p48_pool48_part_0343
    gPool8p48_pool48_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0346 : BasePool := (.node gPool8p48_pool48_part_0342
    gPool8p48_pool48_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0347 : BasePool := (.node gPool8p48_pool48_part_0339
    gPool8p48_pool48_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0348 : BasePool := (.node gPool8p48_pool48_part_0332
    gPool8p48_pool48_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0349 : BasePool := (.leaf ⟨((-2185, 7130, -6670), (-2530,
    -7015, -6670), (-9430, 230,
    3335)), 1, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0350 : BasePool := (.leaf ⟨((8855, 1610, 4370), (-2530,
    9545, 1610), (-3910, -2530, 8855)),
    1, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0351 : BasePool := (.node gPool8p48_pool48_part_0349
    gPool8p48_pool48_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0352 : BasePool := (.leaf ⟨((-9019, -1508, -4060), (-580,
    9715, -2320), (4292, -1856,
    -8845)), 3, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0353 : BasePool := (.leaf ⟨((9715, 580, 2320), (1508,
    -9019,
    -4060), (1856, 4292, -8845)),
    1, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0354 : BasePool := (.node gPool8p48_pool48_part_0352
    gPool8p48_pool48_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0355 : BasePool := (.node gPool8p48_pool48_part_0351
    gPool8p48_pool48_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0356 : BasePool := (.leaf ⟨((1595, -6380, -7540), (-7540,
    4147, -5104), (6380, 6496,
    -4147)), 3, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0357 : BasePool := (.leaf ⟨((-5075, -812, 8584), (2900,
    -9541, 812), (8120, 2900, 5075)),
    1, 5, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0358 : BasePool := (.node gPool8p48_pool48_part_0356
    gPool8p48_pool48_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0359 : BasePool := (.leaf ⟨((-1595, -580, -9860), (-9860,
    -493, 1624), (-580, 9976, -493)),
    3, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0360 : BasePool := (.leaf ⟨((-2185, 6026, 7682), (7130,
    -4393, 5474), (6670, 6670, -3335)), 1, 6, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0361 : BasePool := (.node gPool8p48_pool48_part_0359
    gPool8p48_pool48_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0362 : BasePool := (.node gPool8p48_pool48_part_0358
    gPool8p48_pool48_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0363 : BasePool := (.node gPool8p48_pool48_part_0355
    gPool8p48_pool48_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0364 : BasePool := (.leaf ⟨((2185, -1702, -9614), (-9430,
    2185, -2530), (2530, 9614,
    -1127)), 3, 6, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0365 : BasePool := (.leaf ⟨((5075, -4756, -7192), (-6380,
    -7685, 580), (-5800, 4292,
    -6931)), 1, 6, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0366 : BasePool := (.node gPool8p48_pool48_part_0364
    gPool8p48_pool48_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0367 : BasePool := (.leaf ⟨((-5543, -2990, 7774), (7774,
    1495, 6118), (-2990,
    9430, 1495)), 1, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0368 : BasePool := (.leaf ⟨((-3335, -230, 9430), (9338,
    -1495, 3266), (1334, 9890,
    713)), 1, 3, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0369 : BasePool := (.node gPool8p48_pool48_part_0367
    gPool8p48_pool48_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0370 : BasePool := (.node gPool8p48_pool48_part_0366
    gPool8p48_pool48_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0371 : BasePool := (.leaf ⟨((-5543, 5750, -6026), (8326,
    4025, -3818), (230,
    -7130, -7015)), 3, 3, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0372 : BasePool := (.leaf ⟨((-3335, -9338, -1334), (-230,
    1495, -9890), (9430,
    -3266, -713)), 1, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0373 : BasePool := (.node gPool8p48_pool48_part_0371
    gPool8p48_pool48_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0374 : BasePool := (.leaf ⟨((-4025, 5750, -7130), (-1334,
    7337, 6670), (9062,
    3634, -2185)), 3, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0375 : BasePool := (.leaf ⟨((-2185, -7682, -6026),
    (-6670,
    -3335, 6670), (-7130,
    5474, -4393)), 4, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0376 : BasePool := (.node gPool8p48_pool48_part_0374
    gPool8p48_pool48_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0377 : BasePool := (.node gPool8p48_pool48_part_0373
    gPool8p48_pool48_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0378 : BasePool := (.node gPool8p48_pool48_part_0370
    gPool8p48_pool48_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0379 : BasePool := (.node gPool8p48_pool48_part_0363
    gPool8p48_pool48_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0380 : BasePool := (.node gPool8p48_pool48_part_0348
    gPool8p48_pool48_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0381 : BasePool := (.node gPool8p48_pool48_part_0317
    gPool8p48_pool48_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0382 : BasePool := (.leaf ⟨((7337,
    1334, 6670), (-3910, 8855, 2530), (-5566, -4462, 7015)), 2, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0383 : BasePool := (.leaf ⟨((2185, 9706,
    1058), (9430, -1817, -2806), (-2530, 1610, -9545)), 2, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0384 : BasePool := (.node gPool8p48_pool48_part_0382
    gPool8p48_pool48_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0385 : BasePool := (.leaf ⟨((2295,
    -5790, 7830), (-4770, 6345, 6090), (-8490, -5130, -1305)), 0, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0386 : BasePool := (.leaf ⟨((-7785,
    -5130, -3630), (-1770, 7335, -6570), (6030, -4470, -6615)), 0, 0, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0387 : BasePool := (.node gPool8p48_pool48_part_0385
    gPool8p48_pool48_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0388 : BasePool := (.node gPool8p48_pool48_part_0384
    gPool8p48_pool48_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0389 : BasePool := (.leaf ⟨((-3255, 4410, -8370), (-9270,
    -3255, 1890), (-1890, 8370, 5145)), 0, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0390 : BasePool := (.leaf ⟨((585, 1530, 9870), (6630,
    7335,
    -1530), (-7470, 6630, -585)), 0, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0391 : BasePool := (.node gPool8p48_pool48_part_0389
    gPool8p48_pool48_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0392 : BasePool := (.leaf ⟨((-6615, 4470, 6030), (6570,
    7335, 1770), (-3630, 5130, -7785)), 0, 0, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0393 : BasePool := (.leaf ⟨((2285, -4420, -8680), (5380,
    8005, -2660), (8120, -4060, 4205)), 1, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0394 : BasePool := (.node gPool8p48_pool48_part_0392
    gPool8p48_pool48_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0395 : BasePool := (.node gPool8p48_pool48_part_0391
    gPool8p48_pool48_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0396 : BasePool := (.node gPool8p48_pool48_part_0388
    gPool8p48_pool48_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0397 : BasePool := (.leaf ⟨((-5755, -7300, -3700),
    (-4700,
    -755, 8800), (-6700, 6800, -2995)), 1,
    0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0398 : BasePool := (.leaf ⟨((725, 1880, 9800), (5800,
    -8075,
    1120), (8120, 5600, -1675)), 1, 0, 15,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0399 : BasePool := (.node gPool8p48_pool48_part_0397
    gPool8p48_pool48_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0400 : BasePool := (.leaf ⟨((-8315, -4420, -3380),
    (-4420,
    1555, 8840), (-3380, 8840, -3245)), 3, 0,
    1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0401 : BasePool := (.leaf ⟨((-3475, -4700, 8120), (-9380,
    1925, -2900), (-200, -8620, -5075)), 3, 0, 11,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0402 : BasePool := (.node gPool8p48_pool48_part_0400
    gPool8p48_pool48_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0403 : BasePool := (.node gPool8p48_pool48_part_0399
    gPool8p48_pool48_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0404 : BasePool := (.leaf ⟨((-5435, -580, 8380), (-3620,
    -8845, -2960), (7580, -4640, 4595)),
    3, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0405 : BasePool := (.leaf ⟨((8845, 1340, 4480), (4060,
    2555,
    -8780), (-2320, 9580, 1715)), 3, 0,
    13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0406 : BasePool := (.node gPool8p48_pool48_part_0404
    gPool8p48_pool48_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0407 : BasePool := (.leaf ⟨((3725, 7900, 4880), (-8380,
    5125, -1900), (-4000, -3380, 8525)), 3,
    0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0408 : BasePool := (.leaf ⟨((-8775, -4794, -342), (-2850,
    4617, 8406), (-3870, 7470, -5415)), 0, 5,
    7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0409 : BasePool := (.node gPool8p48_pool48_part_0407
    gPool8p48_pool48_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0410 : BasePool := (.node gPool8p48_pool48_part_0406
    gPool8p48_pool48_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0411 : BasePool := (.node gPool8p48_pool48_part_0403
    gPool8p48_pool48_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0412 : BasePool := (.node gPool8p48_pool48_part_0396
    gPool8p48_pool48_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0413 : BasePool := (.leaf ⟨((-5655, 2610, 7830), (-3510,
    -9351, 582),
    (7470, -2418, 6201)), 0, 5, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0414 : BasePool := (.leaf ⟨((7575, 6534, 162), (-4050,
    4887,
    -7734), (-5130,
    5790, 6345)), 0, 5, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0415 : BasePool := (.node gPool8p48_pool48_part_0413
    gPool8p48_pool48_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0416 : BasePool := (.leaf ⟨((5895, -174, -8082), (2010,
    -9657, 1674),
    (-7830, -2610, -5655)), 0, 5, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0417 : BasePool := (.leaf ⟨((-1305, 2610, 9570), (-8730,
    4281, -2358),
    (-4710, -8658, 1719)), 0, 6, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0418 : BasePool := (.node gPool8p48_pool48_part_0416
    gPool8p48_pool48_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0419 : BasePool := (.node gPool8p48_pool48_part_0415
    gPool8p48_pool48_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0420 : BasePool := (.leaf ⟨((1555, 7480, 6460), (7480,
    -5165, 4180), (6460, 4180, -6395)), 1, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0421 : BasePool := (.leaf ⟨((4805, -1420, 8660), (-5620,
    7085,
    4280), (-6740, -6920, 2605)), 1, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0422 : BasePool := (.node gPool8p48_pool48_part_0420
    gPool8p48_pool48_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0423 : BasePool := (.leaf ⟨((-6125, 700, -7880), (5380,
    7675,
    -3500), (5800, -6380, -5075)), 1, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0424 : BasePool := (.leaf ⟨((-7675, -5620, -3100), (5300,
    -8275,
    1880), (-3620, -200, 9325)), 1, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0425 : BasePool := (.node gPool8p48_pool48_part_0423
    gPool8p48_pool48_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0426 : BasePool := (.node gPool8p48_pool48_part_0422
    gPool8p48_pool48_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0427 : BasePool := (.node gPool8p48_pool48_part_0419
    gPool8p48_pool48_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0428 : BasePool := (.leaf ⟨((5435, 7580,
    3620), (8380, -4595, -2960), (-580, 4640, -8845)), 1, 0, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0429 : BasePool := (.leaf ⟨((-365, 6280,
    -7780), (9320, -2605, -2540), (-3620, -7340, -5755)), 2, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0430 : BasePool := (.node gPool8p48_pool48_part_0428
    gPool8p48_pool48_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0431 : BasePool := (.leaf ⟨((1595,
    -580, -9860), (-9820, -1165, -1520), (-1060, 9920, -755)), 2, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0432 : BasePool := (.leaf ⟨((3115,
    -1880, 9320), (3880, 9205, 560), (-8680, 3440, 3595)), 2, 0, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0433 : BasePool := (.node gPool8p48_pool48_part_0431
    gPool8p48_pool48_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0434 : BasePool := (.node gPool8p48_pool48_part_0430
    gPool8p48_pool48_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0435 : BasePool := (.leaf ⟨((7955, 4220, 4360), (-580,
    7685,
    -6380), (-6040, 4820, 6355)), 2, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0436 : BasePool := (.leaf ⟨((-5555, -140, -8320), (7340,
    -4795, -4820), (-3920, -8780, 2765)), 2, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0437 : BasePool := (.node gPool8p48_pool48_part_0435
    gPool8p48_pool48_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0438 : BasePool := (.leaf ⟨((2675, 6500, 7120), (5380,
    5125,
    -6700), (-8000, 5620, -2125)), 2, 0, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0439 : BasePool := (.leaf ⟨((-245, -9040, -4280), (-5840,
    3605, -7280), (8120, 2320, -5365)), 3, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0440 : BasePool := (.node gPool8p48_pool48_part_0438
    gPool8p48_pool48_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0441 : BasePool := (.node gPool8p48_pool48_part_0437
    gPool8p48_pool48_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0442 : BasePool := (.node gPool8p48_pool48_part_0434
    gPool8p48_pool48_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0443 : BasePool := (.node gPool8p48_pool48_part_0427
    gPool8p48_pool48_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0444 : BasePool := (.node gPool8p48_pool48_part_0412
    gPool8p48_pool48_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0445 : BasePool := (.leaf ⟨((-4165, -3980, 8180), (-8780,
    -595, -4760), (2380, -9160,
    -3245)), 3, 0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0446 : BasePool := (.leaf ⟨((-6955, -5720, -4360), (-680,
    -5515, 8320), (-7160, 6080,
    3445)), 3, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0447 : BasePool := (.node gPool8p48_pool48_part_0445
    gPool8p48_pool48_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0448 : BasePool := (.leaf ⟨((5075, -3500, 7880), (-6380,
    -7675, 700), (5800,
    -5380, -6125)), 3, 0, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0449 : BasePool := (.leaf ⟨((5125, -5380, 6700), (-6500,
    2675, 7120), (-5620,
    -8000, -2125)), 3, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0450 : BasePool := (.node gPool8p48_pool48_part_0448
    gPool8p48_pool48_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0451 : BasePool := (.node gPool8p48_pool48_part_0447
    gPool8p48_pool48_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0452 : BasePool := (.leaf ⟨((-3245, -2380, 9160), (-8180,
    -4165,
    -3980), (4760, -8780, -595)), 3, 0, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0453 : BasePool := (.leaf ⟨((-8045, -5320, -2660),
    (-5320,
    4435,
    7220), (-2660, 7220, -6395)), 3, 0, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0454 : BasePool := (.node gPool8p48_pool48_part_0452
    gPool8p48_pool48_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0455 : BasePool := (.leaf ⟨((2675, -6500, -7120), (-5380,
    5125, -6700), (8000, 5620, -2125)), 3, 0, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0456 : BasePool := (.leaf ⟨((7795, -1540, 6080), (2660,
    9595,
    -980), (-5680, 2380, 7885)), 4, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0457 : BasePool := (.node gPool8p48_pool48_part_0455
    gPool8p48_pool48_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0458 : BasePool := (.node gPool8p48_pool48_part_0454
    gPool8p48_pool48_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0459 : BasePool := (.node gPool8p48_pool48_part_0451
    gPool8p48_pool48_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0460 : BasePool := (.leaf ⟨((1675, -1120,
    9800), (-5600, 8075, 1880), (-8120, -5800, 725)), 4, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0461 : BasePool := (.leaf ⟨((1715, 2320, 9580),
    (-4480, 8845, -1340), (-8780, -4060, 2555)), 4, 0, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0462 : BasePool := (.node gPool8p48_pool48_part_0460
    gPool8p48_pool48_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0463 : BasePool := (.leaf ⟨((-8075, -1120,
    -5800), (-5600, -1675, 8120), (-1880, 9800, 725)), 4, 0, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0464 : BasePool := (.leaf ⟨((8635, 4220, 2780),
    (5020, -7795, -3760), (580, 4640, -8845)), 4, 0, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0465 : BasePool := (.node gPool8p48_pool48_part_0463
    gPool8p48_pool48_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0466 : BasePool := (.node gPool8p48_pool48_part_0462
    gPool8p48_pool48_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0467 : BasePool := (.leaf ⟨((-3245,
    -9160, -2380), (-4760, -595, 8780), (-8180, 3980, -4165)), 4, 0, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0468 : BasePool := (.leaf ⟨((4311,
    5310, 7302), (-1530, -7545, 6390), (8898, -3870, -2439)), 0, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0469 : BasePool := (.node gPool8p48_pool48_part_0467
    gPool8p48_pool48_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0470 : BasePool := (.leaf ⟨((2295, -4770, 8490), (-9738,
    -1065, 2034), (-66, -8730, -4887)), 0, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0471 : BasePool := (.leaf ⟨((-8217, -5310, -2094), (5706,
    -7545, -3258), (150, -3870, 9225)), 0, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0472 : BasePool := (.node gPool8p48_pool48_part_0470
    gPool8p48_pool48_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0473 : BasePool := (.node gPool8p48_pool48_part_0469
    gPool8p48_pool48_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0474 : BasePool := (.node gPool8p48_pool48_part_0466
    gPool8p48_pool48_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0475 : BasePool := (.node gPool8p48_pool48_part_0459
    gPool8p48_pool48_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0476 : BasePool := (.leaf ⟨((8841, 2790, 3762), (-450,
    8505,
    -5250), (-4662, 4470, 7641)),
    0, 3, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0477 : BasePool := (.leaf ⟨((2727, -3870, 8814), (-9414,
    -2985, 1602), (2010, -8730, -4455)), 0,
    3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0478 : BasePool := (.node gPool8p48_pool48_part_0476
    gPool8p48_pool48_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0479 : BasePool := (.leaf ⟨((5895, 7470, 3090), (-2682,
    5415, -7974), (-7626, 3870, 5193)),
    0, 3, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0480 : BasePool := (.leaf ⟨((-2871, 2610, -9222), (6570,
    7545, 90), (6978, -6030, -3879)), 0, 3,
    17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0481 : BasePool := (.node gPool8p48_pool48_part_0479
    gPool8p48_pool48_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0482 : BasePool := (.node gPool8p48_pool48_part_0478
    gPool8p48_pool48_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0483 : BasePool := (.leaf ⟨((-2313, -8250, -5166),
    (-2334,
    5625, -7938), (9450, -630,
    -3225)), 0, 3, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0484 : BasePool := (.leaf ⟨((4089, -2430, -8802), (-7830,
    -5895, -2010), (-4698, 7710,
    -4311)), 0, 3, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0485 : BasePool := (.node gPool8p48_pool48_part_0483
    gPool8p48_pool48_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0486 : BasePool := (.leaf ⟨((1575, 450, 9870), (-9846,
    903,
    1530), (-822, -9954,
    585)), 0, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0487 : BasePool := (.leaf ⟨((-1305, 990, -9870), (3654,
    9303, 450), (9222, -3546, -1575)),
    0, 4, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0488 : BasePool := (.node gPool8p48_pool48_part_0486
    gPool8p48_pool48_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0489 : BasePool := (.node gPool8p48_pool48_part_0485
    gPool8p48_pool48_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0490 : BasePool := (.node gPool8p48_pool48_part_0482
    gPool8p48_pool48_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0491 : BasePool := (.leaf ⟨((-1305, -2610, -9570), (6714,
    6873, -2790),
    (7302, -6786, 855)), 0, 4, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0492 : BasePool := (.leaf ⟨((-855, -7974, -5982), (9810,
    393, -1926), (1770,
    -6030, 7785)), 0, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0493 : BasePool := (.node gPool8p48_pool48_part_0491
    gPool8p48_pool48_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0494 : BasePool := (.leaf ⟨((3255, 8550, 4050), (-1890,
    -3609, 9138),
    (9270, -3738, 441)), 0, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0495 : BasePool := (.leaf ⟨((3255, -5310, -7830), (9450,
    1431, 2958), (-450,
    -8358, 5481)), 0, 5, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0496 : BasePool := (.node gPool8p48_pool48_part_0494
    gPool8p48_pool48_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0497 : BasePool := (.node gPool8p48_pool48_part_0493
    gPool8p48_pool48_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0498 : BasePool := (.leaf ⟨((6615, 7506, -42), (-6570,
    5817,
    4806),
    (3630, -3150, 8775)), 0, 5, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0499 : BasePool := (.leaf ⟨((-1065, 774, 9918), (-4770,
    -8793, 174), (8730,
    -4710, 1305)), 0, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0500 : BasePool := (.node gPool8p48_pool48_part_0498
    gPool8p48_pool48_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0501 : BasePool := (.leaf ⟨((5625, 18, -8274), (-630,
    -9975,
    -450), (-8250,
    774, -5607)), 0, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0502 : BasePool := (.leaf ⟨((-585, 4698, -8814), (7470,
    -5655, -3510), (-6630,
    -6786, -3177)), 0, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0503 : BasePool := (.node gPool8p48_pool48_part_0501
    gPool8p48_pool48_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0504 : BasePool := (.node gPool8p48_pool48_part_0500
    gPool8p48_pool48_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0505 : BasePool := (.node gPool8p48_pool48_part_0497
    gPool8p48_pool48_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0506 : BasePool := (.node gPool8p48_pool48_part_0490
    gPool8p48_pool48_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0507 : BasePool := (.node gPool8p48_pool48_part_0475
    gPool8p48_pool48_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0508 : BasePool := (.node gPool8p48_pool48_part_0444
    gPool8p48_pool48_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0509 : BasePool := (.node gPool8p48_pool48_part_0381
    gPool8p48_pool48_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p48_pool48_part_0510 : BasePool := (.node gPool8p48_pool48_part_0254
    gPool8p48_pool48_part_0509)

/-- Generated certificate root. -/
noncomputable def pool48 : BasePool := gPool8p48_pool48_part_0510

theorem pool48_ok : poolValid 23 29 dirs23 dirs29 pool48 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
