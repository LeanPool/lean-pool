/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p88 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool88` for the quad geo pool8p88 case. -/
noncomputable abbrev gPool8p88_pool88_part_0000 : BasePool := (.leaf ⟨((-7405, -5240, 4220), (-4040,
    -1555, -9020), (5380, -8380, -965)), 3, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0001 : BasePool := (.leaf ⟨((7047, -1554, -6930), (6090,
    6345, 4770), (3654, -7578, 5415)), 0, 1, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0002 : BasePool := (.node gPool8p88_pool88_part_0000
    gPool8p88_pool88_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0003 : BasePool := (.leaf ⟨((-2871, 6222, 7290), (9222,
    -279, 3870), (2610, 7830, -5655)), 0, 1, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0004 : BasePool := (.leaf ⟨((7047, -3654, -6090), (-6930,
    -5415, -4770), (-1554, 7578, -6345)), 0, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0005 : BasePool := (.node gPool8p88_pool88_part_0003
    gPool8p88_pool88_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0006 : BasePool := (.node gPool8p88_pool88_part_0002
    gPool8p88_pool88_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0007 : BasePool := (.leaf ⟨((8631, 150,
    -5058), (-1470, -9495, -2790), (-4842, 3150, -8169)), 0, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0008 : BasePool := (.leaf ⟨((-585, -6978,
    7146), (-6630, 5625, 4950), (-7470, -4446, -4953)), 0, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0009 : BasePool := (.node gPool8p88_pool88_part_0007
    gPool8p88_pool88_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0010 : BasePool := (.leaf ⟨((-2989,
    6248, -7220), (8600, -1525, -4880), (-4148, -7664, -4915)), 2, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0011 : BasePool := (.leaf ⟨((-6035,
    2020, -7720), (7652, 4211, -4880), (2264, -8848, -4085)), 2, 1, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0012 : BasePool := (.node gPool8p88_pool88_part_0010
    gPool8p88_pool88_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0013 : BasePool := (.node gPool8p88_pool88_part_0009
    gPool8p88_pool88_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0014 : BasePool := (.node gPool8p88_pool88_part_0006
    gPool8p88_pool88_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0015 : BasePool := (.leaf ⟨((7405, 6520, -1660), (-6296,
    5845, -5128), (-2372, 4840, 8429)), 2, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0016 : BasePool := (.leaf ⟨((-2933, -9440, 1544), (-640,
    1805, 9820), (-9544, 2780, -1133)), 2, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0017 : BasePool := (.node gPool8p88_pool88_part_0015
    gPool8p88_pool88_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0018 : BasePool := (.leaf ⟨((5645, -4480, 6940), (6656,
    7445, -608), (-4892, 4960, 7181)), 2, 3, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0019 : BasePool := (.leaf ⟨((-6349, 80, 7732), (-2768,
    -9365, -2176), (7220, -3520, 5965)), 2, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0020 : BasePool := (.node gPool8p88_pool88_part_0018
    gPool8p88_pool88_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0021 : BasePool := (.node gPool8p88_pool88_part_0017
    gPool8p88_pool88_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0022 : BasePool := (.leaf ⟨((5845, 4840, -6520), (-5128,
    8429, 1660), (6296, 2372, 7405)), 2, 4,
    15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0023 : BasePool := (.leaf ⟨((-2555, -8468, 4676), (-4060,
    -3451, -8468), (8780, -4060, -2555)), 2, 5, 5,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0024 : BasePool := (.node gPool8p88_pool88_part_0022
    gPool8p88_pool88_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0025 : BasePool := (.leaf ⟨((-8635, 308, 5044), (5020,
    1669,
    8492), (-580, 9860, -1595)), 2, 5, 6,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0026 : BasePool := (.leaf ⟨((1285, -7004, 7028), (-8980,
    -3835, -2180), (4220, -6028, -6779)), 2, 5, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0027 : BasePool := (.node gPool8p88_pool88_part_0025
    gPool8p88_pool88_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0028 : BasePool := (.node gPool8p88_pool88_part_0024
    gPool8p88_pool88_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0029 : BasePool := (.node gPool8p88_pool88_part_0021
    gPool8p88_pool88_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0030 : BasePool := (.node gPool8p88_pool88_part_0014
    gPool8p88_pool88_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0031 : BasePool := (.leaf ⟨((-3115, 4616, -8312), (1880,
    -8275, -5300),
    (-9320, -3212, 1709)), 2, 5, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0032 : BasePool := (.leaf ⟨((-5995, 1856, 7792), (4480,
    8845, 1340),
    (-6640, 4292, -6131)), 2, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0033 : BasePool := (.node gPool8p88_pool88_part_0031
    gPool8p88_pool88_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0034 : BasePool := (.leaf ⟨((7795, -2948, -5536), (-1540,
    7661,
    -6248), (6080, 5720, 5515)), 2, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0035 : BasePool := (.leaf ⟨((7301, 6268, -2740), (6380,
    -7685, -580),
    (-2468, -1324, -9605)), 3, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0036 : BasePool := (.node gPool8p88_pool88_part_0034
    gPool8p88_pool88_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0037 : BasePool := (.node gPool8p88_pool88_part_0033
    gPool8p88_pool88_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0038 : BasePool := (.leaf ⟨((-9493, -2624, 1760), (2624,
    -3443, 9020), (-1760, 9020, 3955)), 3, 1, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0039 : BasePool := (.leaf ⟨((-7181, -2608, 6460), (6640,
    245,
    7480), (-2108, 9656, 1555)), 3, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0040 : BasePool := (.node gPool8p88_pool88_part_0038
    gPool8p88_pool88_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0041 : BasePool := (.leaf ⟨((-1925, 4700, 8620), (7948,
    -4411,
    4180), (5764, 7652, -2885)), 3, 1, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0042 : BasePool := (.leaf ⟨((-763, -6884, 7220), (-1516,
    7237, 6740),
    (-9860, -580, -1595)), 3, 1, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0043 : BasePool := (.node gPool8p88_pool88_part_0041
    gPool8p88_pool88_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0044 : BasePool := (.node gPool8p88_pool88_part_0040
    gPool8p88_pool88_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0045 : BasePool := (.node gPool8p88_pool88_part_0037
    gPool8p88_pool88_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0046 : BasePool := (.leaf ⟨((13, -316, 10000),
    (7484, 6637, 200), (-6640, 7480, 245)), 3, 1, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0047 : BasePool := (.leaf ⟨((3563, -6416, 6800), (2384,
    -6413, -7300), (9040, 4220, -755)), 3, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0048 : BasePool := (.node gPool8p88_pool88_part_0046
    gPool8p88_pool88_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0049 : BasePool := (.leaf ⟨((8459, 4360, -3088),
    (-4088, 9005, 1516), (3440, -20, 9395)), 3, 2, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0050 : BasePool := (.leaf ⟨((2245, 5180, 8260), (7756,
    -6085, 1708), (5908, 6020, -5381)), 3, 2, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0051 : BasePool := (.node gPool8p88_pool88_part_0049
    gPool8p88_pool88_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0052 : BasePool := (.node gPool8p88_pool88_part_0048
    gPool8p88_pool88_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0053 : BasePool := (.leaf ⟨((-2165, -8680,
    4480), (-1624, -4205, -8932), (9632, -2660, -499)), 3, 2, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0054 : BasePool := (.leaf ⟨((-8525, 3380,
    4000), (-5044, -3245, -8008), (-1408, -8840, 4469)), 3, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0055 : BasePool := (.node gPool8p88_pool88_part_0053
    gPool8p88_pool88_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0056 : BasePool := (.leaf ⟨((-3629,
    -1900, -9128), (-5228, 8525, 304), (7720, 4880, -4085)), 3, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0057 : BasePool := (.leaf ⟨((1421, -6500,
    7472), (-9628, -2675, -496), (2320, -7120, -6635)), 3, 3, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0058 : BasePool := (.node gPool8p88_pool88_part_0056
    gPool8p88_pool88_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0059 : BasePool := (.node gPool8p88_pool88_part_0055
    gPool8p88_pool88_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0060 : BasePool := (.node gPool8p88_pool88_part_0052
    gPool8p88_pool88_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0061 : BasePool := (.node gPool8p88_pool88_part_0045
    gPool8p88_pool88_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0062 : BasePool := (.node gPool8p88_pool88_part_0030
    gPool8p88_pool88_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0063 : BasePool := (.leaf ⟨((2125, -7120, 6700), (-9296,
    -3595, -872), (3028, -6040, -7379)), 3, 3,
    16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0064 : BasePool := (.leaf ⟨((8525, -620, -5200), (4756,
    5075, 7192), (2192, -8600, 4619)), 3, 3, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0065 : BasePool := (.node gPool8p88_pool88_part_0063
    gPool8p88_pool88_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0066 : BasePool := (.leaf ⟨((-6931, 580, -7192), (-892,
    -9965, 56), (-7160, 680, 6955)), 3, 3, 23,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0067 : BasePool := (.leaf ⟨((1723, -2764, 9460), (-9764,
    827, 2020), (-1340, -9580, -2555)), 3, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0068 : BasePool := (.node gPool8p88_pool88_part_0066
    gPool8p88_pool88_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0069 : BasePool := (.node gPool8p88_pool88_part_0065
    gPool8p88_pool88_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0070 : BasePool := (.leaf ⟨((5701, 4532, -6860), (-6140,
    -3205, -7220), (-5468, 8324, 955)), 3, 4,
    8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0071 : BasePool := (.leaf ⟨((7379, -872, -6700), (6040,
    -3595, 7120), (-3028, -9296, -2125)), 3, 4, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0072 : BasePool := (.node gPool8p88_pool88_part_0070
    gPool8p88_pool88_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0073 : BasePool := (.leaf ⟨((9659, -2012, -1660), (1420,
    -1285, 9820), (-2188, -9716, -955)), 3, 4,
    15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0074 : BasePool := (.leaf ⟨((6395, -2660, 7220), (4180,
    9083, -356), (-6460, 3244, 6917)), 3, 5, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0075 : BasePool := (.node gPool8p88_pool88_part_0073
    gPool8p88_pool88_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0076 : BasePool := (.node gPool8p88_pool88_part_0072
    gPool8p88_pool88_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0077 : BasePool := (.node gPool8p88_pool88_part_0069
    gPool8p88_pool88_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0078 : BasePool := (.leaf ⟨((-2555, 8468, -4676), (4060,
    -3451, -8468), (-8780,
    -4060, -2555)), 3, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0079 : BasePool := (.leaf ⟨((2245, 9716, -812), (9380,
    -1925, 2900), (2660, -1412,
    -9541)), 3, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0080 : BasePool := (.node gPool8p88_pool88_part_0078
    gPool8p88_pool88_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0081 : BasePool := (.leaf ⟨((5755, 7748, -2636), (7340,
    -3461, 5852), (3620,
    -5300, -7675)), 3, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0082 : BasePool := (.leaf ⟨((5755, -1420, -8060), (-4700,
    7493, -4676), (6700,
    6476, 3643)), 3, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0083 : BasePool := (.node gPool8p88_pool88_part_0081
    gPool8p88_pool88_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0084 : BasePool := (.node gPool8p88_pool88_part_0080
    gPool8p88_pool88_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0085 : BasePool := (.leaf ⟨((-245, 4280, 9040), (200,
    9043,
    -4276),
    (-10000, 76, -307)), 3, 5, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0086 : BasePool := (.leaf ⟨((5555, 7540, -3520), (140,
    4147,
    9104), (8320,
    -5104, 2197)), 3, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0087 : BasePool := (.node gPool8p88_pool88_part_0085
    gPool8p88_pool88_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0088 : BasePool := (.leaf ⟨((4235, -392, 9056), (7880,
    -4781, -3892), (4480,
    8780, -1715)), 3, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0089 : BasePool := (.leaf ⟨((3595, 9104, -2072), (4880,
    -3725, -7900), (-7960, 1828,
    -5779)), 3, 6, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0090 : BasePool := (.node gPool8p88_pool88_part_0088
    gPool8p88_pool88_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0091 : BasePool := (.node gPool8p88_pool88_part_0087
    gPool8p88_pool88_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0092 : BasePool := (.node gPool8p88_pool88_part_0084
    gPool8p88_pool88_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0093 : BasePool := (.node gPool8p88_pool88_part_0077
    gPool8p88_pool88_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0094 : BasePool := (.leaf ⟨((-7795, -4640, 4220), (-1760,
    -4843, -8576), (6020, -7424, 2957)), 3, 6, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0095 : BasePool := (.leaf ⟨((-1675, -5600, 8120), (-8512,
    -3341, -4060), (4984, -7588, -4205)), 3, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0096 : BasePool := (.node gPool8p88_pool88_part_0094
    gPool8p88_pool88_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0097 : BasePool := (.leaf ⟨((-4235, 5120, 7480),
    (8992, 1331, 4180), (1144, 8492, -5165)), 3, 1, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0098 : BasePool := (.leaf ⟨((-4613, 1316, -8780), (-5684,
    7163, 4060), (6820, 6860, -2555)), 3, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0099 : BasePool := (.node gPool8p88_pool88_part_0097
    gPool8p88_pool88_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0100 : BasePool := (.node gPool8p88_pool88_part_0096
    gPool8p88_pool88_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0101 : BasePool := (.leaf ⟨((-7181, 2608,
    -6460), (-6640, 245, 7480), (2108, 9656, 1555)), 2, 4, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0102 : BasePool := (.leaf ⟨((2197, -9104, -3520),
    (5104, 4147, -7540), (8320, -140, 5555)), 2, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0103 : BasePool := (.node gPool8p88_pool88_part_0101
    gPool8p88_pool88_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0104 : BasePool := (.leaf ⟨((-5491, -7888, -2780),
    (3920, -5365, 7480), (-7388, 3016, 6035)), 2, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0105 : BasePool := (.leaf ⟨((9541, -2588, -1540), (2900,
    9275, 2380), (812, -2716, 9595)), 2, 4, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0106 : BasePool := (.node gPool8p88_pool88_part_0104
    gPool8p88_pool88_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0107 : BasePool := (.node gPool8p88_pool88_part_0103
    gPool8p88_pool88_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0108 : BasePool := (.node gPool8p88_pool88_part_0100
    gPool8p88_pool88_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0109 : BasePool := (.leaf ⟨((-9605,
    -2540, -1180), (1180, -7493, 6524), (-2540, 6124, 7493)), 2, 6, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0110 : BasePool := (.leaf ⟨((2509,
    -5620, 7888), (-6388, -7085, -3016), (7280, -4280, -5365)), 3, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0111 : BasePool := (.node gPool8p88_pool88_part_0109
    gPool8p88_pool88_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0112 : BasePool := (.leaf ⟨((4883, 1240, -8644), (-8680,
    -395, -4960), (-956, 9920, 883)), 3, 3, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0113 : BasePool := (.leaf ⟨((1817, -9706, -1610), (9430,
    2185, -2530), (2806, -1058, 9545)), 2, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0114 : BasePool := (.node gPool8p88_pool88_part_0112
    gPool8p88_pool88_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0115 : BasePool := (.node gPool8p88_pool88_part_0111
    gPool8p88_pool88_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0116 : BasePool := (.leaf ⟨((1817, 9706, 1610), (-9430,
    2185, -2530), (-2806, -1058, 9545)), 3, 1, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0117 : BasePool := (.leaf ⟨((-2295, 2790, -9330), (4770,
    8679, 1422), (8490, -4122, -3321)), 0, 5, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0118 : BasePool := (.node gPool8p88_pool88_part_0116
    gPool8p88_pool88_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0119 : BasePool := (.leaf ⟨((1675, -5600, 8120), (-7168,
    -6349, -2900), (6776, -5332, -5075)), 2, 1, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0120 : BasePool := (.leaf ⟨((133, -9956, 980), (9644,
    -133,
    -2660), (2660, 980, 9595)), 2, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0121 : BasePool := (.node gPool8p88_pool88_part_0119
    gPool8p88_pool88_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0122 : BasePool := (.node gPool8p88_pool88_part_0118
    gPool8p88_pool88_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0123 : BasePool := (.node gPool8p88_pool88_part_0115
    gPool8p88_pool88_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0124 : BasePool := (.node gPool8p88_pool88_part_0108
    gPool8p88_pool88_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0125 : BasePool := (.node gPool8p88_pool88_part_0093
    gPool8p88_pool88_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0126 : BasePool := (.node gPool8p88_pool88_part_0062
    gPool8p88_pool88_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0127 : BasePool := (.leaf ⟨((4619, -7192, 5200), (-8600,
    -5075, 620),
    (2192, -4756, -8525)), 2, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0128 : BasePool := (.leaf ⟨((1141, -1088, -9880), (9440,
    -2995, 1420),
    (-3112, -9484, 685)), 2, 4, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0129 : BasePool := (.node gPool8p88_pool88_part_0127
    gPool8p88_pool88_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0130 : BasePool := (.leaf ⟨((5365, 3016, -7888), (4280,
    7085, 5620),
    (7280, -6388, 2509)), 2, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0131 : BasePool := (.leaf ⟨((4619, 7192, -5200), (8600,
    -5075, 620), (-2192,
    -4756, -8525)), 3, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0132 : BasePool := (.node gPool8p88_pool88_part_0130
    gPool8p88_pool88_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0133 : BasePool := (.node gPool8p88_pool88_part_0129
    gPool8p88_pool88_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0134 : BasePool := (.leaf ⟨((5125, -1828, -8396), (-6700,
    -6971,
    -2572), (-5380, 6940, -4795)), 3, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0135 : BasePool := (.leaf ⟨((-5075, 6380, 5800), (7700,
    325,
    6380),
    (3880, 7700, -5075)), 3, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0136 : BasePool := (.node gPool8p88_pool88_part_0134
    gPool8p88_pool88_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0137 : BasePool := (.leaf ⟨((5365, -3016, 7888), (-4280,
    7085, 5620),
    (-7280, -6388, 2509)), 3, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0138 : BasePool := (.leaf ⟨((-2185, -3634, -9062), (6670,
    -7337, 1334),
    (-7130, -5750, 4025)), 2, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0139 : BasePool := (.node gPool8p88_pool88_part_0137
    gPool8p88_pool88_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0140 : BasePool := (.node gPool8p88_pool88_part_0136
    gPool8p88_pool88_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0141 : BasePool := (.node gPool8p88_pool88_part_0133
    gPool8p88_pool88_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0142 : BasePool := (.leaf ⟨((-8855, 4462, 1334),
    (2530, 7015, -6670), (-3910, -5566, -7337)), 2, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0143 : BasePool := (.leaf ⟨((-3205, -580, 9460),
    (-2020, -9715, -1280), (9260, -2320, 2995)), 2, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0144 : BasePool := (.node gPool8p88_pool88_part_0142
    gPool8p88_pool88_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0145 : BasePool := (.leaf ⟨((6345, 7182,
    -2874), (-630, -3225, -9450), (-7710, 6174, -1593)), 0, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0146 : BasePool := (.leaf ⟨((-585, 6978,
    -7146), (6630, 5625, 4950), (7470, -4446, -4953)), 0, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0147 : BasePool := (.node gPool8p88_pool88_part_0145
    gPool8p88_pool88_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0148 : BasePool := (.node gPool8p88_pool88_part_0144
    gPool8p88_pool88_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0149 : BasePool := (.leaf ⟨((-6395, -2660, 7220), (-7372,
    -571, -6740), (2204, -9628, -1595)), 2, 1, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0150 : BasePool := (.leaf ⟨((4045, -8240, 3980), (1168,
    -3851, -9160), (9076, 4168, -595)), 2, 1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0151 : BasePool := (.node gPool8p88_pool88_part_0149
    gPool8p88_pool88_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0152 : BasePool := (.leaf ⟨((3661, 7252, 5840), (-2900,
    -5075, 8120), (8848, -4664, 245)), 2, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0153 : BasePool := (.leaf ⟨((2605, 8236, 5048), (620,
    5075,
    -8600), (-9640, 2552, 811)), 2, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0154 : BasePool := (.node gPool8p88_pool88_part_0152
    gPool8p88_pool88_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0155 : BasePool := (.node gPool8p88_pool88_part_0151
    gPool8p88_pool88_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0156 : BasePool := (.node gPool8p88_pool88_part_0148
    gPool8p88_pool88_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0157 : BasePool := (.node gPool8p88_pool88_part_0141
    gPool8p88_pool88_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0158 : BasePool := (.leaf ⟨((1675, 3136, -9352), (-1120,
    9485, 2980), (9800, 548, 1939)), 2, 5, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0159 : BasePool := (.leaf ⟨((6395, 2660, -7220), (-4180,
    9083, -356), (6460, 3244, 6917)), 2, 5, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0160 : BasePool := (.node gPool8p88_pool88_part_0158
    gPool8p88_pool88_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0161 : BasePool := (.leaf ⟨((-3245, 3688, -8716), (9160,
    3541, -1912), (2380, -8600, -4525)), 2, 5, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0162 : BasePool := (.leaf ⟨((8005, -1100, 5900), (-4420,
    5573, 7036), (-4060, -8236, 3973)), 2, 6, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0163 : BasePool := (.node gPool8p88_pool88_part_0161
    gPool8p88_pool88_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0164 : BasePool := (.node gPool8p88_pool88_part_0160
    gPool8p88_pool88_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0165 : BasePool := (.leaf ⟨((-6395, 2660, -7220), (7372,
    -571, -6740), (-2204, -9628,
    -1595)), 3, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0166 : BasePool := (.leaf ⟨((-6989, -748, 7120), (6380,
    -5165, 5720), (3248, 8536, 4085)),
    3, 4, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0167 : BasePool := (.node gPool8p88_pool88_part_0165
    gPool8p88_pool88_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0168 : BasePool := (.leaf ⟨((755, 1060, 9920), (7132,
    6899,
    -1280), (-6976, 7168, -235)),
    3, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0169 : BasePool := (.leaf ⟨((1613, 4816, -8620), (-7216,
    -5387, -4360), (-6740, 6920, 2605)), 3,
    4, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0170 : BasePool := (.node gPool8p88_pool88_part_0168
    gPool8p88_pool88_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0171 : BasePool := (.node gPool8p88_pool88_part_0167
    gPool8p88_pool88_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0172 : BasePool := (.node gPool8p88_pool88_part_0164
    gPool8p88_pool88_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0173 : BasePool := (.leaf ⟨((2605, -8236, -5048), (-620,
    5075, -8600), (9640,
    2552, 811)), 3, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0174 : BasePool := (.leaf ⟨((-755, -6976, 7132), (-9920,
    -235, -1280), (1060, -7168,
    -6899)), 3, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0175 : BasePool := (.node gPool8p88_pool88_part_0173
    gPool8p88_pool88_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0176 : BasePool := (.leaf ⟨((-3115, -4616, 8312), (-1880,
    -8275, -5300), (9320,
    -3212, 1709)), 3, 5, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0177 : BasePool := (.leaf ⟨((7795, 2948, 5536), (1540,
    7661,
    -6248), (-6080, 5720,
    5515)), 3, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0178 : BasePool := (.node gPool8p88_pool88_part_0176
    gPool8p88_pool88_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0179 : BasePool := (.node gPool8p88_pool88_part_0175
    gPool8p88_pool88_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0180 : BasePool := (.leaf ⟨((-9493, 2624, -1760), (-2624,
    -3443, 9020),
    (1760, 9020, 3955)), 2, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0181 : BasePool := (.leaf ⟨((-5435, 7444, -3892), (-8380,
    -5125, 1900), (-580,
    4292, 9019)), 2, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0182 : BasePool := (.node gPool8p88_pool88_part_0180
    gPool8p88_pool88_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0183 : BasePool := (.leaf ⟨((-9293, 3424, -1420), (-224,
    3307, 9440), (3700,
    8800, -2995)), 2, 4, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0184 : BasePool := (.leaf ⟨((-7979, -1672, 5800), (5720,
    -5165, 6380), (1928, 8404,
    5075)), 3, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0185 : BasePool := (.node gPool8p88_pool88_part_0183
    gPool8p88_pool88_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0186 : BasePool := (.node gPool8p88_pool88_part_0182
    gPool8p88_pool88_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0187 : BasePool := (.node gPool8p88_pool88_part_0179
    gPool8p88_pool88_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0188 : BasePool := (.node gPool8p88_pool88_part_0172
    gPool8p88_pool88_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0189 : BasePool := (.node gPool8p88_pool88_part_0157
    gPool8p88_pool88_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0190 : BasePool := (.leaf ⟨((-2555, 8780, 4060),
    (6820, 4613, -5684), (-6860, 1316, -7163)), 3, 6, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0191 : BasePool := (.leaf ⟨((6345, -7182, 2874), (630,
    -3225, -9450), (7710, 6174, -1593)), 0, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0192 : BasePool := (.node gPool8p88_pool88_part_0190
    gPool8p88_pool88_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0193 : BasePool := (.leaf ⟨((-6035, -2020, 7720),
    (-7652, 4211, -4880), (-2264, -8848, -4085)), 3, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0194 : BasePool := (.leaf ⟨((-1555, -8060, 5720),
    (-8060, -2317, -5456), (5720, -5456, -6133)), 3, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0195 : BasePool := (.node gPool8p88_pool88_part_0193
    gPool8p88_pool88_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0196 : BasePool := (.node gPool8p88_pool88_part_0192
    gPool8p88_pool88_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0197 : BasePool := (.leaf ⟨((-9,
    6090, 7938), (9870, 1305, -990), (-1638, 7830, -6009)), 0, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0198 : BasePool := (.leaf ⟨((4617, -2850,
    8406), (-4794, -8775, -342), (7470, -3870, -5415)), 0, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0199 : BasePool := (.node gPool8p88_pool88_part_0197
    gPool8p88_pool88_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0200 : BasePool := (.leaf ⟨((-365,
    7780, -6280), (3620, -5755, -7340), (-9320, -2540, -2605)), 2, 0, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0201 : BasePool := (.leaf ⟨((-1959,
    -162, 9810), (-9162, 3609, -1770), (-3510, -9330, -855)), 0, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0202 : BasePool := (.node gPool8p88_pool88_part_0200
    gPool8p88_pool88_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0203 : BasePool := (.node gPool8p88_pool88_part_0199
    gPool8p88_pool88_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0204 : BasePool := (.node gPool8p88_pool88_part_0196
    gPool8p88_pool88_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0205 : BasePool := (.leaf ⟨((6615, 4470, 6030), (-6846,
    297,
    7290), (3078, -8946, 3255)), 0, 1, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0206 : BasePool := (.leaf ⟨((-4617, -4794, 7470), (2850,
    -8775, -3870), (8406, 342, 5415)), 0, 4, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0207 : BasePool := (.node gPool8p88_pool88_part_0205
    gPool8p88_pool88_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0208 : BasePool := (.leaf ⟨((-1431, 5310, -8358), (9450,
    3255, 450), (2958, -7830, -5481)), 0, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0209 : BasePool := (.leaf ⟨((-2199, -7218, -6570), (6282,
    -6201, 4710), (-7470, -3090, 5895)), 0, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0210 : BasePool := (.node gPool8p88_pool88_part_0208
    gPool8p88_pool88_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0211 : BasePool := (.node gPool8p88_pool88_part_0207
    gPool8p88_pool88_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0212 : BasePool := (.leaf ⟨((-2871, -6222, -7290),
    (-9222,
    -279, 3870), (-2610, 7830, -5655)), 0,
    4, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0213 : BasePool := (.leaf ⟨((3465, 906, 9342), (-1470,
    -9783, 1494), (9270, -1890, -3255)), 0, 6, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0214 : BasePool := (.node gPool8p88_pool88_part_0212
    gPool8p88_pool88_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0215 : BasePool := (.leaf ⟨((-6317, -4556, 6280), (7756,
    -3917, 4960), (200, 8000, 6005)), 1, 1, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0216 : BasePool := (.leaf ⟨((8819, -2608, -3940), (-400,
    -8725, 4880), (-4708, -4144, -7795)), 1, 1, 6,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0217 : BasePool := (.node gPool8p88_pool88_part_0215
    gPool8p88_pool88_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0218 : BasePool := (.node gPool8p88_pool88_part_0214
    gPool8p88_pool88_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0219 : BasePool := (.node gPool8p88_pool88_part_0211
    gPool8p88_pool88_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0220 : BasePool := (.node gPool8p88_pool88_part_0204
    gPool8p88_pool88_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0221 : BasePool := (.leaf ⟨((-5621, 8272, 280), (6160,
    3955,
    6820), (5528,
    4004, -7315)), 1, 1, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0222 : BasePool := (.leaf ⟨((-6133, 5456, 5720), (-5456,
    2317, -8060), (-5720,
    -8060, 1555)), 1, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0223 : BasePool := (.node gPool8p88_pool88_part_0221
    gPool8p88_pool88_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0224 : BasePool := (.leaf ⟨((-6125, 700, -7880), (-1412,
    9709, 1960), (7784,
    2312, -5845)), 1, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0225 : BasePool := (.leaf ⟨((1555, -260, 9880), (9412,
    3091,
    -1400), (-3016, 9512,
    725)), 1, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0226 : BasePool := (.node gPool8p88_pool88_part_0224
    gPool8p88_pool88_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0227 : BasePool := (.node gPool8p88_pool88_part_0223
    gPool8p88_pool88_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0228 : BasePool := (.leaf ⟨((5165, -7480, -4180), (-7832,
    -6101, 1240),
    (-3476, 2632, -9005)), 1, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0229 : BasePool := (.leaf ⟨((-133, -5644, -8260), (-4156,
    -7483, 5180),
    (-9100, 3500, -2245)), 1, 1, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0230 : BasePool := (.node gPool8p88_pool88_part_0228
    gPool8p88_pool88_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0231 : BasePool := (.leaf ⟨((-3973, 6236, 6740), (-8236,
    827,
    -5620), (-4060, -7780, 4805)), 1, 1, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0232 : BasePool := (.leaf ⟨((3541, 3688, -8600), (-9160,
    3245,
    -2380), (1912, 8716, 4525)), 1, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0233 : BasePool := (.node gPool8p88_pool88_part_0231
    gPool8p88_pool88_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0234 : BasePool := (.node gPool8p88_pool88_part_0230
    gPool8p88_pool88_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0235 : BasePool := (.node gPool8p88_pool88_part_0227
    gPool8p88_pool88_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0236 : BasePool := (.leaf ⟨((1331, -8992,
    -4180), (-5120, -4235, 7480), (-8492, 1144, -5165)), 1, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0237 : BasePool := (.leaf ⟨((1477, 9436,
    2980), (4564, -3323, 8260), (8780, 140, -4795)), 1, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0238 : BasePool := (.node gPool8p88_pool88_part_0236
    gPool8p88_pool88_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0239 : BasePool := (.leaf ⟨((1939, 9352,
    2980), (-9800, 1675, 1120), (548, -3136, 9485)), 1, 1, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0240 : BasePool := (.leaf ⟨((5621, 5528, -6160),
    (280, 7315, 6820), (8272, -4004, 3955)), 1, 1, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0241 : BasePool := (.node gPool8p88_pool88_part_0239
    gPool8p88_pool88_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0242 : BasePool := (.node gPool8p88_pool88_part_0238
    gPool8p88_pool88_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0243 : BasePool := (.leaf ⟨((-365, 6280,
    7780), (8488, 4309, -3080), (-5284, 6488, -5485)), 1, 1, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0244 : BasePool := (.leaf ⟨((-3115, -5320,
    7880), (-9368, 301, -3500), (1624, -8468, -5075)), 1, 1, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0245 : BasePool := (.node gPool8p88_pool88_part_0243
    gPool8p88_pool88_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0246 : BasePool := (.leaf ⟨((-4421,
    -2660, 8572), (5972, -8005, 596), (6700, 5380, 5125)), 1, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0247 : BasePool := (.leaf ⟨((757, -80, 9976),
    (-8240, -5645, 580), (5624, -8260, -493)), 1, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0248 : BasePool := (.node gPool8p88_pool88_part_0246
    gPool8p88_pool88_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0249 : BasePool := (.node gPool8p88_pool88_part_0245
    gPool8p88_pool88_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0250 : BasePool := (.node gPool8p88_pool88_part_0242
    gPool8p88_pool88_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0251 : BasePool := (.node gPool8p88_pool88_part_0235
    gPool8p88_pool88_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0252 : BasePool := (.node gPool8p88_pool88_part_0220
    gPool8p88_pool88_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0253 : BasePool := (.node gPool8p88_pool88_part_0189
    gPool8p88_pool88_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0254 : BasePool := (.node gPool8p88_pool88_part_0126
    gPool8p88_pool88_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0255 : BasePool := (.leaf ⟨((5755, -8180, -260), (-5596,
    -4165, 7172), (-5972, -3980,
    -6971)), 1, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0256 : BasePool := (.leaf ⟨((3973, 2740, 8764), (-580,
    9605,
    -2740), (-9164, 580, 3973)),
    1, 2, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0257 : BasePool := (.node gPool8p88_pool88_part_0255
    gPool8p88_pool88_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0258 : BasePool := (.leaf ⟨((-5459, -1100, -8312),
    (-3788,
    -8525, 3616), (-7480, 5120,
    4235)), 1, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0259 : BasePool := (.leaf ⟨((6005, -6280, -4960), (7624,
    2605, 5932), (-2432, -7340,
    6349)), 1, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0260 : BasePool := (.node gPool8p88_pool88_part_0258
    gPool8p88_pool88_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0261 : BasePool := (.node gPool8p88_pool88_part_0257
    gPool8p88_pool88_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0262 : BasePool := (.leaf ⟨((499, 700, -9968), (7868,
    6125,
    824), (6160,
    -7880, -245)), 1, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0263 : BasePool := (.leaf ⟨((-6293, 2320, -7424), (6800,
    -2995, -6700), (-3776,
    -9260, 307)), 1, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0264 : BasePool := (.node gPool8p88_pool88_part_0262
    gPool8p88_pool88_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0265 : BasePool := (.leaf ⟨((-365, 6280, 7780), (-2696,
    7435, -6128),
    (-9628, -2320, 1421)), 1, 2, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0266 : BasePool := (.leaf ⟨((-9019, 3380, 2708), (1508,
    8315, -5356),
    (-4060, -4420, -8005)), 1, 2, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0267 : BasePool := (.node gPool8p88_pool88_part_0265
    gPool8p88_pool88_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0268 : BasePool := (.node gPool8p88_pool88_part_0264
    gPool8p88_pool88_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0269 : BasePool := (.node gPool8p88_pool88_part_0261
    gPool8p88_pool88_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0270 : BasePool := (.leaf ⟨((-8525, -3380, 4000),
    (-2764, 9395, 2048), (-4448, 640, -8939)), 1, 2, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0271 : BasePool := (.leaf ⟨((827, -8236, -5620), (6236,
    -3973, 6740), (-7780, -4060, 4805)), 1, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0272 : BasePool := (.node gPool8p88_pool88_part_0270
    gPool8p88_pool88_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0273 : BasePool := (.leaf ⟨((2675, 6500, -7120),
    (-3172, 7571, 5720), (9104, 728, 4085)), 1, 4, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0274 : BasePool := (.leaf ⟨((3221, 5072, 8000), (80,
    8435,
    -5380), (-9472, 1796, 2675)), 1, 4, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0275 : BasePool := (.node gPool8p88_pool88_part_0273
    gPool8p88_pool88_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0276 : BasePool := (.node gPool8p88_pool88_part_0272
    gPool8p88_pool88_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0277 : BasePool := (.leaf ⟨((-6349, -3568, 6860),
    (-5840, -3605, -7280), (5068, -8624, 205)), 1, 4, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0278 : BasePool := (.leaf ⟨((4421, 5972, -6700), (2660,
    -8005, -5380), (-8572, 596, -5125)), 1, 4, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0279 : BasePool := (.node gPool8p88_pool88_part_0277
    gPool8p88_pool88_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0280 : BasePool := (.leaf ⟨((-6779, 6028, 4220),
    (-2180, 3835, -8980), (-7028, -7004, -1285)), 2, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0281 : BasePool := (.leaf ⟨((6469, 892, 7580), (5300,
    -7675, -3620), (5492, 6356, -5435)), 2, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0282 : BasePool := (.node gPool8p88_pool88_part_0280
    gPool8p88_pool88_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0283 : BasePool := (.node gPool8p88_pool88_part_0279
    gPool8p88_pool88_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0284 : BasePool := (.node gPool8p88_pool88_part_0276
    gPool8p88_pool88_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0285 : BasePool := (.node gPool8p88_pool88_part_0269
    gPool8p88_pool88_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0286 : BasePool := (.leaf ⟨((-3451, -4468, 8260), (-4060,
    8645, 2980), (-8468, -2324, -4795)), 2, 1, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0287 : BasePool := (.leaf ⟨((811, -1352, -9880), (-9880,
    1235, -980), (1352, 9836, -1235)), 2, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0288 : BasePool := (.node gPool8p88_pool88_part_0286
    gPool8p88_pool88_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0289 : BasePool := (.leaf ⟨((-1043, -1724, 9800), (-6076,
    -7693, -2000), (7880, -6160, -245)), 2, 1, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0290 : BasePool := (.leaf ⟨((-3277, -8236, -4640),
    (-5036,
    5677, -6520), (8000, 200, -6005)), 2, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0291 : BasePool := (.node gPool8p88_pool88_part_0289
    gPool8p88_pool88_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0292 : BasePool := (.node gPool8p88_pool88_part_0288
    gPool8p88_pool88_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0293 : BasePool := (.leaf ⟨((4469, -1408, -8840), (4000,
    -8525, 3380), (-8008, -5044, -3245)), 2, 1, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0294 : BasePool := (.leaf ⟨((5491, -5312, -6460), (5600,
    8075, -1880), (6212, -2584, 7405)), 2, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0295 : BasePool := (.node gPool8p88_pool88_part_0293
    gPool8p88_pool88_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0296 : BasePool := (.leaf ⟨((-1291, -9040, -4088), (8912,
    755, -4484), (4360, -4220, 7955)), 2, 2, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0297 : BasePool := (.leaf ⟨((-1229, 6700, 7328), (-9772,
    -2125, 304), (1760, -7120, 6805)), 2, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0298 : BasePool := (.node gPool8p88_pool88_part_0296
    gPool8p88_pool88_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0299 : BasePool := (.node gPool8p88_pool88_part_0295
    gPool8p88_pool88_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0300 : BasePool := (.node gPool8p88_pool88_part_0292
    gPool8p88_pool88_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0301 : BasePool := (.leaf ⟨((-3629, 1900, 9128), (5228,
    8525, 304), (-7720, 4880, -4085)),
    2, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0302 : BasePool := (.leaf ⟨((-9901, 140, 1432), (-1268,
    -5555, -8224), (680, -8320, 5515)), 2, 2,
    13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0303 : BasePool := (.node gPool8p88_pool88_part_0301
    gPool8p88_pool88_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0304 : BasePool := (.leaf ⟨((-9043, 4280, 76), (200, 245,
    10000), (4276, 9040, -307)), 2, 2, 15,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0305 : BasePool := (.leaf ⟨((3221, 8000, -5072), (-9472,
    2675, -1796), (-80, 5380, 8435)), 2, 2, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0306 : BasePool := (.node gPool8p88_pool88_part_0304
    gPool8p88_pool88_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0307 : BasePool := (.node gPool8p88_pool88_part_0303
    gPool8p88_pool88_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0308 : BasePool := (.leaf ⟨((-3973, -4060, 8236), (-6740,
    -4805, -5620), (6236, -7780, -827)), 2,
    2, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0309 : BasePool := (.leaf ⟨((1421, -928, -9860), (-8320,
    -5515, -680), (-5372, 8296, -1555)), 2, 4,
    7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0310 : BasePool := (.node gPool8p88_pool88_part_0308
    gPool8p88_pool88_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0311 : BasePool := (.leaf ⟨((-4235, -5120, -7480),
    (-8992,
    1331, 4180), (-1144, 8492, -5165)), 2,
    4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0312 : BasePool := (.leaf ⟨((2005, 7960, 5720), (2552,
    -6061, 7540), (9464, -52, -3245)), 2, 4, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0313 : BasePool := (.node gPool8p88_pool88_part_0311
    gPool8p88_pool88_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0314 : BasePool := (.node gPool8p88_pool88_part_0310
    gPool8p88_pool88_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0315 : BasePool := (.node gPool8p88_pool88_part_0307
    gPool8p88_pool88_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0316 : BasePool := (.node gPool8p88_pool88_part_0300
    gPool8p88_pool88_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0317 : BasePool := (.node gPool8p88_pool88_part_0285
    gPool8p88_pool88_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0318 : BasePool := (.leaf ⟨((-1925, -4700, -8620),
    (-7948,
    -4411,
    4180), (-5764, 7652, -2885)), 2, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0319 : BasePool := (.leaf ⟨((-1363, 5684, -8120), (1484,
    -7987,
    -5840), (-9800, -2000, 245)), 2, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0320 : BasePool := (.node gPool8p88_pool88_part_0318
    gPool8p88_pool88_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0321 : BasePool := (.leaf ⟨((4907, 824, 8680), (3176,
    9107,
    -2660), (-8120, 4060, 4205)), 2, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0322 : BasePool := (.leaf ⟨((7795, -2660, -5680), (5788,
    6541,
    4880), (2416, -7088, 6635)), 2, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0323 : BasePool := (.node gPool8p88_pool88_part_0321
    gPool8p88_pool88_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0324 : BasePool := (.node gPool8p88_pool88_part_0320
    gPool8p88_pool88_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0325 : BasePool := (.leaf ⟨((8243, -5524, -1280),
    (-3476, -6707, 6560), (-4480, -4960, -7445)), 2, 4, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0326 : BasePool := (.leaf ⟨((-1525, -400, 9880),
    (3952, 9139, 980), (-9064, 4052, -1235)), 2, 4, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0327 : BasePool := (.node gPool8p88_pool88_part_0325
    gPool8p88_pool88_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0328 : BasePool := (.leaf ⟨((4165, -6020, -6820),
    (6508, -3269, 6860), (-6356, -7292, 2555)), 2, 4, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0329 : BasePool := (.leaf ⟨((-1555, -4420, -8840),
    (-4420, -7693, 4624), (-8840, 4624, -757)), 2, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0330 : BasePool := (.node gPool8p88_pool88_part_0328
    gPool8p88_pool88_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0331 : BasePool := (.node gPool8p88_pool88_part_0327
    gPool8p88_pool88_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0332 : BasePool := (.node gPool8p88_pool88_part_0324
    gPool8p88_pool88_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0333 : BasePool := (.leaf ⟨((-755, 8800, 4700), (9920,
    1163,
    -584), (-1060, 4616, -8813)), 2, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0334 : BasePool := (.leaf ⟨((-3245, -3380, 8840), (-9100,
    -1453, -3896), (2600, -9304, -2603)), 2, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0335 : BasePool := (.node gPool8p88_pool88_part_0333
    gPool8p88_pool88_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0336 : BasePool := (.leaf ⟨((-3475, -5788, 7384), (-4700,
    -5741, -6712), (8120, -5800, -725)), 2, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0337 : BasePool := (.leaf ⟨((6355, 340, -7720), (4820,
    -7987, 3616), (-6040, -6016, -5237)), 2, 6, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0338 : BasePool := (.node gPool8p88_pool88_part_0336
    gPool8p88_pool88_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0339 : BasePool := (.node gPool8p88_pool88_part_0335
    gPool8p88_pool88_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0340 : BasePool := (.leaf ⟨((-5125, 7844, 3508), (-3380,
    1915, -9220), (-7900, -5908, 1669)), 2, 6,
    20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0341 : BasePool := (.leaf ⟨((5125, 1828, 8396), (6700,
    -6971, -2572), (5380, 6940, -4795)), 2, 6, 24,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0342 : BasePool := (.node gPool8p88_pool88_part_0340
    gPool8p88_pool88_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0343 : BasePool := (.leaf ⟨((-3667, -8756, -3160),
    (-6644,
    83, 7480), (-6520, 4840, -5845)), 3, 1,
    7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0344 : BasePool := (.leaf ⟨((-1915, -20, -9820), (-5348,
    -8389, 1060), (-8236, 5452, 1595)), 3, 1, 9,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0345 : BasePool := (.node gPool8p88_pool88_part_0343
    gPool8p88_pool88_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0346 : BasePool := (.node gPool8p88_pool88_part_0342
    gPool8p88_pool88_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0347 : BasePool := (.node gPool8p88_pool88_part_0339
    gPool8p88_pool88_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0348 : BasePool := (.node gPool8p88_pool88_part_0332
    gPool8p88_pool88_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0349 : BasePool := (.leaf ⟨((-1363, -5684, 8120), (-1484,
    -7987, -5840),
    (9800, -2000, 245)), 3, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0350 : BasePool := (.leaf ⟨((-3451, 8932, 2900), (8780,
    4165, -2380), (-3332,
    1724, -9275)), 3, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0351 : BasePool := (.node gPool8p88_pool88_part_0349
    gPool8p88_pool88_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0352 : BasePool := (.leaf ⟨((-6971, 7172, -260), (-3980,
    -4165, -8180),
    (-5972, -5596, 5755)), 3, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0353 : BasePool := (.leaf ⟨((2605, -9580, 1240), (-1684,
    -1715, -9712),
    (9512, 2320, -2059)), 3, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0354 : BasePool := (.node gPool8p88_pool88_part_0352
    gPool8p88_pool88_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0355 : BasePool := (.node gPool8p88_pool88_part_0351
    gPool8p88_pool88_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0356 : BasePool := (.leaf ⟨((8429, 1660, -5128), (-2372,
    -7405, -6296), (-4840, 6520, -5845)), 3, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0357 : BasePool := (.leaf ⟨((3307, -1120, 9376), (-4640,
    -8845, 580), (8224, -4540, -3443)), 3, 2, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0358 : BasePool := (.node gPool8p88_pool88_part_0356
    gPool8p88_pool88_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0359 : BasePool := (.leaf ⟨((-187, 1540, 9884), (2380,
    -9595, 1540), (9716, 2380, -187)), 3, 2, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0360 : BasePool := (.leaf ⟨((-685, -8756, -4792), (8180,
    -3245,
    4760), (-5720, -3592, 7381)), 3, 6, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0361 : BasePool := (.node gPool8p88_pool88_part_0359
    gPool8p88_pool88_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0362 : BasePool := (.node gPool8p88_pool88_part_0358
    gPool8p88_pool88_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0363 : BasePool := (.node gPool8p88_pool88_part_0355
    gPool8p88_pool88_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0364 : BasePool := (.leaf ⟨((-6805, 304,
    7328), (-7120, 2125, -6700), (-1760, -9772, -1229)), 3, 6, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0365 : BasePool := (.leaf ⟨((-4165, 5596,
    7172), (8180, 5755, 260), (-3980, 5972, -6971)), 3, 6, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0366 : BasePool := (.node gPool8p88_pool88_part_0364
    gPool8p88_pool88_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0367 : BasePool := (.leaf ⟨((1555, -9640,
    -2180), (5240, -1067, 8456), (-8380, -2456, 4883)), 3, 6, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0368 : BasePool := (.leaf ⟨((9467, -3044,
    -1100), (-1844, -7867, 5900), (-2660, -5380, -8005)), 4, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0369 : BasePool := (.node gPool8p88_pool88_part_0367
    gPool8p88_pool88_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0370 : BasePool := (.node gPool8p88_pool88_part_0366
    gPool8p88_pool88_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0371 : BasePool := (.leaf ⟨((5261, -6752, -5180), (2080,
    -4885, 8480), (-8252, -5536, -1165)), 4, 1, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0372 : BasePool := (.leaf ⟨((-7181, -4960, 4892), (608,
    -7445, -6656), (6940, -4480, 5645)), 4, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0373 : BasePool := (.node gPool8p88_pool88_part_0371
    gPool8p88_pool88_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0374 : BasePool := (.leaf ⟨((6541, 2660, 7088), (-5788,
    7795, 2416), (-4880, -5680, 6635)), 4, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0375 : BasePool := (.leaf ⟨((3245, 2380, 9160), (-8716,
    4525, 1912), (-3688, -8600, 3541)), 4, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0376 : BasePool := (.node gPool8p88_pool88_part_0374
    gPool8p88_pool88_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0377 : BasePool := (.node gPool8p88_pool88_part_0373
    gPool8p88_pool88_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0378 : BasePool := (.node gPool8p88_pool88_part_0370
    gPool8p88_pool88_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0379 : BasePool := (.node gPool8p88_pool88_part_0363
    gPool8p88_pool88_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0380 : BasePool := (.node gPool8p88_pool88_part_0348
    gPool8p88_pool88_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0381 : BasePool := (.node gPool8p88_pool88_part_0317
    gPool8p88_pool88_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0382 : BasePool := (.leaf ⟨((6293, -6800, -3776), (-2320,
    2995, -9260), (7424,
    6700, 307)), 4, 2, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0383 : BasePool := (.leaf ⟨((-7693, -2000, 6076), (-6160,
    -245, -7880), (1724, -9800,
    -1043)), 4, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0384 : BasePool := (.node gPool8p88_pool88_part_0382
    gPool8p88_pool88_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0385 : BasePool := (.leaf ⟨((8939, 640, -4448), (2048,
    -9395, 2764), (-4000,
    -3380, -8525)), 4, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0386 : BasePool := (.leaf ⟨((-725, 1880, 9800), (-9976,
    -365, -668), (232, -9820,
    1901)), 4, 2, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0387 : BasePool := (.node gPool8p88_pool88_part_0385
    gPool8p88_pool88_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0388 : BasePool := (.node gPool8p88_pool88_part_0384
    gPool8p88_pool88_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0389 : BasePool := (.leaf ⟨((-8149, -4040, 4168), (232,
    -7405, -6724),
    (5800, -5380, 6125)), 4, 2, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0390 : BasePool := (.leaf ⟨((7795, -6160, -1180), (-5872,
    -7829, 2080),
    (-2204, -928, -9715)), 4, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0391 : BasePool := (.node gPool8p88_pool88_part_0389
    gPool8p88_pool88_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0392 : BasePool := (.leaf ⟨((-3923, 7064, 5900), (-6136,
    2773,
    -7400), (-6860, -6520, 3245)), 4, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0393 : BasePool := (.leaf ⟨((-6139, -6548, 4420), (-7900,
    5125,
    -3380), (-52, -5564, -8315)), 4, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0394 : BasePool := (.node gPool8p88_pool88_part_0392
    gPool8p88_pool88_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0395 : BasePool := (.node gPool8p88_pool88_part_0391
    gPool8p88_pool88_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0396 : BasePool := (.node gPool8p88_pool88_part_0388
    gPool8p88_pool88_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0397 : BasePool := (.leaf ⟨((-5419, 7192,
    4360), (200, -5075, 8620), (8408, 4756, 2605)), 4, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0398 : BasePool := (.leaf ⟨((-8813, 584, 4700),
    (4616, -1163, 8800), (1060, 9920, 755)), 4, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0399 : BasePool := (.node gPool8p88_pool88_part_0397
    gPool8p88_pool88_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0400 : BasePool := (.leaf ⟨((6101, 2632, 7480),
    (-1240, -9005, 4180), (7832, -3476, -5165)), 4, 4, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0401 : BasePool := (.leaf ⟨((1477, -9436, -2980),
    (-4564, -3323, 8260), (-8780, 140, -4795)), 4, 4, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0402 : BasePool := (.node gPool8p88_pool88_part_0400
    gPool8p88_pool88_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0403 : BasePool := (.node gPool8p88_pool88_part_0399
    gPool8p88_pool88_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0404 : BasePool := (.leaf ⟨((2885,
    1828, -9404), (9580, -571, 2828), (-20, -9820, -1915)), 4, 6, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0405 : BasePool := (.leaf ⟨((365, -2696,
    9628), (-6280, 7435, 2320), (-7780, -6128, -1421)), 4, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0406 : BasePool := (.node gPool8p88_pool88_part_0404
    gPool8p88_pool88_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0407 : BasePool := (.leaf ⟨((-3245,
    1100, -9400), (2380, -9523, -1936), (-9160, -2864, 2827)), 4, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0408 : BasePool := (.leaf ⟨((3445, 1856,
    -9208), (-2080, 9715, 1180), (9160, 1508, 3731)), 4, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0409 : BasePool := (.node gPool8p88_pool88_part_0407
    gPool8p88_pool88_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0410 : BasePool := (.node gPool8p88_pool88_part_0406
    gPool8p88_pool88_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0411 : BasePool := (.node gPool8p88_pool88_part_0403
    gPool8p88_pool88_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0412 : BasePool := (.node gPool8p88_pool88_part_0396
    gPool8p88_pool88_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0413 : BasePool := (.leaf ⟨((2245, 3500, -9100), (5180,
    7483, 4156), (8260, -5644, -133)), 4, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0414 : BasePool := (.leaf ⟨((-4795, -4820, -7340),
    (-5380,
    -4997, 6796), (-6940, 7204, -197)), 4, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0415 : BasePool := (.node gPool8p88_pool88_part_0413
    gPool8p88_pool88_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0416 : BasePool := (.leaf ⟨((6955, -7192, 56), (-7160,
    -6931, -892), (680, 580, -9965)), 4, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0417 : BasePool := (.leaf ⟨((-4435, 8968, 76), (5320,
    2699,
    -8032), (-7220, -3520, -5965)), 4, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0418 : BasePool := (.node gPool8p88_pool88_part_0416
    gPool8p88_pool88_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0419 : BasePool := (.node gPool8p88_pool88_part_0415
    gPool8p88_pool88_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0420 : BasePool := (.leaf ⟨((2555, -9572, 1396), (-9460,
    -2171, 2428), (-2020, -1940, -9605)), 4, 6, 22,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0421 : BasePool := (.leaf ⟨((-755, -8800, -4700), (-9920,
    1163, -584), (1060, 4616, -8813)), 3, 6, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0422 : BasePool := (.node gPool8p88_pool88_part_0420
    gPool8p88_pool88_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0423 : BasePool := (.leaf ⟨((-6061, -7948, -440), (-7540,
    5555, 3520), (-2552, 2464, -9355)), 2, 1, 2,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0424 : BasePool := (.leaf ⟨((-2059, -9712, 1240), (2320,
    -1715, -9580), (9512, -1684, 2605)), 2, 1, 12,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0425 : BasePool := (.node gPool8p88_pool88_part_0423
    gPool8p88_pool88_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0426 : BasePool := (.node gPool8p88_pool88_part_0422
    gPool8p88_pool88_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0427 : BasePool := (.node gPool8p88_pool88_part_0419
    gPool8p88_pool88_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0428 : BasePool := (.leaf ⟨((725, 9880, 1400), (9976,
    -685,
    -332), (-232, 1420,
    -9901)), 3, 2, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0429 : BasePool := (.leaf ⟨((3321, 8490, -4122), (9330,
    -2295, 2790), (1422, -4770,
    -8679)), 0, 2, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0430 : BasePool := (.node gPool8p88_pool88_part_0428
    gPool8p88_pool88_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0431 : BasePool := (.leaf ⟨((2745, 8250, -4950), (3630,
    3879, 8478), (8910, -4122,
    -1929)), 0, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0432 : BasePool := (.leaf ⟨((2745, -8250, 4950), (-3630,
    3879, 8478), (-8910, -4122,
    -1929)), 0, 6, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0433 : BasePool := (.node gPool8p88_pool88_part_0431
    gPool8p88_pool88_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0434 : BasePool := (.node gPool8p88_pool88_part_0430
    gPool8p88_pool88_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0435 : BasePool := (.leaf ⟨((3465, -906, -9342), (1470,
    -9783, 1494),
    (-9270, -1890, -3255)), 0, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0436 : BasePool := (.leaf ⟨((-8467, -3256, -4220), (1256,
    -8917, 4360),
    (-5180, 3160, 7955)), 2, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0437 : BasePool := (.node gPool8p88_pool88_part_0435
    gPool8p88_pool88_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0438 : BasePool := (.leaf ⟨((-6635, -6128, 4304), (-5680,
    371,
    -8228), (4880, -7900, -3725)), 2, 6, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0439 : BasePool := (.leaf ⟨((-4165, -5596, -7172),
    (-8180,
    5755,
    260), (3980, 5972, -6971)), 2, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0440 : BasePool := (.node gPool8p88_pool88_part_0438
    gPool8p88_pool88_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0441 : BasePool := (.node gPool8p88_pool88_part_0437
    gPool8p88_pool88_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0442 : BasePool := (.node gPool8p88_pool88_part_0434
    gPool8p88_pool88_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0443 : BasePool := (.node gPool8p88_pool88_part_0427
    gPool8p88_pool88_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0444 : BasePool := (.node gPool8p88_pool88_part_0412
    gPool8p88_pool88_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0445 : BasePool := (.leaf ⟨((-8525, 1172, 5104), (1900,
    9779, 928), (-4880, 1760, -8555)), 3, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0446 : BasePool := (.leaf ⟨((-8315,
    -5116, 2188), (-1420, 5755, 8060), (-5380, 6388, -5509)), 3, 6, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0447 : BasePool := (.node gPool8p88_pool88_part_0445
    gPool8p88_pool88_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0448 : BasePool := (.leaf ⟨((-5365, 7480, 3920), (6728,
    979,
    7340), (5104, 6572, -5555)), 3, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0449 : BasePool := (.leaf ⟨((-9715,
    1180, -2080), (-1508, 3731, 9160), (1856, 9208, -3445)), 3, 1, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0450 : BasePool := (.node gPool8p88_pool88_part_0448
    gPool8p88_pool88_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0451 : BasePool := (.node gPool8p88_pool88_part_0447
    gPool8p88_pool88_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0452 : BasePool := (.leaf ⟨((-4045, 9040, -1420), (-6128,
    -3829, -6920), (-6796, -1928, 7085)), 3, 1, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0453 : BasePool := (.leaf ⟨((-3255, -9198, 2214), (-7830,
    1305, -6090), (5310, -3714, -7623)), 0, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0454 : BasePool := (.node gPool8p88_pool88_part_0452
    gPool8p88_pool88_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0455 : BasePool := (.leaf ⟨((-2933, -1544, -9440),
    (-9544,
    1133, 2780), (640, 9820, -1805)), 1, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0456 : BasePool := (.leaf ⟨((5909, 5312, 6080), (-6080,
    7885, -980), (-5312, -3116, 7885)), 1, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0457 : BasePool := (.node gPool8p88_pool88_part_0455
    gPool8p88_pool88_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0458 : BasePool := (.node gPool8p88_pool88_part_0454
    gPool8p88_pool88_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0459 : BasePool := (.node gPool8p88_pool88_part_0451
    gPool8p88_pool88_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0460 : BasePool := (.leaf ⟨((-6955, -4840, -5320), (6712,
    -1709, -7220), (2584, -8588, 4435)), 1,
    1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0461 : BasePool := (.leaf ⟨((3835, 8980, 2180), (-7748,
    4411, -4540), (-5036, 52, 8645)), 2, 1, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0462 : BasePool := (.node gPool8p88_pool88_part_0460
    gPool8p88_pool88_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0463 : BasePool := (.leaf ⟨((8693, 3224, 3760), (4376,
    -8557, -2780), (2320, 4060, -8845)), 2, 1,
    10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0464 : BasePool := (.leaf ⟨((-1555, -9640, -2180),
    (-9512,
    2059, -2320), (2684, 1712, -9485)), 2, 1, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0465 : BasePool := (.node gPool8p88_pool88_part_0463
    gPool8p88_pool88_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0466 : BasePool := (.node gPool8p88_pool88_part_0462
    gPool8p88_pool88_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0467 : BasePool := (.leaf ⟨((6157, 7876, -400), (-4924,
    3443, -8000), (-6160, 5120, 5995)),
    2, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0468 : BasePool := (.leaf ⟨((-1211, 9748, -1900), (5380,
    -965, -8380), (-8348, -2036, -5125)), 2,
    4, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0469 : BasePool := (.node gPool8p88_pool88_part_0467
    gPool8p88_pool88_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0470 : BasePool := (.leaf ⟨((9395, -332, -3424), (-2740,
    5299, -8032), (2080, 8480, 4885)),
    3, 6, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0471 : BasePool := (.leaf ⟨((-2933, 1544, 9440), (9544,
    1133, 2780), (-640, 9820, -1805)), 4, 4, 3,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0472 : BasePool := (.node gPool8p88_pool88_part_0470
    gPool8p88_pool88_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0473 : BasePool := (.node gPool8p88_pool88_part_0469
    gPool8p88_pool88_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0474 : BasePool := (.node gPool8p88_pool88_part_0466
    gPool8p88_pool88_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0475 : BasePool := (.node gPool8p88_pool88_part_0459
    gPool8p88_pool88_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0476 : BasePool := (.leaf ⟨((5909, -5312, -6080), (6080,
    7885, -980), (5312,
    -3116, 7885)), 4, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0477 : BasePool := (.leaf ⟨((-5419, -7192, -4360), (-200,
    -5075, 8620), (-8408,
    4756, 2605)), 1, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0478 : BasePool := (.node gPool8p88_pool88_part_0476
    gPool8p88_pool88_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0479 : BasePool := (.leaf ⟨((-7795, 4640, -4220), (1760,
    -4843, -8576),
    (-6020, -7424, 2957)), 2, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0480 : BasePool := (.leaf ⟨((2995, -9460, 1280), (-7412,
    -1459, 6560),
    (-6016, -2912, -7445)), 4, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0481 : BasePool := (.node gPool8p88_pool88_part_0479
    gPool8p88_pool88_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0482 : BasePool := (.node gPool8p88_pool88_part_0478
    gPool8p88_pool88_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0483 : BasePool := (.leaf ⟨((-713, 3266, 9430), (-9890,
    -1495, -230), (1334, -9338, 3335)), 3, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0484 : BasePool := (.leaf ⟨((9325, -3620, 200), (-3100,
    -7675,
    5620), (-1880, -5300, -8275)), 2, 0, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0485 : BasePool := (.node gPool8p88_pool88_part_0483
    gPool8p88_pool88_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0486 : BasePool := (.leaf ⟨((-7405, 5240, -4220), (4040,
    -1555, -9020), (-5380, -8380, -965)), 2, 0, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0487 : BasePool := (.leaf ⟨((7047, 1554, 6930), (-6090,
    6345, 4770), (-3654, -7578, 5415)), 0, 4, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0488 : BasePool := (.node gPool8p88_pool88_part_0486
    gPool8p88_pool88_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0489 : BasePool := (.node gPool8p88_pool88_part_0485
    gPool8p88_pool88_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0490 : BasePool := (.node gPool8p88_pool88_part_0482
    gPool8p88_pool88_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0491 : BasePool := (.leaf ⟨((8631,
    -150, 5058), (1470, -9495, -2790), (4842, 3150, -8169)), 0, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0492 : BasePool := (.leaf ⟨((7047, 3654,
    6090), (6930, -5415, -4770), (1554, 7578, -6345)), 0, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0493 : BasePool := (.node gPool8p88_pool88_part_0491
    gPool8p88_pool88_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0494 : BasePool := (.leaf ⟨((5701,
    -4532, 6860), (6140, -3205, -7220), (5468, 8324, 955)), 2, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0495 : BasePool := (.leaf ⟨((1723, 2764,
    -9460), (9764, 827, 2020), (1340, -9580, -2555)), 2, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0496 : BasePool := (.node gPool8p88_pool88_part_0494
    gPool8p88_pool88_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0497 : BasePool := (.node gPool8p88_pool88_part_0493
    gPool8p88_pool88_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0498 : BasePool := (.leaf ⟨((7379,
    872, 6700), (-6040, -3595, 7120), (3028, -9296, -2125)), 2, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0499 : BasePool := (.leaf ⟨((9659, 2012,
    1660), (-1420, -1285, 9820), (2188, -9716, -955)), 2, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0500 : BasePool := (.node gPool8p88_pool88_part_0498
    gPool8p88_pool88_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0501 : BasePool := (.leaf ⟨((-8525,
    -3380, -4000), (5044, -3245, -8008), (1408, -8840, 4469)), 2, 2, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0502 : BasePool := (.leaf ⟨((2125, 7120,
    -6700), (9296, -3595, -872), (-3028, -6040, -7379)), 2, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0503 : BasePool := (.node gPool8p88_pool88_part_0501
    gPool8p88_pool88_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0504 : BasePool := (.node gPool8p88_pool88_part_0500
    gPool8p88_pool88_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0505 : BasePool := (.node gPool8p88_pool88_part_0497
    gPool8p88_pool88_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0506 : BasePool := (.node gPool8p88_pool88_part_0490
    gPool8p88_pool88_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0507 : BasePool := (.node gPool8p88_pool88_part_0475
    gPool8p88_pool88_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0508 : BasePool := (.node gPool8p88_pool88_part_0444
    gPool8p88_pool88_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0509 : BasePool := (.node gPool8p88_pool88_part_0381
    gPool8p88_pool88_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88_part_0510 : BasePool := (.node gPool8p88_pool88_part_0254
    gPool8p88_pool88_part_0509)

/-- Generated certificate root. -/
noncomputable def pool88 : BasePool := gPool8p88_pool88_part_0510

theorem pool88_ok : poolValid 23 29 dirs23 dirs29 pool88 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
