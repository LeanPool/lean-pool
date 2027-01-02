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
noncomputable abbrev gPool8p88_pool88Part0000 : BasePool := (.leaf ⟨((-7405, -5240, 4220), (-4040,
    -1555, -9020), (5380, -8380, -965)), 3, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0001 : BasePool := (.leaf ⟨((7047, -1554, -6930), (6090,
    6345, 4770), (3654, -7578, 5415)), 0, 1, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0002 : BasePool := (.node gPool8p88_pool88Part0000
    gPool8p88_pool88Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0003 : BasePool := (.leaf ⟨((-2871, 6222, 7290), (9222,
    -279, 3870), (2610, 7830, -5655)), 0, 1, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0004 : BasePool := (.leaf ⟨((7047, -3654, -6090), (-6930,
    -5415, -4770), (-1554, 7578, -6345)), 0, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0005 : BasePool := (.node gPool8p88_pool88Part0003
    gPool8p88_pool88Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0006 : BasePool := (.node gPool8p88_pool88Part0002
    gPool8p88_pool88Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0007 : BasePool := (.leaf ⟨((8631, 150,
    -5058), (-1470, -9495, -2790), (-4842, 3150, -8169)), 0, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0008 : BasePool := (.leaf ⟨((-585, -6978,
    7146), (-6630, 5625, 4950), (-7470, -4446, -4953)), 0, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0009 : BasePool := (.node gPool8p88_pool88Part0007
    gPool8p88_pool88Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0010 : BasePool := (.leaf ⟨((-2989,
    6248, -7220), (8600, -1525, -4880), (-4148, -7664, -4915)), 2, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0011 : BasePool := (.leaf ⟨((-6035,
    2020, -7720), (7652, 4211, -4880), (2264, -8848, -4085)), 2, 1, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0012 : BasePool := (.node gPool8p88_pool88Part0010
    gPool8p88_pool88Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0013 : BasePool := (.node gPool8p88_pool88Part0009
    gPool8p88_pool88Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0014 : BasePool := (.node gPool8p88_pool88Part0006
    gPool8p88_pool88Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0015 : BasePool := (.leaf ⟨((7405, 6520, -1660), (-6296,
    5845, -5128), (-2372, 4840, 8429)), 2, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0016 : BasePool := (.leaf ⟨((-2933, -9440, 1544), (-640,
    1805, 9820), (-9544, 2780, -1133)), 2, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0017 : BasePool := (.node gPool8p88_pool88Part0015
    gPool8p88_pool88Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0018 : BasePool := (.leaf ⟨((5645, -4480, 6940), (6656,
    7445, -608), (-4892, 4960, 7181)), 2, 3, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0019 : BasePool := (.leaf ⟨((-6349, 80, 7732), (-2768,
    -9365, -2176), (7220, -3520, 5965)), 2, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0020 : BasePool := (.node gPool8p88_pool88Part0018
    gPool8p88_pool88Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0021 : BasePool := (.node gPool8p88_pool88Part0017
    gPool8p88_pool88Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0022 : BasePool := (.leaf ⟨((5845, 4840, -6520), (-5128,
    8429, 1660), (6296, 2372, 7405)), 2, 4,
    15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0023 : BasePool := (.leaf ⟨((-2555, -8468, 4676), (-4060,
    -3451, -8468), (8780, -4060, -2555)), 2, 5, 5,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0024 : BasePool := (.node gPool8p88_pool88Part0022
    gPool8p88_pool88Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0025 : BasePool := (.leaf ⟨((-8635, 308, 5044), (5020,
    1669,
    8492), (-580, 9860, -1595)), 2, 5, 6,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0026 : BasePool := (.leaf ⟨((1285, -7004, 7028), (-8980,
    -3835, -2180), (4220, -6028, -6779)), 2, 5, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0027 : BasePool := (.node gPool8p88_pool88Part0025
    gPool8p88_pool88Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0028 : BasePool := (.node gPool8p88_pool88Part0024
    gPool8p88_pool88Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0029 : BasePool := (.node gPool8p88_pool88Part0021
    gPool8p88_pool88Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0030 : BasePool := (.node gPool8p88_pool88Part0014
    gPool8p88_pool88Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0031 : BasePool := (.leaf ⟨((-3115, 4616, -8312), (1880,
    -8275, -5300),
    (-9320, -3212, 1709)), 2, 5, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0032 : BasePool := (.leaf ⟨((-5995, 1856, 7792), (4480,
    8845, 1340),
    (-6640, 4292, -6131)), 2, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0033 : BasePool := (.node gPool8p88_pool88Part0031
    gPool8p88_pool88Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0034 : BasePool := (.leaf ⟨((7795, -2948, -5536), (-1540,
    7661,
    -6248), (6080, 5720, 5515)), 2, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0035 : BasePool := (.leaf ⟨((7301, 6268, -2740), (6380,
    -7685, -580),
    (-2468, -1324, -9605)), 3, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0036 : BasePool := (.node gPool8p88_pool88Part0034
    gPool8p88_pool88Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0037 : BasePool := (.node gPool8p88_pool88Part0033
    gPool8p88_pool88Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0038 : BasePool := (.leaf ⟨((-9493, -2624, 1760), (2624,
    -3443, 9020), (-1760, 9020, 3955)), 3, 1, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0039 : BasePool := (.leaf ⟨((-7181, -2608, 6460), (6640,
    245,
    7480), (-2108, 9656, 1555)), 3, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0040 : BasePool := (.node gPool8p88_pool88Part0038
    gPool8p88_pool88Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0041 : BasePool := (.leaf ⟨((-1925, 4700, 8620), (7948,
    -4411,
    4180), (5764, 7652, -2885)), 3, 1, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0042 : BasePool := (.leaf ⟨((-763, -6884, 7220), (-1516,
    7237, 6740),
    (-9860, -580, -1595)), 3, 1, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0043 : BasePool := (.node gPool8p88_pool88Part0041
    gPool8p88_pool88Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0044 : BasePool := (.node gPool8p88_pool88Part0040
    gPool8p88_pool88Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0045 : BasePool := (.node gPool8p88_pool88Part0037
    gPool8p88_pool88Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0046 : BasePool := (.leaf ⟨((13, -316, 10000),
    (7484, 6637, 200), (-6640, 7480, 245)), 3, 1, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0047 : BasePool := (.leaf ⟨((3563, -6416, 6800), (2384,
    -6413, -7300), (9040, 4220, -755)), 3, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0048 : BasePool := (.node gPool8p88_pool88Part0046
    gPool8p88_pool88Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0049 : BasePool := (.leaf ⟨((8459, 4360, -3088),
    (-4088, 9005, 1516), (3440, -20, 9395)), 3, 2, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0050 : BasePool := (.leaf ⟨((2245, 5180, 8260), (7756,
    -6085, 1708), (5908, 6020, -5381)), 3, 2, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0051 : BasePool := (.node gPool8p88_pool88Part0049
    gPool8p88_pool88Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0052 : BasePool := (.node gPool8p88_pool88Part0048
    gPool8p88_pool88Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0053 : BasePool := (.leaf ⟨((-2165, -8680,
    4480), (-1624, -4205, -8932), (9632, -2660, -499)), 3, 2, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0054 : BasePool := (.leaf ⟨((-8525, 3380,
    4000), (-5044, -3245, -8008), (-1408, -8840, 4469)), 3, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0055 : BasePool := (.node gPool8p88_pool88Part0053
    gPool8p88_pool88Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0056 : BasePool := (.leaf ⟨((-3629,
    -1900, -9128), (-5228, 8525, 304), (7720, 4880, -4085)), 3, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0057 : BasePool := (.leaf ⟨((1421, -6500,
    7472), (-9628, -2675, -496), (2320, -7120, -6635)), 3, 3, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0058 : BasePool := (.node gPool8p88_pool88Part0056
    gPool8p88_pool88Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0059 : BasePool := (.node gPool8p88_pool88Part0055
    gPool8p88_pool88Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0060 : BasePool := (.node gPool8p88_pool88Part0052
    gPool8p88_pool88Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0061 : BasePool := (.node gPool8p88_pool88Part0045
    gPool8p88_pool88Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0062 : BasePool := (.node gPool8p88_pool88Part0030
    gPool8p88_pool88Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0063 : BasePool := (.leaf ⟨((2125, -7120, 6700), (-9296,
    -3595, -872), (3028, -6040, -7379)), 3, 3,
    16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0064 : BasePool := (.leaf ⟨((8525, -620, -5200), (4756,
    5075, 7192), (2192, -8600, 4619)), 3, 3, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0065 : BasePool := (.node gPool8p88_pool88Part0063
    gPool8p88_pool88Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0066 : BasePool := (.leaf ⟨((-6931, 580, -7192), (-892,
    -9965, 56), (-7160, 680, 6955)), 3, 3, 23,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0067 : BasePool := (.leaf ⟨((1723, -2764, 9460), (-9764,
    827, 2020), (-1340, -9580, -2555)), 3, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0068 : BasePool := (.node gPool8p88_pool88Part0066
    gPool8p88_pool88Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0069 : BasePool := (.node gPool8p88_pool88Part0065
    gPool8p88_pool88Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0070 : BasePool := (.leaf ⟨((5701, 4532, -6860), (-6140,
    -3205, -7220), (-5468, 8324, 955)), 3, 4,
    8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0071 : BasePool := (.leaf ⟨((7379, -872, -6700), (6040,
    -3595, 7120), (-3028, -9296, -2125)), 3, 4, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0072 : BasePool := (.node gPool8p88_pool88Part0070
    gPool8p88_pool88Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0073 : BasePool := (.leaf ⟨((9659, -2012, -1660), (1420,
    -1285, 9820), (-2188, -9716, -955)), 3, 4,
    15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0074 : BasePool := (.leaf ⟨((6395, -2660, 7220), (4180,
    9083, -356), (-6460, 3244, 6917)), 3, 5, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0075 : BasePool := (.node gPool8p88_pool88Part0073
    gPool8p88_pool88Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0076 : BasePool := (.node gPool8p88_pool88Part0072
    gPool8p88_pool88Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0077 : BasePool := (.node gPool8p88_pool88Part0069
    gPool8p88_pool88Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0078 : BasePool := (.leaf ⟨((-2555, 8468, -4676), (4060,
    -3451, -8468), (-8780,
    -4060, -2555)), 3, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0079 : BasePool := (.leaf ⟨((2245, 9716, -812), (9380,
    -1925, 2900), (2660, -1412,
    -9541)), 3, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0080 : BasePool := (.node gPool8p88_pool88Part0078
    gPool8p88_pool88Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0081 : BasePool := (.leaf ⟨((5755, 7748, -2636), (7340,
    -3461, 5852), (3620,
    -5300, -7675)), 3, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0082 : BasePool := (.leaf ⟨((5755, -1420, -8060), (-4700,
    7493, -4676), (6700,
    6476, 3643)), 3, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0083 : BasePool := (.node gPool8p88_pool88Part0081
    gPool8p88_pool88Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0084 : BasePool := (.node gPool8p88_pool88Part0080
    gPool8p88_pool88Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0085 : BasePool := (.leaf ⟨((-245, 4280, 9040), (200,
    9043,
    -4276),
    (-10000, 76, -307)), 3, 5, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0086 : BasePool := (.leaf ⟨((5555, 7540, -3520), (140,
    4147,
    9104), (8320,
    -5104, 2197)), 3, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0087 : BasePool := (.node gPool8p88_pool88Part0085
    gPool8p88_pool88Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0088 : BasePool := (.leaf ⟨((4235, -392, 9056), (7880,
    -4781, -3892), (4480,
    8780, -1715)), 3, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0089 : BasePool := (.leaf ⟨((3595, 9104, -2072), (4880,
    -3725, -7900), (-7960, 1828,
    -5779)), 3, 6, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0090 : BasePool := (.node gPool8p88_pool88Part0088
    gPool8p88_pool88Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0091 : BasePool := (.node gPool8p88_pool88Part0087
    gPool8p88_pool88Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0092 : BasePool := (.node gPool8p88_pool88Part0084
    gPool8p88_pool88Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0093 : BasePool := (.node gPool8p88_pool88Part0077
    gPool8p88_pool88Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0094 : BasePool := (.leaf ⟨((-7795, -4640, 4220), (-1760,
    -4843, -8576), (6020, -7424, 2957)), 3, 6, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0095 : BasePool := (.leaf ⟨((-1675, -5600, 8120), (-8512,
    -3341, -4060), (4984, -7588, -4205)), 3, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0096 : BasePool := (.node gPool8p88_pool88Part0094
    gPool8p88_pool88Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0097 : BasePool := (.leaf ⟨((-4235, 5120, 7480),
    (8992, 1331, 4180), (1144, 8492, -5165)), 3, 1, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0098 : BasePool := (.leaf ⟨((-4613, 1316, -8780), (-5684,
    7163, 4060), (6820, 6860, -2555)), 3, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0099 : BasePool := (.node gPool8p88_pool88Part0097
    gPool8p88_pool88Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0100 : BasePool := (.node gPool8p88_pool88Part0096
    gPool8p88_pool88Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0101 : BasePool := (.leaf ⟨((-7181, 2608,
    -6460), (-6640, 245, 7480), (2108, 9656, 1555)), 2, 4, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0102 : BasePool := (.leaf ⟨((2197, -9104, -3520),
    (5104, 4147, -7540), (8320, -140, 5555)), 2, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0103 : BasePool := (.node gPool8p88_pool88Part0101
    gPool8p88_pool88Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0104 : BasePool := (.leaf ⟨((-5491, -7888, -2780),
    (3920, -5365, 7480), (-7388, 3016, 6035)), 2, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0105 : BasePool := (.leaf ⟨((9541, -2588, -1540), (2900,
    9275, 2380), (812, -2716, 9595)), 2, 4, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0106 : BasePool := (.node gPool8p88_pool88Part0104
    gPool8p88_pool88Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0107 : BasePool := (.node gPool8p88_pool88Part0103
    gPool8p88_pool88Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0108 : BasePool := (.node gPool8p88_pool88Part0100
    gPool8p88_pool88Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0109 : BasePool := (.leaf ⟨((-9605,
    -2540, -1180), (1180, -7493, 6524), (-2540, 6124, 7493)), 2, 6, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0110 : BasePool := (.leaf ⟨((2509,
    -5620, 7888), (-6388, -7085, -3016), (7280, -4280, -5365)), 3, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0111 : BasePool := (.node gPool8p88_pool88Part0109
    gPool8p88_pool88Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0112 : BasePool := (.leaf ⟨((4883, 1240, -8644), (-8680,
    -395, -4960), (-956, 9920, 883)), 3, 3, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0113 : BasePool := (.leaf ⟨((1817, -9706, -1610), (9430,
    2185, -2530), (2806, -1058, 9545)), 2, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0114 : BasePool := (.node gPool8p88_pool88Part0112
    gPool8p88_pool88Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0115 : BasePool := (.node gPool8p88_pool88Part0111
    gPool8p88_pool88Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0116 : BasePool := (.leaf ⟨((1817, 9706, 1610), (-9430,
    2185, -2530), (-2806, -1058, 9545)), 3, 1, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0117 : BasePool := (.leaf ⟨((-2295, 2790, -9330), (4770,
    8679, 1422), (8490, -4122, -3321)), 0, 5, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0118 : BasePool := (.node gPool8p88_pool88Part0116
    gPool8p88_pool88Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0119 : BasePool := (.leaf ⟨((1675, -5600, 8120), (-7168,
    -6349, -2900), (6776, -5332, -5075)), 2, 1, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0120 : BasePool := (.leaf ⟨((133, -9956, 980), (9644,
    -133,
    -2660), (2660, 980, 9595)), 2, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0121 : BasePool := (.node gPool8p88_pool88Part0119
    gPool8p88_pool88Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0122 : BasePool := (.node gPool8p88_pool88Part0118
    gPool8p88_pool88Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0123 : BasePool := (.node gPool8p88_pool88Part0115
    gPool8p88_pool88Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0124 : BasePool := (.node gPool8p88_pool88Part0108
    gPool8p88_pool88Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0125 : BasePool := (.node gPool8p88_pool88Part0093
    gPool8p88_pool88Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0126 : BasePool := (.node gPool8p88_pool88Part0062
    gPool8p88_pool88Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0127 : BasePool := (.leaf ⟨((4619, -7192, 5200), (-8600,
    -5075, 620),
    (2192, -4756, -8525)), 2, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0128 : BasePool := (.leaf ⟨((1141, -1088, -9880), (9440,
    -2995, 1420),
    (-3112, -9484, 685)), 2, 4, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0129 : BasePool := (.node gPool8p88_pool88Part0127
    gPool8p88_pool88Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0130 : BasePool := (.leaf ⟨((5365, 3016, -7888), (4280,
    7085, 5620),
    (7280, -6388, 2509)), 2, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0131 : BasePool := (.leaf ⟨((4619, 7192, -5200), (8600,
    -5075, 620), (-2192,
    -4756, -8525)), 3, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0132 : BasePool := (.node gPool8p88_pool88Part0130
    gPool8p88_pool88Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0133 : BasePool := (.node gPool8p88_pool88Part0129
    gPool8p88_pool88Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0134 : BasePool := (.leaf ⟨((5125, -1828, -8396), (-6700,
    -6971,
    -2572), (-5380, 6940, -4795)), 3, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0135 : BasePool := (.leaf ⟨((-5075, 6380, 5800), (7700,
    325,
    6380),
    (3880, 7700, -5075)), 3, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0136 : BasePool := (.node gPool8p88_pool88Part0134
    gPool8p88_pool88Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0137 : BasePool := (.leaf ⟨((5365, -3016, 7888), (-4280,
    7085, 5620),
    (-7280, -6388, 2509)), 3, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0138 : BasePool := (.leaf ⟨((-2185, -3634, -9062), (6670,
    -7337, 1334),
    (-7130, -5750, 4025)), 2, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0139 : BasePool := (.node gPool8p88_pool88Part0137
    gPool8p88_pool88Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0140 : BasePool := (.node gPool8p88_pool88Part0136
    gPool8p88_pool88Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0141 : BasePool := (.node gPool8p88_pool88Part0133
    gPool8p88_pool88Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0142 : BasePool := (.leaf ⟨((-8855, 4462, 1334),
    (2530, 7015, -6670), (-3910, -5566, -7337)), 2, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0143 : BasePool := (.leaf ⟨((-3205, -580, 9460),
    (-2020, -9715, -1280), (9260, -2320, 2995)), 2, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0144 : BasePool := (.node gPool8p88_pool88Part0142
    gPool8p88_pool88Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0145 : BasePool := (.leaf ⟨((6345, 7182,
    -2874), (-630, -3225, -9450), (-7710, 6174, -1593)), 0, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0146 : BasePool := (.leaf ⟨((-585, 6978,
    -7146), (6630, 5625, 4950), (7470, -4446, -4953)), 0, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0147 : BasePool := (.node gPool8p88_pool88Part0145
    gPool8p88_pool88Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0148 : BasePool := (.node gPool8p88_pool88Part0144
    gPool8p88_pool88Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0149 : BasePool := (.leaf ⟨((-6395, -2660, 7220), (-7372,
    -571, -6740), (2204, -9628, -1595)), 2, 1, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0150 : BasePool := (.leaf ⟨((4045, -8240, 3980), (1168,
    -3851, -9160), (9076, 4168, -595)), 2, 1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0151 : BasePool := (.node gPool8p88_pool88Part0149
    gPool8p88_pool88Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0152 : BasePool := (.leaf ⟨((3661, 7252, 5840), (-2900,
    -5075, 8120), (8848, -4664, 245)), 2, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0153 : BasePool := (.leaf ⟨((2605, 8236, 5048), (620,
    5075,
    -8600), (-9640, 2552, 811)), 2, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0154 : BasePool := (.node gPool8p88_pool88Part0152
    gPool8p88_pool88Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0155 : BasePool := (.node gPool8p88_pool88Part0151
    gPool8p88_pool88Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0156 : BasePool := (.node gPool8p88_pool88Part0148
    gPool8p88_pool88Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0157 : BasePool := (.node gPool8p88_pool88Part0141
    gPool8p88_pool88Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0158 : BasePool := (.leaf ⟨((1675, 3136, -9352), (-1120,
    9485, 2980), (9800, 548, 1939)), 2, 5, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0159 : BasePool := (.leaf ⟨((6395, 2660, -7220), (-4180,
    9083, -356), (6460, 3244, 6917)), 2, 5, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0160 : BasePool := (.node gPool8p88_pool88Part0158
    gPool8p88_pool88Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0161 : BasePool := (.leaf ⟨((-3245, 3688, -8716), (9160,
    3541, -1912), (2380, -8600, -4525)), 2, 5, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0162 : BasePool := (.leaf ⟨((8005, -1100, 5900), (-4420,
    5573, 7036), (-4060, -8236, 3973)), 2, 6, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0163 : BasePool := (.node gPool8p88_pool88Part0161
    gPool8p88_pool88Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0164 : BasePool := (.node gPool8p88_pool88Part0160
    gPool8p88_pool88Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0165 : BasePool := (.leaf ⟨((-6395, 2660, -7220), (7372,
    -571, -6740), (-2204, -9628,
    -1595)), 3, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0166 : BasePool := (.leaf ⟨((-6989, -748, 7120), (6380,
    -5165, 5720), (3248, 8536, 4085)),
    3, 4, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0167 : BasePool := (.node gPool8p88_pool88Part0165
    gPool8p88_pool88Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0168 : BasePool := (.leaf ⟨((755, 1060, 9920), (7132,
    6899,
    -1280), (-6976, 7168, -235)),
    3, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0169 : BasePool := (.leaf ⟨((1613, 4816, -8620), (-7216,
    -5387, -4360), (-6740, 6920, 2605)), 3,
    4, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0170 : BasePool := (.node gPool8p88_pool88Part0168
    gPool8p88_pool88Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0171 : BasePool := (.node gPool8p88_pool88Part0167
    gPool8p88_pool88Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0172 : BasePool := (.node gPool8p88_pool88Part0164
    gPool8p88_pool88Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0173 : BasePool := (.leaf ⟨((2605, -8236, -5048), (-620,
    5075, -8600), (9640,
    2552, 811)), 3, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0174 : BasePool := (.leaf ⟨((-755, -6976, 7132), (-9920,
    -235, -1280), (1060, -7168,
    -6899)), 3, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0175 : BasePool := (.node gPool8p88_pool88Part0173
    gPool8p88_pool88Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0176 : BasePool := (.leaf ⟨((-3115, -4616, 8312), (-1880,
    -8275, -5300), (9320,
    -3212, 1709)), 3, 5, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0177 : BasePool := (.leaf ⟨((7795, 2948, 5536), (1540,
    7661,
    -6248), (-6080, 5720,
    5515)), 3, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0178 : BasePool := (.node gPool8p88_pool88Part0176
    gPool8p88_pool88Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0179 : BasePool := (.node gPool8p88_pool88Part0175
    gPool8p88_pool88Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0180 : BasePool := (.leaf ⟨((-9493, 2624, -1760), (-2624,
    -3443, 9020),
    (1760, 9020, 3955)), 2, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0181 : BasePool := (.leaf ⟨((-5435, 7444, -3892), (-8380,
    -5125, 1900), (-580,
    4292, 9019)), 2, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0182 : BasePool := (.node gPool8p88_pool88Part0180
    gPool8p88_pool88Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0183 : BasePool := (.leaf ⟨((-9293, 3424, -1420), (-224,
    3307, 9440), (3700,
    8800, -2995)), 2, 4, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0184 : BasePool := (.leaf ⟨((-7979, -1672, 5800), (5720,
    -5165, 6380), (1928, 8404,
    5075)), 3, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0185 : BasePool := (.node gPool8p88_pool88Part0183
    gPool8p88_pool88Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0186 : BasePool := (.node gPool8p88_pool88Part0182
    gPool8p88_pool88Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0187 : BasePool := (.node gPool8p88_pool88Part0179
    gPool8p88_pool88Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0188 : BasePool := (.node gPool8p88_pool88Part0172
    gPool8p88_pool88Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0189 : BasePool := (.node gPool8p88_pool88Part0157
    gPool8p88_pool88Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0190 : BasePool := (.leaf ⟨((-2555, 8780, 4060),
    (6820, 4613, -5684), (-6860, 1316, -7163)), 3, 6, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0191 : BasePool := (.leaf ⟨((6345, -7182, 2874), (630,
    -3225, -9450), (7710, 6174, -1593)), 0, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0192 : BasePool := (.node gPool8p88_pool88Part0190
    gPool8p88_pool88Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0193 : BasePool := (.leaf ⟨((-6035, -2020, 7720),
    (-7652, 4211, -4880), (-2264, -8848, -4085)), 3, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0194 : BasePool := (.leaf ⟨((-1555, -8060, 5720),
    (-8060, -2317, -5456), (5720, -5456, -6133)), 3, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0195 : BasePool := (.node gPool8p88_pool88Part0193
    gPool8p88_pool88Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0196 : BasePool := (.node gPool8p88_pool88Part0192
    gPool8p88_pool88Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0197 : BasePool := (.leaf ⟨((-9,
    6090, 7938), (9870, 1305, -990), (-1638, 7830, -6009)), 0, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0198 : BasePool := (.leaf ⟨((4617, -2850,
    8406), (-4794, -8775, -342), (7470, -3870, -5415)), 0, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0199 : BasePool := (.node gPool8p88_pool88Part0197
    gPool8p88_pool88Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0200 : BasePool := (.leaf ⟨((-365,
    7780, -6280), (3620, -5755, -7340), (-9320, -2540, -2605)), 2, 0, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0201 : BasePool := (.leaf ⟨((-1959,
    -162, 9810), (-9162, 3609, -1770), (-3510, -9330, -855)), 0, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0202 : BasePool := (.node gPool8p88_pool88Part0200
    gPool8p88_pool88Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0203 : BasePool := (.node gPool8p88_pool88Part0199
    gPool8p88_pool88Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0204 : BasePool := (.node gPool8p88_pool88Part0196
    gPool8p88_pool88Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0205 : BasePool := (.leaf ⟨((6615, 4470, 6030), (-6846,
    297,
    7290), (3078, -8946, 3255)), 0, 1, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0206 : BasePool := (.leaf ⟨((-4617, -4794, 7470), (2850,
    -8775, -3870), (8406, 342, 5415)), 0, 4, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0207 : BasePool := (.node gPool8p88_pool88Part0205
    gPool8p88_pool88Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0208 : BasePool := (.leaf ⟨((-1431, 5310, -8358), (9450,
    3255, 450), (2958, -7830, -5481)), 0, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0209 : BasePool := (.leaf ⟨((-2199, -7218, -6570), (6282,
    -6201, 4710), (-7470, -3090, 5895)), 0, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0210 : BasePool := (.node gPool8p88_pool88Part0208
    gPool8p88_pool88Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0211 : BasePool := (.node gPool8p88_pool88Part0207
    gPool8p88_pool88Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0212 : BasePool := (.leaf ⟨((-2871, -6222, -7290),
    (-9222,
    -279, 3870), (-2610, 7830, -5655)), 0,
    4, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0213 : BasePool := (.leaf ⟨((3465, 906, 9342), (-1470,
    -9783, 1494), (9270, -1890, -3255)), 0, 6, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0214 : BasePool := (.node gPool8p88_pool88Part0212
    gPool8p88_pool88Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0215 : BasePool := (.leaf ⟨((-6317, -4556, 6280), (7756,
    -3917, 4960), (200, 8000, 6005)), 1, 1, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0216 : BasePool := (.leaf ⟨((8819, -2608, -3940), (-400,
    -8725, 4880), (-4708, -4144, -7795)), 1, 1, 6,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0217 : BasePool := (.node gPool8p88_pool88Part0215
    gPool8p88_pool88Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0218 : BasePool := (.node gPool8p88_pool88Part0214
    gPool8p88_pool88Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0219 : BasePool := (.node gPool8p88_pool88Part0211
    gPool8p88_pool88Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0220 : BasePool := (.node gPool8p88_pool88Part0204
    gPool8p88_pool88Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0221 : BasePool := (.leaf ⟨((-5621, 8272, 280), (6160,
    3955,
    6820), (5528,
    4004, -7315)), 1, 1, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0222 : BasePool := (.leaf ⟨((-6133, 5456, 5720), (-5456,
    2317, -8060), (-5720,
    -8060, 1555)), 1, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0223 : BasePool := (.node gPool8p88_pool88Part0221
    gPool8p88_pool88Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0224 : BasePool := (.leaf ⟨((-6125, 700, -7880), (-1412,
    9709, 1960), (7784,
    2312, -5845)), 1, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0225 : BasePool := (.leaf ⟨((1555, -260, 9880), (9412,
    3091,
    -1400), (-3016, 9512,
    725)), 1, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0226 : BasePool := (.node gPool8p88_pool88Part0224
    gPool8p88_pool88Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0227 : BasePool := (.node gPool8p88_pool88Part0223
    gPool8p88_pool88Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0228 : BasePool := (.leaf ⟨((5165, -7480, -4180), (-7832,
    -6101, 1240),
    (-3476, 2632, -9005)), 1, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0229 : BasePool := (.leaf ⟨((-133, -5644, -8260), (-4156,
    -7483, 5180),
    (-9100, 3500, -2245)), 1, 1, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0230 : BasePool := (.node gPool8p88_pool88Part0228
    gPool8p88_pool88Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0231 : BasePool := (.leaf ⟨((-3973, 6236, 6740), (-8236,
    827,
    -5620), (-4060, -7780, 4805)), 1, 1, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0232 : BasePool := (.leaf ⟨((3541, 3688, -8600), (-9160,
    3245,
    -2380), (1912, 8716, 4525)), 1, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0233 : BasePool := (.node gPool8p88_pool88Part0231
    gPool8p88_pool88Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0234 : BasePool := (.node gPool8p88_pool88Part0230
    gPool8p88_pool88Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0235 : BasePool := (.node gPool8p88_pool88Part0227
    gPool8p88_pool88Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0236 : BasePool := (.leaf ⟨((1331, -8992,
    -4180), (-5120, -4235, 7480), (-8492, 1144, -5165)), 1, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0237 : BasePool := (.leaf ⟨((1477, 9436,
    2980), (4564, -3323, 8260), (8780, 140, -4795)), 1, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0238 : BasePool := (.node gPool8p88_pool88Part0236
    gPool8p88_pool88Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0239 : BasePool := (.leaf ⟨((1939, 9352,
    2980), (-9800, 1675, 1120), (548, -3136, 9485)), 1, 1, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0240 : BasePool := (.leaf ⟨((5621, 5528, -6160),
    (280, 7315, 6820), (8272, -4004, 3955)), 1, 1, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0241 : BasePool := (.node gPool8p88_pool88Part0239
    gPool8p88_pool88Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0242 : BasePool := (.node gPool8p88_pool88Part0238
    gPool8p88_pool88Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0243 : BasePool := (.leaf ⟨((-365, 6280,
    7780), (8488, 4309, -3080), (-5284, 6488, -5485)), 1, 1, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0244 : BasePool := (.leaf ⟨((-3115, -5320,
    7880), (-9368, 301, -3500), (1624, -8468, -5075)), 1, 1, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0245 : BasePool := (.node gPool8p88_pool88Part0243
    gPool8p88_pool88Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0246 : BasePool := (.leaf ⟨((-4421,
    -2660, 8572), (5972, -8005, 596), (6700, 5380, 5125)), 1, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0247 : BasePool := (.leaf ⟨((757, -80, 9976),
    (-8240, -5645, 580), (5624, -8260, -493)), 1, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0248 : BasePool := (.node gPool8p88_pool88Part0246
    gPool8p88_pool88Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0249 : BasePool := (.node gPool8p88_pool88Part0245
    gPool8p88_pool88Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0250 : BasePool := (.node gPool8p88_pool88Part0242
    gPool8p88_pool88Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0251 : BasePool := (.node gPool8p88_pool88Part0235
    gPool8p88_pool88Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0252 : BasePool := (.node gPool8p88_pool88Part0220
    gPool8p88_pool88Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0253 : BasePool := (.node gPool8p88_pool88Part0189
    gPool8p88_pool88Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0254 : BasePool := (.node gPool8p88_pool88Part0126
    gPool8p88_pool88Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0255 : BasePool := (.leaf ⟨((5755, -8180, -260), (-5596,
    -4165, 7172), (-5972, -3980,
    -6971)), 1, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0256 : BasePool := (.leaf ⟨((3973, 2740, 8764), (-580,
    9605,
    -2740), (-9164, 580, 3973)),
    1, 2, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0257 : BasePool := (.node gPool8p88_pool88Part0255
    gPool8p88_pool88Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0258 : BasePool := (.leaf ⟨((-5459, -1100, -8312),
    (-3788,
    -8525, 3616), (-7480, 5120,
    4235)), 1, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0259 : BasePool := (.leaf ⟨((6005, -6280, -4960), (7624,
    2605, 5932), (-2432, -7340,
    6349)), 1, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0260 : BasePool := (.node gPool8p88_pool88Part0258
    gPool8p88_pool88Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0261 : BasePool := (.node gPool8p88_pool88Part0257
    gPool8p88_pool88Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0262 : BasePool := (.leaf ⟨((499, 700, -9968), (7868,
    6125,
    824), (6160,
    -7880, -245)), 1, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0263 : BasePool := (.leaf ⟨((-6293, 2320, -7424), (6800,
    -2995, -6700), (-3776,
    -9260, 307)), 1, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0264 : BasePool := (.node gPool8p88_pool88Part0262
    gPool8p88_pool88Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0265 : BasePool := (.leaf ⟨((-365, 6280, 7780), (-2696,
    7435, -6128),
    (-9628, -2320, 1421)), 1, 2, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0266 : BasePool := (.leaf ⟨((-9019, 3380, 2708), (1508,
    8315, -5356),
    (-4060, -4420, -8005)), 1, 2, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0267 : BasePool := (.node gPool8p88_pool88Part0265
    gPool8p88_pool88Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0268 : BasePool := (.node gPool8p88_pool88Part0264
    gPool8p88_pool88Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0269 : BasePool := (.node gPool8p88_pool88Part0261
    gPool8p88_pool88Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0270 : BasePool := (.leaf ⟨((-8525, -3380, 4000),
    (-2764, 9395, 2048), (-4448, 640, -8939)), 1, 2, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0271 : BasePool := (.leaf ⟨((827, -8236, -5620), (6236,
    -3973, 6740), (-7780, -4060, 4805)), 1, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0272 : BasePool := (.node gPool8p88_pool88Part0270
    gPool8p88_pool88Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0273 : BasePool := (.leaf ⟨((2675, 6500, -7120),
    (-3172, 7571, 5720), (9104, 728, 4085)), 1, 4, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0274 : BasePool := (.leaf ⟨((3221, 5072, 8000), (80,
    8435,
    -5380), (-9472, 1796, 2675)), 1, 4, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0275 : BasePool := (.node gPool8p88_pool88Part0273
    gPool8p88_pool88Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0276 : BasePool := (.node gPool8p88_pool88Part0272
    gPool8p88_pool88Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0277 : BasePool := (.leaf ⟨((-6349, -3568, 6860),
    (-5840, -3605, -7280), (5068, -8624, 205)), 1, 4, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0278 : BasePool := (.leaf ⟨((4421, 5972, -6700), (2660,
    -8005, -5380), (-8572, 596, -5125)), 1, 4, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0279 : BasePool := (.node gPool8p88_pool88Part0277
    gPool8p88_pool88Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0280 : BasePool := (.leaf ⟨((-6779, 6028, 4220),
    (-2180, 3835, -8980), (-7028, -7004, -1285)), 2, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0281 : BasePool := (.leaf ⟨((6469, 892, 7580), (5300,
    -7675, -3620), (5492, 6356, -5435)), 2, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0282 : BasePool := (.node gPool8p88_pool88Part0280
    gPool8p88_pool88Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0283 : BasePool := (.node gPool8p88_pool88Part0279
    gPool8p88_pool88Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0284 : BasePool := (.node gPool8p88_pool88Part0276
    gPool8p88_pool88Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0285 : BasePool := (.node gPool8p88_pool88Part0269
    gPool8p88_pool88Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0286 : BasePool := (.leaf ⟨((-3451, -4468, 8260), (-4060,
    8645, 2980), (-8468, -2324, -4795)), 2, 1, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0287 : BasePool := (.leaf ⟨((811, -1352, -9880), (-9880,
    1235, -980), (1352, 9836, -1235)), 2, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0288 : BasePool := (.node gPool8p88_pool88Part0286
    gPool8p88_pool88Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0289 : BasePool := (.leaf ⟨((-1043, -1724, 9800), (-6076,
    -7693, -2000), (7880, -6160, -245)), 2, 1, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0290 : BasePool := (.leaf ⟨((-3277, -8236, -4640),
    (-5036,
    5677, -6520), (8000, 200, -6005)), 2, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0291 : BasePool := (.node gPool8p88_pool88Part0289
    gPool8p88_pool88Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0292 : BasePool := (.node gPool8p88_pool88Part0288
    gPool8p88_pool88Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0293 : BasePool := (.leaf ⟨((4469, -1408, -8840), (4000,
    -8525, 3380), (-8008, -5044, -3245)), 2, 1, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0294 : BasePool := (.leaf ⟨((5491, -5312, -6460), (5600,
    8075, -1880), (6212, -2584, 7405)), 2, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0295 : BasePool := (.node gPool8p88_pool88Part0293
    gPool8p88_pool88Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0296 : BasePool := (.leaf ⟨((-1291, -9040, -4088), (8912,
    755, -4484), (4360, -4220, 7955)), 2, 2, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0297 : BasePool := (.leaf ⟨((-1229, 6700, 7328), (-9772,
    -2125, 304), (1760, -7120, 6805)), 2, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0298 : BasePool := (.node gPool8p88_pool88Part0296
    gPool8p88_pool88Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0299 : BasePool := (.node gPool8p88_pool88Part0295
    gPool8p88_pool88Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0300 : BasePool := (.node gPool8p88_pool88Part0292
    gPool8p88_pool88Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0301 : BasePool := (.leaf ⟨((-3629, 1900, 9128), (5228,
    8525, 304), (-7720, 4880, -4085)),
    2, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0302 : BasePool := (.leaf ⟨((-9901, 140, 1432), (-1268,
    -5555, -8224), (680, -8320, 5515)), 2, 2,
    13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0303 : BasePool := (.node gPool8p88_pool88Part0301
    gPool8p88_pool88Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0304 : BasePool := (.leaf ⟨((-9043, 4280, 76), (200, 245,
    10000), (4276, 9040, -307)), 2, 2, 15,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0305 : BasePool := (.leaf ⟨((3221, 8000, -5072), (-9472,
    2675, -1796), (-80, 5380, 8435)), 2, 2, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0306 : BasePool := (.node gPool8p88_pool88Part0304
    gPool8p88_pool88Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0307 : BasePool := (.node gPool8p88_pool88Part0303
    gPool8p88_pool88Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0308 : BasePool := (.leaf ⟨((-3973, -4060, 8236), (-6740,
    -4805, -5620), (6236, -7780, -827)), 2,
    2, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0309 : BasePool := (.leaf ⟨((1421, -928, -9860), (-8320,
    -5515, -680), (-5372, 8296, -1555)), 2, 4,
    7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0310 : BasePool := (.node gPool8p88_pool88Part0308
    gPool8p88_pool88Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0311 : BasePool := (.leaf ⟨((-4235, -5120, -7480),
    (-8992,
    1331, 4180), (-1144, 8492, -5165)), 2,
    4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0312 : BasePool := (.leaf ⟨((2005, 7960, 5720), (2552,
    -6061, 7540), (9464, -52, -3245)), 2, 4, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0313 : BasePool := (.node gPool8p88_pool88Part0311
    gPool8p88_pool88Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0314 : BasePool := (.node gPool8p88_pool88Part0310
    gPool8p88_pool88Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0315 : BasePool := (.node gPool8p88_pool88Part0307
    gPool8p88_pool88Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0316 : BasePool := (.node gPool8p88_pool88Part0300
    gPool8p88_pool88Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0317 : BasePool := (.node gPool8p88_pool88Part0285
    gPool8p88_pool88Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0318 : BasePool := (.leaf ⟨((-1925, -4700, -8620),
    (-7948,
    -4411,
    4180), (-5764, 7652, -2885)), 2, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0319 : BasePool := (.leaf ⟨((-1363, 5684, -8120), (1484,
    -7987,
    -5840), (-9800, -2000, 245)), 2, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0320 : BasePool := (.node gPool8p88_pool88Part0318
    gPool8p88_pool88Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0321 : BasePool := (.leaf ⟨((4907, 824, 8680), (3176,
    9107,
    -2660), (-8120, 4060, 4205)), 2, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0322 : BasePool := (.leaf ⟨((7795, -2660, -5680), (5788,
    6541,
    4880), (2416, -7088, 6635)), 2, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0323 : BasePool := (.node gPool8p88_pool88Part0321
    gPool8p88_pool88Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0324 : BasePool := (.node gPool8p88_pool88Part0320
    gPool8p88_pool88Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0325 : BasePool := (.leaf ⟨((8243, -5524, -1280),
    (-3476, -6707, 6560), (-4480, -4960, -7445)), 2, 4, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0326 : BasePool := (.leaf ⟨((-1525, -400, 9880),
    (3952, 9139, 980), (-9064, 4052, -1235)), 2, 4, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0327 : BasePool := (.node gPool8p88_pool88Part0325
    gPool8p88_pool88Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0328 : BasePool := (.leaf ⟨((4165, -6020, -6820),
    (6508, -3269, 6860), (-6356, -7292, 2555)), 2, 4, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0329 : BasePool := (.leaf ⟨((-1555, -4420, -8840),
    (-4420, -7693, 4624), (-8840, 4624, -757)), 2, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0330 : BasePool := (.node gPool8p88_pool88Part0328
    gPool8p88_pool88Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0331 : BasePool := (.node gPool8p88_pool88Part0327
    gPool8p88_pool88Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0332 : BasePool := (.node gPool8p88_pool88Part0324
    gPool8p88_pool88Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0333 : BasePool := (.leaf ⟨((-755, 8800, 4700), (9920,
    1163,
    -584), (-1060, 4616, -8813)), 2, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0334 : BasePool := (.leaf ⟨((-3245, -3380, 8840), (-9100,
    -1453, -3896), (2600, -9304, -2603)), 2, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0335 : BasePool := (.node gPool8p88_pool88Part0333
    gPool8p88_pool88Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0336 : BasePool := (.leaf ⟨((-3475, -5788, 7384), (-4700,
    -5741, -6712), (8120, -5800, -725)), 2, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0337 : BasePool := (.leaf ⟨((6355, 340, -7720), (4820,
    -7987, 3616), (-6040, -6016, -5237)), 2, 6, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0338 : BasePool := (.node gPool8p88_pool88Part0336
    gPool8p88_pool88Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0339 : BasePool := (.node gPool8p88_pool88Part0335
    gPool8p88_pool88Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0340 : BasePool := (.leaf ⟨((-5125, 7844, 3508), (-3380,
    1915, -9220), (-7900, -5908, 1669)), 2, 6,
    20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0341 : BasePool := (.leaf ⟨((5125, 1828, 8396), (6700,
    -6971, -2572), (5380, 6940, -4795)), 2, 6, 24,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0342 : BasePool := (.node gPool8p88_pool88Part0340
    gPool8p88_pool88Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0343 : BasePool := (.leaf ⟨((-3667, -8756, -3160),
    (-6644,
    83, 7480), (-6520, 4840, -5845)), 3, 1,
    7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0344 : BasePool := (.leaf ⟨((-1915, -20, -9820), (-5348,
    -8389, 1060), (-8236, 5452, 1595)), 3, 1, 9,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0345 : BasePool := (.node gPool8p88_pool88Part0343
    gPool8p88_pool88Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0346 : BasePool := (.node gPool8p88_pool88Part0342
    gPool8p88_pool88Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0347 : BasePool := (.node gPool8p88_pool88Part0339
    gPool8p88_pool88Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0348 : BasePool := (.node gPool8p88_pool88Part0332
    gPool8p88_pool88Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0349 : BasePool := (.leaf ⟨((-1363, -5684, 8120), (-1484,
    -7987, -5840),
    (9800, -2000, 245)), 3, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0350 : BasePool := (.leaf ⟨((-3451, 8932, 2900), (8780,
    4165, -2380), (-3332,
    1724, -9275)), 3, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0351 : BasePool := (.node gPool8p88_pool88Part0349
    gPool8p88_pool88Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0352 : BasePool := (.leaf ⟨((-6971, 7172, -260), (-3980,
    -4165, -8180),
    (-5972, -5596, 5755)), 3, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0353 : BasePool := (.leaf ⟨((2605, -9580, 1240), (-1684,
    -1715, -9712),
    (9512, 2320, -2059)), 3, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0354 : BasePool := (.node gPool8p88_pool88Part0352
    gPool8p88_pool88Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0355 : BasePool := (.node gPool8p88_pool88Part0351
    gPool8p88_pool88Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0356 : BasePool := (.leaf ⟨((8429, 1660, -5128), (-2372,
    -7405, -6296), (-4840, 6520, -5845)), 3, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0357 : BasePool := (.leaf ⟨((3307, -1120, 9376), (-4640,
    -8845, 580), (8224, -4540, -3443)), 3, 2, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0358 : BasePool := (.node gPool8p88_pool88Part0356
    gPool8p88_pool88Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0359 : BasePool := (.leaf ⟨((-187, 1540, 9884), (2380,
    -9595, 1540), (9716, 2380, -187)), 3, 2, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0360 : BasePool := (.leaf ⟨((-685, -8756, -4792), (8180,
    -3245,
    4760), (-5720, -3592, 7381)), 3, 6, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0361 : BasePool := (.node gPool8p88_pool88Part0359
    gPool8p88_pool88Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0362 : BasePool := (.node gPool8p88_pool88Part0358
    gPool8p88_pool88Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0363 : BasePool := (.node gPool8p88_pool88Part0355
    gPool8p88_pool88Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0364 : BasePool := (.leaf ⟨((-6805, 304,
    7328), (-7120, 2125, -6700), (-1760, -9772, -1229)), 3, 6, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0365 : BasePool := (.leaf ⟨((-4165, 5596,
    7172), (8180, 5755, 260), (-3980, 5972, -6971)), 3, 6, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0366 : BasePool := (.node gPool8p88_pool88Part0364
    gPool8p88_pool88Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0367 : BasePool := (.leaf ⟨((1555, -9640,
    -2180), (5240, -1067, 8456), (-8380, -2456, 4883)), 3, 6, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0368 : BasePool := (.leaf ⟨((9467, -3044,
    -1100), (-1844, -7867, 5900), (-2660, -5380, -8005)), 4, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0369 : BasePool := (.node gPool8p88_pool88Part0367
    gPool8p88_pool88Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0370 : BasePool := (.node gPool8p88_pool88Part0366
    gPool8p88_pool88Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0371 : BasePool := (.leaf ⟨((5261, -6752, -5180), (2080,
    -4885, 8480), (-8252, -5536, -1165)), 4, 1, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0372 : BasePool := (.leaf ⟨((-7181, -4960, 4892), (608,
    -7445, -6656), (6940, -4480, 5645)), 4, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0373 : BasePool := (.node gPool8p88_pool88Part0371
    gPool8p88_pool88Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0374 : BasePool := (.leaf ⟨((6541, 2660, 7088), (-5788,
    7795, 2416), (-4880, -5680, 6635)), 4, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0375 : BasePool := (.leaf ⟨((3245, 2380, 9160), (-8716,
    4525, 1912), (-3688, -8600, 3541)), 4, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0376 : BasePool := (.node gPool8p88_pool88Part0374
    gPool8p88_pool88Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0377 : BasePool := (.node gPool8p88_pool88Part0373
    gPool8p88_pool88Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0378 : BasePool := (.node gPool8p88_pool88Part0370
    gPool8p88_pool88Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0379 : BasePool := (.node gPool8p88_pool88Part0363
    gPool8p88_pool88Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0380 : BasePool := (.node gPool8p88_pool88Part0348
    gPool8p88_pool88Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0381 : BasePool := (.node gPool8p88_pool88Part0317
    gPool8p88_pool88Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0382 : BasePool := (.leaf ⟨((6293, -6800, -3776), (-2320,
    2995, -9260), (7424,
    6700, 307)), 4, 2, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0383 : BasePool := (.leaf ⟨((-7693, -2000, 6076), (-6160,
    -245, -7880), (1724, -9800,
    -1043)), 4, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0384 : BasePool := (.node gPool8p88_pool88Part0382
    gPool8p88_pool88Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0385 : BasePool := (.leaf ⟨((8939, 640, -4448), (2048,
    -9395, 2764), (-4000,
    -3380, -8525)), 4, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0386 : BasePool := (.leaf ⟨((-725, 1880, 9800), (-9976,
    -365, -668), (232, -9820,
    1901)), 4, 2, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0387 : BasePool := (.node gPool8p88_pool88Part0385
    gPool8p88_pool88Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0388 : BasePool := (.node gPool8p88_pool88Part0384
    gPool8p88_pool88Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0389 : BasePool := (.leaf ⟨((-8149, -4040, 4168), (232,
    -7405, -6724),
    (5800, -5380, 6125)), 4, 2, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0390 : BasePool := (.leaf ⟨((7795, -6160, -1180), (-5872,
    -7829, 2080),
    (-2204, -928, -9715)), 4, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0391 : BasePool := (.node gPool8p88_pool88Part0389
    gPool8p88_pool88Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0392 : BasePool := (.leaf ⟨((-3923, 7064, 5900), (-6136,
    2773,
    -7400), (-6860, -6520, 3245)), 4, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0393 : BasePool := (.leaf ⟨((-6139, -6548, 4420), (-7900,
    5125,
    -3380), (-52, -5564, -8315)), 4, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0394 : BasePool := (.node gPool8p88_pool88Part0392
    gPool8p88_pool88Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0395 : BasePool := (.node gPool8p88_pool88Part0391
    gPool8p88_pool88Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0396 : BasePool := (.node gPool8p88_pool88Part0388
    gPool8p88_pool88Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0397 : BasePool := (.leaf ⟨((-5419, 7192,
    4360), (200, -5075, 8620), (8408, 4756, 2605)), 4, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0398 : BasePool := (.leaf ⟨((-8813, 584, 4700),
    (4616, -1163, 8800), (1060, 9920, 755)), 4, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0399 : BasePool := (.node gPool8p88_pool88Part0397
    gPool8p88_pool88Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0400 : BasePool := (.leaf ⟨((6101, 2632, 7480),
    (-1240, -9005, 4180), (7832, -3476, -5165)), 4, 4, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0401 : BasePool := (.leaf ⟨((1477, -9436, -2980),
    (-4564, -3323, 8260), (-8780, 140, -4795)), 4, 4, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0402 : BasePool := (.node gPool8p88_pool88Part0400
    gPool8p88_pool88Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0403 : BasePool := (.node gPool8p88_pool88Part0399
    gPool8p88_pool88Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0404 : BasePool := (.leaf ⟨((2885,
    1828, -9404), (9580, -571, 2828), (-20, -9820, -1915)), 4, 6, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0405 : BasePool := (.leaf ⟨((365, -2696,
    9628), (-6280, 7435, 2320), (-7780, -6128, -1421)), 4, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0406 : BasePool := (.node gPool8p88_pool88Part0404
    gPool8p88_pool88Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0407 : BasePool := (.leaf ⟨((-3245,
    1100, -9400), (2380, -9523, -1936), (-9160, -2864, 2827)), 4, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0408 : BasePool := (.leaf ⟨((3445, 1856,
    -9208), (-2080, 9715, 1180), (9160, 1508, 3731)), 4, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0409 : BasePool := (.node gPool8p88_pool88Part0407
    gPool8p88_pool88Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0410 : BasePool := (.node gPool8p88_pool88Part0406
    gPool8p88_pool88Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0411 : BasePool := (.node gPool8p88_pool88Part0403
    gPool8p88_pool88Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0412 : BasePool := (.node gPool8p88_pool88Part0396
    gPool8p88_pool88Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0413 : BasePool := (.leaf ⟨((2245, 3500, -9100), (5180,
    7483, 4156), (8260, -5644, -133)), 4, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0414 : BasePool := (.leaf ⟨((-4795, -4820, -7340),
    (-5380,
    -4997, 6796), (-6940, 7204, -197)), 4, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0415 : BasePool := (.node gPool8p88_pool88Part0413
    gPool8p88_pool88Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0416 : BasePool := (.leaf ⟨((6955, -7192, 56), (-7160,
    -6931, -892), (680, 580, -9965)), 4, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0417 : BasePool := (.leaf ⟨((-4435, 8968, 76), (5320,
    2699,
    -8032), (-7220, -3520, -5965)), 4, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0418 : BasePool := (.node gPool8p88_pool88Part0416
    gPool8p88_pool88Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0419 : BasePool := (.node gPool8p88_pool88Part0415
    gPool8p88_pool88Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0420 : BasePool := (.leaf ⟨((2555, -9572, 1396), (-9460,
    -2171, 2428), (-2020, -1940, -9605)), 4, 6, 22,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0421 : BasePool := (.leaf ⟨((-755, -8800, -4700), (-9920,
    1163, -584), (1060, 4616, -8813)), 3, 6, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0422 : BasePool := (.node gPool8p88_pool88Part0420
    gPool8p88_pool88Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0423 : BasePool := (.leaf ⟨((-6061, -7948, -440), (-7540,
    5555, 3520), (-2552, 2464, -9355)), 2, 1, 2,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0424 : BasePool := (.leaf ⟨((-2059, -9712, 1240), (2320,
    -1715, -9580), (9512, -1684, 2605)), 2, 1, 12,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0425 : BasePool := (.node gPool8p88_pool88Part0423
    gPool8p88_pool88Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0426 : BasePool := (.node gPool8p88_pool88Part0422
    gPool8p88_pool88Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0427 : BasePool := (.node gPool8p88_pool88Part0419
    gPool8p88_pool88Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0428 : BasePool := (.leaf ⟨((725, 9880, 1400), (9976,
    -685,
    -332), (-232, 1420,
    -9901)), 3, 2, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0429 : BasePool := (.leaf ⟨((3321, 8490, -4122), (9330,
    -2295, 2790), (1422, -4770,
    -8679)), 0, 2, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0430 : BasePool := (.node gPool8p88_pool88Part0428
    gPool8p88_pool88Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0431 : BasePool := (.leaf ⟨((2745, 8250, -4950), (3630,
    3879, 8478), (8910, -4122,
    -1929)), 0, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0432 : BasePool := (.leaf ⟨((2745, -8250, 4950), (-3630,
    3879, 8478), (-8910, -4122,
    -1929)), 0, 6, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0433 : BasePool := (.node gPool8p88_pool88Part0431
    gPool8p88_pool88Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0434 : BasePool := (.node gPool8p88_pool88Part0430
    gPool8p88_pool88Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0435 : BasePool := (.leaf ⟨((3465, -906, -9342), (1470,
    -9783, 1494),
    (-9270, -1890, -3255)), 0, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0436 : BasePool := (.leaf ⟨((-8467, -3256, -4220), (1256,
    -8917, 4360),
    (-5180, 3160, 7955)), 2, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0437 : BasePool := (.node gPool8p88_pool88Part0435
    gPool8p88_pool88Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0438 : BasePool := (.leaf ⟨((-6635, -6128, 4304), (-5680,
    371,
    -8228), (4880, -7900, -3725)), 2, 6, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0439 : BasePool := (.leaf ⟨((-4165, -5596, -7172),
    (-8180,
    5755,
    260), (3980, 5972, -6971)), 2, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0440 : BasePool := (.node gPool8p88_pool88Part0438
    gPool8p88_pool88Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0441 : BasePool := (.node gPool8p88_pool88Part0437
    gPool8p88_pool88Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0442 : BasePool := (.node gPool8p88_pool88Part0434
    gPool8p88_pool88Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0443 : BasePool := (.node gPool8p88_pool88Part0427
    gPool8p88_pool88Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0444 : BasePool := (.node gPool8p88_pool88Part0412
    gPool8p88_pool88Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0445 : BasePool := (.leaf ⟨((-8525, 1172, 5104), (1900,
    9779, 928), (-4880, 1760, -8555)), 3, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0446 : BasePool := (.leaf ⟨((-8315,
    -5116, 2188), (-1420, 5755, 8060), (-5380, 6388, -5509)), 3, 6, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0447 : BasePool := (.node gPool8p88_pool88Part0445
    gPool8p88_pool88Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0448 : BasePool := (.leaf ⟨((-5365, 7480, 3920), (6728,
    979,
    7340), (5104, 6572, -5555)), 3, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0449 : BasePool := (.leaf ⟨((-9715,
    1180, -2080), (-1508, 3731, 9160), (1856, 9208, -3445)), 3, 1, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0450 : BasePool := (.node gPool8p88_pool88Part0448
    gPool8p88_pool88Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0451 : BasePool := (.node gPool8p88_pool88Part0447
    gPool8p88_pool88Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0452 : BasePool := (.leaf ⟨((-4045, 9040, -1420), (-6128,
    -3829, -6920), (-6796, -1928, 7085)), 3, 1, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0453 : BasePool := (.leaf ⟨((-3255, -9198, 2214), (-7830,
    1305, -6090), (5310, -3714, -7623)), 0, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0454 : BasePool := (.node gPool8p88_pool88Part0452
    gPool8p88_pool88Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0455 : BasePool := (.leaf ⟨((-2933, -1544, -9440),
    (-9544,
    1133, 2780), (640, 9820, -1805)), 1, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0456 : BasePool := (.leaf ⟨((5909, 5312, 6080), (-6080,
    7885, -980), (-5312, -3116, 7885)), 1, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0457 : BasePool := (.node gPool8p88_pool88Part0455
    gPool8p88_pool88Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0458 : BasePool := (.node gPool8p88_pool88Part0454
    gPool8p88_pool88Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0459 : BasePool := (.node gPool8p88_pool88Part0451
    gPool8p88_pool88Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0460 : BasePool := (.leaf ⟨((-6955, -4840, -5320), (6712,
    -1709, -7220), (2584, -8588, 4435)), 1,
    1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0461 : BasePool := (.leaf ⟨((3835, 8980, 2180), (-7748,
    4411, -4540), (-5036, 52, 8645)), 2, 1, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0462 : BasePool := (.node gPool8p88_pool88Part0460
    gPool8p88_pool88Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0463 : BasePool := (.leaf ⟨((8693, 3224, 3760), (4376,
    -8557, -2780), (2320, 4060, -8845)), 2, 1,
    10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0464 : BasePool := (.leaf ⟨((-1555, -9640, -2180),
    (-9512,
    2059, -2320), (2684, 1712, -9485)), 2, 1, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0465 : BasePool := (.node gPool8p88_pool88Part0463
    gPool8p88_pool88Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0466 : BasePool := (.node gPool8p88_pool88Part0462
    gPool8p88_pool88Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0467 : BasePool := (.leaf ⟨((6157, 7876, -400), (-4924,
    3443, -8000), (-6160, 5120, 5995)),
    2, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0468 : BasePool := (.leaf ⟨((-1211, 9748, -1900), (5380,
    -965, -8380), (-8348, -2036, -5125)), 2,
    4, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0469 : BasePool := (.node gPool8p88_pool88Part0467
    gPool8p88_pool88Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0470 : BasePool := (.leaf ⟨((9395, -332, -3424), (-2740,
    5299, -8032), (2080, 8480, 4885)),
    3, 6, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0471 : BasePool := (.leaf ⟨((-2933, 1544, 9440), (9544,
    1133, 2780), (-640, 9820, -1805)), 4, 4, 3,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0472 : BasePool := (.node gPool8p88_pool88Part0470
    gPool8p88_pool88Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0473 : BasePool := (.node gPool8p88_pool88Part0469
    gPool8p88_pool88Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0474 : BasePool := (.node gPool8p88_pool88Part0466
    gPool8p88_pool88Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0475 : BasePool := (.node gPool8p88_pool88Part0459
    gPool8p88_pool88Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0476 : BasePool := (.leaf ⟨((5909, -5312, -6080), (6080,
    7885, -980), (5312,
    -3116, 7885)), 4, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0477 : BasePool := (.leaf ⟨((-5419, -7192, -4360), (-200,
    -5075, 8620), (-8408,
    4756, 2605)), 1, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0478 : BasePool := (.node gPool8p88_pool88Part0476
    gPool8p88_pool88Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0479 : BasePool := (.leaf ⟨((-7795, 4640, -4220), (1760,
    -4843, -8576),
    (-6020, -7424, 2957)), 2, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0480 : BasePool := (.leaf ⟨((2995, -9460, 1280), (-7412,
    -1459, 6560),
    (-6016, -2912, -7445)), 4, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0481 : BasePool := (.node gPool8p88_pool88Part0479
    gPool8p88_pool88Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0482 : BasePool := (.node gPool8p88_pool88Part0478
    gPool8p88_pool88Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0483 : BasePool := (.leaf ⟨((-713, 3266, 9430), (-9890,
    -1495, -230), (1334, -9338, 3335)), 3, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0484 : BasePool := (.leaf ⟨((9325, -3620, 200), (-3100,
    -7675,
    5620), (-1880, -5300, -8275)), 2, 0, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0485 : BasePool := (.node gPool8p88_pool88Part0483
    gPool8p88_pool88Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0486 : BasePool := (.leaf ⟨((-7405, 5240, -4220), (4040,
    -1555, -9020), (-5380, -8380, -965)), 2, 0, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0487 : BasePool := (.leaf ⟨((7047, 1554, 6930), (-6090,
    6345, 4770), (-3654, -7578, 5415)), 0, 4, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0488 : BasePool := (.node gPool8p88_pool88Part0486
    gPool8p88_pool88Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0489 : BasePool := (.node gPool8p88_pool88Part0485
    gPool8p88_pool88Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0490 : BasePool := (.node gPool8p88_pool88Part0482
    gPool8p88_pool88Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0491 : BasePool := (.leaf ⟨((8631,
    -150, 5058), (1470, -9495, -2790), (4842, 3150, -8169)), 0, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0492 : BasePool := (.leaf ⟨((7047, 3654,
    6090), (6930, -5415, -4770), (1554, 7578, -6345)), 0, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0493 : BasePool := (.node gPool8p88_pool88Part0491
    gPool8p88_pool88Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0494 : BasePool := (.leaf ⟨((5701,
    -4532, 6860), (6140, -3205, -7220), (5468, 8324, 955)), 2, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0495 : BasePool := (.leaf ⟨((1723, 2764,
    -9460), (9764, 827, 2020), (1340, -9580, -2555)), 2, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0496 : BasePool := (.node gPool8p88_pool88Part0494
    gPool8p88_pool88Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0497 : BasePool := (.node gPool8p88_pool88Part0493
    gPool8p88_pool88Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0498 : BasePool := (.leaf ⟨((7379,
    872, 6700), (-6040, -3595, 7120), (3028, -9296, -2125)), 2, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0499 : BasePool := (.leaf ⟨((9659, 2012,
    1660), (-1420, -1285, 9820), (2188, -9716, -955)), 2, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0500 : BasePool := (.node gPool8p88_pool88Part0498
    gPool8p88_pool88Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0501 : BasePool := (.leaf ⟨((-8525,
    -3380, -4000), (5044, -3245, -8008), (1408, -8840, 4469)), 2, 2, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0502 : BasePool := (.leaf ⟨((2125, 7120,
    -6700), (9296, -3595, -872), (-3028, -6040, -7379)), 2, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0503 : BasePool := (.node gPool8p88_pool88Part0501
    gPool8p88_pool88Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0504 : BasePool := (.node gPool8p88_pool88Part0500
    gPool8p88_pool88Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0505 : BasePool := (.node gPool8p88_pool88Part0497
    gPool8p88_pool88Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0506 : BasePool := (.node gPool8p88_pool88Part0490
    gPool8p88_pool88Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0507 : BasePool := (.node gPool8p88_pool88Part0475
    gPool8p88_pool88Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0508 : BasePool := (.node gPool8p88_pool88Part0444
    gPool8p88_pool88Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0509 : BasePool := (.node gPool8p88_pool88Part0381
    gPool8p88_pool88Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p88_pool88Part0510 : BasePool := (.node gPool8p88_pool88Part0254
    gPool8p88_pool88Part0509)

/-- Generated certificate root. -/
noncomputable def pool88 : BasePool := gPool8p88_pool88Part0510

theorem pool88_ok : poolValid 23 29 dirs23 dirs29 pool88 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
